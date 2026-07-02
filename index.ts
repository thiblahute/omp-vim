/**
 * pi-vim — omp-native port
 *
 * Vim-style modal editing for omp's TUI editor. Subclasses omp's
 * `CustomEditor` (correct `super(theme)` constructor) and implements modal
 * editing on top of omp's PUBLIC Editor API:
 *   - `getText()` / `setText()` for buffer snapshots
 *   - `getCursor()` / `getLines()` for state reads
 *   - `super.handleInput(escapeSeq)` for cursor movement + deletion
 *     (omp's Editor matches default terminal escape sequences)
 *   - own undo/redo stack (snapshots of {text, cursor})
 *
 * The pre-fork `@earendil-works/pi-tui` Editor used soft TS-private fields
 * (`this.state.lines`, `this.state.cursorLine`, …) that pi-vim reached into
 * via a cast. omp's Editor uses hard `#`-private fields, so this port never
 * touches base-class state directly — only public methods and escape-sequence
 * feeding.
 */

import { spawn, spawnSync } from "node:child_process";

import {
  CustomEditor,
  type ExtensionAPI,
} from "@oh-my-pi/pi-coding-agent";
import {
  CURSOR_MARKER,
  Key,
  matchesKey,
  truncateToWidth,
  visibleWidth,
} from "@oh-my-pi/pi-tui";
import {
  type ClipboardMirrorPolicy,
  DEFAULT_CLIPBOARD_MIRROR_POLICY,
  type RegisterWriteSource,
  resolveClipboardMirrorPolicy,
} from "./clipboard-policy.js";
import {
  findCharMotionTarget,
  findFirstNonWhitespaceColumn,
  findParagraphMotionTarget,
  getLineGraphemes,
  reverseCharMotion,
  type WordMotionClass,
} from "./motions.js";
import {
  type ModeChangeSettings,
  type ModeColorSettings,
  readPiVimSettings,
} from "./settings.js";
import {
  resolveDelimitedTextObjectRange,
  resolveMatchingPairMotionTarget,
  resolveWordTextObjectRange,
  type TextObjectKind,
  type TextObjectRange,
  type WordTextObjectClass,
} from "./text-objects.js";
import type {
  CharMotion,
  LastCharMotion,
  Mode,
  PendingMotion,
  PendingOperator,
} from "./types.js";
import {
  CHAR_MOTION_KEYS,
  CTRL_A,
  CTRL_E,
  CTRL_K,
  CTRL_R,
  CTRL_UNDERSCORE,
  ESC_DOWN,
  ESC_LEFT,
  ESC_RIGHT,
  ESC_UP,
  NEWLINE,
  NORMAL_KEYS,
} from "./types.js";
import {
  WordBoundaryCache,
  type WordMotionDirection,
  type WordMotionTarget,
} from "./word-boundary-cache.js";

const MAX_COUNT = 9999;
const SOFTWARE_CURSOR_START = "\x1b[7m";
const INSERT_CURSOR_SHAPE = "\x1b[5 q";
const BLOCK_CURSOR_SHAPE = "\x1b[1 q";
const RESET_CURSOR_SHAPE = "\x1b[0 q";
const MODE_COLORS = {
  insert: "borderMuted",
  normal: "borderAccent",
  ex: "warning",
} as const;
const TOKEN = /^[A-Za-z][A-Za-z0-9_-]{0,63}$/;

export interface EditorSnapshot {
  text: string;
  cursor: { line: number; col: number };
}

type ModeColorKey = keyof typeof MODE_COLORS;
type ModeColorizers = Record<ModeColorKey, (s: string) => string>;
export interface ModalEditorOptions {
  labelColorizers?: ModeColorizers | null;
  borderColorizers?: ModeColorizers | null;
}
type ThemeLike = { fg(token: string, text: string): string };

type CursorShapeSequence =
  | typeof INSERT_CURSOR_SHAPE
  | typeof BLOCK_CURSOR_SHAPE
  | typeof RESET_CURSOR_SHAPE;

type CursorShapeRuntime = {
  getShowHardwareCursor?: () => boolean;
  writeCursorShape?: (seq: string) => void;
};
type CursorShapeCleanup = (event: unknown) => void;
type ModeChangeCommandRunner = (command: string) => void;

// ─── cursor-shape helpers ──────────────────────────────────────────────────

function enableCursorShapeSupport(tui: {
  getShowHardwareCursor?: () => boolean;
  write?: (data: string) => void;
  on?: (event: string, cb: () => void) => () => void;
}): CursorShapeCleanup | null {
  if (typeof tui.write !== "function") return null;
  const restore = () => {
    try {
      tui.write!(RESET_CURSOR_SHAPE);
    } catch {}
  };
  const onLeave = typeof tui.on === "function" ? tui.on("leave", restore) : null;
  return () => {
    restore();
    onLeave?.();
  };
}

function stripSoftwareCursorAfterMarker(line: string): string {
  const markerIndex = line.indexOf(CURSOR_MARKER);
  if (markerIndex === -1) return line;
  const searchStart = markerIndex + CURSOR_MARKER.length;
  const cursorStart = line.indexOf(SOFTWARE_CURSOR_START, searchStart);
  if (cursorStart === -1) return line;
  const before = line.slice(0, cursorStart);
  const afterStart = cursorStart + SOFTWARE_CURSOR_START.length;
  for (const reset of ["\x1b[0m", "\x1b[27m"]) {
    const ri = line.indexOf(reset, afterStart);
    if (ri !== -1) return before + line.slice(ri + reset.length);
  }
  return before + line.slice(afterStart);
}

// ─── mode colorizers ───────────────────────────────────────────────────────

function resolveModeColors(
  settings: ModeColorSettings | undefined,
): Required<ModeColorSettings> {
  const fallback = MODE_COLORS;
  const result: Required<ModeColorSettings> = {
    insert: settings?.insert ?? fallback.insert,
    normal: settings?.normal ?? fallback.normal,
    ex: settings?.ex ?? fallback.ex,
  };
  for (const k of ["insert", "normal", "ex"] as const) {
    if (!TOKEN.test(result[k])) result[k] = fallback[k];
  }
  return result;
}

function buildModeColorizers(
  theme: ThemeLike,
  colors: Required<ModeColorSettings>,
  transform?: (s: string) => string,
): ModeColorizers {
  const wrap = (token: string) => {
    const fn = (s: string) => theme.fg(token, s);
    return transform ? (s: string) => transform(fn(s)) : fn;
  };
  return {
    insert: wrap(colors.insert),
    normal: wrap(colors.normal),
    ex: wrap(colors.ex),
  };
}

// ─── mode-change command runner (IME switching) ────────────────────────────

let pendingModeChangeTimer: ReturnType<typeof setTimeout> | null = null;
let pendingModeChangeChild: ReturnType<typeof spawn> | null = null;

function clearPendingModeChangeCommand(): void {
  if (pendingModeChangeTimer) {
    clearTimeout(pendingModeChangeTimer);
    pendingModeChangeTimer = null;
  }
  if (pendingModeChangeChild) {
    try {
      pendingModeChangeChild.kill("SIGTERM");
    } catch {}
    pendingModeChangeChild = null;
  }
}

function createModeChangeHandler(
  settings: ModeChangeSettings | undefined,
  emit: (event: { mode: Mode; previousMode: Mode }) => void,
): ((mode: Mode, prevMode: Mode) => void) | null {
  if (!settings) return null;
  return (mode, previousMode) => {
    emit({ mode, previousMode });
    if (mode === previousMode) return;
    const command = settings[mode];
    if (typeof command !== "string" || command.length === 0) {
      clearPendingModeChangeCommand();
      return;
    }
    clearPendingModeChangeCommand();
    try {
      pendingModeChangeChild = spawn(command, {
        shell: true,
        stdio: "ignore",
        detached: false,
      });
      const child = pendingModeChangeChild;
      pendingModeChangeTimer = setTimeout(() => {
        try {
          child.kill("SIGTERM");
        } catch {}
      }, 2000);
      child.on?.("exit", () => {
        if (pendingModeChangeChild === child) pendingModeChangeChild = null;
        if (pendingModeChangeTimer) {
          clearTimeout(pendingModeChangeTimer);
          pendingModeChangeTimer = null;
        }
      });
    } catch {}
  };
}

// ─── clipboard helpers ─────────────────────────────────────────────────────

const CLIPBOARD_HELPER_SOURCE = `
import { copyToClipboard } from "@oh-my-pi/pi-coding-agent";
const chunks = [];
for await (const chunk of process.stdin) chunks.push(chunk);
const text = Buffer.concat(chunks).toString("utf8");
await copyToClipboard(text);
`.trim();

const CLIPBOARD_READ_HELPER_SOURCE = `
const { spawnSync } = require("node:child_process");
const r = spawnSync(process.platform === "darwin" ? "pbpaste" : "powershell.exe", ["-command", "Get-Clipboard -Raw"], { encoding: "utf8", timeout: 750 });
process.stdout.write(r.stdout || "");
`.trim();

function writeClipboard(text: string, signal: AbortSignal): Promise<void> {
  return new Promise((resolve, reject) => {
    let stdin: import("node:stream").Writable | null = null;
    const child = spawn(
      process.execPath,
      ["--eval", CLIPBOARD_HELPER_SOURCE],
      { stdio: ["pipe", "ignore", "ignore"], signal },
    );
    stdin = child.stdin;
    if (!stdin) {
      child.kill();
      reject(new Error("clipboard stdin unavailable"));
      return;
    }
    stdin.end(text);
    child.on("error", reject);
    child.on("exit", (code) => {
      if (code === 0) resolve();
      else reject(new Error(`clipboard write exited ${code}`));
    });
  });
}

function readClipboard(): string | null {
  try {
    const r = spawnSync(
      process.execPath,
      ["--eval", CLIPBOARD_READ_HELPER_SOURCE],
      { encoding: "utf8", timeout: 750, maxBuffer: 1024 * 1024 },
    );
    return r.stdout || null;
  } catch {
    return null;
  }
}

// ─── ModalEditor ───────────────────────────────────────────────────────────

type EditorTheme = {
  borderColor: (str: string) => string;
  selectList: unknown;
  symbols: { boxRound: { topLeft: string; topRight: string; bottomLeft: string; bottomRight: string; horizontal: string; vertical: string } };
  editorPaddingX?: number;
};
type TUILike = {
  getShowHardwareCursor?: () => boolean;
  write?: (data: string) => void;
  requestRender?: () => void;
  on?: (event: string, cb: () => void) => () => void;
};
type KeybindingsLike = {
  matches: (data: string, action: string) => boolean;
};

export class ModalEditor extends CustomEditor {
  private mode: Mode = "insert";
  private pendingMotion: PendingMotion = null;
  private pendingOperator: PendingOperator = null;
  private pendingTextObject: TextObjectKind | null = null;
  private count = 0;
  private register = "";
  private lastCharMotion: LastCharMotion | null = null;
  private undoStack: EditorSnapshot[] = [];
  private redoStack: EditorSnapshot[] = [];
  private wordBoundaryCache = new WordBoundaryCache();

  private labelColorizers: ModeColorizers | null;
  private borderColorizers: ModeColorizers | null;
  private cursorShapeRuntime: CursorShapeRuntime | null = null;
  private lastCursorShapeSequence: CursorShapeSequence | null = null;

  private tui: TUILike;
  private kb: KeybindingsLike;

  private quitFn: (() => void) | null = null;
  private notifyFn: ((message: string) => void) | null = null;
  private modeChangeFn: ((mode: Mode, prevMode: Mode) => void) | null = null;
  private clipboardMirrorPolicy: ClipboardMirrorPolicy = DEFAULT_CLIPBOARD_MIRROR_POLICY;

  private pendingExCommand = "";
  private inExMode = false;
  private lastLineCache: { l: string; w: number; label: string; result: string } = {
    l: "",
    w: 0,
    label: "",
    result: "",
  };

  constructor(
    tui: TUILike,
    theme: EditorTheme,
    kb: KeybindingsLike,
    opts?: ModalEditorOptions,
  ) {
    super(theme);
    this.tui = tui;
    this.kb = kb;
    this.labelColorizers = opts?.labelColorizers ?? null;
    this.borderColorizers = opts?.borderColorizers ?? null;
    this.installModeBorderColorizer();
  }

  // ── mode ─────────────────────────────────────────────────────────────────

  private getModeLabel(): string {
    if (this.inExMode) return ` -- ${this.pendingExCommand || ":"} -- `;
    return this.mode === "insert" ? " INSERT " : " NORMAL ";
  }

  private getModeLabelColorizer(): ((s: string) => string) | null {
    const key: ModeColorKey = this.inExMode ? "ex" : this.mode;
    return this.labelColorizers?.[key] ?? null;
  }

  private setMode(next: Mode = "insert"): void {
    if (this.mode === next) return;
    const prev = this.mode;
    this.mode = next;
    this.pendingMotion = null;
    this.pendingOperator = null;
    this.pendingTextObject = null;
    this.count = 0;
    this.modeChangeFn?.(next, prev);
    this.tui.requestRender?.();
  }

  private installModeBorderColorizer(): void {
    if (!this.borderColorizers) return;
    const base = this.borderColor;
    const modeBorder = (text: string) =>
      (this.borderColorizers?.[this.inExMode ? "ex" : this.mode] ?? base)(text);
    this.borderColor = modeBorder;
  }

  // ── register / clipboard ──────────────────────────────────────────────────

  private setClipboardMirrorPolicy(p: ClipboardMirrorPolicy): void {
    this.clipboardMirrorPolicy = p;
  }

  private setQuitFn(fn: () => void): void {
    this.quitFn = fn;
  }

  private setNotifyFn(fn: (message: string) => void): void {
    this.notifyFn = fn;
  }

  private setModeChangeFn(fn: (mode: Mode, prevMode: Mode) => void): void {
    this.modeChangeFn = fn;
  }

  private writeToRegister(text: string, source: RegisterWriteSource = "mutation"): void {
    this.register = text;
    if (this.clipboardMirrorPolicy === "all" || (this.clipboardMirrorPolicy === "yank" && source === "yank")) {
      if (text.length === 0) return;
      const controller = new AbortController();
      void writeClipboard(text, controller.signal).catch(() => {});
    }
  }

  private getRegisterText(): string {
    if (this.register) return this.register;
    if (this.clipboardMirrorPolicy !== "never") {
      const clip = readClipboard();
      if (clip !== null) return clip;
    }
    return "";
  }

  // ── undo / redo (own stack) ───────────────────────────────────────────────

  private captureSnapshot(): EditorSnapshot {
    return { text: this.getText(), cursor: this.getCursor() };
  }

  private pushUndo(): void {
    this.undoStack.push(this.captureSnapshot());
    if (this.undoStack.length > 100) this.undoStack.shift();
    this.redoStack.length = 0;
  }

  private restoreSnapshot(s: EditorSnapshot): void {
    this.setText(s.text);
    this.setCursorTo(s.cursor.line, s.cursor.col);
  }

  private performUndo(): void {
    const snap = this.undoStack.pop();
    if (!snap) return;
    this.redoStack.push(this.captureSnapshot());
    this.restoreSnapshot(snap);
  }

  private performRedo(): void {
    const snap = this.redoStack.pop();
    if (!snap) return;
    this.undoStack.push(this.captureSnapshot());
    this.restoreSnapshot(snap);
  }

  // ── cursor positioning ────────────────────────────────────────────────────
  //
  // omp's Editor has no public setCursor(line, col). We position the cursor by
  // feeding escape sequences to super.handleInput(), which omp's Editor
  // matches against its default keybindings:
  //   \x1b[D = left, \x1b[C = right, \x1b[A = up, \x1b[B = down
  //   \x01 = ctrl+a = line start, \x05 = ctrl+e = line end
  // For absolute positioning we go to line start (ctrl+a), then move right N.

  private setCursorTo(line: number, col: number): void {
    const cur = this.getCursor();
    // Move to target line via up/down
    const lineDelta = line - cur.line;
    if (lineDelta !== 0) {
      const seq = lineDelta > 0 ? ESC_DOWN : ESC_UP;
      for (let i = 0; i < Math.abs(lineDelta); i++) super.handleInput(seq);
    }
    // Now move to line start, then right col
    super.handleInput(CTRL_A);
    for (let i = 0; i < col; i++) super.handleInput(ESC_RIGHT);
  }

  private moveCursorBy(delta: number): void {
    if (delta === 0) return;
    const seq = delta > 0 ? ESC_RIGHT : ESC_LEFT;
    for (let i = 0; i < Math.abs(delta); i++) super.handleInput(seq);
  }

  private moveCursorVertically(delta: number): void {
    if (delta === 0) return;
    const seq = delta > 0 ? ESC_DOWN : ESC_UP;
    for (let i = 0; i < Math.abs(delta); i++) super.handleInput(seq);
  }

  private moveCursorToLineStart(lineIndex: number): void {
    const lines = this.getLines();
    const target = Math.max(0, Math.min(lineIndex, lines.length - 1));
    this.setCursorTo(target, 0);
  }

  private moveCursorToFirstNonWhitespace(): void {
    const { line, col } = this.getCursor();
    const text = this.getLines()[line] ?? "";
    const target = findFirstNonWhitespaceColumn(text);
    this.setCursorTo(line, target);
  }

  private moveCursorToLineEnd(lineIndex: number): void {
    const lines = this.getLines();
    const target = Math.max(0, Math.min(lineIndex, lines.length - 1));
    this.setCursorTo(target, (lines[target] ?? "").length);
  }

  private moveCursorToBufferEnd(): void {
    const lines = this.getLines();
    this.moveCursorToLineStart(Math.max(0, lines.length - 1));
  }

  private isCursorAtOrPastEol(): boolean {
    const { line, col } = this.getCursor();
    const text = this.getLines()[line] ?? "";
    return col >= text.length;
  }

  // ── absolute index helpers ────────────────────────────────────────────────

  private getAbsoluteIndex(line: number, col: number): number {
    const lines = this.getLines();
    let idx = 0;
    for (let i = 0; i < line; i++) idx += (lines[i] ?? "").length + 1;
    return idx + col;
  }

  private getAbsoluteIndexFromCursor(): number {
    const c = this.getCursor();
    return this.getAbsoluteIndex(c.line, c.col);
  }

  private getCursorFromAbsoluteIndex(text: string, abs: number): { line: number; col: number } {
    const lines = text.split("\n");
    let remaining = abs;
    for (let i = 0; i < lines.length; i++) {
      const len = (lines[i] ?? "").length;
      if (remaining <= len) return { line: i, col: remaining };
      remaining -= len + 1;
    }
    return { line: Math.max(0, lines.length - 1), col: (lines[lines.length - 1] ?? "").length };
  }

  // ── count ─────────────────────────────────────────────────────────────────

  private takeCount(min: number = 1): number {
    const c = this.count >= min ? this.count : min;
    this.count = 0;
    return Math.min(c, MAX_COUNT);
  }

  private hasPendingCount(): boolean {
    return this.count > 0;
  }

  // ── buffer mutation ───────────────────────────────────────────────────────
  //
  // Replace text in the buffer and position the cursor. We snapshot before
  // (for undo), call setText, then position the cursor.

  private replaceText(newText: string, cursorAbs: number): void {
    this.pushUndo();
    this.setText(newText);
    const { line, col } = this.getCursorFromAbsoluteIndex(newText, cursorAbs);
    this.setCursorTo(line, col);
    this.onChange?.(this.getText());
    this.tui.requestRender?.();
  }

  private replaceTextInBuffer(newText: string, cursorAbs: number): void {
    this.replaceText(newText, cursorAbs);
  }

  private deleteRangeByAbsolute(startAbs: number, endAbs: number): void {
    const text = this.getText();
    const newText = text.slice(0, startAbs) + text.slice(endAbs);
    this.replaceText(newText, startAbs);
  }

  private deleteRange(
    col: number,
    targetCol: number,
    inclusive: boolean,
  ): void {
    const cursor = this.getCursor();
    const line = this.getLines()[cursor.line] ?? "";
    const lineStartAbs = this.getAbsoluteIndex(cursor.line, 0);
    const start = Math.min(col, targetCol);
    const rawEnd = Math.max(col, targetCol) + (inclusive ? 1 : 0);
    const end = Math.min(rawEnd, line.length);
    this.deleteRangeByAbsolute(lineStartAbs + start, lineStartAbs + end);
  }

  // ── register yank helpers ─────────────────────────────────────────────────

  private yankRange(col: number, targetCol: number, inclusive: boolean): void {
    const line = this.getLines()[this.getCursor().line] ?? "";
    const start = Math.min(col, targetCol);
    const rawEnd = Math.max(col, targetCol) + (inclusive ? 1 : 0);
    const end = Math.min(rawEnd, line.length);
    this.writeToRegister(line.slice(start, end), "yank");
  }

  private yankRangeByAbsolute(startAbs: number, endAbs: number): void {
    const text = this.getText();
    this.writeToRegister(text.slice(startAbs, endAbs), "yank");
  }

  // ── linewise helpers ──────────────────────────────────────────────────────

  private getNormalizedLineRange(
    startLine: number,
    endLine: number,
  ): { start: number; end: number } {
    const lines = this.getLines();
    const last = Math.max(0, lines.length - 1);
    return {
      start: Math.max(0, Math.min(startLine, last)),
      end: Math.max(0, Math.min(endLine, last)),
    };
  }

  private getLinewisePayload(startLine: number, endLine: number): string {
    const lines = this.getLines();
    const { start, end } = this.getNormalizedLineRange(startLine, endLine);
    return `${lines.slice(start, end + 1).join("\n")}\n`;
  }

  private getLinewiseRangeAbs(startLine: number, endLine: number): { startAbs: number; endAbs: number } {
    const lines = this.getLines();
    const text = this.getText();
    const { start, end } = this.getNormalizedLineRange(startLine, endLine);
    const startAbs = this.getAbsoluteIndex(start, 0);
    const lastLine = Math.max(0, lines.length - 1);
    const endAbs =
      end >= lastLine
        ? text.length
        : this.getAbsoluteIndex(end + 1, 0) - 1;
    return { startAbs, endAbs };
  }

  private deleteLineRange(startLine: number, endLine: number): void {
    const lines = this.getLines();
    if (lines.length === 0) return;
    const payload = this.getLinewisePayload(startLine, endLine);
    this.writeToRegister(payload);
    const { startAbs, endAbs } = this.getLinewiseRangeAbs(startLine, endLine);
    const text = this.getText();
    let newText = text.slice(0, startAbs) + text.slice(endAbs);
    // Ensure we don't leave an empty buffer with no lines
    if (newText.length === 0) newText = "";
    this.replaceText(newText, startAbs);
    // Move to first non-whitespace of the new current line
    this.moveCursorToFirstNonWhitespace();
  }

  private yankLineRange(startLine: number, endLine: number): void {
    if (this.getLines().length === 0) return;
    this.writeToRegister(this.getLinewisePayload(startLine, endLine), "yank");
  }

  // ── paste ─────────────────────────────────────────────────────────────────

  private putAfter(): void {
    const count = this.takeCount(1);
    const text = this.getRegisterText();
    if (!text) return;
    if (text.endsWith("\n")) {
      // Linewise: open line below and insert content
      const content = text.slice(0, -1);
      for (let i = 0; i < count; i++) {
        super.handleInput(CTRL_E);
        super.handleInput(NEWLINE);
        super.handleInput(ESC_UP);
        for (const char of content) {
          super.handleInput(char === "\n" ? NEWLINE : char);
        }
      }
      return;
    }
    if (!this.isCursorAtOrPastEol()) super.handleInput(ESC_RIGHT);
    for (let i = 0; i < count; i++) {
      for (const char of text) super.handleInput(char === "\n" ? NEWLINE : char);
    }
  }

  private putBefore(): void {
    const count = this.takeCount(1);
    const text = this.getRegisterText();
    if (!text) return;
    if (text.endsWith("\n")) {
      const content = text.slice(0, -1);
      for (let i = 0; i < count; i++) {
        super.handleInput(CTRL_A);
        super.handleInput(NEWLINE);
        super.handleInput(ESC_UP);
        for (const char of content) {
          super.handleInput(char === "\n" ? NEWLINE : char);
        }
      }
      return;
    }
    super.handleInput(CTRL_A);
    for (let i = 0; i < count; i++) {
      for (const char of text) super.handleInput(char === "\n" ? NEWLINE : char);
    }
  }

  // ── open line ─────────────────────────────────────────────────────────────

  private openLineBelow(): void {
    super.handleInput(CTRL_E);
    super.handleInput(NEWLINE);
    this.setMode("insert");
  }

  private openLineAbove(): void {
    super.handleInput(CTRL_A);
    super.handleInput(NEWLINE);
    super.handleInput(ESC_UP);
    this.setMode("insert");
  }

  // ── single-key edits ──────────────────────────────────────────────────────

  private deleteChar(): void {
    const count = this.takeCount(1);
    const { line, col } = this.getCursor();
    const text = this.getLines()[line] ?? "";
    if (col >= text.length) return;
    const graphemes = getLineGraphemes(text);
    let end = col + 1;
    for (let i = 0; i < count; i++) {
      const g = graphemes[end];
      if (g) end = g.end;
      else end++;
    }
    this.deleteRange(col, end - 1, true);
  }

  private replaceChar(char: string): void {
    const count = this.takeCount(1);
    const { line, col } = this.getCursor();
    const text = this.getLines()[line] ?? "";
    if (col >= text.length) return;
    const newText = text.slice(0, col) + char.repeat(count) + text.slice(col + count);
    const fullText = this.getText();
    const lineStartAbs = this.getAbsoluteIndex(line, 0);
    this.replaceText(
      fullText.slice(0, lineStartAbs) + newText + fullText.slice(lineStartAbs + text.length),
      lineStartAbs + col + count - 1,
    );
  }

  // ── word motions ──────────────────────────────────────────────────────────

  private findWordTarget(
    motion: "w" | "b" | "e" | "W" | "B" | "E",
    count: number = 1,
  ): boolean {
    const semanticClass: WordMotionClass =
      motion === "W" || motion === "B" || motion === "E" ? "WORD" : "word";
    const direction: WordMotionDirection =
      motion === "b" || motion === "B" ? "backward" : "forward";
    const target: WordMotionTarget =
      motion === "e" || motion === "E" ? "end" : "start";

    for (let i = 0; i < count; i++) {
      const { line, col } = this.getCursor();
      const lines = this.getLines();
      const text = this.getText();

      // Try line-local first
      const lineText = lines[line] ?? "";
      const targetCol = this.wordBoundaryCache.tryFindTarget(
        lineText,
        col,
        direction,
        target,
        semanticClass,
      );

      if (targetCol !== null) {
        this.setCursorTo(line, targetCol);
        continue;
      }

      // Cross-line: search in full text
      const currentAbs = this.getAbsoluteIndexFromCursor();
      const wordTarget = this.findWordTargetInText(
        text,
        currentAbs,
        direction,
        target,
        semanticClass,
      );
      if (wordTarget === null) return false;
      const { line: nl, col: nc } = this.getCursorFromAbsoluteIndex(text, wordTarget);
      this.setCursorTo(nl, nc);
    }
    return true;
  }

  private findWordTargetInText(
    text: string,
    fromAbs: number,
    direction: WordMotionDirection,
    target: WordMotionTarget,
    semanticClass: WordMotionClass,
  ): number | null {
    // Simple cross-line word motion: join lines and use line-local finder
    const lines = text.split("\n");
    let abs = fromAbs;
    for (let pass = 0; pass < lines.length + 1; pass++) {
      // Find current line/col from abs
      let lineIdx = 0;
      let remaining = abs;
      for (let i = 0; i < lines.length; i++) {
        if (remaining <= (lines[i] ?? "").length) { lineIdx = i; break; }
        remaining -= (lines[i] ?? "").length + 1;
        lineIdx = i;
      }
      const lineText = lines[lineIdx] ?? "";
      const col = remaining >= 0 && remaining <= lineText.length ? remaining : lineText.length;
      if (targetCol !== null) {
        return this.getAbsoluteIndex(lineIdx, targetCol);
      }
      // Move to next/prev line boundary
      if (direction === "forward") {
        const nextAbs = this.getAbsoluteIndex(lineIdx, lineText.length) + 1;
        if (nextAbs >= text.length) {
          // land at end
          return text.length - (target === "end" ? 0 : 0);
        }
        abs = nextAbs;
        if (target === "start") {
          // landing on the start of next line
          return abs;
        }
      } else {
        if (lineIdx === 0) return 0;
        abs = this.getAbsoluteIndex(lineIdx - 1, (lines[lineIdx - 1] ?? "").length);
        if (target === "start") return abs;
      }
    }
    return null;
  }

  // ── char-find motions (f/F/t/T) ───────────────────────────────────────────

  private executeCharMotion(
    motion: CharMotion,
    targetChar: string,
  ): void {
    const count = this.takeCount(1);
    const { line, col } = this.getCursor();
    const lineText = this.getLines()[line] ?? "";
    const targetCol = findCharMotionTarget(lineText, col, motion, targetChar, false, count);
    if (targetCol === null) {
      this.notifyFn?.(`E486: Pattern not found: ${targetChar}`);
      return;
    }
    this.setCursorTo(line, targetCol);
    this.lastCharMotion = { motion, char: targetChar };
  }

  private repeatCharMotion(reverse: boolean): void {
    if (!this.lastCharMotion) return;
    const count = this.takeCount(1);
    const { line, col } = this.getCursor();
    const lineText = this.getLines()[line] ?? "";
    const motion = reverse ? reverseCharMotion(this.lastCharMotion.motion) : this.lastCharMotion.motion;
    const targetCol = findCharMotionTarget(lineText, col, motion, this.lastCharMotion.char, true, count);
    if (targetCol === null) return;
    this.setCursorTo(line, targetCol);
  }

  // ── paragraph motions ─────────────────────────────────────────────────────

  private executeParagraphMotion(direction: "forward" | "backward"): void {
    const count = this.takeCount(1);
    const lines = this.getLines();
    const fromLine = this.getCursor().line;
    const targetLine = findParagraphMotionTarget(lines, fromLine, direction, count);
    this.moveCursorToLineStart(targetLine);
  }

  // ── matching pair (%) ─────────────────────────────────────────────────────

  private getMatchingPairMotionTarget(): void {
    const cursor = this.getCursor();
    const lineStartAbs = this.getAbsoluteIndex(cursor.line, 0);
    const target = resolveMatchingPairMotionTarget(
      this.getText(),
      this.getAbsoluteIndexFromCursor(),
      lineStartAbs,
      lineStartAbs + (this.getLines()[cursor.line] ?? "").length,
    );
    if (target === null) return;
    const { line, col } = this.getCursorFromAbsoluteIndex(this.getText(), target);
    this.setCursorTo(line, col);
  }

  // ── delete/change/yank with motion ────────────────────────────────────────

  private deleteWithMotion(motion: string, count: number = 1): boolean {
    const cursor = this.getCursor();
    const col = cursor.col;

    if (motion === "$") {
      const line = this.getLines()[cursor.line] ?? "";
      const lineStartAbs = this.getAbsoluteIndex(cursor.line, 0);
      this.writeToRegister(line.slice(col));
      this.deleteRangeByAbsolute(lineStartAbs + col, lineStartAbs + line.length);
      return true;
    }
    if (motion === "0" || motion === "^" || motion === "_") {
      const target = motion === "0" ? 0 : findFirstNonWhitespaceColumn(this.getLines()[cursor.line] ?? "");
      this.deleteRange(col, target, false);
      return true;
    }
    if (motion === "w" || motion === "W" || motion === "e" || motion === "E" || motion === "b" || motion === "B") {
      const before = this.captureSnapshot();
      const ok = this.findWordTarget(motion as "w" | "b" | "e" | "W" | "B" | "E", count);
      if (!ok) { this.restoreSnapshot(before); return false; }
      const after = this.getCursor();
      this.restoreSnapshot(before);
      this.deleteRange(col, after.col, motion === "e" || motion === "E");
      return true;
    }
    if (motion === "j" || motion === "k") {
      const delta = motion === "j" ? count : -count;
      const targetLine = Math.max(0, Math.min(cursor.line + delta, this.getLines().length - 1));
      this.deleteLineRange(cursor.line, targetLine);
      return true;
    }
    if (motion === "G" || motion === "gg") {
      const targetLine = motion === "G" ? this.getLines().length - 1 : 0;
      this.deleteLineRange(Math.min(cursor.line, targetLine), Math.max(cursor.line, targetLine));
      return true;
    }
    if (motion === "%") {
      const before = this.captureSnapshot();
      this.getMatchingPairMotionTarget();
      const after = this.getCursor();
      this.restoreSnapshot(before);
      const startAbs = Math.min(this.getAbsoluteIndexFromCursor(), this.getAbsoluteIndex(after.line, after.col));
      const endAbs = Math.max(this.getAbsoluteIndexFromCursor(), this.getAbsoluteIndex(after.line, after.col));
      this.deleteRangeByAbsolute(startAbs, endAbs + 1);
      return true;
    }
    return false;
  }

  private deleteWithCharMotion(motion: CharMotion, targetChar: string): void {
    const line = this.getLines()[this.getCursor().line] ?? "";
    const col = this.getCursor().col;
    const count = this.takeCount(1);
    const targetCol = findCharMotionTarget(line, col, motion, targetChar, false, count);
    if (targetCol === null) {
      this.notifyFn?.(`E486: Pattern not found: ${targetChar}`);
      return;
    }
    const inclusive = motion === "f" || motion === "F";
    this.deleteRange(col, targetCol, inclusive);
  }

  private yankWithMotion(motion: string): boolean {
    const cursor = this.getCursor();
    const col = cursor.col;
    if (motion === "$") {
      const line = this.getLines()[cursor.line] ?? "";
      this.writeToRegister(line.slice(col), "yank");
      return true;
    }
    if (motion === "w" || motion === "W" || motion === "e" || motion === "E" || motion === "b" || motion === "B") {
      const before = this.captureSnapshot();
      const ok = this.findWordTarget(motion as "w" | "b" | "e" | "W" | "B" | "E", 1);
      if (!ok) { this.restoreSnapshot(before); return false; }
      const after = this.getCursor();
      this.restoreSnapshot(before);
      this.yankRange(col, after.col, motion === "e" || motion === "E");
      return true;
    }
    if (motion === "j" || motion === "k") {
      const delta = motion === "j" ? 1 : -1;
      const targetLine = Math.max(0, Math.min(cursor.line + delta, this.getLines().length - 1));
      this.yankLineRange(Math.min(cursor.line, targetLine), Math.max(cursor.line, targetLine));
      return true;
    }
    return false;
  }

  private yankWithCharMotion(motion: CharMotion, targetChar: string): void {
    const line = this.getLines()[this.getCursor().line] ?? "";
    const col = this.getCursor().col;
    const targetCol = findCharMotionTarget(line, col, motion, targetChar, false, 1);
    if (targetCol === null) return;
    const inclusive = motion === "f" || motion === "F";
    this.yankRange(col, targetCol, inclusive);
  }

  // ── text objects ──────────────────────────────────────────────────────────

  private resolveTextObjectRange(
    kind: TextObjectKind,
    obj: string,
  ): TextObjectRange | null {
    const lines = this.getLines();
    const cursor = this.getCursor();
    const line = lines[cursor.line] ?? "";
    const lineStartAbs = this.getAbsoluteIndex(cursor.line, 0);

    if (obj === "w" || obj === "W") {
      const cls: WordTextObjectClass = obj === "W" ? "WORD" : "word";
      return resolveWordTextObjectRange(line, cursor.col, kind, cls);
    }
    return resolveDelimitedTextObjectRange(
      this.getText(),
      this.getAbsoluteIndexFromCursor(),
      lineStartAbs,
      lineStartAbs + line.length,
      kind,
      obj,
    );
  }

  private executeOperatorOnTextObject(kind: TextObjectKind, obj: string): void {
    const range = this.resolveTextObjectRange(kind, obj);
    if (!range) {
      this.notifyFn?.("E490: No fold found");
      return;
    }
    const text = this.getText();
    const yanked = text.slice(range.startAbs, range.endAbs);
    if (this.pendingOperator === "y") {
      this.writeToRegister(yanked, "yank");
    } else {
      this.writeToRegister(yanked);
      this.deleteRangeByAbsolute(range.startAbs, range.endAbs);
      if (this.pendingOperator === "c") this.setMode("insert");
    }
  }

  // ── EX mini-mode ──────────────────────────────────────────────────────────

  private isExCommandQuit(cmd: string): "safe" | "force" | null {
    const trimmed = cmd.trim();
    if (trimmed === ":q!" || trimmed === ":qa!") return "force";
    if (trimmed === ":q" || trimmed === ":qa") return "safe";
    return null;
  }

  private hasNonEmptyPrompt(): boolean {
    return this.getText().trim().length > 0;
  }

  private submitPendingExCommand(): void {
    const cmd = this.pendingExCommand;
    const quitKind = this.isExCommandQuit(cmd);
    if (quitKind === "force") {
      this.quitFn?.();
    } else if (quitKind === "safe") {
      if (this.hasNonEmptyPrompt()) {
        this.notifyFn?.("E37: No write since last change");
      } else {
        this.quitFn?.();
      }
    } else if (cmd.trim().length > 1) {
      this.notifyFn?.(`E492: Not an editor command: ${cmd.trim()}`);
    }
    this.pendingExCommand = "";
    this.inExMode = false;
    this.tui.requestRender?.();
  }

  // ── handleInput ───────────────────────────────────────────────────────────

  handleInput(data: string): void {
    // In insert mode, delegate to omp's CustomEditor.handleInput which handles
    // all paste, autocomplete, app shortcuts, and text editing.
    if (this.mode === "insert" && !this.inExMode) {
      // Esc / Ctrl+[ → normal mode
      if (matchesKey(data, "escape") || matchesKey(data, "ctrl+[")) {
        this.setMode("normal");
        return;
      }
      super.handleInput(data);
      return;
    }

    // EX mini-mode
    if (this.inExMode) {
      if (matchesKey(data, "escape")) {
        this.pendingExCommand = "";
        this.inExMode = false;
        this.tui.requestRender?.();
        return;
      }
      if (matchesKey(data, "enter") || data === "\n" || data === "\r") {
        this.submitPendingExCommand();
        return;
      }
      if (matchesKey(data, "backspace") || matchesKey(data, "ctrl+h") || data === "\x08" || data === "\x7f") {
        this.pendingExCommand = this.pendingExCommand.slice(0, -1);
        if (this.pendingExCommand.length === 0) {
          this.inExMode = false;
        }
        this.tui.requestRender?.();
        return;
      }
      // Printable char → append to ex command
      const printable = data.length === 1 ? data : data.replace(/\x1b\[[0-9;]*[a-zA-Z]/g, "");
      if (printable.length > 0 && printable.length <= 2) {
        this.pendingExCommand += printable;
        this.tui.requestRender?.();
      }
      return;
    }

    // Normal mode
    this.handleNormalInput(data);
  }

  private handleNormalInput(data: string): void {
    // Esc in normal mode → pass to omp (aborts agent under default keybindings)
    if (matchesKey(data, "escape") || matchesKey(data, "ctrl+[")) {
      super.handleInput(data);
      return;
    }

    // Count prefix
    if (data >= "0" && data <= "9") {
      if (data === "0" && !this.hasPendingCount()) {
        // 0 as a motion = line start
        this.executePendingOperator("0");
        return;
      }
      this.count = this.count * 10 + Number.parseInt(data, 10);
      if (this.count > MAX_COUNT) this.count = MAX_COUNT;
      return;
    }

    // If waiting for a char-motion target char
    if (this.pendingMotion) {
      this.executeCharMotion(this.pendingMotion, data);
      this.pendingMotion = null;
      return;
    }

    // If waiting for a text object specifier
    if (this.pendingTextObject) {
      this.executeOperatorOnTextObject(this.pendingTextObject, data);
      this.pendingTextObject = null;
      this.pendingOperator = null;
      return;
    }

    // If we have a pending operator, expect a motion
    if (this.pendingOperator) {
      this.applyOperator(data);
      return;
    }

    this.handleNormalCommand(data);
  }

  private executePendingOperator(motion: string): void {
    if (!this.pendingOperator) {
      this.handleNormalCommand(motion);
      return;
    }
    const op = this.pendingOperator;
    this.pendingOperator = null;
    const count = this.takeCount(1);

    if (op === "d") {
      if (motion === "d") {
        const c = this.takeCount(1);
        this.deleteLineRange(this.getCursor().line, this.getCursor().line + c - 1);
      } else if (CHAR_MOTION_KEYS.has(motion)) {
        this.pendingMotion = motion as CharMotion;
      } else {
        this.deleteWithMotion(motion, count);
      }
    } else if (op === "c") {
      if (motion === "c") {
        const c = this.takeCount(1);
        const line = this.getCursor().line;
        // Change line content: delete line text but keep the line
        const lines = this.getLines();
        const payload = `${lines.slice(line, line + c).join("\n")}\n`;
        this.writeToRegister(payload);
        const lineStartAbs = this.getAbsoluteIndex(line, 0);
        const lineEndAbs = lineStartAbs + (lines[line] ?? "").length;
        this.deleteRangeByAbsolute(lineStartAbs, lineEndAbs);
        this.setMode("insert");
      } else if (CHAR_MOTION_KEYS.has(motion)) {
        this.pendingMotion = motion as CharMotion;
        // Will change on char motion completion — mark for change
        this.pendingOperator = "c"; // re-set, will be consumed in char motion path
      } else {
        const before = this.captureSnapshot();
        this.deleteWithMotion(motion, count);
        this.setMode("insert");
        void before;
      }
    } else if (op === "y") {
      if (motion === "y") {
        const c = this.takeCount(1);
        this.yankLineRange(this.getCursor().line, this.getCursor().line + c - 1);
      } else if (CHAR_MOTION_KEYS.has(motion)) {
        this.yankWithCharMotion(motion as CharMotion, data ?? "");
      } else {
        this.yankWithMotion(motion);
      }
    }
  }

  private applyOperator(motion: string): void {
    this.executePendingOperator(motion);
  }

  private handleNormalCommand(data: string): void {
    // Line motions
    if (data === "h") {
      const c = this.takeCount(1);
      this.moveCursorBy(-c);
      return;
    }
    if (data === "l") {
      const c = this.takeCount(1);
      this.moveCursorBy(c);
      return;
    }
    if (data === "j") {
      const c = this.takeCount(1);
      this.moveCursorVertically(c);
      return;
    }
    if (data === "k") {
      const c = this.takeCount(1);
      this.moveCursorVertically(-c);
      return;
    }
    if (data === "0") {
      const { line } = this.getCursor();
      this.setCursorTo(line, 0);
      return;
    }
    if (data === "$") {
      const c = this.takeCount(1);
      const { line } = this.getCursor();
      const lines = this.getLines();
      const targetLine = Math.min(line + c - 1, lines.length - 1);
      this.setCursorTo(targetLine, (lines[targetLine] ?? "").length);
      return;
    }
    if (data === "^" || data === "_") {
      this.moveCursorToFirstNonWhitespace();
      return;
    }
    if (data === "g" && !this.hasPendingCount()) {
      // gg — need second g; track via a simple flag
      this.pendingG = true;
      return;
    }
    if (data === "g" && this.pendingG) {
      const c = this.takeCount(1);
      this.moveCursorToLineStart(Math.max(0, c - 1));
      this.pendingG = false;
      return;
    }
    if (data === "G") {
      const c = this.hasPendingCount() ? this.takeCount(1) : this.getLines().length;
      this.moveCursorToLineStart(Math.max(0, c - 1));
      return;
    }

    // Word motions
    if (data === "w" || data === "W" || data === "b" || data === "B" || data === "e" || data === "E") {
      const c = this.takeCount(1);
      this.findWordTarget(data, c);
      return;
    }

    // Paragraph motions
    if (data === "}") {
      this.executeParagraphMotion("forward");
      return;
    }
    if (data === "{") {
      this.executeParagraphMotion("backward");
      return;
    }

    // Matching pair
    if (data === "%") {
      this.getMatchingPairMotionTarget();
      return;
    }

    // Char-find motions
    if (CHAR_MOTION_KEYS.has(data)) {
      this.pendingMotion = data as CharMotion;
      return;
    }
    if (data === ";") {
      this.repeatCharMotion(false);
      return;
    }
    if (data === ",") {
      this.repeatCharMotion(true);
      return;
    }

    // Insert mode entries
    if (data === "i") {
      this.setMode("insert");
      return;
    }
    if (data === "a") {
      if (!this.isCursorAtOrPastEol()) super.handleInput(ESC_RIGHT);
      this.setMode("insert");
      return;
    }
    if (data === "A") {
      super.handleInput(CTRL_E);
      this.setMode("insert");
      return;
    }
    if (data === "I") {
      this.moveCursorToFirstNonWhitespace();
      this.setMode("insert");
      return;
    }
    if (data === "o") {
      this.openLineBelow();
      return;
    }
    if (data === "O") {
      this.openLineAbove();
      return;
    }

    // Operators
    if (data === "d") {
      this.pendingOperator = "d";
      return;
    }
    if (data === "c") {
      this.pendingOperator = "c";
      return;
    }
    if (data === "y") {
      this.pendingOperator = "y";
      return;
    }

    // Text objects (after operator): i/a + object
    if ((data === "i" || data === "a") && this.pendingOperator) {
      this.pendingTextObject = data;
      return;
    }

    // Single-key edits
    if (data === "x") {
      this.deleteChar();
      return;
    }
    if (data === "D") {
      const { line, col } = this.getCursor();
      const text = this.getLines()[line] ?? "";
      const lineStartAbs = this.getAbsoluteIndex(line, 0);
      this.writeToRegister(text.slice(col));
      this.deleteRangeByAbsolute(lineStartAbs + col, lineStartAbs + text.length);
      return;
    }
    if (data === "C") {
      const { line, col } = this.getCursor();
      const text = this.getLines()[line] ?? "";
      const lineStartAbs = this.getAbsoluteIndex(line, 0);
      this.writeToRegister(text.slice(col));
      this.deleteRangeByAbsolute(lineStartAbs + col, lineStartAbs + text.length);
      this.setMode("insert");
      return;
    }
    if (data === "s") {
      this.deleteChar();
      this.setMode("insert");
      return;
    }
    if (data === "S") {
      const { line } = this.getCursor();
      const text = this.getLines()[line] ?? "";
      this.writeToRegister(text);
      const lineStartAbs = this.getAbsoluteIndex(line, 0);
      this.deleteRangeByAbsolute(lineStartAbs, lineStartAbs + text.length);
      this.setMode("insert");
      return;
    }
    if (data === "r") {
      this.pendingReplace = true;
      return;
    }

    // Paste
    if (data === "p") {
      this.putAfter();
      return;
    }
    if (data === "P") {
      this.putBefore();
      return;
    }

    // Undo / redo
    if (data === "u" || data === CTRL_UNDERSCORE || matchesKey(data, "ctrl+_")) {
      this.performUndo();
      return;
    }
    if (data === CTRL_R || matchesKey(data, "ctrl+r")) {
      this.performRedo();
      return;
    }

    // EX mode
    if (data === ":") {
      this.inExMode = true;
      this.pendingExCommand = ":";
      this.tui.requestRender?.();
      return;
    }

    // Unknown — ignore
  }

  private pendingG = false;
  private pendingReplace = false;

  // ── render (mode indicator) ───────────────────────────────────────────────

  private fitModeLabel(rawLabel: string, width: number): string {
    if (visibleWidth(rawLabel) <= width) return rawLabel;
    return truncateToWidth(rawLabel, width, "");
  }

  render(width: number): string[] {
    const base = super.render(width);
    if (base.length === 0) return [...base];

    const rawLabel = this.fitModeLabel(this.getModeLabel(), width);
    const colorize = this.getModeLabelColorizer();
    const label = colorize ? colorize(rawLabel) : rawLabel;
    const labelWidth = visibleWidth(rawLabel);
    const last = base.length - 1;
    const lastLine = base[last] ?? "";
    // Return a fresh array — omp's TUI uses reference equality to skip
    // unchanged renders, so mutating `base` in place would hide the mode label.
    const lines = [...base];
    const lineWidth = visibleWidth(lastLine);
    if (lineWidth < labelWidth) return lines;

    // The last line is typically the bottom border: ╰─ ... ─╯
    // Preserve the trailing border corner (─╯ or similar) and overlay the
    // mode label just before it, replacing ─ fill chars.
    const c = this.lastLineCache;
    if (lastLine !== c.l || width !== c.w || label !== c.label) {
      c.l = lastLine;
      c.w = width;
      c.label = label;
      // Keep the content up to where the label goes, then the label, then
      // the trailing border chars. Truncate the content portion to make room.
      const contentWidth = width - labelWidth;
      const truncated = truncateToWidth(lastLine, contentWidth, "");
      c.result = truncated + label;
    }
    lines[last] = c.result;
    return lines;
  }
}

// ─── extension factory ─────────────────────────────────────────────────────

export default function (pi: ExtensionAPI): void {
  let cursorShapeCleanup: CursorShapeCleanup | null = null;

  pi.on("session_start", (_event, ctx) => {
    const piVimSettings = readPiVimSettings(ctx.cwd);
    const clipboardMirrorPolicy = resolveClipboardMirrorPolicy(
      piVimSettings.clipboardMirror,
    );
    if (clipboardMirrorPolicy.warning && ctx.hasUI) {
      ctx.ui.notify(clipboardMirrorPolicy.warning, "warning");
    }

    const t = ctx.ui.theme as ThemeLike | null;
    const modeColors = resolveModeColors(piVimSettings.modeColors);
    const reverseVideo = (s: string) => `\x1b[7m${s}\x1b[27m`;
    const labelColorizers = t
      ? buildModeColorizers(t, modeColors, reverseVideo)
      : null;
    const borderColorizers =
      t && piVimSettings.syncBorderColorWithMode === true
        ? buildModeColorizers(t, modeColors)
        : null;
    const modeChangeHandler = createModeChangeHandler(
      piVimSettings.modeChange,
      (event) => pi.events.emit("pi-vim:mode-change", event),
    );

    ctx.ui.setEditorComponent((tui, theme, kb) => {
      cursorShapeCleanup = enableCursorShapeSupport(tui as TUILike) ?? null;
      const editor = new ModalEditor(tui as TUILike, theme as EditorTheme, kb as KeybindingsLike, {
        labelColorizers,
        borderColorizers,
      });
      editor.setClipboardMirrorPolicy(clipboardMirrorPolicy.policy);
      editor.setQuitFn(() => ctx.shutdown());
      editor.setNotifyFn((message) => ctx.ui.notify(message, "warning"));
      if (modeChangeHandler) editor.setModeChangeFn(modeChangeHandler);
      return editor;
    });
  });

  pi.on("session_shutdown", () => {
    try {
      cursorShapeCleanup?.(null);
    } finally {
      clearPendingModeChangeCommand();
      cursorShapeCleanup = null;
    }
  });
}
