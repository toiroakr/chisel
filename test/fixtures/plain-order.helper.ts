// Names no entry of chisel, so a command finds its source only where it asks for that of every file.
export const full = (lines: readonly string[]): boolean => lines.length >= 2;
