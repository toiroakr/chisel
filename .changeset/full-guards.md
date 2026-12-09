---
"@toiroakr/chisel": patch
---

`chisel diagram` writes a condition on an arrow whole by default, with only the fields that tell the arrow from the others, and adds a `%% guard` line with the whole condition for every guarded arrow; `--guard-limit <n>` brings back the cut (keeping the fields that decide). The yellow-box legend now has one row per form the figure uses (`command`, `command, effect failed`, `command, died after effect N`, `command (no change)`), and the `chisel-explain` skill reads the whole condition from the `%% guard` lines. The yellow box now lists the form of what stays in a box (`command, effect failed`) once, not each command's name; the names are in `%% stays` lines. A yellow box shared by several boxes has no heading any more, so the `shared` legend key is removed (a `--legend-text` file naming it is refused as an unknown key).
