---
"@toiroakr/chisel": patch
---

The `chisel-explain` skill no longer tells the agent to label its plain-language sentences as its own ("in my words", "say which wording is yours"). It now has the agent put a short summary (about 20 characters) of each arrow's condition on the arrow itself, and keep the sentences, the condition chisel cut and the whole condition in the arrow's hover text and in a table or folded block below the figure; the summary does not replace the whole condition.
