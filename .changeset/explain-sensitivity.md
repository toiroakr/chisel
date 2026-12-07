---
"@toiroakr/chisel": patch
---

`chisel explain --mutate` now says, for each invariant, transition and precondition, which changes to the update it rejected (`Claim.noticed`), lists the changes only something else refused (`Sensitivity.noticedElsewhere`), and words each change no law noticed as a sentence: "if the guard `$.state.phase == "draft"` used `!=` instead of `==`, nothing would notice" (`Sensitivity.gapSentences`). A law that rejected none of the changes tried says so.
