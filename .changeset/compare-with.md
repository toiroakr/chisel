---
"@toiroakr/chisel": patch
---

Add `c.compareWith(implementation, { reference, project?, where? })`, which runs a model and an existing function on every input of the behavior's schema and reports the inputs they answer differently. A schema that cannot be listed whole is refused rather than skipped; `where` narrows the inputs, `deps` fixes the model's dependencies and `limit` bounds the inputs.
