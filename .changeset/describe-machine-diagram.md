---
"@toiroakr/chisel": patch
---

Draw the explanations a specification already carries. `machine` takes a `description`, drawn as the title of the state diagram and written under the heading of `chisel docs`. The description of the state object goes first in the legend, and each described command that has an arrow is listed with its text beside the figure. A law (`invariant`, `transition`, `reach`) takes a `description` among its notes, written by `chisel docs` and `chisel explain` and carried by a counterexample beside `authority` and `limits`. The flowchart of a model takes the behavior's description as its title.
