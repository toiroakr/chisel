---
name: chisel-explain
description: Tell a person what a chisel check guarantees and what it does not. Use when asked what `held` means for a machine, to explain or summarize a model-check result, to write a report about it, or to check that the laws say what the person intended.
---

# Explaining what a chisel check guarantees

`held` says the laws held over the states searched. It does not say the laws are the ones the person meant, or that they would notice a wrong update. Do this with the person, in this order, and say only what the explanation says.

1. **Start from the explanation, not the code.** Run `chisel explain <file> --examples --mutate` (add `--name <machine>` when the file has several). Read its claims, goals, vacuity, sensitivity, scope and unchecked list. Do not infer what a law means from its source.
2. **Restate each claim in one sentence with its evidence level.** Use the explanation's own words: `exhausted` (every state the search reached), `sampled` (only some starts), `assumed` (rests on a declared symmetry or an unproved refinement), `refuted` (a counterexample names it), `unestablished` (the search did not finish: a limit cut it, or a counterexample to another law stopped it before this law was established). Never write `always`, `never` or `every` without saying which states the search reached.
3. **Ask which mistakes matter.** Ask the person which kinds of bug they fear (a quantity going negative, a step skipped, a double charge). List the kinds no law speaks to, by name, as laws still to write.
4. **Have the person judge the examples.** `--examples` gives an invariant an allowed state and a precondition an accepted and a refused command; a transition law gets no example. Show each law the shape it has, and ask whether the person agrees each should be allowed or refused. For a transition law, ask the person for a before and after state it should accept or refuse. Record each disagreement as a new invariant or a changed precondition, not as a note.
5. **Ask about the surviving changes.** For each change `--mutate` lists as noticed by no law (a gap), ask whether it would matter. If it would, propose a law that rejects it. If it would not, say why it is left.
6. **End with what was not checked.** Copy the explanation's unchecked list, the unreached goals and the scope bounds (states reached, starts, limits). Do not drop one because it reads as bad news.
7. **Lint the report before sending it.** Save the report and run `chisel explain <file> --name <machine> --lint report.md`. Fix each sentence it lists, then run it again.

Full reference: the README section "Explaining what a check guarantees".
