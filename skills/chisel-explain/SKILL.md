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

## Choosing what to show, and saying it in plain words

Pick the form from what the person wants to know, not from what the tool prints first.

| The person wants to know | Show | Command today |
|---|---|---|
| How something moves over time, which command leads where | a state diagram, with a legend | `chisel diagram <file> --view <fields>` |
| How sure the check is of each law | a list of the laws, each with its certainty and the mistakes it can catch | `chisel explain <file> --mutate` |
| A real violation: how one run broke a law | a timeline of the run | `chisel model-check <file> --out-sequence run.mmd` |
| How a decision comes out for each kind of input, and which inputs no rule covers or two rules both cover | a decision table: one row per case of the input, with the result and whether an example row takes it | none yet: read the implementation's cases and write the table yourself, saying so |
| What values the inputs take | a table of examples: one column for each field that changes from row to row, and the fields that are the same in every row written once above the table | none yet: read `c.examples(...)` and write the table yourself, saying so |

The decision table and the example table are planned as commands; until they exist, do not write a command for them in a procedure, and do not invent output. Do not offer the flowchart (`--kind decision`) or the entity diagram (`--kind data`) for now: a model that answers case by case draws boxes with no condition in them (the flowchart prints a condition only where the model writes a choice), and people found the entity diagram hard to read.

Do not draw the counterexample of a mutant (a deliberately broken version of the model that the check was run against): it breaks because it was broken, so it tells the person nothing about their model. Show a timeline only for a violation of the real specification.

**Put it in plain words, and say which words are yours.**

1. **Never paste an identifier as the sentence.** A law's name, a state field, a column or a command name (`scriptReadsPreviousRecords`, `idx`, `tables.A.fp`) means nothing to someone who did not write it. Write a plain sentence first and put the identifier after it in small type or parentheses, so the person can find it again.
2. **Read the definition before rewording it.** Open the law, the precondition or the `describe` text and the `labels` of an enum, and say what they say. If you cannot tell what a law means from its definition, ask rather than guess.
3. **Say that the rewording is yours.** Chisel prints names and the rule as written; the plain sentence is something you add. Mark it ("in my words: ...") so the person can tell the tool's output from your reading of it, and so a wrong reading can be corrected.
4. **Say how sure the check is with fixed words.** When writing in Japanese: `proved` is 証明済み, `exhausted` is 範囲内を全部調べた, `sampled` is 一部だけ調べた, `assumed` is 前提として置いた, `refuted` is 反例あり, `unestablished` is 調べ切れていない. Do not write 全部試した, and do not call a mutant a 壊した版: the column that lists the mutants that a law rejects is 「この保証が見つけられる間違い」 (the mistakes this law can catch), and each entry is written as the mistake, not as the mutant's name.

## Drawing it for the person

A table of claims is easier to judge beside a picture. Make the diagram from chisel's output (`chisel diagram`, or `chisel model-check --out-sequence`) and add only what the output does not carry: Japanese node names, the reason on an arrow and the legend. What you add is your own wording, so tell the person which parts are yours. Do not draw an arrow by hand: a hand-drawn arrow is what the writer expects, and the tool's output is what the model does. Where the output has fenced `mermaid` blocks keep them, otherwise put it in one, and keep the `%%` lines the command wrote (`%% note:`, `%% violated:`). Say that a state or counterexample drawing shows what the exploration reached and does not say the laws hold.

1. **Fold the states into the few stages the person thinks in.** A machine of 30,000 states is not a picture. Ask which fields the person speaks of (`phase`, `status`), and draw `chisel diagram <file> --view phase`: states with the same value are one node, so a hundred quantities read as four phases. Choose the view with the person, not for them, and fold by as few fields as tell the stages apart. The view folds the states only after they are explored, so a machine bigger than the exploration limit (10,000 states by default) is refused whatever the view: raise `--max-states` when the person agrees to wait, or draw a smaller instance.
2. **Name a node by its value alone.** Write `Start`, not `step=Start`: the field name before the value is noise to the reader. Where the state field is an enum with `labels`, or has a `describe` text, use that wording in the person's language.
3. **Give an arrow with several outcomes a reason in parentheses.** `submit (stock is enough)` and `submit (stock is short)`. The condition does not appear in the output, so read it from the definition and add it, as your own wording.
4. **Give every diagram a legend** for what it draws. A state diagram: what a plain box is, what a dashed box is (a state the run also reaches when a write fails and stops, or, where crashes are declared, when the process dies), what the box marked `violated` is (a state that breaks a law, with the shortest way to it) and what a loop arrow marked `no change` is (a command that leaves the state as it was). A drawing the person has to decode alone is not an explanation.
5. **When the diagram is refused above the node limit, change the view first.** Do not just raise `--max-nodes` until it draws: a picture the person cannot read explains nothing. A declared `symmetry` shrinks the search `model-check` runs, not the drawing (the diagram reads the machine as written), so with many interchangeable items draw a smaller instance (two tables, not twelve) or fold the items away in the view.
6. **Ask the person to judge the picture, node by node and arrow by arrow.** For each node: "Is it allowed that an order is in this state?" A state that should not exist is a missing invariant. For each node: "Is there a command that should leave this state and has no arrow?" An arrow that is missing may be a command the domain leaves out, a precondition that is too strict, or a command that leaves the state as it was (draw it with `--show-refusals`, and read the `%% note:` lines, before deciding which); an arrow that should not be there may be a precondition still to write or an update that computes the wrong next state. Record each answer as a new law, a changed precondition or an example, not as a note.
7. **Read a violation from the drawing, then from the sequence.** Where the drawing marks a violation, the arrows of the shortest run to it are labelled `counterexample 1:`, `counterexample 2:`; tell it as the sequence diagram so the person sees the command, the effect that failed or the process that died, and the field that changed. Keep two things apart in the table that lists it: the step of the run (which move of the counterexample it is) and the state's fields (`idx` and the like); a column that mixes the two makes the reader take a step number for a value. Then ask whether that run is a real bug or a law that was written too loosely. Not every violation is marked in the drawing (a stuck state, where no command changes the state, is found by `model-check` and not by the diagram), so when the drawing marks none, run `chisel model-check` and tell its counterexample.

Full reference: the README sections "Explaining what a check guarantees", the state diagram and the counterexample as a sequence diagram.
