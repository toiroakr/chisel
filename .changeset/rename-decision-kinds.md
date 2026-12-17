---
"@toiroakr/chisel": minor
---

Name what decides a case for what it is, so that "decision" stops meaning four things. The same inputs give the same answers and reports for an implementation rebuilt with this version.

Implementations built with an older version are not supported: `perform`, `performSync`, `check`, `generate` and `modelChanges` refuse a case whose kind is `"decision"` or `"rules"` with a `SpecificationError` that asks for a rebuild, instead of running it as a callback or reporting its ways as complete.

- The hand-written case body (`Decision`, `kind: "decision"`) is a `Callback`, `kind: "callback"`.
- What `model()` (and `action()` with guards) builds (`RulesDecision`, `kind: "rules"`) is a `ModelBody`, `kind: "model"`.
- `chisel diagram --kind decision` is `--kind flow`, and `diagramDecision`, `DecisionDiagram` and `DecisionDiagramOptions` of `@toiroakr/chisel/verification` are `diagramFlow`, `FlowDiagram` and `FlowDiagramOptions`.
- The table `chisel diagram --kind table` writes is a way table: `decisionTable`, `DecisionTable`, `DecisionRow` and `DecisionTableOptions` are `wayTable`, `WayTable`, `WayRow` and `WayTableOptions`.

The fields `decision` and `rules` of the JSON report keep their names.
