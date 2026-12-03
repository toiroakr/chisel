import ChiselTla.CompileModule
import ChiselTla.ModuleInterleave

/-!
# What `interleavingsToTla` writes

`compInterleave` writes, as a shape and the trees of its holes, what `interleavingsToTla` in `src/tla.ts` writes for a machine. The pieces are compiled in the order it compiles them (one counter
for the names a quantifier, a `LET` and a comprehension take): `Step`, the initial states, the invariants, the states, the transitions, the schema of the command (`Compiler.schema`), then the
commands of the copies (written into the text before `Step`).

`CommandOK` is the one line whose text is no tree: `Compiler.schema` writes a schema as a formula with `\in Int`, `DOMAIN c = {…}` and the like, which `Syntax.lean` has no form for. `compSchema`
writes it as a string (the rules of the invariants of the schema are trees, written through `compRule`), and the shape carries it, as it carries `Rank`: checked as text against the translator's.
-/
namespace ChiselTla

/-- A schema without a container whose elements are told apart: the kinds `Compiler.schema` writes in the fragment. -/
inductive Leaf where
  | integer
  | int64
  /-- `decimal(scale)`: a whole count of units (a decimal with no scale is refused) -/
  | decimal
  | boolean
  | string
  | enum (vals : List String)
  | literal (v : Val)

/-- A schema of a command, with the rules of its invariants (each reads the value itself as the command at the path where the schema stands). -/
inductive SchemaN where
  | leaf (l : Leaf) (invs : List RuleN)
  | object (fields : List (String × SchemaN)) (invs : List RuleN)
  | variants (disc : String) (cases : List (String × List (String × SchemaN))) (invs : List RuleN)

def quoted (s : String) : String := String.ofList (renderString s)

def txText (t : TX) : String := String.ofList t.render

def braced (items : List String) : String := "{" ++ ", ".intercalate items ++ "}"

def schemaIdent (f : String) : Bool := isIdent f || writable f

mutual
  /-- `domainAndFields` of `Compiler`: the domain of the record, then each field's schema. -/
  partial def compFieldsOf (nm : Names) (v : TX) (always : List String) (fields : List (String × SchemaN)) (k : Nat) :
      Option (String × List TX × Nat) := do
    if !(fields.all fun p => schemaIdent p.1) then none else
    let names := (always ++ fields.map (·.1)).map quoted
    let mut parts : List String := ["DOMAIN " ++ txText v ++ " = " ++ braced names]
    let mut used : List TX := []
    let mut k' := k
    for (f, s) in fields do
      let (t, u, k2) ← compSchema nm (v.projOf (stepsOf [f])) s k'
      parts := parts ++ [t]
      used := used ++ u
      k' := k2
    some (" /\\ ".intercalate parts, used, k')

  partial def compSchema (nm : Names) (v : TX) : SchemaN → Nat → Option (String × List TX × Nat)
    | .leaf l invs, k => do
      let vs := txText v
      let (ty, used, k1) : String × List TX × Nat ← match l with
        | .integer => some ("(" ++ vs ++ " \\in Int /\\ " ++ vs ++ " >= -9007199254740991 /\\ " ++ vs ++ " <= 9007199254740991)", [], k)
        | .int64 => some ("(" ++ vs ++ " \\in Int /\\ " ++ vs ++ " >= -9223372036854775808 /\\ " ++ vs ++ " <= 9223372036854775807)", [], k)
        | .decimal => some ("(" ++ vs ++ " \\in Int /\\ " ++ vs ++ " >= -2147483648 /\\ " ++ vs ++ " <= 2147483647)", [], k)
        | .boolean => some (vs ++ " \\in BOOLEAN", [], k)
        | .string => some (vs ++ " \\in STRING", [], k)
        | .enum vals => do
          let (ts, k') ← compVals (vals.map Val.tag) k
          some (vs ++ " \\in " ++ braced (ts.map txText), ts, k')
        | .literal x => do
          let (t, k') ← compVal x k
          some (vs ++ " = " ++ txText t, [t], k')
      withInvs nm ty used k1 invs
    | .object fields invs, k => do
      let (ty, used, k1) : String × List TX × Nat ← match fields with
        | [] => some (txText v ++ " = " ++ txText .emptyObj, [], k)
        | _ => do
          let (t, u, k') ← compFieldsOf nm v [] fields k
          some ("(" ++ t ++ ")", u, k')
      withInvs nm ty used k1 invs
    | .variants disc cases invs, k => do
      if !(schemaIdent disc) then none else
      let mut texts : List String := []
      let mut used : List TX := []
      let mut k' := k
      for (tag, fields) in cases do
        if !(writable tag) then none else
        let (t, u, k2) ← compFieldsOf nm v [disc] fields k'
        texts := texts ++ ["(" ++ txText (v.projOf (stepsOf [disc])) ++ " = " ++ quoted tag ++ " /\\ " ++ t ++ ")"]
        used := used ++ u
        k' := k2
      withInvs nm ("(" ++ " \\/ ".intercalate texts ++ ")") used k' invs

  /-- The type and then the invariants of the schema, each rule compiled in turn. -/
  partial def withInvs (nm : Names) (ty : String) (used : List TX) (k : Nat) (invs : List RuleN) : Option (String × List TX × Nat) := do
    let (ts, k') ← compRuleList nm invs k
    match ts with
    | [] => some (ty, used, k')
    | _ => some ("(" ++ ty ++ " /\\ " ++ " /\\ ".intercalate (ts.map txText) ++ ")", used ++ ts, k')
end

structure InterleaveN where
  name : String
  maxCommands : Nat
  step : ExprN
  invariantRules : List RuleN
  transitions : List TransN
  schema : SchemaN
  states : List Val
  initial : List Val
  /-- the commands the copies start with -/
  commands : List Val

def IShape.fillsOf (sh : IShape) (cmds : TX) (step : TX) (inits sts : List TX) (invs : List TX) (trs : List (List TX)) : Fills :=
  [[], [], [], [], [cmds]] ++ (sh.rank.toList.map fun _ => []) ++ [[step], []]
  ++ [inits] ++ sh.actionLines.map (fun _ => [])
  ++ [[], [], sts, sts, []]
  ++ invs.map (fun t => [t])
  ++ trs
  ++ [[]]

/-- The text of the one `interleavingsToTla` writes, as a shape and the trees in its holes. -/
def compInterleave (m : InterleaveN) : Option (IShape × Fills) := do
  let (body, k1) ← compExpr ⟨"s", "c"⟩ [] true m.step 0
  let (ins, k2) ← compVals m.initial k1
  let (invs, k3) ← compRuleList ⟨"state", "command"⟩ m.invariantRules k2
  let (sts, k4) ← compVals m.states k3
  let (trs, k5) ← compTrans ⟨"previous", "state"⟩ m.transitions k4
  let (ok, used, k6) ← compSchema ⟨"state", "c"⟩ (.var (.root "c")) m.schema k5
  let (cmds, _) ← compVals m.commands k6
  if m.commands.isEmpty || m.maxCommands == 0 || m.states.isEmpty || m.initial.isEmpty then none else
  if !(m.name.toList.all isIdentChar) || m.name.isEmpty then none else
  let tuple : TX := .tuple (txsOf cmds)
  let sh : IShape :=
    { name := m.name
      copies := cmds.length
      maxCommands := m.maxCommands
      rank := rankOf ([body, tuple] ++ invs ++ (trs.flatMap (·.2)) ++ sts ++ ins ++ used)
      commandOK := ok.toList
      nStates := sts.length
      nInits := ins.length
      nInvs := invs.length
      trs := trs.map (·.1) }
  some (sh, sh.fillsOf tuple body ins sts invs (trs.map (·.2)))

end ChiselTla
