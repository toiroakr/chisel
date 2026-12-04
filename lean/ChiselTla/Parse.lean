import ChiselTla.Render

/-!
# Reading the text back

`TX.parse` reads the text of `Render.lean` into the tree it came from. It reads exactly the grammar `render` writes: every binary form in
its parentheses, the separators with their spaces. A text that leans on precedence (`a /\ b \/ c`) or on a missing space is refused, not read
one way or the other, so a text that parses has the one reading the tree gives it.

The functions take a fuel, one unit for each nested form; `parse` starts with the length of the text, which is more than the forms it holds.
-/
namespace ChiselTla

/-- The longest prefix whose characters satisfy `p`, and what follows it. -/
def spanBy (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then ((c :: (spanBy p cs).1), (spanBy p cs).2) else ([], c :: cs)

def readNat (ds : List Char) : Nat := ds.foldl (fun a c => a * 10 + (c.toNat - 48)) 0

/-- Digits as `String(n)` writes a natural number: some, and no leading zero unless the number is 0. -/
def canonical (ds : List Char) : Bool :=
  match ds with
  | [] => false
  | d :: rest => ds.all isDigit && (d != '0' || rest.isEmpty)

def genName (pre : List Char) (mk : Nat → VName) (cs : List Char) : Option VName :=
  if pre.isPrefixOf cs then
    let ds := cs.drop pre.length
    if canonical ds then some (mk (readNat ds)) else none
  else none

/-- A name read: `elementN`, `indexN` and `localN` are the names the translator generates; any other is the name of the state or the command. -/
def classify (cs : List Char) : VName :=
  match genName "element".toList VName.elem cs with
  | some v => v
  | none =>
    match genName "index".toList VName.idx cs with
    | some v => v
    | none =>
      match genName "local".toList VName.loc cs with
      | some v => v
      | none => .root (String.ofList cs)

def unescape (c : Char) : Option Char :=
  if c = '"' then some '"'
  else if c = '\\' then some '\\'
  else if c = 't' then some '\t'
  else if c = 'n' then some '\n'
  else if c = 'f' then some '\u000c'
  else if c = 'r' then some '\r'
  else none

/-- The characters of a string up to its closing quote, and what follows. -/
def parseStr : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest => do
    let u ← unescape c
    let (s, r) ← parseStr rest
    some (u :: s, r)
  | c :: rest =>
    if c = '\\' ∨ c = '\t' ∨ c = '\n' ∨ c = '\u000c' ∨ c = '\r' then none
    else do
      let (s, r) ← parseStr rest
      some (c :: s, r)

/-- The text of `lit` at the head of `cs`, dropped. -/
def dropLit (lit cs : List Char) : Option (List Char) :=
  if lit.isPrefixOf cs then some (cs.drop lit.length) else none

/-- A name: the identifier at the head of `cs`. -/
def parseName (cs : List Char) : Option (VName × List Char) :=
  match spanBy isIdentChar cs with
  | ([], _) => none
  | (c :: t, rest) => if isLetter c then some (classify (c :: t), rest) else none

/-- The separator at the head of `r`, and what follows it. -/
def sepOf (r : List Char) : Option (Sep × List Char) :=
  let tries : List Sep := [.cmp .eq, .cmp .ne, .cmp .le, .cmp .lt, .cmp .ge, .cmp .gt, .plus, .conj, .disj, .minus, .times, .mem]
  tries.findSome? fun s => (dropLit s.text r).map (s, ·)

def Sep.binary : Sep → Bool
  | .plus | .conj | .disj => false
  | _ => true

def TXs.length : TXs → Nat
  | .nil => 0
  | .cons _ t => t.length + 1

def isPostStart (c : Char) : Bool := c == '.' || c == '['

mutual
  /-- An atom and the accesses after it. -/
  def pTX : Nat → List Char → Option (TX × List Char)
    | 0, _ => none
    | n + 1, cs => do
      let (a, rest) ← pAtom n cs
      let (ps, rest') ← pPosts n rest
      match ps with
      | .nil => some (a, rest')
      | _ => some (.proj a ps, rest')

  def pPosts : Nat → List Char → Option (TXPosts × List Char)
    | 0, cs => some (.nil, cs)
    | n + 1, '.' :: r =>
      match spanBy isIdentChar r with
      | ([], _) => none
      | (c :: t, r') => do
        if isLetter c then
          let (ps, rest) ← pPosts n r'
          some (.dot (String.ofList (c :: t)) ps, rest)
        else none
    | n + 1, '[' :: '"' :: r => do
      let (f, r') ← parseStr r
      match r' with
      | ']' :: r'' => do
        let (ps, rest) ← pPosts n r''
        some (.key (String.ofList f) ps, rest)
      | _ => none
    | n + 1, '[' :: r => do
      let (i, r') ← pTX n r
      match r' with
      | ']' :: r'' => do
        let (ps, rest) ← pPosts n r''
        some (.at i ps, rest)
      | _ => none
    | _, cs => some (.nil, cs)

  def pAtom : Nat → List Char → Option (TX × List Char)
    | 0, _ => none
    | n + 1, cs =>
      match cs with
      | '"' :: r => do
        let (s, r') ← parseStr r
        some (.str (String.ofList s), r')
      | '-' :: r =>
        match spanBy isDigit r with
        | ([], _) => none
        | (ds, r') => if canonical ds then some (.int (-(readNat ds : Int)), r') else none
      | '~' :: '(' :: r => do
        let (t, r') ← pTX n r
        match r' with
        | ')' :: r'' => some (.not t, r'')
        | _ => none
      | '[' :: r =>
        match (do
          let (x, r1) ← parseName r
          let r2 ← dropLit kwOver r1
          let (o, r3) ← pTX n r2
          let r4 ← dropLit kwBar r3
          let (b, r5) ← pTX n r4
          match r5 with
          | ']' :: r6 => some (.comp x o b, r6)
          | _ => none) with
        | some res => some res
        | none => pBracket n r
      | '<' :: '<' :: r => do
        let (xs, r1) ← pTuple n r
        some (.tuple xs, r1)
      | '{' :: r =>
        match dropLit kwEmpty ('{' :: r) with
        | some r1 => some (.emptyObj, r1)
        | none => none
      | '(' :: r => pParen n r
      | c :: _ =>
        if isDigit c then
          match spanBy isDigit cs with
          | (ds, r') => if canonical ds then some (.int (readNat ds : Int), r') else none
        else if isLetter c then
          match spanBy isIdentChar cs with
          | (tok, r') =>
            if tok = "TRUE".toList then some (.bool true, r')
            else if tok = "FALSE".toList then some (.bool false, r')
            else if tok = "Null".toList then some (.null, r')
            else if tok = "IF".toList || tok = "LET".toList || tok = "CHOOSE".toList then none
            else if tok = "Step".toList then
              match dropLit "(s, c)".toList r' with
              | some r'' => some (.call, r'')
              | none => none
            else if tok = "Len".toList then
              match r' with
              | '(' :: r'' => do
                let (t, r3) ← pTX n r''
                match r3 with
                | ')' :: r4 => some (.len t, r4)
                | _ => none
              | _ => none
            else some (.var (classify tok), r')
        else none
      | [] => none

  /-- The items of a tuple, after `<<`, and the closing `>>`. -/
  def pTuple : Nat → List Char → Option (TXs × List Char)
    | 0, _ => none
    | n + 1, r =>
      match dropLit kwEnd r with
      | some r' => some (.nil, r')
      | none => do
        let (xs, r1) ← pList n r
        match dropLit kwEnd r1 with
        | some r2 => some (xs, r2)
        | none => none

  /-- Items separated by a comma, up to what is neither. -/
  def pList : Nat → List Char → Option (TXs × List Char)
    | 0, _ => none
    | n + 1, r => do
      let (t, r1) ← pTX n r
      match dropLit kwComma r1 with
      | some r2 => do
        let (rest, r3) ← pList n r2
        some (.cons t rest, r3)
      | none => some (.cons t .nil, r1)

  /-- After `[`, where the form is no comprehension: a record whose fields are identifiers, or one written as a `CASE`. -/
  def pBracket : Nat → List Char → Option (TX × List Char)
    | 0, _ => none
    | n + 1, r =>
      match pFields n r with
      | some (fs, ']' :: r') => some (.record fs, r')
      | _ =>
        match dropLit kwField r with
        | none => none
        | some r1 =>
          match spanBy isDigit r1 with
          | (ds, r2) =>
            if canonical ds then do
              let r3 ← dropLit kwInSet r2
              let (keys, r4) ← pKeys n r3
              let r5 ← dropLit kwCase r4
              let (fs, r6) ← pBranches (readNat ds) n keys r5
              match r6 with
              | ']' :: r7 => some (.recCase (readNat ds) fs, r7)
              | _ => none
            else none

  /-- `f |-> a, g |-> b`, up to what is no comma. -/
  def pFields : Nat → List Char → Option (TXFields × List Char)
    | 0, _ => none
    | n + 1, r =>
      match spanBy isIdentChar r with
      | ([], _) => none
      | (c :: t, r1) =>
        if isLetter c then do
          let r2 ← dropLit kwArrow r1
          let (v, r3) ← pTX n r2
          match dropLit kwComma r3 with
          | some r4 => do
            let (rest, r5) ← pFields n r4
            some (.cons (String.ofList (c :: t)) v rest, r5)
          | none => some (.cons (String.ofList (c :: t)) v .nil, r3)
        else none

  /-- `"a", "b"`, up to what is no comma. -/
  def pKeys : Nat → List Char → Option (List String × List Char)
    | 0, _ => none
    | n + 1, '"' :: r => do
      let (s, r1) ← parseStr r
      match dropLit kwComma r1 with
      | some r2 => do
        let (ks, r3) ← pKeys n r2
        some (String.ofList s :: ks, r3)
      | none => some ([String.ofList s], r1)
    | _, _ => none

  /-- The branches of a `CASE`, one for each key, in their order. -/
  def pBranches (k : Nat) : Nat → List String → List Char → Option (TXFields × List Char)
    | 0, _, _ => none
    | _ + 1, [], r => some (.nil, r)
    | n + 1, f :: fs, r => do
      let r1 ← dropLit (kwField ++ digitsOf k ++ kwEqual ++ renderString f ++ kwTo) r
      let (v, r2) ← pTX n r1
      match fs with
      | [] => some (.cons f v .nil, r2)
      | _ => do
        let r3 ← dropLit kwOr r2
        let (rest, r4) ← pBranches k n fs r3
        some (.cons f v rest, r4)

  /-- After an opening parenthesis: a form of a first operand and what follows it, or one that begins with a word. The first is tried first,
  and a word that begins the other (`IF`, `LET`, and `\A` which is no name) is no name, so the first fails on it. -/
  def pParen : Nat → List Char → Option (TX × List Char)
    | 0, _ => none
    | n + 1, cs =>
      match (do let (t0, r) ← pTX n cs; pTail n t0 r) with
      | some res => some res
      | none =>
      match dropLit kwIF cs with
      | some r => do
        let (c, r1) ← pTX n r
        let r2 ← dropLit kwTHEN r1
        let (y, r3) ← pTX n r2
        let r4 ← dropLit kwELSE r3
        let (no, r5) ← pTX n r4
        match r5 with
        | ')' :: r6 => some (.ite c y no, r6)
        | _ => none
      | none =>
      match dropLit kwLET cs with
      | some r =>
        match (do
          let (x, r1) ← parseName r
          let r2 ← dropLit kwEQ r1
          let (v, r3) ← pTX n r2
          let r4 ← dropLit kwIN r3
          let (b, r5) ← pTX n r4
          match r5 with
          | ')' :: r6 => some (.letIn x v b, r6)
          | _ => none) with
        | some res => some res
        | none => pFold n r
      | none =>
      match dropLit kwAll cs with
      | some r => pQuant n true r
      | none =>
      match dropLit kwAny cs with
      | some r => pQuant n false r
      | none =>
      match dropLit kwChoose cs with
      | some r => do
        let (t, r1) ← pTX n r
        match r1 with
        | ')' :: r2 => some (.rank t, r2)
        | _ => none
      | none => none

  /-- After `(LET `: a recursive fold, whose names are the generated `localF`, `localA` and `indexI`, each repeated as the text repeats it. -/
  def pFold : Nat → List Char → Option (TX × List Char)
    | 0, _ => none
    | n + 1, r => do
      let r1 ← dropLit kwRecursive r
      let (fx, r2) ← parseName r1
      match fx with
      | .loc f => do
        let r3 ← dropLit kwNoArgs r2
        let r4 ← dropLit (renderName (.loc f)) r3
        let r5 ← dropLit ['('] r4
        let (ax, r6) ← parseName r5
        match ax with
        | .loc a => do
          let r7 ← dropLit kwComma r6
          let (ix, r8) ← parseName r7
          match ix with
          | .idx i => do
            let r9 ← dropLit kwFoldDef r8
            let r10 ← dropLit (renderName (.idx i)) r9
            let r11 ← dropLit kwFoldLen r10
            let (o, r12) ← pTX n r11
            let r13 ← dropLit kwFoldThen r12
            let r14 ← dropLit (renderName (.loc a)) r13
            let r15 ← dropLit kwFoldElse r14
            let r16 ← dropLit (renderName (.loc f)) r15
            let r17 ← dropLit ['('] r16
            let (b, r18) ← pTX n r17
            let r19 ← dropLit kwFoldNext r18
            let r20 ← dropLit (renderName (.idx i)) r19
            let r21 ← dropLit kwFoldStep r20
            let r22 ← dropLit (renderName (.loc f)) r21
            let r23 ← dropLit ['('] r22
            let (x, r24) ← pTX n r23
            let r25 ← dropLit kwFoldOne r24
            some (.fold f a i o x b, r25)
          | _ => none
        | _ => none
      | _ => none

  def pQuant : Nat → Bool → List Char → Option (TX × List Char)
    | 0, _, _ => none
    | n + 1, universal, r => do
      let (x, r1) ← parseName r
      let r2 ← dropLit kwOver r1
      let (o, r3) ← pTX n r2
      let r4 ← dropLit kwColon r3
      let (b, r5) ← pTX n r4
      match r5 with
      | ')' :: r6 => some (.quant universal x o b, r6)
      | _ =>
        if universal then none else do
          let r6 ← dropLit kwEqual r5
          let (rhs, r7) ← pTX n r6
          match r7 with
          | ')' :: r8 => some (.incl x o b rhs, r8)
          | _ => none

  /-- After the first operand of a parenthesised form: the closing parenthesis, or a separator and the items it separates. -/
  def pTail : Nat → TX → List Char → Option (TX × List Char)
    | 0, _, _ => none
    | n + 1, t0, r =>
      match r with
      | ')' :: r' => some (.paren t0, r')
      | _ =>
        match sepOf r with
        | some (s, r1) => do
          let (xs, r2) ← pChain n s.text r1
          if s.binary && xs.length != 1 then none else some (.op s (.cons t0 xs), r2)
        | none => none

  /-- The items after the first separator, up to the closing parenthesis. -/
  def pChain : Nat → List Char → List Char → Option (TXs × List Char)
    | 0, _, _ => none
    | n + 1, sep, r => do
      let (t, r1) ← pTX n r
      match r1 with
      | ')' :: r2 => some (.cons t .nil, r2)
      | _ =>
        match dropLit sep r1 with
        | some r2 => do
          let (rest, r3) ← pChain n sep r2
          some (.cons t rest, r3)
        | none => none
end

/-- A whole text read with `fuel`: the tree it is the text of. -/
def TX.parseWith (fuel : Nat) (cs : List Char) : Option TX :=
  match pTX fuel cs with
  | some (t, []) => some t
  | _ => none

/-- A whole text, with fuel enough for the text (every form takes at least one character, and eight units of fuel). -/
def TX.parse (cs : List Char) : Option TX := TX.parseWith (8 * cs.length + 8) cs

end ChiselTla
