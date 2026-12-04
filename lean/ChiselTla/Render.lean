import ChiselTla.Syntax

/-!
# Writing the tree as the text `tla-ts` reads

`TX.render` is the text of a tree, as a list of characters (the exe turns it into a `String` at its border, so a proof never meets a
`String` function). It is the text `Compiler` in `src/tla.ts` writes, form by form: every binary form in parentheses, the separators with
a space either side, `..` and `\in` as the translator writes them. `Parse.lean` reads it back.
-/
namespace ChiselTla

def isDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

/-- `isIdentifier` of `src/tla.ts`: `^[A-Za-z][A-Za-z0-9_]*$`. -/
def isLetter (c : Char) : Bool := decide ((97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 90))

def isIdentChar (c : Char) : Bool := isLetter c || isDigit c || c == '_'

def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: rest => isLetter c && rest.all isIdentChar
  | [] => false

/-- The decimal digits of `n`, as `String(n)` writes them: no leading zero, `0` for 0. -/
def digitsOf (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)] else digitsOf (n / 10) ++ [Char.ofNat (48 + n % 10)]
decreasing_by omega

def renderInt (z : Int) : List Char :=
  if z < 0 then '-' :: digitsOf z.natAbs else digitsOf z.toNat

def renderName : VName → List Char
  | .root s => s.toList
  | .elem n => "element".toList ++ digitsOf n
  | .idx n => "index".toList ++ digitsOf n
  | .loc n => "local".toList ++ digitsOf n

/-- What a TLA+ string escapes: `\"`, `\\`, `\t`, `\n`, `\f` and `\r`. -/
def escape (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\t' then ['\\', 't']
  else if c = '\n' then ['\\', 'n']
  else if c = '\u000c' then ['\\', 'f']
  else if c = '\r' then ['\\', 'r']
  else [c]

def renderString (s : String) : List Char := '"' :: (s.toList.flatMap escape ++ ['"'])

def Op.text : Op → List Char
  | .eq => ['=']
  | .ne => ['#']
  | .lt => ['<']
  | .le => ['<', '=']
  | .gt => ['>']
  | .ge => ['>', '=']

def Sep.text : Sep → List Char
  | .cmp o => ' ' :: (o.text ++ [' '])
  | .plus => " + ".toList
  | .conj => " /\\ ".toList
  | .disj => " \\/ ".toList
  | .minus => " - ".toList
  | .times => " * ".toList
  | .mem => " \\in DOMAIN ".toList

/-- The words and punctuation of the forms that begin with a word. They are named so that a proof reads them as the one text they are, and
unfolds them only where it compares two of them. -/
@[irreducible] def kwIF : List Char := "IF ".toList
@[irreducible] def kwTHEN : List Char := " THEN ".toList
@[irreducible] def kwELSE : List Char := " ELSE ".toList
@[irreducible] def kwLET : List Char := "LET ".toList
@[irreducible] def kwEQ : List Char := " == ".toList
@[irreducible] def kwIN : List Char := " IN ".toList
@[irreducible] def kwAll : List Char := "\\A ".toList
@[irreducible] def kwAny : List Char := "\\E ".toList
@[irreducible] def kwOver : List Char := " \\in 1..Len(".toList
@[irreducible] def kwColon : List Char := "): ".toList
@[irreducible] def kwBar : List Char := ") |-> ".toList
@[irreducible] def kwComma : List Char := ", ".toList
@[irreducible] def kwEnd : List Char := ">>".toList
@[irreducible] def kwArrow : List Char := " |-> ".toList
@[irreducible] def kwInSet : List Char := " \\in {".toList
@[irreducible] def kwCase : List Char := "} |-> CASE ".toList
@[irreducible] def kwEqual : List Char := " = ".toList
@[irreducible] def kwTo : List Char := " -> ".toList
@[irreducible] def kwOr : List Char := " [] ".toList
@[irreducible] def kwRecursive : List Char := "RECURSIVE ".toList
@[irreducible] def kwNoArgs : List Char := "(_, _) ".toList
@[irreducible] def kwFoldDef : List Char := ") == IF (".toList
@[irreducible] def kwFoldLen : List Char := " > Len(".toList
@[irreducible] def kwFoldThen : List Char := ")) THEN ".toList
@[irreducible] def kwFoldElse : List Char := " ELSE ".toList
@[irreducible] def kwFoldNext : List Char := ", (".toList
@[irreducible] def kwFoldStep : List Char := " + 1)) IN ".toList
@[irreducible] def kwFoldOne : List Char := ", 1))".toList
@[irreducible] def kwEmpty : List Char := "{{}}".toList
@[irreducible] def kwField : List Char := "field".toList
@[irreducible] def kwChoose : List Char := "CHOOSE i \\in 1..Len(Rank): Rank[i] = ".toList

def quantText (universal : Bool) : List Char := if universal then kwAll else kwAny

mutual
  def TX.render : TX → List Char
    | .bool true => "TRUE".toList
    | .bool false => "FALSE".toList
    | .int n => renderInt n
    | .str s => renderString s
    | .null => "Null".toList
    | .call => "Step(s, c)".toList
    | .var n => renderName n
    | .proj b ps => b.render ++ ps.render
    | .len t => "Len(".toList ++ t.render ++ [')']
    | .paren t => '(' :: (t.render ++ [')'])
    | .ite c y n => '(' :: (kwIF ++ c.render ++ kwTHEN ++ y.render ++ kwELSE ++ n.render ++ [')'])
    | .letIn x v b => '(' :: (kwLET ++ renderName x ++ kwEQ ++ v.render ++ kwIN ++ b.render ++ [')'])
    | .quant u x o b => '(' :: (quantText u ++ renderName x ++ kwOver ++ o.render ++ kwColon ++ b.render ++ [')'])
    | .comp x o b => '[' :: (renderName x ++ kwOver ++ o.render ++ kwBar ++ b.render ++ [']'])
    | .fold f a i o x b =>
      '(' :: (kwLET ++ kwRecursive ++ renderName (.loc f) ++ kwNoArgs ++ renderName (.loc f) ++ '(' :: (renderName (.loc a) ++ kwComma ++ renderName (.idx i)
        ++ kwFoldDef ++ renderName (.idx i) ++ kwFoldLen ++ o.render ++ kwFoldThen ++ renderName (.loc a) ++ kwFoldElse ++ renderName (.loc f)
        ++ '(' :: (b.render ++ kwFoldNext ++ renderName (.idx i) ++ kwFoldStep ++ renderName (.loc f) ++ '(' :: (x.render ++ kwFoldOne))))
    | .op s xs => '(' :: (xs.render s.text ++ [')'])
    | .not t => "~(".toList ++ t.render ++ [')']
    | .tuple xs => '<' :: '<' :: (xs.render kwComma ++ kwEnd)
    | .record fs => '[' :: (fs.renderRec ++ [']'])
    | .recCase n fs => '[' :: (kwField ++ digitsOf n ++ kwInSet ++ fs.renderKeys ++ kwCase ++ fs.renderBranches n ++ [']'])
    | .emptyObj => kwEmpty
    | .rank t => '(' :: (kwChoose ++ t.render ++ [')'])
    | .incl x o l r => '(' :: (kwAny ++ renderName x ++ kwOver ++ o.render ++ kwColon ++ l.render ++ kwEqual ++ r.render ++ [')'])

  /-- `f |-> a, g |-> b` -/
  def TXFields.renderRec : TXFields → List Char
    | .nil => []
    | .cons f v .nil => f.toList ++ kwArrow ++ v.render
    | .cons f v t => f.toList ++ kwArrow ++ v.render ++ kwComma ++ t.renderRec

  /-- `"a", "b"` -/
  def TXFields.renderKeys : TXFields → List Char
    | .nil => []
    | .cons f _ .nil => renderString f
    | .cons f _ t => renderString f ++ kwComma ++ t.renderKeys

  /-- `field3 = "a" -> a [] field3 = "b" -> b` -/
  def TXFields.renderBranches (n : Nat) : TXFields → List Char
    | .nil => []
    | .cons f v .nil => kwField ++ digitsOf n ++ kwEqual ++ renderString f ++ kwTo ++ v.render
    | .cons f v t => kwField ++ digitsOf n ++ kwEqual ++ renderString f ++ kwTo ++ v.render ++ kwOr ++ t.renderBranches n

  def TXPosts.render : TXPosts → List Char
    | .nil => []
    | .dot f rest => '.' :: (f.toList ++ rest.render)
    | .key f rest => '[' :: (renderString f ++ (']' :: rest.render))
    | .at i rest => '[' :: (i.render ++ (']' :: rest.render))

  /-- The items with `sep` between them. -/
  def TXs.render (sep : List Char) : TXs → List Char
    | .nil => []
    | .cons h .nil => h.render
    | .cons h t => h.render ++ sep ++ t.render sep
end

end ChiselTla
