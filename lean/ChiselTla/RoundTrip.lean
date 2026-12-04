import ChiselTla.RoundTripNames

/-!
# Reading what is written: `TX.parse (TX.render t) = some t`

For a tree whose text has one reading: `TX.wf` says which. A name of the state or the command is an identifier that is no word of the text and no
generated name; a form with an item list has at least two items (binary forms exactly two); an access by a field is `.f` for an identifier and
`["f"]` for any other, and an access by an index is not written as a string. `Validate.lean` evaluates `wf` of every tree it writes.
-/
set_option linter.unusedSimpArgs false

namespace ChiselTla

def TX.isAtom : TX → Bool
  | .proj _ _ => false
  | _ => true

def TX.startsQuote : TX → Bool
  | .str _ => true
  | .proj b _ => b.startsQuote
  | _ => false

mutual
  def TX.size : TX → Nat
    | .bool _ | .int _ | .str _ | .null | .var _ | .call => 8
    | .proj b ps => 8 + b.size + ps.size
    | .len t | .paren t | .not t => 8 + t.size
    | .ite c y n => 8 + c.size + y.size + n.size
    | .letIn _ v b => 8 + v.size + b.size
    | .quant _ _ o b | .comp _ o b => 8 + o.size + b.size
    | .fold _ _ _ o x b => 8 + o.size + x.size + b.size
    | .op _ xs => 8 + xs.size
    | .tuple xs => 8 + xs.size
    | .record fs | .recCase _ fs => 8 + fs.size
    | .emptyObj => 8
    | .rank t => 8 + t.size
    | .incl _ o l r => 8 + o.size + l.size + r.size

  def TXFields.size : TXFields → Nat
    | .nil => 0
    | .cons _ v t => 8 + v.size + t.size

  def TXs.size : TXs → Nat
    | .nil => 0
    | .cons h t => 8 + h.size + t.size

  def TXPosts.size : TXPosts → Nat
    | .nil => 0
    | .dot _ r | .key _ r => 8 + r.size
    | .at i r => 8 + i.size + r.size
end

mutual
  def TX.wf : TX → Bool
    | .bool _ | .int _ | .str _ | .null | .call => true
    | .var x => wfName x
    | .proj b ps => b.isAtom && b.wf && ps.nonNil && ps.wf
    | .len t | .paren t | .not t | .rank t => t.wf
    | .incl x o l r => wfName x && o.wf && l.wf && r.wf
    | .ite c y n => c.wf && y.wf && n.wf
    | .letIn x v b => wfName x && v.wf && b.wf
    | .quant _ x o b | .comp x o b => wfName x && o.wf && b.wf
    | .fold _ _ _ o x b => o.wf && x.wf && b.wf
    | .op s xs => xs.wf && (if s.binary then xs.length == 2 else decide (2 ≤ xs.length))
    | .tuple xs => xs.wf
    | .record fs => fs.nonNil && fs.wfRec
    | .recCase _ fs => fs.nonNil && fs.wfCase
    | .emptyObj => true

  def TXFields.nonNil : TXFields → Bool
    | .nil => false
    | _ => true

  /-- A record of identifiers: each name an identifier, each value with one reading. -/
  def TXFields.wfRec : TXFields → Bool
    | .nil => true
    | .cons f v t => isIdent f && v.wf && t.wfRec

  def TXFields.wfCase : TXFields → Bool
    | .nil => true
    | .cons _ v t => v.wf && t.wfCase

  def TXFields.keys : TXFields → List String
    | .nil => []
    | .cons f _ t => f :: t.keys

  def TXs.wf : TXs → Bool
    | .nil => true
    | .cons h t => h.wf && t.wf

  def TXPosts.nonNil : TXPosts → Bool
    | .nil => false
    | _ => true

  def TXPosts.wf : TXPosts → Bool
    | .nil => true
    | .dot f r => isIdent f && r.wf
    | .key f r => !isIdent f && r.wf
    | .at i r => i.wf && !i.startsQuote && r.wf
end

theorem dropLit_self (lit r : List Char) : dropLit lit (lit ++ r) = some r := by
  simp [dropLit, isPrefixOf_self_append, List.drop_left']

theorem sepOf_text (s : Sep) (r : List Char) : sepOf (s.text ++ r) = some (s, r) := by
  cases s with
  | cmp o => cases o <;> simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]
  | plus => simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]
  | conj => simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]
  | disj => simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]
  | minus => simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]
  | times => simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]
  | mem => simp [sepOf, Sep.text, Op.text, dropLit, List.isPrefixOf, List.findSome?]

theorem word_IF : "IF".toList = ['I', 'F'] := rfl
theorem word_LET : "LET".toList = ['L', 'E', 'T'] := rfl
theorem word_CHOOSE : "CHOOSE".toList = ['C', 'H', 'O', 'O', 'S', 'E'] := rfl
theorem word_TRUE : "TRUE".toList = ['T', 'R', 'U', 'E'] := rfl
theorem word_FALSE : "FALSE".toList = ['F', 'A', 'L', 'S', 'E'] := rfl
theorem word_Null : "Null".toList = ['N', 'u', 'l', 'l'] := rfl
theorem word_Step : "Step".toList = ['S', 't', 'e', 'p'] := rfl
theorem word_Len : "Len".toList = ['L', 'e', 'n'] := rfl
theorem word_LenP : "Len(".toList = ['L', 'e', 'n', '('] := rfl
theorem word_Not : "~(".toList = ['~', '('] := rfl

/-- `IF` and `LET` begin the forms that are no name: the form of a first operand fails on them, whatever the fuel. -/
theorem pAtom_word (k : Nat) (w : List Char) (rest : List Char) (hw : w = ['I', 'F'] ∨ w = ['L', 'E', 'T'] ∨ w = ['C', 'H', 'O', 'O', 'S', 'E'])
    (hrest : Tok rest) : pAtom (k + 1) (w ++ rest) = none := by
  rcases hw with rfl | rfl | rfl
  · have h := span_ident ['I', 'F'] rest (by decide) hrest
    simp only [List.cons_append, List.nil_append] at h
    simp [pAtom, isLetter, isDigit, h, word_TRUE, word_FALSE, word_Null, word_IF, word_LET, word_CHOOSE, word_Len, word_Step]
  · have h := span_ident ['L', 'E', 'T'] rest (by decide) hrest
    simp only [List.cons_append, List.nil_append] at h
    simp [pAtom, isLetter, isDigit, h, word_TRUE, word_FALSE, word_Null, word_IF, word_LET, word_CHOOSE, word_Len, word_Step]
  · have h := span_ident ['C', 'H', 'O', 'O', 'S', 'E'] rest (by decide) hrest
    simp only [List.cons_append, List.nil_append] at h
    simp [pAtom, isLetter, isDigit, h, word_TRUE, word_FALSE, word_Null, word_IF, word_LET, word_CHOOSE, word_Len, word_Step]

theorem pTX_word (fuel : Nat) (w : List Char) (rest : List Char) (hw : w = ['I', 'F'] ∨ w = ['L', 'E', 'T'] ∨ w = ['C', 'H', 'O', 'O', 'S', 'E'])
    (hrest : Tok rest) : pTX fuel (w ++ rest) = none := by
  cases fuel with
  | zero => simp [pTX]
  | succ k =>
    cases k with
    | zero => rcases hw with rfl | rfl | rfl <;> simp [pTX, pAtom]
    | succ k => simp [pTX, pAtom_word k w rest hw hrest]

theorem pTX_backslash (fuel : Nat) (rest : List Char) : pTX fuel ('\\' :: rest) = none := by
  cases fuel with
  | zero => simp [pTX]
  | succ k =>
    cases k with
    | zero => simp [pTX, pAtom]
    | succ k => simp [pTX, pAtom, isDigit, isLetter]

theorem pPosts_stop (k : Nat) (rest : List Char) (h : Stop rest) : pPosts k rest = some (.nil, rest) := by
  cases k with
  | zero => simp [pPosts]
  | succ k =>
    cases rest with
    | nil => simp [pPosts]
    | cons c cs =>
      obtain ⟨_, h1, h2⟩ := h c (by simp)
      simp [pPosts, h1, h2]

theorem pTX_of_atom (k : Nat) (cs rest : List Char) (t : TX) (hA : pAtom k cs = some (t, rest)) (h : Stop rest) :
    pTX (k + 1) cs = some (t, rest) := by
  simp [pTX, hA, pPosts_stop k rest h]

theorem Sep.text_head (s : Sep) : ∃ t, s.text = ' ' :: t := by
  cases s with
  | cmp o => cases o <;> exact ⟨_, rfl⟩
  | plus => exact ⟨_, rfl⟩
  | conj => exact ⟨_, rfl⟩
  | disj => exact ⟨_, rfl⟩
  | minus => exact ⟨_, rfl⟩
  | times => exact ⟨_, rfl⟩
  | mem => exact ⟨_, rfl⟩

theorem isIdent_spec (f : String) (h : isIdent f = true) : f.toList ≠ [] ∧ f.toList.all isIdentChar = true := by
  simp only [isIdent] at h
  revert h
  cases f.toList with
  | nil => simp
  | cons c cs =>
    intro h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    refine ⟨by simp, ?_⟩
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨by simp [isIdentChar, h.1], h.2⟩

theorem posts_tok (r : TXPosts) (rest : List Char) (h : Stop rest) : Tok (r.render ++ rest) := by
  cases r with
  | nil => exact h.tok
  | dot f r => intro c hc; simp [TXPosts.render] at hc; subst hc; decide
  | key f r => intro c hc; simp [TXPosts.render] at hc; subst hc; decide
  | «at» i r => intro c hc; simp [TXPosts.render] at hc; subst hc; decide

theorem stop_cons (c : Char) (rest : List Char) (h1 : isIdentChar c = false) (h2 : c ≠ '.') (h3 : c ≠ '[') : Stop (c :: rest) := by
  intro d hd
  simp at hd
  subst hd
  exact ⟨h1, h2, h3⟩

theorem ident_ne_quote (c : Char) (h : isIdentChar c = true) : c ≠ '"' := by
  rintro rfl; simp [isIdentChar, isLetter, isDigit] at h

theorem renderName_head (x : VName) (h : wfName x = true) (cs : List Char) : ∃ c tl, renderName x ++ cs = c :: tl ∧ isIdentChar c = true := by
  have hall := renderName_all x h
  cases x with
  | root s =>
    simp only [wfName, wfRoot, Bool.and_eq_true] at h
    obtain ⟨hne, hall'⟩ := isIdent_spec s h.1.1
    simp only [renderName]
    generalize s.toList = l at hne hall' ⊢
    cases l with
    | nil => exact absurd rfl hne
    | cons c cs' =>
      simp only [List.all_cons, Bool.and_eq_true] at hall'
      exact ⟨c, _, rfl, hall'.1⟩
  | elem n => exact ⟨'e', _, rfl, by decide⟩
  | idx n => exact ⟨'i', _, rfl, by decide⟩
  | loc n => exact ⟨'l', _, rfl, by decide⟩

theorem render_head (t : TX) (hw : t.wf = true) (hq : t.startsQuote = false) (cs : List Char) :
    ∃ c tl, t.render ++ cs = c :: tl ∧ c ≠ '"' := by
  cases t with
  | bool b => cases b <;> exact ⟨_, _, rfl, by decide⟩
  | int n =>
    simp only [TX.render, renderInt]
    split
    · exact ⟨'-', _, rfl, by decide⟩
    · obtain ⟨c, cs', hc⟩ : ∃ c cs', digitsOf n.toNat = c :: cs' := by
        have := digitsOf_ne_nil n.toNat
        revert this; cases digitsOf n.toNat with
        | nil => simp
        | cons c cs' => intro _; exact ⟨c, cs', rfl⟩
      have hall := digitsOf_all n.toNat
      rw [hc] at hall ⊢
      simp only [List.all_cons, Bool.and_eq_true] at hall
      refine ⟨c, _, rfl, ?_⟩
      rintro rfl; simp [isDigit] at hall
  | str s => simp [TX.startsQuote] at hq
  | null => exact ⟨_, _, rfl, by decide⟩
  | call => exact ⟨_, _, rfl, by decide⟩
  | var x =>
    simp only [TX.wf] at hw
    obtain ⟨c, tl, h1, h2⟩ := renderName_head x hw cs
    exact ⟨c, tl, h1, ident_ne_quote c h2⟩
  | proj b ps =>
    simp only [TX.wf, TX.startsQuote, Bool.and_eq_true] at hw hq
    obtain ⟨c, tl, h1, h2⟩ := render_head b hw.1.1.2 hq (ps.render ++ cs)
    exact ⟨c, tl, by simp [TX.render, ← h1], h2⟩
  | len t => exact ⟨_, _, rfl, by decide⟩
  | paren t => exact ⟨_, _, rfl, by decide⟩
  | not t => exact ⟨_, _, rfl, by decide⟩
  | rank t => exact ⟨_, _, rfl, by decide⟩
  | incl x o l r => exact ⟨_, _, rfl, by decide⟩
  | ite c y n => exact ⟨_, _, rfl, by decide⟩
  | letIn x v b => exact ⟨_, _, rfl, by decide⟩
  | quant u x o b => exact ⟨_, _, rfl, by decide⟩
  | comp x o b => exact ⟨_, _, rfl, by decide⟩
  | fold f a i o x b => exact ⟨_, _, rfl, by decide⟩
  | op s xs => exact ⟨_, _, rfl, by decide⟩
  | tuple xs => exact ⟨_, _, rfl, by decide⟩
  | record fs => exact ⟨_, _, rfl, by decide⟩
  | recCase n fs => exact ⟨_, _, rfl, by decide⟩
  | emptyObj => exact ⟨'{', _, by simp only [TX.render]; unfold kwEmpty; rfl, by decide⟩

theorem kwComma_eq : kwComma = [',', ' '] := by unfold kwComma; rfl
theorem kwEnd_eq : kwEnd = ['>', '>'] := by unfold kwEnd; rfl
theorem kwArrow_eq : kwArrow = [' ', '|', '-', '>', ' '] := by unfold kwArrow; rfl
theorem kwInSet_eq : kwInSet = [' ', '\\', 'i', 'n', ' ', '{'] := by unfold kwInSet; rfl
theorem kwCase_eq : kwCase = ['}', ' ', '|', '-', '>', ' ', 'C', 'A', 'S', 'E', ' '] := by unfold kwCase; rfl
theorem kwField_eq : kwField = ['f', 'i', 'e', 'l', 'd'] := by unfold kwField; rfl
theorem kwEmpty_eq : kwEmpty = ['{', '{', '}', '}'] := by unfold kwEmpty; rfl

theorem stop_arrow (Z : List Char) : Stop (kwArrow ++ Z) := by rw [kwArrow_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_inset (Z : List Char) : Stop (kwInSet ++ Z) := by rw [kwInSet_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_comma (Z : List Char) : Stop (kwComma ++ Z) := by rw [kwComma_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_case (Z : List Char) : Stop (kwCase ++ Z) := by rw [kwCase_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_end (Z : List Char) : Stop (kwEnd ++ Z) := by rw [kwEnd_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_close (Z : List Char) : Stop (']' :: Z) := stop_cons _ _ (by decide) (by decide) (by decide)

/-- Where a list of items ends, no comma follows. -/
theorem noComma_cons (c : Char) (Z : List Char) (h : c ≠ ',') : dropLit kwComma (c :: Z) = none := by
  have h' : ',' ≠ c := fun e => h e.symm
  rw [kwComma_eq]; simp [dropLit, List.isPrefixOf, h']

theorem noComma_end (Z : List Char) : dropLit kwComma (kwEnd ++ Z) = none := by
  rw [kwEnd_eq, kwComma_eq]; simp [dropLit, List.isPrefixOf]

theorem noComma_case (Z : List Char) : dropLit kwComma (kwCase ++ Z) = none := by
  rw [kwCase_eq, kwComma_eq]; simp [dropLit, List.isPrefixOf]

/-- Whatever a tree is the text of, it does not begin with `>`. -/
theorem render_head_gt (t : TX) (hw : t.wf = true) (cs : List Char) :
    ∃ c tl, t.render ++ cs = c :: tl ∧ c ≠ '>' := by
  cases t with
  | bool b => cases b <;> exact ⟨_, _, rfl, by decide⟩
  | int n =>
    simp only [TX.render, renderInt]
    split
    · exact ⟨'-', _, rfl, by decide⟩
    · obtain ⟨c, cs', hc⟩ : ∃ c cs', digitsOf n.toNat = c :: cs' := by
        have := digitsOf_ne_nil n.toNat
        revert this; cases digitsOf n.toNat with
        | nil => simp
        | cons c cs' => intro _; exact ⟨c, cs', rfl⟩
      have hall := digitsOf_all n.toNat
      rw [hc] at hall ⊢
      simp only [List.all_cons, Bool.and_eq_true] at hall
      refine ⟨c, _, rfl, ?_⟩
      rintro rfl; simp [isDigit] at hall
  | str s => exact ⟨'"', (s.toList.flatMap escape ++ ['"']) ++ cs, rfl, by decide⟩
  | null => exact ⟨_, _, rfl, by decide⟩
  | call => exact ⟨_, _, rfl, by decide⟩
  | var x =>
    simp only [TX.wf] at hw
    obtain ⟨c, tl, h1, h2⟩ := renderName_head x hw cs
    refine ⟨c, tl, h1, ?_⟩
    rintro rfl; simp [isIdentChar, isLetter, isDigit] at h2
  | proj b ps =>
    simp only [TX.wf, Bool.and_eq_true] at hw
    obtain ⟨c, tl, h1, h2⟩ := render_head_gt b hw.1.1.2 (ps.render ++ cs)
    exact ⟨c, tl, by simp [TX.render, ← h1], h2⟩
  | len t => exact ⟨_, _, rfl, by decide⟩
  | paren t => exact ⟨_, _, rfl, by decide⟩
  | not t => exact ⟨_, _, rfl, by decide⟩
  | rank t => exact ⟨_, _, rfl, by decide⟩
  | incl x o l r => exact ⟨_, _, rfl, by decide⟩
  | ite c y n => exact ⟨_, _, rfl, by decide⟩
  | letIn x v b => exact ⟨_, _, rfl, by decide⟩
  | quant u x o b => exact ⟨_, _, rfl, by decide⟩
  | comp x o b => exact ⟨_, _, rfl, by decide⟩
  | fold f a i o x b => exact ⟨_, _, rfl, by decide⟩
  | op s xs => exact ⟨_, _, rfl, by decide⟩
  | tuple xs => exact ⟨_, _, rfl, by decide⟩
  | record fs => exact ⟨_, _, rfl, by decide⟩
  | recCase n fs => exact ⟨_, _, rfl, by decide⟩
  | emptyObj => exact ⟨'{', _, by simp only [TX.render]; unfold kwEmpty; rfl, by decide⟩

theorem pAtom_succ (fuel : Nat) (h : 4 ≤ fuel) : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩

theorem A_bool (b : Bool) (fuel : Nat) (rest : List Char) (hs : 8 ≤ fuel + 4) (hr : Tok rest) :
    pAtom fuel ((TX.bool b).render ++ rest) = some (.bool b, rest) := by
  obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
  cases b
  · have h := span_ident ['F', 'A', 'L', 'S', 'E'] rest (by decide) hr
    simp only [List.cons_append, List.nil_append] at h
    simp [TX.render, word_FALSE, pAtom, isLetter, isDigit, h, word_TRUE]
  · have h := span_ident ['T', 'R', 'U', 'E'] rest (by decide) hr
    simp only [List.cons_append, List.nil_append] at h
    simp [TX.render, word_TRUE, pAtom, isLetter, isDigit, h]

theorem A_null (fuel : Nat) (rest : List Char) (hs : 8 ≤ fuel + 4) (hr : Tok rest) :
    pAtom fuel (TX.null.render ++ rest) = some (.null, rest) := by
  obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
  have h := span_ident ['N', 'u', 'l', 'l'] rest (by decide) hr
  simp only [List.cons_append, List.nil_append] at h
  simp [TX.render, word_Null, pAtom, isLetter, isDigit, h, word_TRUE, word_FALSE]

theorem A_call (fuel : Nat) (rest : List Char) (hs : 8 ≤ fuel + 4) (_hr : Tok rest) :
    pAtom fuel (TX.call.render ++ rest) = some (.call, rest) := by
  obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
  have h := span_ident ['S', 't', 'e', 'p'] ('(' :: 's' :: ',' :: ' ' :: 'c' :: ')' :: rest) (by decide) (by intro c hc; simp at hc; subst hc; decide)
  simp only [List.cons_append, List.nil_append] at h
  simp [TX.render, word_Step, pAtom, isLetter, isDigit, h, word_TRUE, word_FALSE, word_Null, word_IF, word_LET, word_CHOOSE, dropLit, List.isPrefixOf]

theorem A_str (s : String) (fuel : Nat) (rest : List Char) (hs : 8 ≤ fuel + 4) :
    pAtom fuel ((TX.str s).render ++ rest) = some (.str s, rest) := by
  obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
  have h := parseStr_escape s.toList rest
  simp only [TX.render, renderString, List.cons_append, List.append_assoc]
  simp [pAtom, h]

theorem digit_not_special (c : Char) (hd : isDigit c = true) : c ≠ '"' ∧ c ≠ '-' ∧ c ≠ '~' ∧ c ≠ '[' ∧ c ≠ '(' ∧ c ≠ '<' ∧ c ≠ '{' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [isDigit] at hd

theorem letter_not_special (c : Char) (hd : isLetter c = true) : c ≠ '"' ∧ c ≠ '-' ∧ c ≠ '~' ∧ c ≠ '[' ∧ c ≠ '(' ∧ c ≠ '<' ∧ c ≠ '{' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [isLetter] at hd

theorem letter_not_digit (c : Char) (hd : isLetter c = true) : isDigit c = false := by
  simp only [isLetter, isDigit, decide_eq_true_eq, decide_eq_false_iff_not] at hd ⊢
  omega

theorem A_nat (m : Nat) (k : Nat) (rest : List Char) (hr : Tok rest) :
    pAtom (k + 1) (digitsOf m ++ rest) = some (.int (m : Int), rest) := by
  obtain ⟨c, cs', hc⟩ : ∃ c cs', digitsOf m = c :: cs' := by
    have := digitsOf_ne_nil m
    revert this; cases digitsOf m with
    | nil => simp
    | cons c cs' => intro _; exact ⟨c, cs', rfl⟩
  have hall := digitsOf_all m
  have hcan := digitsOf_canonical m
  have hnat := readNat_digitsOf m
  have hspan := span_digits m rest hr
  rw [hc] at hall hspan hcan hnat ⊢
  simp only [List.cons_append] at hspan
  simp only [List.all_cons, Bool.and_eq_true] at hall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := digit_not_special c hall.1
  simp [pAtom, hspan, hcan, hnat, hall.1, h1, h2, h3, h4, h5, h6, h7]

theorem A_neg (m : Nat) (k : Nat) (rest : List Char) (hr : Tok rest) :
    pAtom (k + 1) ('-' :: (digitsOf m ++ rest)) = some (.int (-(m : Int)), rest) := by
  obtain ⟨c, cs', hc⟩ : ∃ c cs', digitsOf m = c :: cs' := by
    have := digitsOf_ne_nil m
    revert this; cases digitsOf m with
    | nil => simp
    | cons c cs' => intro _; exact ⟨c, cs', rfl⟩
  have hcan := digitsOf_canonical m
  have hnat := readNat_digitsOf m
  have hspan := span_digits m rest hr
  rw [hc] at hspan hcan hnat ⊢
  simp only [List.cons_append] at hspan
  simp [pAtom, hspan, hcan, hnat]

theorem A_int (n : Int) (fuel : Nat) (rest : List Char) (hs : 8 ≤ fuel + 4) (hr : Tok rest) :
    pAtom fuel ((TX.int n).render ++ rest) = some (.int n, rest) := by
  obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
  simp only [TX.render, renderInt]
  by_cases hneg : n < 0
  · simp only [hneg, ite_true, List.cons_append]
    have := A_neg n.natAbs k rest hr
    have e : -(n.natAbs : Int) = n := by omega
    rw [e] at this
    exact this
  · simp only [hneg, ite_false]
    have := A_nat n.toNat k rest hr
    have e : (n.toNat : Int) = n := by omega
    rw [e] at this
    exact this

theorem isIdent_head (f : String) (h : isIdent f = true) : ∃ c cs, f.toList = c :: cs ∧ isLetter c = true := by
  simp only [isIdent] at h
  revert h
  cases f.toList with
  | nil => simp
  | cons c cs =>
    intro h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    exact ⟨c, cs, rfl, h.1⟩

theorem isLetter_ident (c : Char) (h : isLetter c = true) : isIdentChar c = true := by simp [isIdentChar, h]

theorem renderName_head' (x : VName) (h : wfName x = true) (cs : List Char) :
    ∃ c tl, renderName x ++ cs = c :: tl ∧ isLetter c = true := by
  cases x with
  | root s =>
    simp only [wfName, wfRoot, Bool.and_eq_true] at h
    obtain ⟨c, cs', hc, hl⟩ := isIdent_head s h.1.1
    simp only [renderName, hc]
    exact ⟨c, _, rfl, hl⟩
  | elem n => exact ⟨'e', _, rfl, by decide⟩
  | idx n => exact ⟨'i', _, rfl, by decide⟩
  | loc n => exact ⟨'l', _, rfl, by decide⟩

theorem string_toList_inj (a b : String) (h : a.toList = b.toList) : a = b := by
  rw [← String.ofList_toList (s := a), ← String.ofList_toList (s := b), h]

theorem renderName_not_word (x : VName) (h : wfName x = true) :
    renderName x ≠ ['T', 'R', 'U', 'E'] ∧ renderName x ≠ ['F', 'A', 'L', 'S', 'E'] ∧ renderName x ≠ ['N', 'u', 'l', 'l'] ∧
    renderName x ≠ ['I', 'F'] ∧ renderName x ≠ ['L', 'E', 'T'] ∧ renderName x ≠ ['L', 'e', 'n'] ∧ renderName x ≠ ['C', 'H', 'O', 'O', 'S', 'E'] ∧ renderName x ≠ ['S', 't', 'e', 'p'] := by
  cases x with
  | root s =>
    simp only [wfName, wfRoot, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hres := h.1.2
    have hne : ∀ w ∈ reserved, s ≠ w := by
      intro w hw e
      subst e
      have hc : reserved.contains s = true := List.elem_eq_true_of_mem hw
      rw [hc] at hres
      exact absurd hres (by decide)
    have h1 := hne "TRUE" (by simp [reserved])
    have h2 := hne "FALSE" (by simp [reserved])
    have h3 := hne "Null" (by simp [reserved])
    have h6 := hne "Len" (by simp [reserved])
    have h4 := hne "IF" (by simp [reserved])
    have h5 := hne "LET" (by simp [reserved])
    have h7 := hne "CHOOSE" (by simp [reserved])
    have h8 := hne "Step" (by simp [reserved])
    simp only [renderName]
    exact ⟨fun e => h1 (string_toList_inj _ _ (by rw [e]; rfl)), fun e => h2 (string_toList_inj _ _ (by rw [e]; rfl)),
      fun e => h3 (string_toList_inj _ _ (by rw [e]; rfl)), fun e => h4 (string_toList_inj _ _ (by rw [e]; rfl)),
      fun e => h5 (string_toList_inj _ _ (by rw [e]; rfl)), fun e => h6 (string_toList_inj _ _ (by rw [e]; rfl)),
      fun e => h7 (string_toList_inj _ _ (by rw [e]; rfl)), fun e => h8 (string_toList_inj _ _ (by rw [e]; rfl))⟩
  | elem n => simp [renderName]
  | idx n => simp [renderName]
  | loc n => simp [renderName]

theorem A_var (x : VName) (hx : wfName x = true) (fuel : Nat) (rest : List Char) (hs : 8 ≤ fuel + 4) (hr : Tok rest) :
    pAtom fuel ((TX.var x).render ++ rest) = some (.var x, rest) := by
  obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
  obtain ⟨c, tl, hct, hlet⟩ := renderName_head' x hx rest
  have hspan := span_ident (renderName x) rest (renderName_all x hx) hr
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := renderName_not_word x hx
  have hcl := classify_render x hx
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := letter_not_special c hlet
  have hd := letter_not_digit c hlet
  simp only [TX.render]
  rw [hct] at hspan ⊢
  simp [pAtom, hspan, hlet, hd, s1, s2, s3, s4, s5, s6, s7, n1, n2, n3, n4, n5, n6, n7, n8, hcl, word_TRUE, word_FALSE, word_Null, word_IF, word_LET, word_CHOOSE, word_Len, word_Step]

def RT (t : TX) : Prop :=
  (∀ fuel rest, t.wf = true → Stop rest → t.size ≤ fuel → pTX fuel (t.render ++ rest) = some (t, rest)) ∧
  (∀ fuel rest, t.wf = true → t.isAtom = true → Tok rest → t.size ≤ fuel + 4 → pAtom fuel (t.render ++ rest) = some (t, rest))

theorem kwIF_eq : kwIF = ['I', 'F', ' '] := by unfold kwIF; rfl
theorem kwLET_eq : kwLET = ['L', 'E', 'T', ' '] := by unfold kwLET; rfl
theorem kwAll_eq : kwAll = ['\\', 'A', ' '] := by unfold kwAll; rfl
theorem kwAny_eq : kwAny = ['\\', 'E', ' '] := by unfold kwAny; rfl
theorem kwOver_eq : kwOver = ' ' :: '\\' :: 'i' :: 'n' :: ' ' :: '1' :: '.' :: '.' :: 'L' :: 'e' :: 'n' :: ['('] := by unfold kwOver; rfl
theorem kwTHEN_eq : kwTHEN = ' ' :: 'T' :: 'H' :: 'E' :: 'N' :: [' '] := by unfold kwTHEN; rfl
theorem kwELSE_eq : kwELSE = ' ' :: 'E' :: 'L' :: 'S' :: 'E' :: [' '] := by unfold kwELSE; rfl
theorem kwEQ_eq : kwEQ = ' ' :: '=' :: '=' :: [' '] := by unfold kwEQ; rfl
theorem kwIN_eq : kwIN = ' ' :: 'I' :: 'N' :: [' '] := by unfold kwIN; rfl
theorem kwColon_eq : kwColon = ')' :: ':' :: [' '] := by unfold kwColon; rfl
theorem kwChoose_eq : kwChoose = ['C', 'H', 'O', 'O', 'S', 'E', ' ', 'i', ' ', '\\', 'i', 'n', ' ', '1', '.', '.', 'L', 'e', 'n', '(', 'R', 'a', 'n', 'k', ')', ':', ' ', 'R', 'a', 'n', 'k', '[', 'i', ']', ' ', '=', ' '] := by unfold kwChoose; rfl
theorem kwEqual_eq : kwEqual = [' ', '=', ' '] := by unfold kwEqual; rfl
theorem kwRecursive_eq : kwRecursive = ['R', 'E', 'C', 'U', 'R', 'S', 'I', 'V', 'E', ' '] := by unfold kwRecursive; rfl
theorem kwFoldThen_eq : kwFoldThen = [')', ')', ' ', 'T', 'H', 'E', 'N', ' '] := by unfold kwFoldThen; rfl
theorem kwFoldNext_eq : kwFoldNext = [',', ' ', '('] := by unfold kwFoldNext; rfl
theorem kwFoldOne_eq : kwFoldOne = [',', ' ', '1', ')', ')'] := by unfold kwFoldOne; rfl
theorem kwBar_eq : kwBar = ')' :: ' ' :: '|' :: '-' :: '>' :: [' '] := by unfold kwBar; rfl

theorem stop_over (Z : List Char) : Stop (kwOver ++ Z) := by rw [kwOver_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_then (Z : List Char) : Stop (kwTHEN ++ Z) := by rw [kwTHEN_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_else (Z : List Char) : Stop (kwELSE ++ Z) := by rw [kwELSE_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_eq (Z : List Char) : Stop (kwEQ ++ Z) := by rw [kwEQ_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_in (Z : List Char) : Stop (kwIN ++ Z) := by rw [kwIN_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_colon (Z : List Char) : Stop (kwColon ++ Z) := by rw [kwColon_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_equal (Z : List Char) : Stop (kwEqual ++ Z) := by rw [kwEqual_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_foldThen (Z : List Char) : Stop (kwFoldThen ++ Z) := by rw [kwFoldThen_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_foldNext (Z : List Char) : Stop (kwFoldNext ++ Z) := by rw [kwFoldNext_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_foldOne (Z : List Char) : Stop (kwFoldOne ++ Z) := by rw [kwFoldOne_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)
theorem stop_bar (Z : List Char) : Stop (kwBar ++ Z) := by rw [kwBar_eq]; exact stop_cons _ _ (by decide) (by decide) (by decide)

theorem pTail_text (s : Sep) (t0 : TX) (n : Nat) (Z rest : List Char) (xs' : TXs)
    (hchain : pChain n s.text Z = some (xs', rest)) (hbin : s.binary = true → xs'.length = 1) :
    pTail (n + 1) t0 (s.text ++ Z) = some (.op s (.cons t0 xs'), rest) := by
  obtain ⟨tt, hst⟩ := Sep.text_head s
  have hne : ∀ r', s.text ++ Z ≠ ')' :: r' := by
    intro r' h; rw [hst] at h; simp at h
  have hsep := sepOf_text s Z
  unfold pTail
  split
  · rename_i r' h; exact absurd h (hne r')
  · simp only [hsep, hchain, Option.bind_some]
    cases hb : s.binary
    · simp
    · have := hbin hb
      simp [this]

theorem TX.size_ge (t : TX) : 8 ≤ t.size := by
  cases t <;> simp [TX.size] <;> omega

theorem stop_or (Z : List Char) : Stop (kwOr ++ Z) := by
  unfold kwOr; exact stop_cons _ _ (by decide) (by decide) (by decide)

theorem TXFields.size_ge (fs : TXFields) (h : fs.nonNil = true) : 8 ≤ fs.size := by
  cases fs with
  | nil => simp [TXFields.nonNil] at h
  | cons f v t => simp [TXFields.size]; omega

/-- An identifier, then something that is no identifier character, is read as a name. -/
theorem parseName_idents (l : List Char) (hl : l.all isIdentChar = true) (c : Char) (cs : List Char) (hc : l = c :: cs)
    (hlet : isLetter c = true) (Z : List Char) (hZ : Tok Z) : ∃ x, parseName (l ++ Z) = some (x, Z) := by
  have hspan := span_ident l Z hl hZ
  subst hc
  simp only [List.cons_append] at hspan
  exact ⟨classify (c :: cs), by simp [parseName, hspan, hlet]⟩

theorem field_name (f : String) (hf : isIdent f = true) (Z : List Char) (hZ : Tok Z) :
    ∃ c cs, f.toList = c :: cs ∧ isLetter c = true ∧ String.ofList (c :: cs) = f ∧ spanBy isIdentChar (f.toList ++ Z) = (c :: cs, Z) := by
  obtain ⟨hne, hall⟩ := isIdent_spec f hf
  obtain ⟨c, cs, hc, hl⟩ := isIdent_head f hf
  refine ⟨c, cs, hc, hl, ?_, ?_⟩
  · have := String.ofList_toList (s := f)
    rw [hc] at this; exact this
  · have := span_ident f.toList Z hall hZ
    rw [hc] at this ⊢; exact this

theorem rt_keys : ∀ (fs : TXFields) (fuel : Nat) (Z : List Char), fs.nonNil = true → fs.size ≤ fuel → dropLit kwComma Z = none →
    pKeys fuel (fs.renderKeys ++ Z) = some (fs.keys, Z)
  | .nil, _, _, hn, _, _ => by simp [TXFields.nonNil] at hn
  | .cons f v .nil, fuel, Z, _, hs, hno => by
    simp only [TXFields.size] at hs
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by have := TX.size_ge v; omega⟩
    have hstr := parseStr_escape f.toList Z
    simp only [TXFields.renderKeys, renderString, List.cons_append, List.append_assoc]
    simp [pKeys, hstr, hno, TXFields.keys]
  | .cons f v (.cons g w t'), fuel, Z, _, hs, hno => by
    simp only [TXFields.size] at hs
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by have := TX.size_ge v; omega⟩
    have hstr := parseStr_escape f.toList (kwComma ++ ((TXFields.cons g w t').renderKeys ++ Z))
    have ih := rt_keys (.cons g w t') k Z (by simp [TXFields.nonNil]) (by simp only [TXFields.size]; have := TX.size_ge v; omega) hno
    have hd := dropLit_self kwComma ((TXFields.cons g w t').renderKeys ++ Z)
    simp only [TXFields.renderKeys, renderString, List.cons_append, List.append_assoc]
    simp [pKeys, hstr, hd, ih, TXFields.keys]

theorem list_head_gt (xs : TXs) (hw : xs.wf = true) (hl : xs.length ≥ 1) (cs : List Char) :
    ∃ c tl, xs.render kwComma ++ cs = c :: tl ∧ c ≠ '>' := by
  cases xs with
  | nil => simp [TXs.length] at hl
  | cons h t =>
    simp only [TXs.wf, Bool.and_eq_true] at hw
    cases t with
    | nil => simpa [TXs.render] using render_head_gt h hw.1 cs
    | cons h2 t2 =>
      obtain ⟨c, tl, e, hne⟩ := render_head_gt h hw.1 (kwComma ++ ((TXs.cons h2 t2).render kwComma ++ cs))
      exact ⟨c, tl, by simpa [TXs.render, List.append_assoc] using e, hne⟩

theorem rt_of_atom (t : TX) (hA : ∀ fuel rest, t.wf = true → Tok rest → t.size ≤ fuel + 4 → pAtom fuel (t.render ++ rest) = some (t, rest)) :
    RT t := by
  refine ⟨fun fuel rest hw hst hs => ?_, fun fuel rest hw _ hr hs => hA fuel rest hw hr hs⟩
  have := TX.size_ge t
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  exact pTX_of_atom k _ _ t (hA k rest hw hst.tok (by omega)) hst

theorem parseName_render (x : VName) (hx : wfName x = true) (rest : List Char) (hr : Tok rest) :
    parseName (renderName x ++ rest) = some (x, rest) := by
  obtain ⟨c, tl, hct, hlet⟩ := renderName_head' x hx rest
  have hspan := span_ident (renderName x) rest (renderName_all x hx) hr
  rw [hct] at hspan ⊢
  have hcl := classify_render x hx
  have hne : renderName x ≠ [] := by
    cases x with
    | root s =>
      simp only [wfName, wfRoot, Bool.and_eq_true] at hx
      obtain ⟨c, cs, hc, _⟩ := isIdent_head s hx.1.1
      simp [renderName, hc]
    | elem n => simp [renderName]
    | idx n => simp [renderName]
    | loc n => simp [renderName]
  have hc2 : ∀ a b, renderName x = a :: b → isLetter a = true := by
    intro a b h
    rw [h] at hct
    simp only [List.cons_append, List.cons.injEq] at hct
    rw [hct.1]; exact hlet
  simp only [parseName, hspan]
  generalize renderName x = n at hne hcl hc2 ⊢
  cases n with
  | nil => exact absurd rfl hne
  | cons a b => simp [hcl, hc2 a b rfl]

theorem kwNoArgs_eq : kwNoArgs = ['(', '_', ',', ' ', '_', ')', ' '] := by unfold kwNoArgs; rfl
theorem kwFoldDef_eq : kwFoldDef = [')', ' ', '=', '=', ' ', 'I', 'F', ' ', '('] := by unfold kwFoldDef; rfl
theorem tok_noArgs (Z : List Char) : Tok (kwNoArgs ++ Z) := by rw [kwNoArgs_eq]; intro c hc; simp at hc; subst hc; decide
theorem tok_foldDef (Z : List Char) : Tok (kwFoldDef ++ Z) := by rw [kwFoldDef_eq]; intro c hc; simp at hc; subst hc; decide
theorem tok_comma (Z : List Char) : Tok (kwComma ++ Z) := (stop_comma Z).tok
theorem word_local : "local".toList = ['l', 'o', 'c', 'a', 'l'] := rfl

/-- The text of a recursive fold, read once the three parts it holds are: each is read wherever what follows it stops. -/
theorem pFold_text (f a i m : Nat) (o x b : TX) (rest : List Char)
    (ho : ∀ Z, Stop Z → pTX m (o.render ++ Z) = some (o, Z))
    (hx : ∀ Z, Stop Z → pTX m (x.render ++ Z) = some (x, Z))
    (hb : ∀ Z, Stop Z → pTX m (b.render ++ Z) = some (b, Z)) :
    pFold (m + 1) (kwRecursive ++ (renderName (.loc f) ++ (kwNoArgs ++ (renderName (.loc f) ++ ('(' :: (renderName (.loc a) ++ (kwComma ++ (renderName (.idx i) ++ (kwFoldDef ++ (renderName (.idx i) ++ (kwFoldLen ++ (o.render ++ (kwFoldThen ++ (renderName (.loc a) ++ (kwFoldElse ++ (renderName (.loc f) ++ ('(' :: (b.render ++ (kwFoldNext ++ (renderName (.idx i) ++ (kwFoldStep ++ (renderName (.loc f) ++ ('(' :: (x.render ++ (kwFoldOne ++ rest))))))))))))))))))))))))) = some (.fold f a i o x b, rest) := by
  have pf : ∀ r, Tok r → parseName (renderName (.loc f) ++ r) = some (.loc f, r) := fun r hr => parseName_render _ rfl r hr
  have pa : ∀ r, Tok r → parseName (renderName (.loc a) ++ r) = some (.loc a, r) := fun r hr => parseName_render _ rfl r hr
  have pi : ∀ r, Tok r → parseName (renderName (.idx i) ++ r) = some (.idx i, r) := fun r hr => parseName_render _ rfl r hr
  have sf : ∀ r, dropLit (renderName (.loc f)) (renderName (.loc f) ++ r) = some r := fun r => dropLit_self _ r
  have sa : ∀ r, dropLit (renderName (.loc a)) (renderName (.loc a) ++ r) = some r := fun r => dropLit_self _ r
  have si : ∀ r, dropLit (renderName (.idx i)) (renderName (.idx i) ++ r) = some r := fun r => dropLit_self _ r
  have sp : ∀ r, dropLit ['('] ('(' :: r) = some r := fun r => dropLit_self ['('] r
  have hoo : ∀ r, Stop (kwFoldThen ++ r) → pTX m (o.render ++ (kwFoldThen ++ r)) = some (o, kwFoldThen ++ r) := fun r h => ho _ h
  have hbb : ∀ r, Stop (kwFoldNext ++ r) → pTX m (b.render ++ (kwFoldNext ++ r)) = some (b, kwFoldNext ++ r) := fun r h => hb _ h
  have hxx : ∀ r, Stop (kwFoldOne ++ r) → pTX m (x.render ++ (kwFoldOne ++ r)) = some (x, kwFoldOne ++ r) := fun r h => hx _ h
  simp [pFold, dropLit_self, pf, pa, pi, sf, sa, si, sp, hoo, hbb, hxx, tok_noArgs, tok_comma, tok_foldDef, stop_foldThen, stop_foldNext, stop_foldOne]

/-- `RECURSIVE` is read as a name, which is then followed by a space and another name, not by ` == `: `LET x == v IN b` is not what `(LET RECURSIVE …` is. -/
theorem parseName_recursive (f : Nat) (T : List Char) :
    parseName (kwRecursive ++ (renderName (.loc f) ++ T)) = some (.root "RECURSIVE", ' ' :: (renderName (.loc f) ++ T)) := by
  have h := span_ident ['R', 'E', 'C', 'U', 'R', 'S', 'I', 'V', 'E'] (' ' :: (renderName (.loc f) ++ T)) (by decide)
    (by intro c hc; simp at hc; subst hc; decide)
  rw [kwRecursive_eq]
  simp only [List.cons_append, List.nil_append] at h ⊢
  simp only [parseName, h]
  have hc : classify ['R', 'E', 'C', 'U', 'R', 'S', 'I', 'V', 'E'] = .root "RECURSIVE" := by decide
  have hl : isLetter 'R' = true := by decide
  simp [hc, hl]

theorem noEq_local (f : Nat) (T : List Char) : dropLit kwEQ (' ' :: (renderName (.loc f) ++ T)) = none := by
  simp [kwEQ_eq, dropLit, List.isPrefixOf, renderName, word_local]

mutual
  theorem rt_tx : ∀ (t : TX), RT t
    | .bool b => rt_of_atom _ (fun fuel rest _ hr hs => A_bool b fuel rest hs hr)
    | .int n => rt_of_atom _ (fun fuel rest _ hr hs => A_int n fuel rest hs hr)
    | .str s => rt_of_atom _ (fun fuel rest _ hr hs => A_str s fuel rest hs)
    | .null => rt_of_atom _ (fun fuel rest _ hr hs => A_null fuel rest hs hr)
    | .call => rt_of_atom _ (fun fuel rest _ hr hs => A_call fuel rest hs hr)
    | .var x => rt_of_atom _ (fun fuel rest hw hr hs => A_var x (by simpa [TX.wf] using hw) fuel rest hs hr)
    | .proj b ps => by
      refine ⟨fun fuel rest hw hst hs => ?_, fun fuel rest hw hat hr hs => by simp [TX.isAtom] at hat⟩
      have hbs := TX.size_ge b
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨⟨hat, hb⟩, hnn⟩, hps⟩ := hw
      have hsz : 8 + b.size + ps.size ≤ fuel := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      have hA := (rt_tx b).2 k (ps.render ++ rest) hb hat (posts_tok ps rest hst) (by omega)
      have hP := rt_posts ps k rest hps hst (by omega)
      simp only [TX.render, List.append_assoc]
      simp only [pTX, hA, hP, Option.bind_some]
      cases ps <;> simp_all [TXPosts.nonNil]
    | .len t => by
      have ih := rt_tx t
      have hts := TX.size_ge t
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf] at hw
      have hs' : 8 + t.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      have hspan := span_ident ['L', 'e', 'n'] ('(' :: (t.render ++ ')' :: rest)) (by decide)
        (by intro c hc; simp at hc; subst hc; decide)
      have hih := ih.1 k (')' :: rest) hw (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, word_LenP, List.cons_append, List.nil_append, List.append_assoc] at hspan ⊢
      simp [pAtom, hspan, hih, isLetter, isDigit, word_TRUE, word_FALSE, word_Null, word_IF, word_LET, word_Len]
    | .paren t => by
      have ih := rt_tx t
      have hts := TX.size_ge t
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf] at hw
      have hs' : 8 + t.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hih := ih.1 (i + 1) (')' :: rest) hw (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, List.cons_append, List.nil_append, List.append_assoc]
      simp [pAtom, pParen, pTail, hih]
    | .not t => by
      have ih := rt_tx t
      have hts := TX.size_ge t
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf] at hw
      have hs' : 8 + t.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      have hih := ih.1 k (')' :: rest) hw (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, word_Not, List.cons_append, List.nil_append, List.append_assoc]
      simp [pAtom, hih]
    | .ite c y n => by
      have ihc := rt_tx c
      have ihy := rt_tx y
      have ihn := rt_tx n
      have hc0 := TX.size_ge c
      have hy0 := TX.size_ge y
      have hn0 := TX.size_ge n
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨hc, hy⟩, hn⟩ := hw
      have hs' : 8 + c.size + y.size + n.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hgen : pTX j (kwIF ++ (c.render ++ (kwTHEN ++ (y.render ++ (kwELSE ++ (n.render ++ ')' :: rest)))))) = none := by
        have := pTX_word j ['I', 'F'] (' ' :: (c.render ++ (kwTHEN ++ (y.render ++ (kwELSE ++ (n.render ++ ')' :: rest))))))
          (Or.inl rfl) (by intro c hc; simp at hc; subst hc; decide)
        rw [kwIF_eq]; simpa using this
      have h1 := dropLit_self kwIF (c.render ++ (kwTHEN ++ (y.render ++ (kwELSE ++ (n.render ++ ')' :: rest)))))
      have h2 := ihc.1 j (kwTHEN ++ (y.render ++ (kwELSE ++ (n.render ++ ')' :: rest)))) hc (stop_then _) (by omega)
      have h3 := dropLit_self kwTHEN (y.render ++ (kwELSE ++ (n.render ++ ')' :: rest)))
      have h4 := ihy.1 j (kwELSE ++ (n.render ++ ')' :: rest)) hy (stop_else _) (by omega)
      have h5 := dropLit_self kwELSE (n.render ++ ')' :: rest)
      have h6 := ihn.1 j (')' :: rest) hn (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, List.cons_append, List.append_assoc, List.nil_append]
      simp [pAtom, pParen, hgen, h1, h2, h3, h4, h5, h6]
    | .letIn x v b => by
      have ihv := rt_tx v
      have ihb := rt_tx b
      have hv0 := TX.size_ge v
      have hb0 := TX.size_ge b
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨hx, hv⟩, hb⟩ := hw
      have hs' : 8 + v.size + b.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hgen : pTX j (kwLET ++ (renderName x ++ (kwEQ ++ (v.render ++ (kwIN ++ (b.render ++ ')' :: rest)))))) = none := by
        have := pTX_word j ['L', 'E', 'T'] (' ' :: (renderName x ++ (kwEQ ++ (v.render ++ (kwIN ++ (b.render ++ ')' :: rest))))))
          (Or.inr (Or.inl rfl)) (by intro c hc; simp at hc; subst hc; decide)
        rw [kwLET_eq]; simpa using this
      have hif : dropLit kwIF (kwLET ++ (renderName x ++ (kwEQ ++ (v.render ++ (kwIN ++ (b.render ++ ')' :: rest)))))) = none := by
        rw [kwIF_eq, kwLET_eq]; simp [dropLit]
      have h1 := dropLit_self kwLET (renderName x ++ (kwEQ ++ (v.render ++ (kwIN ++ (b.render ++ ')' :: rest)))))
      have hname := parseName_render x hx (kwEQ ++ (v.render ++ (kwIN ++ (b.render ++ ')' :: rest)))) (stop_eq _).tok
      have h2 := dropLit_self kwEQ (v.render ++ (kwIN ++ (b.render ++ ')' :: rest)))
      have h3 := ihv.1 j (kwIN ++ (b.render ++ ')' :: rest)) hv (stop_in _) (by omega)
      have h4 := dropLit_self kwIN (b.render ++ ')' :: rest)
      have h5 := ihb.1 j (')' :: rest) hb (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, List.cons_append, List.append_assoc, List.nil_append]
      simp [pAtom, pParen, hgen, hif, h1, hname, h2, h3, h4, h5]
    | .quant u x o b => by
      have iho := rt_tx o
      have ihb := rt_tx b
      have ho0 := TX.size_ge o
      have hb0 := TX.size_ge b
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨hx, ho⟩, hb⟩ := hw
      have hs' : 8 + o.size + b.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hname := parseName_render x hx (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))) (stop_over _).tok
      have h2 := dropLit_self kwOver (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))
      have h3 := iho.1 m (kwColon ++ (b.render ++ ')' :: rest)) ho (stop_colon _) (by omega)
      have h4 := dropLit_self kwColon (b.render ++ ')' :: rest)
      have h5 := ihb.1 m (')' :: rest) hb (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      cases u
      · have hgen : pTX (m + 1) (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwAny_eq]; simpa using pTX_backslash (m + 1) ('E' :: ' ' :: (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest))))))
        have hif : dropLit kwIF (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwIF_eq, kwAny_eq]; simp [dropLit]
        have hlet : dropLit kwLET (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwLET_eq, kwAny_eq]; simp [dropLit]
        have hall : dropLit kwAll (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwAll_eq, kwAny_eq]; simp [dropLit]
        have h1 := dropLit_self kwAny (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))
        simp only [TX.render, quantText, List.cons_append, List.append_assoc, List.nil_append, Bool.false_eq_true, ite_false]
        simp [pAtom, pParen, pQuant, hgen, hif, hlet, hall, h1, hname, h2, h3, h4, h5]
      · have hgen : pTX (m + 1) (kwAll ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwAll_eq]; simpa using pTX_backslash (m + 1) ('A' :: ' ' :: (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest))))))
        have hif : dropLit kwIF (kwAll ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwIF_eq, kwAll_eq]; simp [dropLit]
        have hlet : dropLit kwLET (kwAll ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))) = none := by
          rw [kwLET_eq, kwAll_eq]; simp [dropLit]
        have h1 := dropLit_self kwAll (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (b.render ++ ')' :: rest)))))
        simp only [TX.render, quantText, List.cons_append, List.append_assoc, List.nil_append, ite_true]
        simp [pAtom, pParen, pQuant, hgen, hif, hlet, h1, hname, h2, h3, h4, h5]
    | .rank t => by
      have ih := rt_tx t
      have hts := TX.size_ge t
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf] at hw
      have hs' : 8 + t.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hgen : pTX (m + 1) (kwChoose ++ (t.render ++ ')' :: rest)) = none := by
        have := pTX_word (m + 1) ['C', 'H', 'O', 'O', 'S', 'E'] (' ' :: 'i' :: ' ' :: '\\' :: 'i' :: 'n' :: ' ' :: '1' :: '.' :: '.' :: 'L' :: 'e' :: 'n' :: '(' :: 'R' :: 'a' :: 'n' :: 'k' :: ')' :: ':' :: ' ' :: 'R' :: 'a' :: 'n' :: 'k' :: '[' :: 'i' :: ']' :: ' ' :: '=' :: ' ' :: (t.render ++ ')' :: rest))
          (Or.inr (Or.inr rfl)) (by intro c hc; simp at hc; subst hc; decide)
        rw [kwChoose_eq]; simpa using this
      have hif : dropLit kwIF (kwChoose ++ (t.render ++ ')' :: rest)) = none := by
        rw [kwIF_eq, kwChoose_eq]; simp [dropLit]
      have hlet : dropLit kwLET (kwChoose ++ (t.render ++ ')' :: rest)) = none := by
        rw [kwLET_eq, kwChoose_eq]; simp [dropLit]
      have hall : dropLit kwAll (kwChoose ++ (t.render ++ ')' :: rest)) = none := by
        rw [kwAll_eq, kwChoose_eq]; simp [dropLit]
      have hany : dropLit kwAny (kwChoose ++ (t.render ++ ')' :: rest)) = none := by
        rw [kwAny_eq, kwChoose_eq]; simp [dropLit]
      have h1 := dropLit_self kwChoose (t.render ++ ')' :: rest)
      have h2 := ih.1 (m + 1) (')' :: rest) hw (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, List.cons_append, List.append_assoc, List.nil_append]
      simp [pAtom, pParen, hgen, hif, hlet, hall, hany, h1, h2]
    | .incl x o l r => by
      have iho := rt_tx o
      have ihl := rt_tx l
      have ihr := rt_tx r
      have ho0 := TX.size_ge o
      have hl0 := TX.size_ge l
      have hr0 := TX.size_ge r
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨⟨hx, ho⟩, hl⟩, hr'⟩ := hw
      have hs' : 8 + o.size + l.size + r.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hname := parseName_render x hx (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))) (stop_over _).tok
      have h2 := dropLit_self kwOver (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))
      have h3 := iho.1 m (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))) ho (stop_colon _) (by omega)
      have h4 := dropLit_self kwColon (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))
      have h5 := ihl.1 m (kwEqual ++ (r.render ++ ')' :: rest)) hl (stop_equal _) (by omega)
      have h6 := dropLit_self kwEqual (r.render ++ ')' :: rest)
      have h7 := ihr.1 m (')' :: rest) hr' (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      have hgen : pTX (m + 1) (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))))) = none := by
        rw [kwAny_eq]; simpa using pTX_backslash (m + 1) ('E' :: ' ' :: (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest))))))))
      have hif : dropLit kwIF (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))))) = none := by
        rw [kwIF_eq, kwAny_eq]; simp [dropLit]
      have hlet : dropLit kwLET (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))))) = none := by
        rw [kwLET_eq, kwAny_eq]; simp [dropLit]
      have hall : dropLit kwAll (kwAny ++ (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))))) = none := by
        rw [kwAll_eq, kwAny_eq]; simp [dropLit]
      have h1 := dropLit_self kwAny (renderName x ++ (kwOver ++ (o.render ++ (kwColon ++ (l.render ++ (kwEqual ++ (r.render ++ ')' :: rest)))))))
      simp only [TX.render, quantText, List.cons_append, List.append_assoc, List.nil_append, Bool.false_eq_true, ite_false]
      have h6b : dropLit kwEqual (' ' :: '=' :: ' ' :: (r.render ++ ')' :: rest)) = some (r.render ++ ')' :: rest) := by
        rw [kwEqual_eq]; simp [dropLit]
      simp only [kwEqual_eq, List.cons_append, List.nil_append] at hname h2 h3 h4 h5 hgen hif hlet hall h1 ⊢
      simp [pAtom, pParen, pQuant, hgen, hif, hlet, hall, h1, hname, h2, h3, h4, h5, h6b, h7]
    | .comp x o b => by
      have iho := rt_tx o
      have ihb := rt_tx b
      have ho := TX.size_ge o
      have hb := TX.size_ge b
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨hx, hwo⟩, hwb⟩ := hw
      have hs' : 8 + o.size + b.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      have hname := parseName_render x hx (kwOver ++ (o.render ++ (kwBar ++ (b.render ++ ']' :: rest)))) (stop_over _).tok
      have h1 := dropLit_self kwOver (o.render ++ (kwBar ++ (b.render ++ ']' :: rest)))
      have h2 := iho.1 k (kwBar ++ (b.render ++ ']' :: rest)) hwo (stop_bar _) (by omega)
      have h3 := dropLit_self kwBar (b.render ++ ']' :: rest)
      have h4 := ihb.1 k (']' :: rest) hwb (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TX.render, List.cons_append, List.append_assoc, List.nil_append]
      simp [pAtom, hname, h1, h2, h3, h4]
    | .fold f a i o x b => by
      have iho := rt_tx o
      have ihx := rt_tx x
      have ihb := rt_tx b
      have ho0 := TX.size_ge o
      have hx0 := TX.size_ge x
      have hb0 := TX.size_ge b
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨hwo, hwx⟩, hwb⟩ := hw
      have hs' : 8 + o.size + x.size + b.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hgen : pTX (m + 1) (kwLET ++ (kwRecursive ++ (renderName (.loc f) ++ (kwNoArgs ++ (renderName (.loc f) ++ ('(' :: (renderName (.loc a) ++ (kwComma ++ (renderName (.idx i) ++ (kwFoldDef ++ (renderName (.idx i) ++ (kwFoldLen ++ (o.render ++ (kwFoldThen ++ (renderName (.loc a) ++ (kwFoldElse ++ (renderName (.loc f) ++ ('(' :: (b.render ++ (kwFoldNext ++ (renderName (.idx i) ++ (kwFoldStep ++ (renderName (.loc f) ++ ('(' :: (x.render ++ (kwFoldOne ++ rest)))))))))))))))))))))))))) = none := by
        have := pTX_word (m + 1) ['L', 'E', 'T'] (' ' :: (kwRecursive ++ (renderName (.loc f) ++ (kwNoArgs ++ (renderName (.loc f) ++ ('(' :: (renderName (.loc a) ++ (kwComma ++ (renderName (.idx i) ++ (kwFoldDef ++ (renderName (.idx i) ++ (kwFoldLen ++ (o.render ++ (kwFoldThen ++ (renderName (.loc a) ++ (kwFoldElse ++ (renderName (.loc f) ++ ('(' :: (b.render ++ (kwFoldNext ++ (renderName (.idx i) ++ (kwFoldStep ++ (renderName (.loc f) ++ ('(' :: (x.render ++ (kwFoldOne ++ rest))))))))))))))))))))))))))
          (Or.inr (Or.inl rfl)) (by intro c hc; simp at hc; subst hc; decide)
        rw [kwLET_eq]; simpa using this
      have hif : dropLit kwIF (kwLET ++ (kwRecursive ++ (renderName (.loc f) ++ (kwNoArgs ++ (renderName (.loc f) ++ ('(' :: (renderName (.loc a) ++ (kwComma ++ (renderName (.idx i) ++ (kwFoldDef ++ (renderName (.idx i) ++ (kwFoldLen ++ (o.render ++ (kwFoldThen ++ (renderName (.loc a) ++ (kwFoldElse ++ (renderName (.loc f) ++ ('(' :: (b.render ++ (kwFoldNext ++ (renderName (.idx i) ++ (kwFoldStep ++ (renderName (.loc f) ++ ('(' :: (x.render ++ (kwFoldOne ++ rest)))))))))))))))))))))))))) = none := by
        rw [kwIF_eq, kwLET_eq]; simp [dropLit]
      have h1 := dropLit_self kwLET (kwRecursive ++ (renderName (.loc f) ++ (kwNoArgs ++ (renderName (.loc f) ++ ('(' :: (renderName (.loc a) ++ (kwComma ++ (renderName (.idx i) ++ (kwFoldDef ++ (renderName (.idx i) ++ (kwFoldLen ++ (o.render ++ (kwFoldThen ++ (renderName (.loc a) ++ (kwFoldElse ++ (renderName (.loc f) ++ ('(' :: (b.render ++ (kwFoldNext ++ (renderName (.idx i) ++ (kwFoldStep ++ (renderName (.loc f) ++ ('(' :: (x.render ++ (kwFoldOne ++ rest)))))))))))))))))))))))))
      have h3 := pFold_text f a i m o x b rest (fun Z hZ => iho.1 m Z hwo hZ (by omega)) (fun Z hZ => ihx.1 m Z hwx hZ (by omega))
        (fun Z hZ => ihb.1 m Z hwb hZ (by omega))
      simp only [TX.render, List.cons_append, List.append_assoc, List.nil_append]
      simp [pAtom, pParen, hgen, hif, h1, parseName_recursive, noEq_local, h3]
    | .op s xs => by
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨hxw, hari⟩ := hw
      cases xs with
      | nil => cases hb : s.binary <;> simp [hb, TXs.length] at hari
      | cons t0 xs' =>
        cases xs' with
        | nil => cases hb : s.binary <;> simp [hb, TXs.length] at hari
        | cons h2 t2 =>
          simp only [TXs.wf, Bool.and_eq_true] at hxw
          obtain ⟨ht0, hxw2⟩ := hxw
          have hbin : s.binary = true → (TXs.cons h2 t2).length = 1 := by
            intro hb; simp [hb, TXs.length] at hari; simp [TXs.length]; omega
          have hlen : (TXs.cons h2 t2).length ≥ 1 := by simp [TXs.length]
          have hs' : 8 + (8 + t0.size + (8 + h2.size + t2.size)) ≤ fuel + 4 := by simpa [TX.size, TXs.size] using hs
          have h0 := TX.size_ge t0
          obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          obtain ⟨tt, hst⟩ := Sep.text_head s
          have hxw' : (TXs.cons h2 t2).wf = true := by simp only [TXs.wf, Bool.and_eq_true]; exact hxw2
          have hch := rt_chain (.cons h2 t2) s n' rest hxw' hlen (by simp only [TXs.size]; omega)
          have hT := pTail_text s t0 n' ((TXs.cons h2 t2).render s.text ++ ')' :: rest) rest (.cons h2 t2) hch hbin
          have hih := (rt_tx t0).1 (n' + 1) (s.text ++ ((TXs.cons h2 t2).render s.text ++ ')' :: rest)) ht0
            (by rw [hst]; exact stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
          simp only [TX.render, TXs.render, List.cons_append, List.append_assoc, List.nil_append]
          simp [pAtom, pParen, hih, hT]

    | .record fs => by
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨hnn, hwf⟩ := hw
      have hs' : 8 + fs.size ≤ fuel + 4 := by simpa [TX.size] using hs
      have hge := TXFields.size_ge fs hnn
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hF := rt_fields fs j rest hwf hnn (by omega)
      cases fs with
      | nil => simp [TXFields.nonNil] at hnn
      | cons f v t =>
        have hfid : isIdent f = true := by
          simp only [TXFields.wfRec, Bool.and_eq_true] at hwf; exact hwf.1.1
        obtain ⟨X, hX⟩ : ∃ X, (TXFields.cons f v t).renderRec = f.toList ++ (kwArrow ++ X) := by
          cases t <;> simp [TXFields.renderRec, List.append_assoc]
        obtain ⟨hne, hall⟩ := isIdent_spec f hfid
        obtain ⟨c, cs, hc, hl, _, _⟩ := field_name f hfid [] (fun c hc => by simp at hc)
        obtain ⟨x, hpn⟩ := parseName_idents f.toList hall c cs hc hl (kwArrow ++ (X ++ ']' :: rest)) (stop_arrow _).tok
        have hov : dropLit kwOver (kwArrow ++ (X ++ ']' :: rest)) = none := by
          rw [kwOver_eq, kwArrow_eq]; simp [dropLit, List.isPrefixOf]
        rw [hX] at hF
        simp only [List.append_assoc] at hF
        simp only [TX.render, List.cons_append, List.append_assoc]
        rw [hX]
        simp only [List.append_assoc]
        simp [pAtom, pBracket, hpn, hov, hF]
    | .recCase n fs => by
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf, Bool.and_eq_true] at hw
      obtain ⟨hnn, hwf⟩ := hw
      have hs' : 8 + fs.size ≤ fuel + 4 := by simpa [TX.size] using hs
      have hge := TXFields.size_ge fs hnn
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hkeys := rt_keys fs (i + 1) (kwCase ++ (fs.renderBranches n ++ ']' :: rest)) hnn (by omega) (noComma_case _)
      have hbr := rt_branches n fs (i + 1) rest hwf hnn (by omega)
      have hall : (kwField ++ digitsOf n).all isIdentChar = true := by
        rw [kwField_eq]; exact digitName_all ['f', 'i', 'e', 'l', 'd'] n (by decide)
      have hhead : kwField ++ digitsOf n = 'f' :: ('i' :: 'e' :: 'l' :: 'd' :: digitsOf n) := by rw [kwField_eq]; rfl
      have hspanI := span_ident (kwField ++ digitsOf n) (kwInSet ++ (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))) hall (stop_inset _).tok
      obtain ⟨x, hpn⟩ := parseName_idents (kwField ++ digitsOf n) hall 'f' _ hhead (by decide)
        (kwInSet ++ (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))) (stop_inset _).tok
      have hov : dropLit kwOver (kwInSet ++ (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))) = none := by
        rw [kwOver_eq, kwInSet_eq]; simp [dropLit, List.isPrefixOf]
      have har : dropLit kwArrow (kwInSet ++ (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))) = none := by
        rw [kwArrow_eq, kwInSet_eq]; simp [dropLit, List.isPrefixOf]
      have hfield := dropLit_self kwField (digitsOf n ++ (kwInSet ++ (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))))
      have hdig := span_digits n (kwInSet ++ (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))) (stop_inset _).tok
      have hin := dropLit_self kwInSet (fs.renderKeys ++ (kwCase ++ (fs.renderBranches n ++ ']' :: rest)))
      have hcs := dropLit_self kwCase (fs.renderBranches n ++ ']' :: rest)
      have hcan := digitsOf_canonical n
      have hnat := readNat_digitsOf n
      simp only [List.append_assoc] at hspanI hpn
      rw [hhead] at hspanI
      simp only [TX.render, List.cons_append, List.append_assoc]
      simp [pAtom, pBracket, pFields, hpn, hov, hspanI, har, hfield, hdig, hin, hcs, hcan, hnat, hkeys, hbr]

    | .tuple xs => by
      refine rt_of_atom _ (fun fuel rest hw hr hs => ?_)
      simp only [TX.wf] at hw
      have hs' : 8 + xs.size ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      cases xs with
      | nil =>
        simp only [TX.render, TXs.render, List.nil_append, List.cons_append]
        rw [kwEnd_eq]
        simp [pAtom, pTuple, dropLit, List.isPrefixOf, kwEnd_eq]
      | cons h t =>
        have hl : (TXs.cons h t).length ≥ 1 := by simp [TXs.length]
        have hsz : (TXs.cons h t).size ≤ j := by simp only [TXs.size] at hs' ⊢; omega
        have hlist := rt_list (.cons h t) j (kwEnd ++ rest) hw hl hsz (stop_end _) (noComma_end _)
        obtain ⟨c, tl, e, hne⟩ := list_head_gt (.cons h t) hw hl (kwEnd ++ rest)
        have hno : dropLit kwEnd ((TXs.cons h t).render kwComma ++ (kwEnd ++ rest)) = none := by
          have h' : '>' ≠ c := fun e => hne e.symm
          rw [e, kwEnd_eq]; simp [dropLit, List.isPrefixOf, h']
        have hend := dropLit_self kwEnd rest
        simp only [TX.render, List.cons_append, List.append_assoc]
        simp [pAtom, pTuple, hno, hlist, hend]
    | .emptyObj => rt_of_atom _ (fun fuel rest _ hr hs => by
      have hs' : 8 ≤ fuel + 4 := by simpa [TX.size] using hs
      obtain ⟨k, rfl⟩ := pAtom_succ fuel (by omega)
      simp only [TX.render]
      rw [kwEmpty_eq]
      simp [pAtom, dropLit, kwEmpty_eq, List.isPrefixOf])

  theorem rt_list : ∀ (xs : TXs) (fuel : Nat) (rest : List Char), xs.wf = true → xs.length ≥ 1 → xs.size ≤ fuel → Stop rest →
      dropLit kwComma rest = none → pList fuel (xs.render kwComma ++ rest) = some (xs, rest)
    | .nil, _, _, _, hl, _, _, _ => by simp [TXs.length] at hl
    | .cons h .nil, fuel, rest, hw, hl, hs, hst, hno => by
      have h0 := TX.size_ge h
      simp only [TXs.size] at hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXs.wf, Bool.and_eq_true] at hw
      have hih := (rt_tx h).1 k rest hw.1 hst (by omega)
      simp [TXs.render, pList, hih, hno]
    | .cons h (.cons h2 t2), fuel, rest, hw, hl, hs, hst, hno => by
      have h0 := TX.size_ge h
      have hs' : 8 + h.size + (8 + h2.size + t2.size) ≤ fuel := by simpa [TXs.size] using hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXs.wf, Bool.and_eq_true] at hw
      have hw2 : (TXs.cons h2 t2).wf = true := by simp only [TXs.wf, Bool.and_eq_true]; exact hw.2
      have hih := (rt_tx h).1 k (kwComma ++ ((TXs.cons h2 t2).render kwComma ++ rest)) hw.1 (stop_comma _) (by omega)
      have ih := rt_list (.cons h2 t2) k rest hw2 (by simp [TXs.length]) (by simp only [TXs.size]; omega) hst hno
      have hd := dropLit_self kwComma ((TXs.cons h2 t2).render kwComma ++ rest)
      simp only [TXs.render, List.append_assoc]
      simp [pList, hih, hd, ih]

  theorem rt_fields : ∀ (fs : TXFields) (fuel : Nat) (rest : List Char), fs.wfRec = true → fs.nonNil = true → fs.size ≤ fuel →
      pFields fuel (fs.renderRec ++ ']' :: rest) = some (fs, ']' :: rest)
    | .nil, _, _, _, hn, _ => by simp [TXFields.nonNil] at hn
    | .cons f v .nil, fuel, rest, hw, _, hs => by
      have h0 := TX.size_ge v
      simp only [TXFields.size] at hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXFields.wfRec, Bool.and_eq_true] at hw
      obtain ⟨c, cs, hc, hl, hf, hspan⟩ := field_name f hw.1.1 (kwArrow ++ (v.render ++ ']' :: rest)) (stop_arrow _).tok
      have hv := (rt_tx v).1 k (']' :: rest) hw.1.2 (stop_close _) (by omega)
      have hd := dropLit_self kwArrow (v.render ++ ']' :: rest)
      have hno := noComma_cons ']' rest (by decide)
      simp only [TXFields.renderRec, List.append_assoc]
      rw [hc] at hspan
      rw [String.ofList_cons] at hf
      simp only [List.cons_append] at hspan
      simp [pFields, hc, hspan, hl, hd, hv, hno, hf]
    | .cons f v (.cons g w t'), fuel, rest, hw, _, hs => by
      have h0 := TX.size_ge v
      have hs' : 8 + v.size + (TXFields.cons g w t').size ≤ fuel := by simpa [TXFields.size] using hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXFields.wfRec, Bool.and_eq_true] at hw
      obtain ⟨c, cs, hc, hl, hf, hspan⟩ := field_name f hw.1.1 (kwArrow ++ (v.render ++ (kwComma ++ ((TXFields.cons g w t').renderRec ++ ']' :: rest)))) (stop_arrow _).tok
      have hv := (rt_tx v).1 k (kwComma ++ ((TXFields.cons g w t').renderRec ++ ']' :: rest)) hw.1.2 (stop_comma _) (by omega)
      have hd := dropLit_self kwArrow (v.render ++ (kwComma ++ ((TXFields.cons g w t').renderRec ++ ']' :: rest)))
      have hc2 := dropLit_self kwComma ((TXFields.cons g w t').renderRec ++ ']' :: rest)
      have hw2 : (TXFields.cons g w t').wfRec = true := by simp only [TXFields.wfRec, Bool.and_eq_true]; exact hw.2
      have ih := rt_fields (.cons g w t') k rest hw2 (by simp [TXFields.nonNil]) (by simp only [TXFields.size] at hs' ⊢; omega)
      simp only [TXFields.renderRec, List.append_assoc]
      rw [hc] at hspan
      rw [String.ofList_cons] at hf
      simp only [List.cons_append] at hspan
      simp [pFields, hc, hspan, hl, hd, hv, hc2, ih, hf]

  theorem rt_branches (k : Nat) : ∀ (fs : TXFields) (fuel : Nat) (rest : List Char), fs.wfCase = true → fs.nonNil = true → fs.size ≤ fuel →
      pBranches k fuel fs.keys (fs.renderBranches k ++ ']' :: rest) = some (fs, ']' :: rest)
    | .nil, _, _, _, hn, _ => by simp [TXFields.nonNil] at hn
    | .cons f v .nil, fuel, rest, hw, _, hs => by
      have h0 := TX.size_ge v
      simp only [TXFields.size] at hs
      obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXFields.wfCase, Bool.and_eq_true] at hw
      have hv := (rt_tx v).1 n (']' :: rest) hw.1 (stop_close _) (by omega)
      have hd := dropLit_self (kwField ++ digitsOf k ++ kwEqual ++ renderString f ++ kwTo) (v.render ++ ']' :: rest)
      simp only [TXFields.renderBranches, TXFields.keys, List.append_assoc] at hd ⊢
      simp [pBranches, hd, hv]
    | .cons f v (.cons g w t'), fuel, rest, hw, _, hs => by
      have h0 := TX.size_ge v
      have hs' : 8 + v.size + (TXFields.cons g w t').size ≤ fuel := by simpa [TXFields.size] using hs
      obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXFields.wfCase, Bool.and_eq_true] at hw
      have hv := (rt_tx v).1 n (kwOr ++ ((TXFields.cons g w t').renderBranches k ++ ']' :: rest)) hw.1 (stop_or _) (by omega)
      have hd := dropLit_self (kwField ++ digitsOf k ++ kwEqual ++ renderString f ++ kwTo) (v.render ++ (kwOr ++ ((TXFields.cons g w t').renderBranches k ++ ']' :: rest)))
      have ho := dropLit_self kwOr ((TXFields.cons g w t').renderBranches k ++ ']' :: rest)
      have hw2 : (TXFields.cons g w t').wfCase = true := by simp only [TXFields.wfCase, Bool.and_eq_true]; exact hw.2
      have ih := rt_branches k (.cons g w t') n rest hw2 (by simp [TXFields.nonNil]) (by simp only [TXFields.size] at hs' ⊢; omega)
      simp only [TXFields.renderBranches, TXFields.keys, List.append_assoc] at hd ih ⊢
      simp [pBranches, hd, hv, ho, ih]

  theorem rt_posts : ∀ (ps : TXPosts) (fuel : Nat) (rest : List Char), ps.wf = true → Stop rest → ps.size ≤ fuel →
      pPosts fuel (ps.render ++ rest) = some (ps, rest)
    | .nil, fuel, rest, _, h, _ => pPosts_stop fuel rest h
    | .dot f r, fuel, rest, hw, h, hs => by
      simp only [TXPosts.size] at hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXPosts.wf, Bool.and_eq_true] at hw
      obtain ⟨hne, hall⟩ := isIdent_spec f hw.1
      have hspan := span_ident f.toList (r.render ++ rest) hall (posts_tok r rest h)
      have ih := rt_posts r k rest hw.2 h (by omega)
      obtain ⟨c, cs', hc⟩ : ∃ c cs', f.toList = c :: cs' := by
        revert hne; cases f.toList with
        | nil => simp
        | cons c cs' => intro _; exact ⟨c, cs', rfl⟩
      simp only [TXPosts.render, List.cons_append, List.append_assoc]
      rw [pPosts]
      rw [hc] at hspan ⊢
      simp only [List.cons_append] at hspan ⊢
      have hl : isLetter c = true := by
        have := hw.1
        simp [isIdent, hc] at this
        exact this.1
      simp [hspan, ih, hl]
      have hf : String.ofList f.toList = f := String.ofList_toList
      rw [hc] at hf
      rw [String.ofList_cons] at hf
      exact hf
    | .key f r, fuel, rest, hw, h, hs => by
      simp only [TXPosts.size] at hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXPosts.wf, Bool.and_eq_true] at hw
      have ih := rt_posts r k rest hw.2 h (by omega)
      have hstr := parseStr_escape f.toList (']' :: (r.render ++ rest))
      simp only [TXPosts.render, renderString, List.cons_append, List.append_assoc]
      simp [pPosts, hstr, ih]
    | .at i r, fuel, rest, hw, h, hs => by
      simp only [TXPosts.size] at hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXPosts.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨⟨hi, hq⟩, hr⟩ := hw
      have ih := rt_posts r k rest hr h (by omega)
      have hi' := (rt_tx i).1 k (']' :: (r.render ++ rest)) hi (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      obtain ⟨c, tl, hct, hne⟩ := render_head i hi hq (']' :: (r.render ++ rest))
      simp only [TXPosts.render, List.cons_append, List.append_assoc]
      generalize i.render ++ ']' :: (r.render ++ rest) = cs at hct hi' ⊢
      subst hct
      simp [pPosts, hne, hi', ih]

  theorem rt_chain : ∀ (xs : TXs) (s : Sep) (fuel : Nat) (rest : List Char), xs.wf = true → xs.length ≥ 1 → xs.size ≤ fuel →
      pChain fuel s.text (xs.render s.text ++ ')' :: rest) = some (xs, rest)
    | .nil, _, _, _, _, hl, _ => by simp [TXs.length] at hl
    | .cons h .nil, s, fuel, rest, hw, hl, hs => by
      have hs0 : 8 + h.size + 0 ≤ fuel := by simpa [TXs.size] using hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXs.wf, Bool.and_eq_true] at hw
      have hs' : 8 + h.size + 0 ≤ k + 1 := by simpa [TXs.size] using hs
      have hih := (rt_tx h).1 k (')' :: rest) hw.1 (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp [TXs.render, pChain, hih]
    | .cons h (.cons h2 t2), s, fuel, rest, hw, hl, hs => by
      have hs' : 8 + h.size + (8 + h2.size + t2.size) ≤ fuel := by simpa [TXs.size] using hs
      obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
      simp only [TXs.wf, Bool.and_eq_true] at hw
      obtain ⟨t, hst⟩ := Sep.text_head s
      have hw2 : (TXs.cons h2 t2).wf = true := by simp only [TXs.wf, Bool.and_eq_true]; exact hw.2
      have ih := rt_chain (.cons h2 t2) s k rest hw2 (by simp [TXs.length]) (by simp only [TXs.size]; omega)
      generalize s.text = T at ih hst ⊢
      subst hst
      have hih := (rt_tx h).1 k (' ' :: t ++ ((TXs.cons h2 t2).render (' ' :: t) ++ ')' :: rest)) hw.1
        (stop_cons _ _ (by decide) (by decide) (by decide)) (by omega)
      simp only [TXs.render, List.append_assoc]
      have hd := dropLit_self (' ' :: t) (TXs.render (' ' :: t) (TXs.cons h2 t2) ++ ')' :: rest)
      simp only [List.cons_append] at hih hd
      simp [pChain, hih, hd, ih]
end

/-- **The round trip.** The text of a tree with one reading (`TX.wf`) is read back as that tree, whenever the fuel is the size of the tree. -/
theorem parseWith_render (t : TX) (hw : t.wf = true) (fuel : Nat) (hf : t.size ≤ fuel) :
    TX.parseWith fuel t.render = some t := by
  have h := (rt_tx t).1 fuel [] hw (fun c hc => by simp at hc) hf
  simp only [List.append_nil] at h
  simp [TX.parseWith, h]

end ChiselTla
