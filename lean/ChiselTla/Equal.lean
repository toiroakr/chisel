import ChiselTla.Core

/-!
# Equality of records and arrays is written as equality in TLA+

`deepEqual` in TypeScript (the keys of a record in any order, the elements of an array in order) and `=` in TLA+ (a
record is a function, equal when the domains and the values are; a sequence is equal element by element) agree on the
values a machine holds, written as TLA+ values.
-/
namespace ChiselTla

mutual
  theorem deepEq_enc : ∀ (a b : Val), TVal.deepEq a.enc b.enc = Val.deepEq a b
    | .obj xs, .obj ys => by
      simp only [Val.enc, TVal.deepEq, Val.deepEq, encFields_eq, List.length_map]
      rw [← encFields_eq, ← encFields_eq, fieldsIn_enc xs ys]
    | .arr xs, .arr ys => by
      simp only [Val.enc, TVal.deepEq, Val.deepEq]
      exact listEq_enc xs ys
    | .bool _, .bool _ => rfl
    | .int _, .int _ => rfl
    | .tag _, .tag _ => rfl
    | .null, .null => rfl
    | .bool _, .int _
    | .bool _, .tag _
    | .bool _, .null
    | .bool _, .obj _
    | .bool _, .arr _
    | .int _, .bool _
    | .int _, .tag _
    | .int _, .null
    | .int _, .obj _
    | .int _, .arr _
    | .tag _, .bool _
    | .tag _, .int _
    | .tag _, .null
    | .tag _, .obj _
    | .tag _, .arr _
    | .null, .bool _
    | .null, .int _
    | .null, .tag _
    | .null, .obj _
    | .null, .arr _
    | .obj _, .bool _
    | .obj _, .int _
    | .obj _, .tag _
    | .obj _, .null
    | .obj _, .arr _
    | .arr _, .bool _
    | .arr _, .int _
    | .arr _, .tag _
    | .arr _, .null
    | .arr _, .obj _ => by simp [Val.enc, TVal.deepEq, Val.deepEq]

  theorem fieldsIn_enc : ∀ (xs ys : List (String × Val)),
      tfieldsIn (encFields xs) (encFields ys) = fieldsIn xs ys
    | [], _ => rfl
    | (k, v) :: rest, ys => by
      have h1 : lookup (encFields ys) k = (lookup ys k).map Val.enc := by
        rw [encFields_eq]; exact lookup_map Val.enc ys k
      simp only [encFields, tfieldsIn, fieldsIn, h1]
      cases hl : lookup ys k with
      | none => simp
      | some w => simp [deepEq_enc v w, fieldsIn_enc rest ys]

  theorem listEq_enc : ∀ (xs ys : List Val), tlistEq (encList xs) (encList ys) = listEq xs ys
    | [], [] => rfl
    | x :: xs, y :: ys => by
      simp only [encList, tlistEq, listEq, deepEq_enc x y, listEq_enc xs ys]
    | [], _ :: _ => by simp [encList, tlistEq, listEq]
    | _ :: _, [] => by simp [encList, tlistEq, listEq]
end

/-- A value and what it is written as have one kind. -/
theorem Val.enc_sort (v : Val) : v.enc.sort = v.ty := by
  cases v <;> rfl

/-- `=` of two written values is `deepEqual` of the values, when they are of one kind, and means nothing otherwise. -/
theorem same_enc (a b : Val) :
    TVal.same a.enc b.enc = if a.ty = b.ty then some (Val.deepEq a b) else none := by
  simp [TVal.same, Val.enc_sort, deepEq_enc]

/-- Of two values of one kind, `compares` reads them alike exactly when `deepEqual` does. -/
theorem alike_eq (a b : Val) (h : a.ty = b.ty) : a.alike b = Val.deepEq a b := by
  cases a <;> cases b <;> simp_all [Val.ty, Val.alike, ordering, Val.deepEq] <;> omega

end ChiselTla
