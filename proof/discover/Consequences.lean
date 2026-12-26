
namespace ProofNodes
-- Distinguish new written routes from new prime values.
theorem leastSquare (t : B) : P (Q t) = P t := by
  let u := P (Q t)
  let p := P t
  have dp : p.val ∣ t.val := (leastSpec t.property).2.1
  have du : u.val ∣ t.val * t.val := (leastSpec (Q t).property).2.1
  have up : u.val ≤ p.val :=
    (leastSpec (Q t).property).2.2 _ p.property
      (Nat.dvd_trans dp (Nat.dvd_mul_right _ _))
  have pu : p.val ≤ u.val := by
    apply Nat.le_of_not_gt
    intro lt
    have x : X u t := by
      intro d hd le dv
      exact Nat.not_lt_of_ge ((leastSpec t.property).2.2 d hd dv) (Nat.lt_of_le_of_lt le lt)
    exact x _ u.property (Nat.le_refl _) ((coprimeAt x u.property (Nat.le_refl _)).dvd_of_dvd_mul_right du)
  exact Subtype.ext (Nat.le_antisymm up pu)

theorem leastAgain (t : B) : P (P t) = P t := primeFix (r16 t)
#print axioms leastSquare
#print axioms leastAgain
end ProofNodes
