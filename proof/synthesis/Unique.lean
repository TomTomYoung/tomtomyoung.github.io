import Std
namespace ProofNodes
-- Orient each unordered pair so that its first constant term is smaller.
theorem uniqueSplit (a b c d e f : Nat) (ha : 2 ≤ a) (ad : a ≤ d) (da : d ≤ 16)
    (be : e ≤ 16) (coeff0 : a*d = 65) (coeff1 : a*e + b*d = 128)
    (coeff2 : a*f + b*e + c*d = 96) :
    a = 5 ∧ b = 6 ∧ c = 2 ∧ d = 13 ∧ e = 10 ∧ f = 2 := by
  have small : a ≤ 8 := by
    apply Nat.le_of_not_gt
    intro h
    have bnd := Nat.mul_le_mul (show 9 ≤ a by omega) (show 9 ≤ d by omega)
    omega
  have z : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  have constants : a = 5 ∧ d = 13 := by
    rcases z with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨rfl,rfl⟩ := constants
  have linear : b = 6 ∧ e = 10 := by omega
  obtain ⟨rfl,rfl⟩ := linear
  omega
#print axioms uniqueSplit
end ProofNodes
