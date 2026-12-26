import Base
namespace ProofNodes
set_option linter.unusedSimpArgs false
theorem germain (a : Nat) (ha : 2 ≤ a) :
    (2*(a*a))*(2*(a*a))+1 = (2*(a*a)-2*a+1)*(2*(a*a)+2*a+1) := by
  have sq : a < a*a := squareGt ⟨a,ha⟩
  rw [show 2*(a*a)-2*a+1 = (2*(a*a)+1)-2*a by omega,
      show 2*(a*a)+2*a+1 = (2*(a*a)+1)+2*a by omega, Nat.sub_mul]
  apply (Nat.eq_sub_of_add_eq (by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [show a*(a*(2*2)) = 4*(a*a) by change a*(a*4) = _; ac_rfl, show a*(a*2) = 2*(a*a) by ac_rfl]
    omega))
#print axioms germain

def Twice (x : B) : Prop := ∃ a : Nat, 2 ≤ a ∧ x.val = 2*(a*a)
def Fourth (x : B) : Prop := ∃ a : Nat, 2 ≤ a ∧ x.val = (2*(a*a))*(2*(a*a))

theorem shift {t : B} (h : W t) : Twice (D t) := by
  obtain ⟨a,ha⟩ := h
  have big : 2 ≤ a := by
    have := t.property
    by_cases z : a = 0
    · simp [z] at ha; omega
    by_cases o : a = 1
    · simp [o] at ha; omega
    omega
  exact ⟨a,big,congrArg (2*·) ha⟩
#print axioms shift

theorem twiceSquare {x : B} (h : Twice x) : W (D x) := by
  obtain ⟨a, _, ha⟩ := h
  refine ⟨2*a, ?_⟩
  change 2*x.val = _
  rw [ha]; ac_rfl
#print axioms twiceSquare

theorem remember {x : B} (h : Twice x) : Fourth (Q x) := by
  obtain ⟨a, b, ha⟩ := h
  exact ⟨a,b,congrArg (fun z => z*z) ha⟩
#print axioms remember

theorem splitFactors {x : B} (h : Fourth x) : C (S x) := by
  obtain ⟨a,big,ha⟩ := h
  have sq : a < a*a := squareGt ⟨a,big⟩
  let d := 2*(a*a)-2*a+1
  let k := 2*(a*a)+2*a+1
  have hd : 2 ≤ d := by unfold d; omega
  have hk : 1 < k := by unfold k; omega
  have eq : (S x).val = d*k := by
    change x.val+1 = _
    rw [ha]; exact germain a big
  refine ⟨d, hd, ?_, ⟨k,eq⟩⟩
  rw [eq]
  simpa using Nat.mul_lt_mul_of_pos_left hk (show 0 < d by omega)
#print axioms splitFactors
end ProofNodes

namespace ProofNodes
def fourfold (t : B) : Nat → B
  | 0 => t
  | k+1 => D (D (fourfold t k))

theorem invariant (t : B) (h : W t) (k : Nat) : W (fourfold t k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact twiceSquare (shift ih)
#print axioms invariant

theorem arbitrarilyLong (t : B) (h : W t) (k : Nat) :
    C (S (Q (D (fourfold t k)))) :=
  splitFactors (remember (shift (invariant t h k)))
#print axioms arbitrarilyLong
theorem fromAny (t : B) (k : Nat) : C (S (Q (D (fourfold (Q t) k)))) :=
  arbitrarilyLong (Q t) (r25 t) k
#print axioms fromAny
end ProofNodes
