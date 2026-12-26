import Std
namespace AutoSum

def Factors (v : Nat) : Prop := ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ v = a*b
def geo (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + x * geo x k

def seq (s q c : Int) : Nat → Int
  | 0 => s
  | k+1 => q * seq s q c k + c

theorem lower (s q c : Int) (hs : 2 ≤ s) (hq : 0 ≤ q) (hd : s ≤ q*s+c)
    (k : Nat) : 2 ≤ seq s q c k := by
  suffices h : s ≤ seq s q c k from Int.le_trans hs h
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    rw [seq]
    exact Int.le_trans hd (Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left ih hq) _)

theorem asFactors {n : Nat} {a b : Int}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (he : (n : Int) = a*b) : Factors n := by
  refine ⟨a.toNat,b.toNat,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ a), Int.toNat_of_nonneg (by omega : 0 ≤ b)]
  exact he

theorem evaluateBound (x p c q lo : Int) (hx : 2 ≤ x) (hq : 0 ≤ q)
    (hc : lo ≤ c) (eq : p = c + (x-2)*q) : lo ≤ p := by
  have h := Int.mul_nonneg (by omega : 0 ≤ x-2) hq
  omega
#print axioms lower
#print axioms asFactors
#print axioms evaluateBound
end AutoSum
