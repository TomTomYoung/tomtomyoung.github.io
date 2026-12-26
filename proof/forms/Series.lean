import Kernel
namespace ProofNodes.Series
def Factors (v : Nat) : Prop := ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ v = a*b

def geo (x : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => 1 + x * geo x n

theorem geo_pos (x n : Nat) : 1 ≤ geo x (n+1) := by rw [geo];omega

theorem geo_big (x n : Nat) (h : 2 ≤ x) : 2 ≤ geo x (n+2) := by
  have h' := Nat.mul_le_mul h (geo_pos x n)
  rw [geo]
  omega

theorem telescope (d y n : Nat) (h : d+1=y) :
    d * geo y n + 1 = y^n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,Nat.pow_succ,←ih,←h]
    grind only

theorem even_id (y k : Nat) : geo y (2*k) = (1+y)*geo (y*y) k := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [Nat.mul_succ,geo,geo,ih,geo.eq_2 (y*y)]
    grind only

theorem odd_id (z k : Nat) :
    let x := z+2
    geo (x*x) (2*k+1) = geo x (2*k+1) * (1+x*(z+1)*geo (x*x) k) := by
  let x := z+2
  let d := (z+1)*(x+1)
  have hd : d+1=x*x := by unfold d x;grind only
  have ht : x=z+1+1 := rfl
  have h1 := telescope d (x*x) (2*k+1) hd
  have h2 := telescope (z+1) x (2*k+1) ht.symm
  have h3 := telescope d (x*x) k hd
  have h4 : (x+1) * (1+x*(z+1)*geo (x*x) k) = x^(2*k+1) + 1 := by
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two,←h3]
    unfold d
    grind only
  change geo (x*x) (2*k+1) = geo x (2*k+1) * (1+x*(z+1)*geo (x*x) k)
  apply Nat.mul_left_cancel (show 0<d by unfold d x;exact Nat.mul_pos (by omega) (by omega))
  apply Nat.add_right_cancel (m := 1)
  rw [h1,Nat.mul_pow,←h2]
  unfold d
  grind only

theorem series (x n : Nat) (hx : 2 ≤ x) (hn : 3 ≤ n) : Factors (geo (x*x) n) := by
  have ht : 2 ≤ x*x := by have := Nat.mul_le_mul hx hx; omega
  by_cases even : n%2=0
  · obtain ⟨k,hk⟩ : ∃ k, n=2*(k+2) := ⟨n/2-2,by omega⟩
    rw [hk,even_id]
    exact ⟨_,_,by omega,geo_big _ _ (by have := Nat.mul_le_mul ht ht; omega),rfl⟩
  · obtain ⟨k,hk⟩ : ∃ k, n=2*(k+1)+1 := ⟨n/2-1,by omega⟩
    obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
    have hleft : 2 ≤ geo x n := by
      have h := geo_big x (n-2) hx
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
    have hright := Nat.mul_le_mul (Nat.mul_le_mul hx (show 1 ≤ z+1 by omega)) (geo_pos (x*x) k)
    refine ⟨geo x n,1+x*(z+1)*geo (x*x) (k+1),hleft,by omega,?_⟩
    rw [hz,hk]
    exact odd_id z (k+1)

theorem all_lengths (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x*x) n)) ↔ 3 ≤ n := by
  refine ⟨?_,fun h x hx => series x n hx h⟩
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h 2 (by decide)
  have hab := Nat.mul_le_mul ha hb
  have h1 := Nat.mul_le_mul_left a hb
  have h2 := Nat.mul_le_mul_right b ha
  by_cases hn : 3 ≤ n
  · exact hn
  have hn' : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases hn' with rfl|rfl|rfl <;> simp [geo] at e <;> try omega
  have : a=2 := by omega
  rw [this] at e
  omega

#print axioms even_id
#print axioms odd_id
#print axioms series
#print axioms all_lengths
end ProofNodes.Series
