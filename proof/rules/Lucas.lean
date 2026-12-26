import Kernel
namespace ProofNodes

-- Binary exponentiation with an explicit bound on the number of bits.
def modPow (a n : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | k+1, e => ((modPow a n k (e/2))^2 % n * (if e%2 = 1 then a else 1)) % n

theorem modPow_eq (a n k e : Nat) (lim : e < 2^k) :
    modPow a n k e = a^e % n := by
  induction k generalizing e with
  | zero =>
    simp only [Nat.pow_zero] at lim
    have h : e = 0 := by omega
    simp [h,modPow]
  | succ k ih =>
    rw [Nat.pow_succ] at lim
    have h := ih (e/2) (by omega)
    rw [modPow,h,Nat.pow_two,Nat.mod_mul_mod (a^(e/2)),Nat.mul_mod_mod,Nat.mod_mul_mod]
    have p : a^(e/2)*a^(e/2) = a^(e/2+e/2) := (Nat.pow_add ..).symm
    rw [p]
    split
    · rw [← Nat.pow_succ,show (e/2+e/2).succ = e by omega]
    · rw [Nat.mul_one,show e/2+e/2 = e by omega]

theorem hit (a n e k : Nat) (lim : e < 2^k) (v : modPow a n k e = 1) :
    a^e % n = 1 := (modPow_eq a n k e lim).symm.trans v

theorem miss (a n e k : Nat) (lim : e < 2^k) (v : modPow a n k e ≠ 1) :
    a^e % n ≠ 1 := by rw [← modPow_eq a n k e lim]; exact v

theorem minimumOf (p : Nat → Prop) (k : Nat) (h : p k) :
    ∃ d, p d ∧ ∀ i, p i → d ≤ i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases ex : ∃ i, i < k ∧ p i
    · obtain ⟨i,lt,v⟩ := ex
      exact ih i lt v
    · exact ⟨k,h,fun i v => Nat.le_of_not_gt (fun lt => ex ⟨i,lt,v⟩)⟩

theorem copOfPrime {p u : Nat} (hp : Prime p) (h : ¬ p ∣ u) : Nat.Coprime p u := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p u) with one | same
  · exact one
  · exact False.elim (h (same ▸ Nat.gcd_dvd_right p u))

-- Every nontrivial divisor of z contains a tested prime factor.
def Covered (n a z : Nat) : Prop :=
  ∀ b : Nat, b ∣ z → 1 < b → ∃ q, 0 < q ∧ q ∣ b ∧ a^((n-1)/q) % n ≠ 1

theorem coverOne (n a : Nat) : Covered n a 1 := by
  intro b h gt
  have := Nat.le_of_dvd (by decide) h
  omega

theorem coverPower (n a z q k : Nat) (hp : Prime q)
    (hm : a^((n-1)/q) % n ≠ 1) (prev : Covered n a z) :
    Covered n a (q^k*z) := by
  induction k with
  | zero => simpa using prev
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (q^k),Nat.mul_assoc]
    intro b hb gt
    by_cases hd : q ∣ b
    · exact ⟨q,Nat.lt_of_lt_of_le (by decide) hp.1,hd,hm⟩
    · exact ih b ((copOfPrime hp hd).symm.dvd_of_dvd_mul_left hb) gt

theorem repeatHit {n a d : Nat} (hn : 2 ≤ n) (hd : a^d % n = 1) (k : Nat) :
    a^(d*k) % n = 1 := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih,hd,Nat.one_mul,Nat.mod_eq_of_lt (by omega)]

theorem firstHit {n a : Nat} (hn : 2 ≤ n) (ok : a^(n-1) % n = 1) (all : Covered n a (n-1)) :
    ∀ i, 0 < i → a^i % n = 1 → n-1 ≤ i := by
  obtain ⟨d,⟨pos,hd⟩,least⟩ := minimumOf (fun i => 0 < i ∧ a^i % n = 1) (n-1) ⟨by omega,ok⟩
  have dvd : d ∣ n-1 := by
    have r : a^((n-1)%d) % n = 1 := by
      have h := ok
      conv at h => lhs; arg 1; arg 2; rw [← Nat.mod_add_div (n-1) d]
      rw [Nat.pow_add,Nat.mul_mod,repeatHit hn hd,Nat.mul_one,Nat.mod_mod] at h
      exact h
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction; intro nonzero
    have := least _ ⟨by omega,r⟩
    have := Nat.mod_lt (n-1) pos
    omega
  have ge : n-1 ≤ d := by
    apply Classical.byContradiction; intro bad
    obtain ⟨b,hb⟩ := dvd
    have big : 1 < b := by
      by_cases zero : b = 0
      · rw [zero,Nat.mul_zero] at hb; omega
      by_cases one : b = 1
      · rw [one,Nat.mul_one] at hb; omega
      omega
    obtain ⟨q,hq,div,missed⟩ := all b ⟨d,hb.trans (Nat.mul_comm ..)⟩ big
    obtain ⟨l,hl⟩ := div
    apply missed
    rw [hb,hl,Nat.mul_left_comm,Nat.mul_div_cancel_left _ hq]
    exact repeatHit hn hd l
  exact fun i p h => Nat.le_trans ge (least i ⟨p,h⟩)

-- Peel off f(k) by moving the last available label into its place.
theorem slots (k n : Nat) (f : Nat → Nat)
    (bound : ∀ i, i < k → f i < n)
    (inj : ∀ i, i < k → ∀ j, j < k → f i = f j → i = j) : k ≤ n := by
  induction k generalizing f n with
  | zero => omega
  | succ k ih =>
    have b := bound k (by omega)
    let g := fun i => if f i = n-1 then f k else f i
    have neq : ∀ i, i < k → f i ≠ f k := by
      intro i lt eq
      have := inj i (by omega) k (by omega) eq
      omega
    have gb : ∀ i, i < k → g i < n-1 := by
      intro i lt
      have := bound i (by omega)
      have := neq i lt
      unfold g; split <;> omega
    have gi : ∀ i, i < k → ∀ j, j < k → g i = g j → i = j := by
      intro i li j lj h
      apply inj i (by omega) j (by omega)
      have := neq i li
      have := neq j lj
      unfold g at h
      split at h <;> split at h <;> omega
    have := ih (n-1) g gb gi
    omega

theorem lucas (n a : Nat) (hn : 2 ≤ n) (ok : a^(n-1) % n = 1)
    (all : Covered n a (n-1)) : Prime n := by
  let f := fun i : Nat => a^i % n
  have distinct : ∀ i, i < n-1 → ∀ j, j < i → f i ≠ f j := by
    intro i li j lj eq
    have same : a^(i+(n-1-j)) % n = a^(j+(n-1-j)) % n := by
      unfold f at eq
      rw [Nat.pow_add,Nat.pow_add a j,Nat.mul_mod,Nat.mul_mod (a^j),eq]
    rw [show i+(n-1-j) = i-j+(n-1) by omega,show j+(n-1-j) = n-1 by omega,
        Nat.pow_add,Nat.mul_mod,ok,Nat.mul_one,Nat.mod_mod] at same
    have := firstHit hn ok all (i-j) (by omega) same
    omega
  have avoid : ∀ i, i < n-1 → ∀ d, d ∣ n → f i = d → d = 1 := by
    intro i li d dv eq
    have p : d ∣ a^i := (Nat.dvd_mod_iff dv).mp (show d ∣ f i by rw [eq]; exact Nat.dvd_refl _)
    have h : d ∣ a^(n-1) := by
      rw [show n-1=i+(n-1-i) by omega,Nat.pow_add]
      exact Nat.dvd_mul_right_of_dvd p _
    have h1 := (Nat.dvd_mod_iff dv).mpr h
    rw [ok] at h1
    exact Nat.eq_one_of_dvd_one h1
  have pos : ∀ i, i < n-1 → 0 < f i := by
    intro i li
    by_cases h : f i = 0
    · have z : a^i % n = 0 := h
      have d : n ∣ a^i := Nat.dvd_of_mod_eq_zero z
      have p : n ∣ a^(n-1) := by
        rw [show n-1=i+(n-1-i) by omega,Nat.pow_add]
        exact Nat.dvd_mul_right_of_dvd d _
      have r := Nat.mod_eq_zero_of_dvd p
      omega
    · omega
  refine ⟨hn,?_⟩
  intro d dv
  by_cases trivial : d = 1 ∨ d = n
  · exact trivial
  have dl := Nat.le_of_dvd (by omega) dv
  have dp := Nat.pos_of_dvd_of_pos dv (by omega)
  let g := fun i => if f i < d then f i-1 else f i-2
  have gb : ∀ i, i < n-1 → g i < n-2 := by
    intro i li
    have : f i < n := Nat.mod_lt _ (by omega)
    have := pos i li
    unfold g; split <;> omega
  have gi : ∀ i, i < n-1 → ∀ j, j < n-1 → g i = g j → i = j := by
    intro i li j lj eq
    have n1 : f i ≠ d := fun h => by have := avoid i li d dv h; omega
    have n2 : f j ≠ d := fun h => by have := avoid j lj d dv h; omega
    have fi := pos i li
    have fj := pos j lj
    have same : f i = f j := by
      unfold g at eq
      split at eq <;> split at eq <;> omega
    by_cases hi : j < i
    · exact False.elim (distinct i li j hi same)
    by_cases hj : i < j
    · exact False.elim (distinct j lj i hj same.symm)
    omega
  have := slots _ _ g gb gi
  omega

#print axioms modPow_eq
#print axioms firstHit
#print axioms lucas
#print axioms coverPower

-- These wrappers keep huge unreduced powers out of the generated goals.
theorem certify (n a k : Nat) (hn : 2 ≤ n) (lim : n-1 < 2^k)
    (ok : modPow a n k (n-1) = 1) (all : Covered n a (n-1)) : Prime n :=
  lucas n a hn (hit _ _ _ _ lim ok) all

theorem factorStep (n a z q r k : Nat) (hp : Prime q) (lim : (n-1)/q < 2^k)
    (hm : modPow a n k ((n-1)/q) ≠ 1) (prev : Covered n a z) :
    Covered n a (q^r*z) :=
  coverPower _ _ _ _ _ hp (miss _ _ _ _ lim hm) prev

#print axioms certify
#print axioms factorStep
end ProofNodes
