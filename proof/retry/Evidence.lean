import Base
namespace AutoSum
namespace Evidence

theorem fewer (f : Nat → Nat) (n : Nat) (l : List Nat)
    (inside : ∀ i, i < n → f i ∈ l)
    (distinct : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := inside n (by omega)
    have hn' := List.length_erase_of_mem hn
    have hpos : 0 < l.length := List.length_pos_of_mem hn
    have h := ih (l.erase (f n)) (fun i hi =>
      (List.mem_erase_of_ne (distinct i n hi (by omega))).mpr (inside i (by omega)))
      (fun i j hij hj => distinct i j hij (by omega))
    omega

theorem first (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ d, d ≤ n ∧ P d ∧ ∀ j, j < d → ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases t : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,pj⟩ := t
      obtain ⟨d,hd,pd,small⟩ := ih j hj pj
      exact ⟨d,by omega,pd,small⟩
    · exact ⟨n,by omega,h,fun j hj pj => t ⟨j,hj,pj⟩⟩

theorem shiftPow (a u k i : Nat) (h : a^k % u = 1) :
    a^(k+i) % u = a^i % u := by
  rw [Nat.pow_add, ← Nat.mod_mul_mod, h, Nat.one_mul]

theorem period (a u F : Nat) (hu : 2 ≤ u) (hf : 0 < F)
    (h : a^F % u = 1) :
    ∃ d, 0 < d ∧ d ≤ u ∧ d ∣ F ∧ a^d % u = 1 := by
  obtain ⟨d,_,⟨hd,hp⟩,mini⟩ := first (fun k => 0 < k ∧ a^k % u = 1) F ⟨hf,h⟩
  have repeatD (l : Nat) : a^(d*l) % u = 1 := by
    induction l with
    | zero => simp only [Nat.mul_zero,Nat.pow_zero,Nat.mod_eq_of_lt (show 1 < u by omega)]
    | succ l ih => rw [Nat.mul_succ,Nat.add_comm,shiftPow _ _ _ _ hp,ih]
  have dvd : d ∣ F := by
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction
    intro hn
    apply mini (F%d) (Nat.mod_lt F hd)
    refine ⟨by omega,?_⟩
    rw [← shiftPow _ _ _ _ (repeatD (F/d)),Nat.add_comm,Nat.mod_add_div,h]
  have bound := fewer (fun i => a^i % u) d (List.range u)
    (fun i _ => List.mem_range.mpr (Nat.mod_lt _ (by omega))) (by
      intro i j hij hj eq
      apply mini (j-i) (by omega)
      refine ⟨by omega,?_⟩
      change a^i % u = a^j % u at eq
      rw [← shiftPow a u d _ hp,show d+(j-i)=j+(d-i) by omega,Nat.pow_add,
          ← Nat.mod_mul_mod,← eq,Nat.mod_mul_mod,← Nat.pow_add,
          show i+(d-i)=d by omega,hp])
  rw [List.length_range] at bound
  exact ⟨d,hd,bound,dvd,hp⟩

def small (p : Nat) : Bool :=
  (List.range p).all fun i => decide (i < 2 ∨ p % i ≠ 0)

theorem cop (t p : Nat) (hp : 2 ≤ p) (hs : small p = true)
    (hn : ¬ p ∣ t) : t.Coprime p := by
  let g := t.gcd p
  have hg : g ∣ p := Nat.gcd_dvd_right _ _
  have gt : g ∣ t := Nat.gcd_dvd_left _ _
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have lt : g < p := by
    have hle := Nat.le_of_dvd (by omega) hg
    apply Classical.byContradiction
    intro h
    rw [show g = p by omega] at gt
    exact hn gt
  have h := of_decide_eq_true (List.all_eq_true.mp hs g (List.mem_range.mpr lt))
  have h0 := Nat.mod_eq_zero_of_dvd hg
  change g = 1
  omega

def remPower (a n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | i+1, e =>
      let z := remPower a n i (e/2)
      (z * z * (if e % 2 = 0 then 1 else a)) % n

theorem calc_eq (a n i e : Nat) (hn : 2 ≤ n) (he : e < 2^i) :
    remPower a n i e = a^e % n := by
  induction i generalizing e with
  | zero =>
    rw [Nat.pow_zero] at he
    rw [remPower,show e=0 by omega,Nat.pow_zero,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    rw [Nat.pow_succ] at he
    simp only [remPower, ih (e/2) (by omega)]
    have aux (v : Nat) : (v%n * (v%n)) % n = (v*v)%n := by rw [Nat.mod_mul_mod,Nat.mul_mod_mod]
    rw [← Nat.mod_mul_mod (a^(e/2)%n * (a^(e/2)%n)),aux,Nat.mod_mul_mod,← Nat.pow_add]
    split
    · rw [Nat.mul_one,show e/2 + e/2 = e by omega]
    · rw [← Nat.pow_succ,show (e/2 + e/2).succ = e by omega]

theorem avoid (a n F d t u p : Nat) (hn : 2 ≤ n) (hu : 2 ≤ u)
    (dvd : u ∣ n) (prod : F = d*t) (per : a^d % u = 1)
    (hp : 2 ≤ p) (hs : small p = true)
    (he : F/p < 2^48)
    (hc : (remPower a n 48 (F/p) - 1).Coprime n) : t.Coprime p := by
  apply cop t p hp hs
  intro bad
  have hd : d ∣ F/p := by
    obtain ⟨b,hb⟩ := bad
    rw [prod,hb,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.dvd_mul_right _ _
  have pow1 : a^(F/p) % u = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.pow_mul,Nat.pow_mod _ k,per,Nat.one_pow,Nat.mod_eq_of_lt (by omega)]
  let v := remPower a n 48 (F/p)
  have hv : v % u = 1 := by
    unfold v
    rw [calc_eq _ _ _ _ hn he,Nat.mod_mod_of_dvd _ dvd,pow1]
  have hdiv : u ∣ v-1 := by
    exact ⟨v/u,by have := Nat.mod_add_div v u; omega⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by omega) hdiv dvd hc

theorem sufficient (n F a : Nat) (hn : 2 ≤ n) (hf : 0 < F) (smallF : F < 2^48)
    (sq : n < F*F) (eq : remPower a n 48 F = 1)
    (steps : ∀ d t u, 2 ≤ u → u ∣ n → F = d*t → a^d % u = 1 → t.Coprime F) :
    ¬ Factors n := by
  have bound (u : Nat) (hu : 2 ≤ u) (dvd : u ∣ n) : F ≤ u := by
    have hpow : a^F % u = 1 := by
      rw [calc_eq _ _ _ _ hn smallF] at eq
      rw [← Nat.mod_mod_of_dvd _ dvd,eq,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨d,_,le,⟨t,prod⟩,per⟩ := period a u F hu hf hpow
    have hcop := steps d t u hu dvd prod per
    have ht := hcop.eq_one_of_dvd (by rw [prod];exact Nat.dvd_mul_left _ _)
    rw [ht,Nat.mul_one] at prod
    omega
  rintro ⟨x,y,hx,hy,h⟩
  have hxy := Nat.mul_le_mul (bound x hx (by rw [h];exact Nat.dvd_mul_right _ _))
    (bound y hy (by rw [h];exact Nat.dvd_mul_left _ _))
  omega
end Evidence
end AutoSum
