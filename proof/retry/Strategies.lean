import Base
namespace AutoSum

def Route (d m r : Nat) : Prop :=
  ∀ x k : Nat, 2 ≤ x → Factors (geo (x^d) (r + m*k))

theorem geo_plus (x n m : Nat) :
    geo x (n+m) = geo x n + x^n * geo x m := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [Nat.succ_add,geo,ih,geo,Nat.pow_succ]
    grind only

theorem geo_times (x n m : Nat) :
    geo x (n*m) = geo x n * geo (x^n) m := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm,geo_plus,ih,geo]
    grind only

theorem geo_gcd (x n m : Nat) :
    (geo x n).gcd (geo x m) = geo x (n.gcd m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,geo]
    have red : (geo x n).gcd (geo x m) = (geo x n).gcd (geo x (m%n)) := by
      conv => lhs; arg 2; rw [← Nat.mod_add_div m n,geo_plus,geo_times]
      rw [← Nat.mul_assoc,Nat.mul_comm (x^(m%n)),Nat.mul_assoc,Nat.gcd_add_mul_left_right]
    rw [red,Nat.gcd_comm,ih (m%n) (Nat.mod_lt _ (by omega)),← Nat.gcd_rec]

theorem geo_pos (x n : Nat) (hn : 1 ≤ n) : 1 ≤ geo x n := by
  cases n with
  | zero => omega
  | succ n => rw [geo]; omega

theorem geo_two (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) : 2 ≤ geo x n := by
  cases n with
  | zero => omega
  | succ n =>
    have := Nat.mul_le_mul hx (geo_pos x n (by omega))
    rw [geo]; omega

theorem geo_grows (x y n : Nat) (h : x < y) (hn : 2 ≤ n) : geo x n < geo y n := by
  have mono (m : Nat) : geo x m ≤ geo y m := by
    induction m with
    | zero => simp [geo]
    | succ m ih =>
      have := Nat.mul_le_mul (Nat.le_of_lt h) ih
      rw [geo,geo]; omega
  cases n with
  | zero => omega
  | succ n =>
    have h₁ := Nat.mul_lt_mul_of_pos_right h (geo_pos x n (by omega))
    have h₂ := Nat.mul_le_mul_left y (mono n)
    rw [geo,geo]; omega

theorem groupTerms (y n a : Nat) (hy : 2 ≤ y) (ha : 2 ≤ a)
    (hlt : a < n) (hd : a ∣ n) : Factors (geo y n) := by
  obtain ⟨b,rfl⟩ := hd
  have hb : 2 ≤ b := by
    by_cases h : b ≤ 1
    · have := Nat.mul_le_mul_left a h
      omega
    · omega
  exact ⟨_,_,geo_two y a hy ha, geo_two (y^a) b (Nat.one_lt_pow (by omega) hy) hb,
    geo_times y a b⟩

theorem exchange (x d n : Nat) (hx : 2 ≤ x) (hd : 2 ≤ d)
    (hn : 2 ≤ n) (hc : n.Coprime d) : Factors (geo (x^d) n) := by
  have hcop : (geo x n).Coprime (geo x d) := by
    rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
    simp [geo]
  have dvd : geo x n ∣ geo (x^d) n := by
    apply hcop.dvd_of_dvd_mul_left
    rw [← geo_times,Nat.mul_comm,geo_times]
    exact Nat.dvd_mul_right _ _
  have lt : x < x^d := by
    simpa only [Nat.pow_one] using Nat.pow_lt_pow_right hx (show 1 < d by omega)
  have gt := geo_grows _ _ n lt hn
  obtain ⟨b,hb⟩ := dvd
  refine ⟨geo x n,b,geo_two _ _ hx hn,?_,hb⟩
  by_cases small : b ≤ 1
  · have := Nat.mul_le_mul_left (geo x n) small
    omega
  · omega

theorem escape (x d n : Nat) (hx : 2 ≤ x) (hd : 2 ≤ d)
    (hn : 2 ≤ n) (no : ¬ n ∣ d) : Factors (geo (x^d) n) := by
  by_cases h : n.gcd d = 1
  · exact exchange x d n hx hd hn h
  · have dvd := Nat.gcd_dvd_left n d
    have pos := Nat.gcd_pos_of_pos_right n (show 0 < d by omega)
    have le := Nat.le_of_dvd (by omega) dvd
    have ne : n.gcd d ≠ n := by
      intro e
      have hdvd := Nat.gcd_dvd_right n d
      rw [e] at hdvd
      exact no hdvd
    exact groupTerms (x^d) n (n.gcd d) (Nat.one_lt_pow (by omega) hx)
      (by omega) (by omega) dvd

theorem liftEscape (x d n p : Nat) (hx : 2 ≤ x) (hd : 2 ≤ d)
    (hn : 2 ≤ n) (hp : 2 ≤ p) (div : p ∣ d) (no : ¬ n ∣ p) :
    Factors (geo (x^d) n) := by
  obtain ⟨u,rfl⟩ := div
  have hu : u ≠ 0 := by intro hu; rw [hu,Nat.mul_zero] at hd;omega
  rw [Nat.mul_comm p u,Nat.pow_mul]
  exact escape (x^u) p n (Nat.one_lt_pow hu hx) hp hn no

theorem twoWays (x d n p q : Nat) (hx : 2 ≤ x) (hd : 2 ≤ d) (hn : 2 ≤ n)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (dp : p ∣ d) (dq : q ∣ d) (c : p.Coprime q) :
    Factors (geo (x^d) n) := by
  by_cases h : n ∣ p
  · exact liftEscape x d n q hx hd hn hq dq (fun k => Nat.not_coprime_of_dvd_of_dvd hn h k c)
  · exact liftEscape x d n p hx hd hn hp dp h

theorem edge (y n : Nat) (h : Factors (geo y n)) : 2 ≤ n := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  have := Nat.mul_le_mul ha hb
  by_cases le : n ≤ 1
  · have cases : n = 0 ∨ n = 1 := by omega
    rcases cases with rfl | rfl <;> simp [geo] at e <;> omega
  · omega

end AutoSum
