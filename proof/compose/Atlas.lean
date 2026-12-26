import Std
/- アルちゃんの数学教室。Lean 4.24.0 と標準ライブラリで検査できる。
   ノードの定義と規則。ここには生成後の証明を置かない。 -/
namespace ProofNodes

abbrev B := { x : Nat // 2 ≤ x }
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

def common : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (common n) (n+1)

theorem factPos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (Nat.succ_pos k)

theorem commonPos (n : Nat) : 0 < common n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.lcm_pos ih (Nat.succ_pos k)

theorem divFact {d n : Nat} (hd : 0 < d) (h : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [fact]
    by_cases eq : d = k+1
    · subst d; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem divCommon {d n : Nat} (hd : 0 < d) (h : d ≤ n) : d ∣ common n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [common]
    by_cases eq : d = k+1
    · subst d; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

-- 「公倍数」だけでなく最小公倍数であることも確認する。
theorem commonLeast {n z : Nat} (h : ∀ d, 0 < d → d ≤ n → d ∣ z) : common n ∣ z := by
  induction n with
  | zero => exact Nat.one_dvd z
  | succ k ih =>
    rw [common]
    exact Nat.lcm_dvd (ih (fun d hp hl => h d hp (by omega)))
      (h (k+1) (by omega) (Nat.le_refl _))

-- t 自身に到達するまで、d から昇順に調べる。
def scan (t d : Nat) : Nat → Nat
  | 0 => d
  | r+1 => if d ∣ t then d else scan t (d+1) r

theorem scanSpec (t d r : Nat) (e : d + r = t) :
    d ≤ scan t d r ∧ scan t d r ∣ t ∧
    ∀ k, d ≤ k → k ∣ t → scan t d r ≤ k := by
  induction r generalizing d with
  | zero =>
    have eq : d = t := by omega
    subst d
    exact ⟨Nat.le_refl _, Nat.dvd_refl _, fun _ le _ => le⟩
  | succ r ih =>
    rw [scan]
    split
    · next h => exact ⟨Nat.le_refl _, h, fun _ le _ => le⟩
    · next h =>
      obtain ⟨lo, dv, least⟩ := ih (d+1) (by omega)
      refine ⟨by omega, dv, ?_⟩
      intro k le dk
      have ne : d ≠ k := fun eq => h (eq.symm ▸ dk)
      exact least k (by omega) dk

def leastDiv (t : Nat) : Nat := scan t 2 (t-2)
theorem leastSpec {t : Nat} (ht : 2 ≤ t) :
    2 ≤ leastDiv t ∧ leastDiv t ∣ t ∧
    ∀ k, 2 ≤ k → k ∣ t → leastDiv t ≤ k :=
  scanSpec t 2 (t-2) (by omega)

theorem posB (t : B) : 0 < t.val := Nat.lt_of_lt_of_le (by decide : 0 < 2) t.property
theorem factGe (t : B) : t.val ≤ fact t.val :=
  Nat.le_of_dvd (factPos _) (divFact (posB t) (Nat.le_refl _))
theorem commonGe (t : B) : t.val ≤ common t.val :=
  Nat.le_of_dvd (commonPos _) (divCommon (posB t) (Nat.le_refl _))
theorem squareGt (t : B) : t.val < t.val * t.val := by
  have h := Nat.mul_lt_mul_of_pos_right (show 1 < t.val from t.property) (posB t)
  rw [Nat.one_mul] at h
  exact h

def S (t : B) : B := ⟨t.val+1, Nat.le.step t.property⟩
def D (t : B) : B := ⟨2*t.val, by have := t.property; omega⟩
def Q (t : B) : B := ⟨t.val*t.val, Nat.le_trans t.property (Nat.le_of_lt (squareGt t))⟩
def F (t : B) : B := ⟨fact t.val, Nat.le_trans t.property (factGe t)⟩
def L (t : B) : B := ⟨common t.val, Nat.le_trans t.property (commonGe t)⟩
def P (t : B) : B := ⟨leastDiv t.val, (leastSpec t.property).1⟩

def G (n t : B) : Prop := n.val ≤ t.val
def H (n t : B) : Prop := n.val < t.val
def M (n t : B) : Prop := ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ t.val
def X (n t : B) : Prop := ∀ d : Nat, 2 ≤ d → d ≤ n.val → ¬ d ∣ t.val
def R (t : B) : Prop := Prime t.val
def E (t : B) : Prop := t.val % 2 = 0
def O (t : B) : Prop := t.val % 2 = 1
def W (t : B) : Prop := ∃ a : Nat, t.val = a * a
def C (t : B) : Prop := ∃ d : Nat, 2 ≤ d ∧ d < t.val ∧ d ∣ t.val

variable {n t : B}

theorem r01 (n : B) : G n n := Nat.le_refl _
theorem r02 (h : G n t) : H n (S t) := Nat.lt_succ_of_le h
theorem r03 (h : G n t) : H n (D t) := by
  change n.val < 2 * t.val
  unfold G at h
  have := t.property
  omega
theorem r04 (h : G n t) : H n (Q t) := Nat.lt_of_le_of_lt h (squareGt t)
theorem r05 (h : G n t) : G n (F t) := Nat.le_trans h (factGe t)
theorem r06 (h : G n t) : G n (L t) := Nat.le_trans h (commonGe t)
theorem r07 (h : H n t) : H n (F t) := Nat.lt_of_lt_of_le h (factGe t)
theorem r08 (h : H n t) : H n (L t) := Nat.lt_of_lt_of_le h (commonGe t)
theorem r09 (h : H n t) : G n t := Nat.le_of_lt h
theorem r10 (h : G n t) : M n (F t) :=
  fun _ hd le => divFact (by omega) (Nat.le_trans le h)
theorem r11 (h : G n t) : M n (L t) :=
  fun _ hd le => divCommon (by omega) (Nat.le_trans le h)
theorem r12 (h : M n t) : M n (D t) :=
  fun d hd le => Nat.dvd_trans (h d hd le) (Nat.dvd_mul_left t.val 2)
theorem r13 (h : M n t) : M n (Q t) :=
  fun d hd le => Nat.dvd_trans (h d hd le) (Nat.dvd_mul_right t.val t.val)
theorem r16 (t : B) : R (P t) := by
  obtain ⟨lo, dv, least⟩ := leastSpec t.property
  refine ⟨lo, ?_⟩
  intro d hd
  have dp : d ∣ leastDiv t.val := hd
  have pos : 0 < d := Nat.pos_of_dvd_of_pos dp (by omega)
  by_cases one : d = 1
  · exact Or.inl one
  · have small := least d (by omega) (Nat.dvd_trans dp dv)
    have upper : d ≤ leastDiv t.val := Nat.le_of_dvd (show 0 < leastDiv t.val by omega) dp
    exact Or.inr (Nat.le_antisymm upper small)
theorem r17 (t : B) : E (D t) := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 2 t.val)
theorem r18 (h : M n t) : E t := Nat.mod_eq_zero_of_dvd (h 2 (Nat.le_refl _) n.property)
theorem r19 (h : E t) : O (S t) := by
  change (t.val+1)%2 = 1
  unfold E at h
  omega
theorem r20 (h : O t) : E (S t) := by
  change (t.val+1)%2 = 0
  unfold O at h
  omega
theorem r21 (h : E t) : E (Q t) := by
  change t.val*t.val%2 = 0
  unfold E at h
  rw [Nat.mul_mod, h]
theorem r22 (h : O t) : O (Q t) := by
  change t.val*t.val%2 = 1
  unfold O at h
  rw [Nat.mul_mod, h]
theorem r23 (h : X n t) : O t :=
  Nat.mod_two_ne_zero.mp (fun eq => h 2 (Nat.le_refl _) n.property (Nat.dvd_of_mod_eq_zero eq))
theorem r24 (r : R t) (h : H n t) : O t := by
  apply Nat.mod_two_ne_zero.mp
  intro eq
  have e := r.2 2 (Nat.dvd_of_mod_eq_zero eq)
  unfold H at h
  have := n.property
  omega
theorem r25 (t : B) : W (Q t) := ⟨t.val, rfl⟩
theorem r26 (h : W t) : C t := by
  obtain ⟨a, ha⟩ := h
  have ge : 2 ≤ a := by
    have low := t.property
    by_cases z : a = 0
    · subst a; simp at ha; omega
    by_cases u : a = 1
    · subst a; simp at ha; omega
    omega
  refine ⟨a, ge, ?_, ?_⟩
  · rw [ha]; exact squareGt ⟨a, ge⟩
  · rw [ha]; exact Nat.dvd_mul_right _ _
theorem r27 (e : E t) (h : H n t) : C t :=
  ⟨2, Nat.le_refl _, Nat.lt_of_le_of_lt n.property h, Nat.dvd_of_mod_eq_zero e⟩
theorem r28 (t : B) : C (D t) := by
  refine ⟨2, Nat.le_refl _, ?_, Nat.dvd_mul_right 2 t.val⟩
  change 2 < 2 * t.val
  have := t.property
  omega

-- 任意の有限リストに対し、その全要素を上から抑える。
def bound : List Nat → Nat
  | [] => 0
  | a :: xs => max a (bound xs)
theorem memBound {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ bound xs := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    cases List.mem_cons.mp hx with
    | inl eq => subst x; exact Nat.le_max_left _ _
    | inr rest => exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)
end ProofNodes

/- Extra arithmetic supplied to proof search. Base.lean is concatenated first.
   Neither of the withheld graph rules is declared in this file. -/
namespace ProofNodes
variable {n t : B}

theorem allLarge (m : M n t) : G n t := Nat.le_of_dvd (posB t) (m _ n.property (Nat.le_refl _))
theorem noneLarge (x : X n t) : H n t :=
  Nat.lt_of_not_ge fun le => x _ t.property le (Nat.dvd_refl _)
theorem primeAbove (h : H n t) (r : R t) : X n t := by
  intro d hd le dvd
  have := r.2 d dvd
  unfold H at h
  omega
theorem incompatible (r : R t) (c : C t) : False := by
  obtain ⟨d, hd, le, dv⟩ := c
  have := r.2 d dv
  omega
theorem onlyTwo (r : R t) (e : E t) : t.val = 2 := by
  have := r.2 _ (Nat.dvd_of_mod_eq_zero e)
  omega
theorem compBig (c : C t) : 2 < t.val := by
  obtain ⟨d, hd, le, _⟩ := c
  omega
theorem oddBig (o : O t) : 2 < t.val := by
  have := t.property
  unfold O at o
  omega
theorem highBig (h : H n t) : 2 < t.val := Nat.lt_of_le_of_lt n.property h
theorem evenBig (e : E t) (b : 2 < t.val) : C t :=
  ⟨2, Nat.le_refl _, b, Nat.dvd_of_mod_eq_zero e⟩
theorem twoAll (a : n.val = 2) (b : t.val = 2) : M n t := by
  intro d hd le
  have eq : d = t.val := by omega
  exact eq.symm ▸ Nat.dvd_refl d
theorem mStrict (m : M n t) (b : 2 < t.val) : H n t := by
  have g : n.val ≤ t.val := allLarge m
  apply Nat.lt_of_not_ge
  intro h
  have dv : t.val - 1 ∣ t.val := m _ (by omega) (by omega)
  have eq : t.val = (t.val-1)+1 := by omega
  have one := (Nat.dvd_add_right (Nat.dvd_refl (t.val-1))).mp (show t.val-1 ∣ (t.val-1)+1 from (by rw [← eq]; exact dv))
  have := Nat.dvd_one.mp one
  omega
theorem primeFix (r : R t) : P t = t := by
  have s := leastSpec t.property
  have alt := r.2 _ s.2.1
  apply Subtype.ext
  change leastDiv t.val = t.val
  omega
theorem leastEven (e : E t) : (P t).val = 2 := by
  have s := leastSpec t.property
  have := s.2.2 2 (by decide) (Nat.dvd_of_mod_eq_zero e)
  change leastDiv t.val = 2
  omega
theorem leastOdd (o : O t) : O (P t) := by
  apply Nat.mod_two_ne_zero.mp
  intro eq
  have m := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero eq) (leastSpec t.property).2.1)
  unfold O at o
  omega

-- Eliminate a factor when it has no common divisor with d.
theorem coprimeAt (x : X n t) {d : Nat} (hd : 2 ≤ d) (le : d ≤ n.val) :
    Nat.Coprime d t.val := by
  have pos := Nat.gcd_pos_of_pos_left t.val (show 0 < d by omega)
  have low := Nat.gcd_le_left t.val (show 0 < d by omega)
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Classical.byContradiction
  intro ne
  exact x _ (by omega : 2 ≤ d.gcd t.val) (by omega) (Nat.gcd_dvd_right _ _)

theorem factAll (t : B) : M t (F t) := r10 (r01 t)
theorem lcmAll (t : B) : M t (L t) := r11 (r01 t)

-- Two small arithmetic checks for certificates with concrete witnesses.
theorem primeSmall (t : B) (b : t.val ≤ 5) (h : t.val ≠ 4) : R t := by
  refine ⟨t.property, ?_⟩
  intro d dvd
  have pos := Nat.pos_of_dvd_of_pos dvd (posB t)
  have le := Nat.le_of_dvd (posB t) dvd
  have lo := t.property
  by_cases two : d = 2
  · subst d; omega
  by_cases three : d = 3
  · subst d; omega
  by_cases four : d = 4
  · subst d; omega
  omega
theorem nonsquare (t : B) (k : Nat) (lo : k*k < t.val) (hi : t.val < (k+1)*(k+1)) : ¬ W t := by
  rintro ⟨a,ha⟩
  by_cases h : a ≤ k
  · have := Nat.mul_le_mul h h
    omega
  · have g : k+1 ≤ a := by omega
    have := Nat.mul_le_mul g g
    omega
end ProofNodes

namespace ProofNodes
set_option linter.unusedSimpArgs false

theorem void_MX (n t : B) (hM : M n t) (hX : X n t) : False := by
  have e : t.val % 2 = 0 := (r18 hM)
  have o : t.val % 2 = 1 := (r23 hX)
  omega
#print axioms void_MX

theorem void_HMR (n t : B) (hH : H n t) (hM : M n t) (hR : R t) : False := by
  exact incompatible hR (r27 (r18 hM) hH)
#print axioms void_HMR

theorem void_XE (n t : B) (hX : X n t) (hE : E t) : False := by
  have e : t.val % 2 = 0 := hE
  have o : t.val % 2 = 1 := (r23 hX)
  omega
#print axioms void_XE

theorem void_HRE (n t : B) (hH : H n t) (hR : R t) (hE : E t) : False := by
  exact incompatible hR (r27 hE hH)
#print axioms void_HRE

theorem void_MO (n t : B) (hM : M n t) (hO : O t) : False := by
  have e : t.val % 2 = 0 := (r18 hM)
  have o : t.val % 2 = 1 := hO
  omega
#print axioms void_MO

theorem void_EO (_n t : B) (hE : E t) (hO : O t) : False := by
  have e : t.val % 2 = 0 := hE
  have o : t.val % 2 = 1 := hO
  omega
#print axioms void_EO

theorem void_RW (_n t : B) (hR : R t) (hW : W t) : False := by
  exact incompatible hR (r26 hW)
#print axioms void_RW

theorem void_RC (_n t : B) (hR : R t) (hC : C t) : False := by
  exact incompatible hR hC
#print axioms void_RC

theorem at_G_2_2 : G ⟨2, by decide⟩ ⟨2, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_2

theorem at_M_2_2 : M ⟨2, by decide⟩ ⟨2, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_M_2_2

theorem at_R_2_2 : R ⟨2, by decide⟩ := (primeSmall ⟨2, by decide⟩ (by decide) (by decide))
#print axioms at_R_2_2

theorem at_E_2_2 : E ⟨2, by decide⟩ := (by unfold E; decide)
#print axioms at_E_2_2

theorem live_GMRE : ∃ n t : B, G n t ∧ M n t ∧ R t ∧ E t :=
  ⟨⟨2, by decide⟩, ⟨2, by decide⟩, at_G_2_2, at_M_2_2, at_R_2_2, at_E_2_2⟩
#print axioms live_GMRE

theorem at_G_2_3 : G ⟨2, by decide⟩ ⟨3, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_3

theorem at_H_2_3 : H ⟨2, by decide⟩ ⟨3, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_3

theorem at_X_2_3 : X ⟨2, by decide⟩ ⟨3, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_X_2_3

theorem at_R_2_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_2_3

theorem at_O_2_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_2_3

theorem live_GHXRO : ∃ n t : B, G n t ∧ H n t ∧ X n t ∧ R t ∧ O t :=
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, at_G_2_3, at_H_2_3, at_X_2_3, at_R_2_3, at_O_2_3⟩
#print axioms live_GHXRO

theorem at_G_2_4 : G ⟨2, by decide⟩ ⟨4, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_4

theorem at_H_2_4 : H ⟨2, by decide⟩ ⟨4, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_4

theorem at_M_2_4 : M ⟨2, by decide⟩ ⟨4, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_M_2_4

theorem at_E_2_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_2_4

theorem at_W_2_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_2_4

theorem at_C_2_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_2_4

theorem live_GHMEWC : ∃ n t : B, G n t ∧ H n t ∧ M n t ∧ E t ∧ W t ∧ C t :=
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, at_G_2_4, at_H_2_4, at_M_2_4, at_E_2_4, at_W_2_4, at_C_2_4⟩
#print axioms live_GHMEWC

theorem at_G_2_9 : G ⟨2, by decide⟩ ⟨9, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_9

theorem at_H_2_9 : H ⟨2, by decide⟩ ⟨9, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_9

theorem at_X_2_9 : X ⟨2, by decide⟩ ⟨9, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_X_2_9

theorem at_O_2_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_2_9

theorem at_W_2_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_2_9

theorem at_C_2_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_2_9

theorem live_GHXOWC : ∃ n t : B, G n t ∧ H n t ∧ X n t ∧ O t ∧ W t ∧ C t :=
  ⟨⟨2, by decide⟩, ⟨9, by decide⟩, at_G_2_9, at_H_2_9, at_X_2_9, at_O_2_9, at_W_2_9, at_C_2_9⟩
#print axioms live_GHXOWC

theorem law_IG_G (n t : B) (hG : G n t) : G n t := by
  exact hG
#print axioms law_IG_G

theorem law_IG_H (n t : B) (hH : H n t) : G n t := by
  exact (r09 hH)
#print axioms law_IG_H

theorem law_IG_M (n t : B) (hM : M n t) : G n t := by
  exact (allLarge hM)
#print axioms law_IG_M

theorem law_IG_X (n t : B) (hX : X n t) : G n t := by
  exact (r09 (noneLarge hX))
#print axioms law_IG_X

theorem at_R_3_2 : R ⟨2, by decide⟩ := (primeSmall ⟨2, by decide⟩ (by decide) (by decide))
#print axioms at_R_3_2

theorem at_E_3_2 : E ⟨2, by decide⟩ := (by unfold E; decide)
#print axioms at_E_3_2

theorem bad_IG_RE : ¬ (∀ n t : B, R t → E t → G n t) := by
  intro f
  have fail : ¬ G ⟨3, by decide⟩ ⟨2, by decide⟩ := by unfold G; decide
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_IG_RE

theorem at_R_4_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_4_3

theorem at_O_4_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_4_3

theorem bad_IG_RO : ¬ (∀ n t : B, R t → O t → G n t) := by
  intro f
  have fail : ¬ G ⟨4, by decide⟩ ⟨3, by decide⟩ := by unfold G; decide
  exact fail (f ⟨4, by decide⟩ ⟨3, by decide⟩ at_R_4_3 at_O_4_3)
#print axioms bad_IG_RO

theorem at_E_5_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_5_4

theorem at_W_5_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_5_4

theorem at_C_5_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_5_4

theorem bad_IG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n t) := by
  intro f
  have fail : ¬ G ⟨5, by decide⟩ ⟨4, by decide⟩ := by unfold G; decide
  exact fail (f ⟨5, by decide⟩ ⟨4, by decide⟩ at_E_5_4 at_W_5_4 at_C_5_4)
#print axioms bad_IG_EWC

theorem at_O_10_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_10_9

theorem at_W_10_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_10_9

theorem at_C_10_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_10_9

theorem bad_IG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n t) := by
  intro f
  have fail : ¬ G ⟨10, by decide⟩ ⟨9, by decide⟩ := by unfold G; decide
  exact fail (f ⟨10, by decide⟩ ⟨9, by decide⟩ at_O_10_9 at_W_10_9 at_C_10_9)
#print axioms bad_IG_OWC

theorem law_IH_H (n t : B) (hH : H n t) : H n t := by
  exact hH
#print axioms law_IH_H

theorem law_IH_X (n t : B) (hX : X n t) : H n t := by
  exact (noneLarge hX)
#print axioms law_IH_X

theorem law_IH_MW (n t : B) (hM : M n t) (hW : W t) : H n t := by
  exact (mStrict hM (compBig (r26 hW)))
#print axioms law_IH_MW

theorem law_IH_MC (n t : B) (hM : M n t) (hC : C t) : H n t := by
  exact (mStrict hM (compBig hC))
#print axioms law_IH_MC

theorem bad_IH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n t) := by
  intro f
  have fail : ¬ H ⟨2, by decide⟩ ⟨2, by decide⟩ := by unfold H; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_IH_GMRE

theorem at_G_3_3 : G ⟨3, by decide⟩ ⟨3, by decide⟩ := (by unfold G; decide)
#print axioms at_G_3_3

theorem at_R_3_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_3_3

theorem at_O_3_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_3_3

theorem bad_IH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n t) := by
  intro f
  have fail : ¬ H ⟨3, by decide⟩ ⟨3, by decide⟩ := by unfold H; decide
  exact fail (f ⟨3, by decide⟩ ⟨3, by decide⟩ at_G_3_3 at_R_3_3 at_O_3_3)
#print axioms bad_IH_GRO

theorem at_G_4_4 : G ⟨4, by decide⟩ ⟨4, by decide⟩ := (by unfold G; decide)
#print axioms at_G_4_4

theorem at_E_4_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_4_4

theorem at_W_4_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_4_4

theorem at_C_4_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_4_4

theorem bad_IH_GEWC : ¬ (∀ n t : B, G n t → E t → W t → C t → H n t) := by
  intro f
  have fail : ¬ H ⟨4, by decide⟩ ⟨4, by decide⟩ := by unfold H; decide
  exact fail (f ⟨4, by decide⟩ ⟨4, by decide⟩ at_G_4_4 at_E_4_4 at_W_4_4 at_C_4_4)
#print axioms bad_IH_GEWC

theorem at_G_9_9 : G ⟨9, by decide⟩ ⟨9, by decide⟩ := (by unfold G; decide)
#print axioms at_G_9_9

theorem at_O_9_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_9_9

theorem at_W_9_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_9_9

theorem at_C_9_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_9_9

theorem bad_IH_GOWC : ¬ (∀ n t : B, G n t → O t → W t → C t → H n t) := by
  intro f
  have fail : ¬ H ⟨9, by decide⟩ ⟨9, by decide⟩ := by unfold H; decide
  exact fail (f ⟨9, by decide⟩ ⟨9, by decide⟩ at_G_9_9 at_O_9_9 at_W_9_9 at_C_9_9)
#print axioms bad_IH_GOWC

theorem law_IM_M (n t : B) (hM : M n t) : M n t := by
  exact hM
#print axioms law_IM_M

theorem law_IM_GRE (n t : B) (hG : G n t) (hR : R t) (hE : E t) : M n t := by
  exact (twoAll (show n.val = 2 from by have h : n.val ≤ _ := hG; have := n.property; have := (onlyTwo hR hE); omega) (onlyTwo hR hE))
#print axioms law_IM_GRE

theorem bad_IM_RE : ¬ (∀ n t : B, R t → E t → M n t) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ ⟨2, by decide⟩ := fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_IM_RE

theorem bad_IM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n t) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ ⟨3, by decide⟩ := fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_IM_GHXRO

theorem at_G_3_4 : G ⟨3, by decide⟩ ⟨4, by decide⟩ := (by unfold G; decide)
#print axioms at_G_3_4

theorem at_H_3_4 : H ⟨3, by decide⟩ ⟨4, by decide⟩ := (by unfold H; decide)
#print axioms at_H_3_4

theorem at_E_3_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_3_4

theorem at_W_3_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_3_4

theorem at_C_3_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_3_4

theorem bad_IM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n t) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ ⟨4, by decide⟩ := fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨4, by decide⟩ at_G_3_4 at_H_3_4 at_E_3_4 at_W_3_4 at_C_3_4)
#print axioms bad_IM_GHEWC

theorem bad_IM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n t) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ ⟨9, by decide⟩ := fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_IM_GHXOWC

theorem law_IX_X (n t : B) (hX : X n t) : X n t := by
  exact hX
#print axioms law_IX_X

theorem law_IX_HR (n t : B) (hH : H n t) (hR : R t) : X n t := by
  exact (primeAbove hH hR)
#print axioms law_IX_HR

theorem bad_IX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n t) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ ⟨2, by decide⟩ := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_IX_GMRE

theorem bad_IX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n t) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ ⟨3, by decide⟩ := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨3, by decide⟩ at_G_3_3 at_R_3_3 at_O_3_3)
#print axioms bad_IX_GRO

theorem bad_IX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n t) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ ⟨4, by decide⟩ := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_IX_GHMEWC

theorem at_G_3_9 : G ⟨3, by decide⟩ ⟨9, by decide⟩ := (by unfold G; decide)
#print axioms at_G_3_9

theorem at_H_3_9 : H ⟨3, by decide⟩ ⟨9, by decide⟩ := (by unfold H; decide)
#print axioms at_H_3_9

theorem at_O_3_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_3_9

theorem at_W_3_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_3_9

theorem at_C_3_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_3_9

theorem bad_IX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n t) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ ⟨9, by decide⟩ := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨9, by decide⟩ at_G_3_9 at_H_3_9 at_O_3_9 at_W_3_9 at_C_3_9)
#print axioms bad_IX_GHOWC

theorem law_IR_R (_n t : B) (hR : R t) : R t := by
  exact hR
#print axioms law_IR_R

theorem bad_IR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R t) := by
  intro f
  have fail : ¬ R ⟨4, by decide⟩ := fun h => incompatible h (show C ⟨4, by decide⟩ from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_IR_GHMEWC

theorem bad_IR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R t) := by
  intro f
  have fail : ¬ R ⟨9, by decide⟩ := fun h => incompatible h (show C ⟨9, by decide⟩ from ⟨3, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_IR_GHXOWC

theorem law_IE_M (n t : B) (hM : M n t) : E t := by
  exact (r18 hM)
#print axioms law_IE_M

theorem law_IE_E (_n t : B) (hE : E t) : E t := by
  exact hE
#print axioms law_IE_E

theorem bad_IE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E t) := by
  intro f
  have fail : ¬ E ⟨3, by decide⟩ := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_IE_GHXRO

theorem bad_IE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E t) := by
  intro f
  have fail : ¬ E ⟨9, by decide⟩ := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_IE_GHXOWC

theorem law_IO_X (n t : B) (hX : X n t) : O t := by
  exact (r23 hX)
#print axioms law_IO_X

theorem law_IO_HR (n t : B) (hH : H n t) (hR : R t) : O t := by
  exact (r23 (primeAbove hH hR))
#print axioms law_IO_HR

theorem law_IO_O (_n t : B) (hO : O t) : O t := by
  exact hO
#print axioms law_IO_O

theorem bad_IO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O t) := by
  intro f
  have fail : ¬ O ⟨2, by decide⟩ := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_IO_GMRE

theorem bad_IO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O t) := by
  intro f
  have fail : ¬ O ⟨4, by decide⟩ := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_IO_GHMEWC

theorem law_IW_W (_n t : B) (hW : W t) : W t := by
  exact hW
#print axioms law_IW_W

theorem bad_IW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W t) := by
  intro f
  have fail : ¬ W ⟨2, by decide⟩ := nonsquare ⟨2, by decide⟩ 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_IW_GMRE

theorem bad_IW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W t) := by
  intro f
  have fail : ¬ W ⟨3, by decide⟩ := nonsquare ⟨3, by decide⟩ 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_IW_GHXRO

theorem at_G_2_6 : G ⟨2, by decide⟩ ⟨6, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_6

theorem at_H_2_6 : H ⟨2, by decide⟩ ⟨6, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_6

theorem at_M_2_6 : M ⟨2, by decide⟩ ⟨6, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_M_2_6

theorem at_E_2_6 : E ⟨6, by decide⟩ := (by unfold E; decide)
#print axioms at_E_2_6

theorem at_C_2_6 : C ⟨6, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_2_6

theorem bad_IW_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → W t) := by
  intro f
  have fail : ¬ W ⟨6, by decide⟩ := nonsquare ⟨6, by decide⟩ 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨6, by decide⟩ at_G_2_6 at_H_2_6 at_M_2_6 at_E_2_6 at_C_2_6)
#print axioms bad_IW_GHMEC

theorem at_G_2_15 : G ⟨2, by decide⟩ ⟨15, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_15

theorem at_H_2_15 : H ⟨2, by decide⟩ ⟨15, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_15

theorem at_X_2_15 : X ⟨2, by decide⟩ ⟨15, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_X_2_15

theorem at_O_2_15 : O ⟨15, by decide⟩ := (by unfold O; decide)
#print axioms at_O_2_15

theorem at_C_2_15 : C ⟨15, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_2_15

theorem bad_IW_GHXOC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → C t → W t) := by
  intro f
  have fail : ¬ W ⟨15, by decide⟩ := nonsquare ⟨15, by decide⟩ 3 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨15, by decide⟩ at_G_2_15 at_H_2_15 at_X_2_15 at_O_2_15 at_C_2_15)
#print axioms bad_IW_GHXOC

theorem law_IC_HM (n t : B) (hH : H n t) (hM : M n t) : C t := by
  exact (r27 (r18 hM) hH)
#print axioms law_IC_HM

theorem law_IC_HE (n t : B) (hH : H n t) (hE : E t) : C t := by
  exact (r27 hE hH)
#print axioms law_IC_HE

theorem law_IC_W (_n t : B) (hW : W t) : C t := by
  exact (r26 hW)
#print axioms law_IC_W

theorem law_IC_C (_n t : B) (hC : C t) : C t := by
  exact hC
#print axioms law_IC_C

theorem bad_IC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C t) := by
  intro f
  have fail : ¬ C ⟨2, by decide⟩ := fun h => incompatible (primeSmall ⟨2, by decide⟩ (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_IC_GMRE

theorem bad_IC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C t) := by
  intro f
  have fail : ¬ C ⟨3, by decide⟩ := fun h => incompatible (primeSmall ⟨3, by decide⟩ (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_IC_GHXRO

theorem law_SG_G (n t : B) (hG : G n t) : G n (S t) := by
  exact (r09 (r02 hG))
#print axioms law_SG_G

theorem law_SG_H (n t : B) (hH : H n t) : G n (S t) := by
  exact (r09 (r02 (r09 hH)))
#print axioms law_SG_H

theorem law_SG_M (n t : B) (hM : M n t) : G n (S t) := by
  exact (r09 (r02 (allLarge hM)))
#print axioms law_SG_M

theorem law_SG_X (n t : B) (hX : X n t) : G n (S t) := by
  exact (r09 (r02 (r09 (noneLarge hX))))
#print axioms law_SG_X

theorem at_R_4_2 : R ⟨2, by decide⟩ := (primeSmall ⟨2, by decide⟩ (by decide) (by decide))
#print axioms at_R_4_2

theorem at_E_4_2 : E ⟨2, by decide⟩ := (by unfold E; decide)
#print axioms at_E_4_2

theorem bad_SG_RE : ¬ (∀ n t : B, R t → E t → G n (S t)) := by
  intro f
  have fail : ¬ G ⟨4, by decide⟩ (S ⟨2, by decide⟩) := by unfold G; decide
  exact fail (f ⟨4, by decide⟩ ⟨2, by decide⟩ at_R_4_2 at_E_4_2)
#print axioms bad_SG_RE

theorem at_R_5_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_5_3

theorem at_O_5_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_5_3

theorem bad_SG_RO : ¬ (∀ n t : B, R t → O t → G n (S t)) := by
  intro f
  have fail : ¬ G ⟨5, by decide⟩ (S ⟨3, by decide⟩) := by unfold G; decide
  exact fail (f ⟨5, by decide⟩ ⟨3, by decide⟩ at_R_5_3 at_O_5_3)
#print axioms bad_SG_RO

theorem at_E_6_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_6_4

theorem at_W_6_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_6_4

theorem at_C_6_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_6_4

theorem bad_SG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S t)) := by
  intro f
  have fail : ¬ G ⟨6, by decide⟩ (S ⟨4, by decide⟩) := by unfold G; decide
  exact fail (f ⟨6, by decide⟩ ⟨4, by decide⟩ at_E_6_4 at_W_6_4 at_C_6_4)
#print axioms bad_SG_EWC

theorem at_O_11_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_11_9

theorem at_W_11_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_11_9

theorem at_C_11_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_11_9

theorem bad_SG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S t)) := by
  intro f
  have fail : ¬ G ⟨11, by decide⟩ (S ⟨9, by decide⟩) := by unfold G; decide
  exact fail (f ⟨11, by decide⟩ ⟨9, by decide⟩ at_O_11_9 at_W_11_9 at_C_11_9)
#print axioms bad_SG_OWC

theorem law_SH_G (n t : B) (hG : G n t) : H n (S t) := by
  exact (r02 hG)
#print axioms law_SH_G

theorem law_SH_H (n t : B) (hH : H n t) : H n (S t) := by
  exact (r02 (r09 hH))
#print axioms law_SH_H

theorem law_SH_M (n t : B) (hM : M n t) : H n (S t) := by
  exact (r02 (allLarge hM))
#print axioms law_SH_M

theorem law_SH_X (n t : B) (hX : X n t) : H n (S t) := by
  exact (r02 (r09 (noneLarge hX)))
#print axioms law_SH_X

theorem bad_SH_RE : ¬ (∀ n t : B, R t → E t → H n (S t)) := by
  intro f
  have fail : ¬ H ⟨3, by decide⟩ (S ⟨2, by decide⟩) := by unfold H; decide
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_SH_RE

theorem bad_SH_RO : ¬ (∀ n t : B, R t → O t → H n (S t)) := by
  intro f
  have fail : ¬ H ⟨4, by decide⟩ (S ⟨3, by decide⟩) := by unfold H; decide
  exact fail (f ⟨4, by decide⟩ ⟨3, by decide⟩ at_R_4_3 at_O_4_3)
#print axioms bad_SH_RO

theorem bad_SH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S t)) := by
  intro f
  have fail : ¬ H ⟨5, by decide⟩ (S ⟨4, by decide⟩) := by unfold H; decide
  exact fail (f ⟨5, by decide⟩ ⟨4, by decide⟩ at_E_5_4 at_W_5_4 at_C_5_4)
#print axioms bad_SH_EWC

theorem bad_SH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S t)) := by
  intro f
  have fail : ¬ H ⟨10, by decide⟩ (S ⟨9, by decide⟩) := by unfold H; decide
  exact fail (f ⟨10, by decide⟩ ⟨9, by decide⟩ at_O_10_9 at_W_10_9 at_C_10_9)
#print axioms bad_SH_OWC

theorem bad_SM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S t)) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ (S ⟨2, by decide⟩) := fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_SM_GMRE

theorem at_G_4_5 : G ⟨4, by decide⟩ ⟨5, by decide⟩ := (by unfold G; decide)
#print axioms at_G_4_5

theorem at_H_4_5 : H ⟨4, by decide⟩ ⟨5, by decide⟩ := (by unfold H; decide)
#print axioms at_H_4_5

theorem at_X_4_5 : X ⟨4, by decide⟩ ⟨5, by decide⟩ := (by intro d a b; change d ≤ 4 at b; have z : d = 2 ∨ d = 3 ∨ d = 4 := (by omega); rcases z with rfl | rfl | rfl <;> decide)
#print axioms at_X_4_5

theorem at_R_4_5 : R ⟨5, by decide⟩ := (primeSmall ⟨5, by decide⟩ (by decide) (by decide))
#print axioms at_R_4_5

theorem at_O_4_5 : O ⟨5, by decide⟩ := (by unfold O; decide)
#print axioms at_O_4_5

theorem bad_SM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S t)) := by
  intro f
  have fail : ¬ M ⟨4, by decide⟩ (S ⟨5, by decide⟩) := fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact fail (f ⟨4, by decide⟩ ⟨5, by decide⟩ at_G_4_5 at_H_4_5 at_X_4_5 at_R_4_5 at_O_4_5)
#print axioms bad_SM_GHXRO

theorem bad_SM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S t)) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ (S ⟨4, by decide⟩) := fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_SM_GHMEWC

theorem at_G_3_25 : G ⟨3, by decide⟩ ⟨25, by decide⟩ := (by unfold G; decide)
#print axioms at_G_3_25

theorem at_H_3_25 : H ⟨3, by decide⟩ ⟨25, by decide⟩ := (by unfold H; decide)
#print axioms at_H_3_25

theorem at_X_3_25 : X ⟨3, by decide⟩ ⟨25, by decide⟩ := (by intro d a b; change d ≤ 3 at b; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide)
#print axioms at_X_3_25

theorem at_O_3_25 : O ⟨25, by decide⟩ := (by unfold O; decide)
#print axioms at_O_3_25

theorem at_W_3_25 : W ⟨25, by decide⟩ := ⟨5, by decide⟩
#print axioms at_W_3_25

theorem at_C_3_25 : C ⟨25, by decide⟩ := ⟨5, by decide, by decide, by decide⟩
#print axioms at_C_3_25

theorem bad_SM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (S ⟨25, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 26) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨25, by decide⟩ at_G_3_25 at_H_3_25 at_X_3_25 at_O_3_25 at_W_3_25 at_C_3_25)
#print axioms bad_SM_GHXOWC

theorem law_SX_M (n t : B) (hM : M n t) : X n (S t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_SX_M

theorem law_SX_GRE (n t : B) (hG : G n t) (hR : R t) (hE : E t) : X n (S t) := by
  exact (primeAbove (r02 hG) (primeSmall (S t) (by change t.val+1 ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change t.val+1 ≠ 4; rw [(onlyTwo hR hE)]; decide)))
#print axioms law_SX_GRE

theorem bad_SX_RE : ¬ (∀ n t : B, R t → E t → X n (S t)) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ (S ⟨2, by decide⟩) := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_SX_RE

theorem bad_SX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (S ⟨3, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_SX_GHXRO

theorem at_G_5_64 : G ⟨5, by decide⟩ ⟨64, by decide⟩ := (by unfold G; decide)
#print axioms at_G_5_64

theorem at_H_5_64 : H ⟨5, by decide⟩ ⟨64, by decide⟩ := (by unfold H; decide)
#print axioms at_H_5_64

theorem at_E_5_64 : E ⟨64, by decide⟩ := (by unfold E; decide)
#print axioms at_E_5_64

theorem at_W_5_64 : W ⟨64, by decide⟩ := ⟨8, by decide⟩
#print axioms at_W_5_64

theorem at_C_5_64 : C ⟨64, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_5_64

theorem bad_SX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S t)) := by
  intro f
  have fail : ¬ X ⟨5, by decide⟩ (S ⟨64, by decide⟩) := fun h => h 5 (by decide) (by decide) (by decide)
  exact fail (f ⟨5, by decide⟩ ⟨64, by decide⟩ at_G_5_64 at_H_5_64 at_E_5_64 at_W_5_64 at_C_5_64)
#print axioms bad_SX_GHEWC

theorem bad_SX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (S ⟨9, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_SX_GHXOWC

theorem law_SR_MR (n t : B) (hM : M n t) (hR : R t) : R (S t) := by
  exact (primeSmall (S t) (by change t.val+1 ≤ 5; rw [(onlyTwo hR (r18 hM))]; decide) (by change t.val+1 ≠ 4; rw [(onlyTwo hR (r18 hM))]; decide))
#print axioms law_SR_MR

theorem law_SR_RE (_n t : B) (hR : R t) (hE : E t) : R (S t) := by
  exact (primeSmall (S t) (by change t.val+1 ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change t.val+1 ≠ 4; rw [(onlyTwo hR hE)]; decide))
#print axioms law_SR_RE

theorem bad_SR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S t)) := by
  intro f
  have fail : ¬ R (S ⟨3, by decide⟩) := fun h => incompatible h (show C (S ⟨3, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_SR_GHXRO

theorem at_G_2_64 : G ⟨2, by decide⟩ ⟨64, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_64

theorem at_H_2_64 : H ⟨2, by decide⟩ ⟨64, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_64

theorem at_M_2_64 : M ⟨2, by decide⟩ ⟨64, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_M_2_64

theorem at_E_2_64 : E ⟨64, by decide⟩ := (by unfold E; decide)
#print axioms at_E_2_64

theorem at_W_2_64 : W ⟨64, by decide⟩ := ⟨8, by decide⟩
#print axioms at_W_2_64

theorem at_C_2_64 : C ⟨64, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_2_64

theorem bad_SR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S t)) := by
  intro f
  have fail : ¬ R (S ⟨64, by decide⟩) := fun h => incompatible h (show C (S ⟨64, by decide⟩) from ⟨5, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨64, by decide⟩ at_G_2_64 at_H_2_64 at_M_2_64 at_E_2_64 at_W_2_64 at_C_2_64)
#print axioms bad_SR_GHMEWC

theorem bad_SR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S t)) := by
  intro f
  have fail : ¬ R (S ⟨9, by decide⟩) := fun h => incompatible h (show C (S ⟨9, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_SR_GHXOWC

theorem law_SE_X (n t : B) (hX : X n t) : E (S t) := by
  exact (r20 (r23 hX))
#print axioms law_SE_X

theorem law_SE_HR (n t : B) (hH : H n t) (hR : R t) : E (S t) := by
  exact (r20 (r23 (primeAbove hH hR)))
#print axioms law_SE_HR

theorem law_SE_O (_n t : B) (hO : O t) : E (S t) := by
  exact (r20 hO)
#print axioms law_SE_O

theorem bad_SE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S t)) := by
  intro f
  have fail : ¬ E (S ⟨2, by decide⟩) := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_SE_GMRE

theorem bad_SE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S t)) := by
  intro f
  have fail : ¬ E (S ⟨4, by decide⟩) := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_SE_GHMEWC

theorem law_SO_M (n t : B) (hM : M n t) : O (S t) := by
  exact (r19 (r18 hM))
#print axioms law_SO_M

theorem law_SO_E (_n t : B) (hE : E t) : O (S t) := by
  exact (r19 hE)
#print axioms law_SO_E

theorem bad_SO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S t)) := by
  intro f
  have fail : ¬ O (S ⟨3, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_SO_GHXRO

theorem bad_SO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S t)) := by
  intro f
  have fail : ¬ O (S ⟨9, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_SO_GHXOWC

theorem bad_SW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S t)) := by
  intro f
  have fail : ¬ W (S ⟨2, by decide⟩) := nonsquare (S ⟨2, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_SW_GMRE

theorem at_G_2_5 : G ⟨2, by decide⟩ ⟨5, by decide⟩ := (by unfold G; decide)
#print axioms at_G_2_5

theorem at_H_2_5 : H ⟨2, by decide⟩ ⟨5, by decide⟩ := (by unfold H; decide)
#print axioms at_H_2_5

theorem at_X_2_5 : X ⟨2, by decide⟩ ⟨5, by decide⟩ := (by intro d a b; change d ≤ 2 at b; have z : d = 2 := (by omega); rcases z with rfl <;> decide)
#print axioms at_X_2_5

theorem at_R_2_5 : R ⟨5, by decide⟩ := (primeSmall ⟨5, by decide⟩ (by decide) (by decide))
#print axioms at_R_2_5

theorem at_O_2_5 : O ⟨5, by decide⟩ := (by unfold O; decide)
#print axioms at_O_2_5

theorem bad_SW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S t)) := by
  intro f
  have fail : ¬ W (S ⟨5, by decide⟩) := nonsquare (S ⟨5, by decide⟩) 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨5, by decide⟩ at_G_2_5 at_H_2_5 at_X_2_5 at_R_2_5 at_O_2_5)
#print axioms bad_SW_GHXRO

theorem bad_SW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S t)) := by
  intro f
  have fail : ¬ W (S ⟨4, by decide⟩) := nonsquare (S ⟨4, by decide⟩) 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_SW_GHMEWC

theorem bad_SW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S t)) := by
  intro f
  have fail : ¬ W (S ⟨9, by decide⟩) := nonsquare (S ⟨9, by decide⟩) 3 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_SW_GHXOWC

theorem law_SC_X (n t : B) (hX : X n t) : C (S t) := by
  exact (r27 (r20 (r23 hX)) (r02 (r09 (noneLarge hX))))
#print axioms law_SC_X

theorem law_SC_HR (n t : B) (hH : H n t) (hR : R t) : C (S t) := by
  exact (r27 (r20 (r23 (primeAbove hH hR))) (r02 (r09 hH)))
#print axioms law_SC_HR

theorem law_SC_O (_n t : B) (hO : O t) : C (S t) := by
  exact (evenBig (r20 hO) (show 2 < (S t).val from Nat.lt_succ_of_le t.property))
#print axioms law_SC_O

theorem bad_SC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S t)) := by
  intro f
  have fail : ¬ C (S ⟨2, by decide⟩) := fun h => incompatible (primeSmall (S ⟨2, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_SC_GMRE

theorem bad_SC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S t)) := by
  intro f
  have fail : ¬ C (S ⟨4, by decide⟩) := fun h => incompatible (primeSmall (S ⟨4, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_SC_GHMEWC

theorem law_DG_G (n t : B) (hG : G n t) : G n (D t) := by
  exact (r09 (r03 hG))
#print axioms law_DG_G

theorem law_DG_H (n t : B) (hH : H n t) : G n (D t) := by
  exact (r09 (r03 (r09 hH)))
#print axioms law_DG_H

theorem law_DG_M (n t : B) (hM : M n t) : G n (D t) := by
  exact (r09 (r03 (allLarge hM)))
#print axioms law_DG_M

theorem law_DG_X (n t : B) (hX : X n t) : G n (D t) := by
  exact (r09 (r03 (r09 (noneLarge hX))))
#print axioms law_DG_X

theorem at_R_5_2 : R ⟨2, by decide⟩ := (primeSmall ⟨2, by decide⟩ (by decide) (by decide))
#print axioms at_R_5_2

theorem at_E_5_2 : E ⟨2, by decide⟩ := (by unfold E; decide)
#print axioms at_E_5_2

theorem bad_DG_RE : ¬ (∀ n t : B, R t → E t → G n (D t)) := by
  intro f
  have fail : ¬ G ⟨5, by decide⟩ (D ⟨2, by decide⟩) := by unfold G; decide
  exact fail (f ⟨5, by decide⟩ ⟨2, by decide⟩ at_R_5_2 at_E_5_2)
#print axioms bad_DG_RE

theorem at_R_7_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_7_3

theorem at_O_7_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_7_3

theorem bad_DG_RO : ¬ (∀ n t : B, R t → O t → G n (D t)) := by
  intro f
  have fail : ¬ G ⟨7, by decide⟩ (D ⟨3, by decide⟩) := by unfold G; decide
  exact fail (f ⟨7, by decide⟩ ⟨3, by decide⟩ at_R_7_3 at_O_7_3)
#print axioms bad_DG_RO

theorem at_E_9_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_9_4

theorem at_W_9_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_9_4

theorem at_C_9_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_9_4

theorem bad_DG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D t)) := by
  intro f
  have fail : ¬ G ⟨9, by decide⟩ (D ⟨4, by decide⟩) := by unfold G; decide
  exact fail (f ⟨9, by decide⟩ ⟨4, by decide⟩ at_E_9_4 at_W_9_4 at_C_9_4)
#print axioms bad_DG_EWC

theorem at_O_19_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_19_9

theorem at_W_19_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_19_9

theorem at_C_19_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_19_9

theorem bad_DG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D t)) := by
  intro f
  have fail : ¬ G ⟨19, by decide⟩ (D ⟨9, by decide⟩) := by unfold G; decide
  exact fail (f ⟨19, by decide⟩ ⟨9, by decide⟩ at_O_19_9 at_W_19_9 at_C_19_9)
#print axioms bad_DG_OWC

theorem law_DH_G (n t : B) (hG : G n t) : H n (D t) := by
  exact (r03 hG)
#print axioms law_DH_G

theorem law_DH_H (n t : B) (hH : H n t) : H n (D t) := by
  exact (r03 (r09 hH))
#print axioms law_DH_H

theorem law_DH_M (n t : B) (hM : M n t) : H n (D t) := by
  exact (r03 (allLarge hM))
#print axioms law_DH_M

theorem law_DH_X (n t : B) (hX : X n t) : H n (D t) := by
  exact (r03 (r09 (noneLarge hX)))
#print axioms law_DH_X

theorem bad_DH_RE : ¬ (∀ n t : B, R t → E t → H n (D t)) := by
  intro f
  have fail : ¬ H ⟨4, by decide⟩ (D ⟨2, by decide⟩) := by unfold H; decide
  exact fail (f ⟨4, by decide⟩ ⟨2, by decide⟩ at_R_4_2 at_E_4_2)
#print axioms bad_DH_RE

theorem at_R_6_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_6_3

theorem at_O_6_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_6_3

theorem bad_DH_RO : ¬ (∀ n t : B, R t → O t → H n (D t)) := by
  intro f
  have fail : ¬ H ⟨6, by decide⟩ (D ⟨3, by decide⟩) := by unfold H; decide
  exact fail (f ⟨6, by decide⟩ ⟨3, by decide⟩ at_R_6_3 at_O_6_3)
#print axioms bad_DH_RO

theorem at_E_8_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_8_4

theorem at_W_8_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_8_4

theorem at_C_8_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_8_4

theorem bad_DH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D t)) := by
  intro f
  have fail : ¬ H ⟨8, by decide⟩ (D ⟨4, by decide⟩) := by unfold H; decide
  exact fail (f ⟨8, by decide⟩ ⟨4, by decide⟩ at_E_8_4 at_W_8_4 at_C_8_4)
#print axioms bad_DH_EWC

theorem at_O_18_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_18_9

theorem at_W_18_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_18_9

theorem at_C_18_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_18_9

theorem bad_DH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D t)) := by
  intro f
  have fail : ¬ H ⟨18, by decide⟩ (D ⟨9, by decide⟩) := by unfold H; decide
  exact fail (f ⟨18, by decide⟩ ⟨9, by decide⟩ at_O_18_9 at_W_18_9 at_C_18_9)
#print axioms bad_DH_OWC

theorem law_DM_M (n t : B) (hM : M n t) : M n (D t) := by
  exact (r12 hM)
#print axioms law_DM_M

theorem law_DM_GRE (n t : B) (hG : G n t) (hR : R t) (hE : E t) : M n (D t) := by
  exact (r12 (twoAll (show n.val = 2 from by have h : n.val ≤ _ := hG; have := n.property; have := (onlyTwo hR hE); omega) (onlyTwo hR hE)))
#print axioms law_DM_GRE

theorem bad_DM_RE : ¬ (∀ n t : B, R t → E t → M n (D t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (D ⟨2, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_DM_RE

theorem at_G_3_5 : G ⟨3, by decide⟩ ⟨5, by decide⟩ := (by unfold G; decide)
#print axioms at_G_3_5

theorem at_H_3_5 : H ⟨3, by decide⟩ ⟨5, by decide⟩ := (by unfold H; decide)
#print axioms at_H_3_5

theorem at_X_3_5 : X ⟨3, by decide⟩ ⟨5, by decide⟩ := (by intro d a b; change d ≤ 3 at b; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide)
#print axioms at_X_3_5

theorem at_R_3_5 : R ⟨5, by decide⟩ := (primeSmall ⟨5, by decide⟩ (by decide) (by decide))
#print axioms at_R_3_5

theorem at_O_3_5 : O ⟨5, by decide⟩ := (by unfold O; decide)
#print axioms at_O_3_5

theorem bad_DM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (D ⟨5, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨5, by decide⟩ at_G_3_5 at_H_3_5 at_X_3_5 at_R_3_5 at_O_3_5)
#print axioms bad_DM_GHXRO

theorem bad_DM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (D ⟨4, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 8) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨4, by decide⟩ at_G_3_4 at_H_3_4 at_E_3_4 at_W_3_4 at_C_3_4)
#print axioms bad_DM_GHEWC

theorem bad_DM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (D ⟨25, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 50) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨25, by decide⟩ at_G_3_25 at_H_3_25 at_X_3_25 at_O_3_25 at_W_3_25 at_C_3_25)
#print axioms bad_DM_GHXOWC

theorem bad_DX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (D ⟨2, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_DX_GMRE

theorem bad_DX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (D ⟨3, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_DX_GHXRO

theorem bad_DX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (D ⟨4, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_DX_GHMEWC

theorem bad_DX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (D ⟨9, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_DX_GHXOWC

theorem bad_DR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D t)) := by
  intro f
  have fail : ¬ R (D ⟨2, by decide⟩) := fun h => incompatible h (show C (D ⟨2, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_DR_GMRE

theorem bad_DR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D t)) := by
  intro f
  have fail : ¬ R (D ⟨3, by decide⟩) := fun h => incompatible h (show C (D ⟨3, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_DR_GHXRO

theorem bad_DR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D t)) := by
  intro f
  have fail : ¬ R (D ⟨4, by decide⟩) := fun h => incompatible h (show C (D ⟨4, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_DR_GHMEWC

theorem bad_DR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D t)) := by
  intro f
  have fail : ¬ R (D ⟨9, by decide⟩) := fun h => incompatible h (show C (D ⟨9, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_DR_GHXOWC

theorem law_DE_nil (_n t : B) : E (D t) := by
  exact (r17 t)
#print axioms law_DE_nil

theorem bad_DO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D t)) := by
  intro f
  have fail : ¬ O (D ⟨2, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_DO_GMRE

theorem bad_DO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D t)) := by
  intro f
  have fail : ¬ O (D ⟨3, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_DO_GHXRO

theorem bad_DO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D t)) := by
  intro f
  have fail : ¬ O (D ⟨4, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_DO_GHMEWC

theorem bad_DO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D t)) := by
  intro f
  have fail : ¬ O (D ⟨9, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_DO_GHXOWC

theorem law_DW_MR (n t : B) (hM : M n t) (hR : R t) : W (D t) := by
  exact (show W (D t) from ⟨2, by change 2 * t.val = 2*2; rw [(onlyTwo hR (r18 hM))]⟩)
#print axioms law_DW_MR

theorem law_DW_RE (_n t : B) (hR : R t) (hE : E t) : W (D t) := by
  exact (show W (D t) from ⟨2, by change 2 * t.val = 2*2; rw [(onlyTwo hR hE)]⟩)
#print axioms law_DW_RE

theorem bad_DW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D t)) := by
  intro f
  have fail : ¬ W (D ⟨3, by decide⟩) := nonsquare (D ⟨3, by decide⟩) 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_DW_GHXRO

theorem bad_DW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D t)) := by
  intro f
  have fail : ¬ W (D ⟨4, by decide⟩) := nonsquare (D ⟨4, by decide⟩) 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_DW_GHMEWC

theorem bad_DW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D t)) := by
  intro f
  have fail : ¬ W (D ⟨9, by decide⟩) := nonsquare (D ⟨9, by decide⟩) 4 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_DW_GHXOWC

theorem law_DC_nil (_n t : B) : C (D t) := by
  exact (r28 t)
#print axioms law_DC_nil

theorem law_QG_G (n t : B) (hG : G n t) : G n (Q t) := by
  exact (r09 (r04 hG))
#print axioms law_QG_G

theorem law_QG_H (n t : B) (hH : H n t) : G n (Q t) := by
  exact (r09 (r04 (r09 hH)))
#print axioms law_QG_H

theorem law_QG_M (n t : B) (hM : M n t) : G n (Q t) := by
  exact (r09 (r04 (allLarge hM)))
#print axioms law_QG_M

theorem law_QG_X (n t : B) (hX : X n t) : G n (Q t) := by
  exact (r09 (r04 (r09 (noneLarge hX))))
#print axioms law_QG_X

theorem bad_QG_RE : ¬ (∀ n t : B, R t → E t → G n (Q t)) := by
  intro f
  have fail : ¬ G ⟨5, by decide⟩ (Q ⟨2, by decide⟩) := by unfold G; decide
  exact fail (f ⟨5, by decide⟩ ⟨2, by decide⟩ at_R_5_2 at_E_5_2)
#print axioms bad_QG_RE

theorem at_R_10_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_10_3

theorem at_O_10_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_10_3

theorem bad_QG_RO : ¬ (∀ n t : B, R t → O t → G n (Q t)) := by
  intro f
  have fail : ¬ G ⟨10, by decide⟩ (Q ⟨3, by decide⟩) := by unfold G; decide
  exact fail (f ⟨10, by decide⟩ ⟨3, by decide⟩ at_R_10_3 at_O_10_3)
#print axioms bad_QG_RO

theorem at_E_17_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_17_4

theorem at_W_17_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_17_4

theorem at_C_17_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_17_4

theorem bad_QG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q t)) := by
  intro f
  have fail : ¬ G ⟨17, by decide⟩ (Q ⟨4, by decide⟩) := by unfold G; decide
  exact fail (f ⟨17, by decide⟩ ⟨4, by decide⟩ at_E_17_4 at_W_17_4 at_C_17_4)
#print axioms bad_QG_EWC

theorem at_O_362881_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_362881_9

theorem at_W_362881_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_362881_9

theorem at_C_362881_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_362881_9

theorem bad_QG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q t)) := by
  intro f
  have fail : ¬ G ⟨362881, by decide⟩ (Q ⟨9, by decide⟩) := by unfold G; decide
  exact fail (f ⟨362881, by decide⟩ ⟨9, by decide⟩ at_O_362881_9 at_W_362881_9 at_C_362881_9)
#print axioms bad_QG_OWC

theorem law_QH_G (n t : B) (hG : G n t) : H n (Q t) := by
  exact (r04 hG)
#print axioms law_QH_G

theorem law_QH_H (n t : B) (hH : H n t) : H n (Q t) := by
  exact (r04 (r09 hH))
#print axioms law_QH_H

theorem law_QH_M (n t : B) (hM : M n t) : H n (Q t) := by
  exact (r04 (allLarge hM))
#print axioms law_QH_M

theorem law_QH_X (n t : B) (hX : X n t) : H n (Q t) := by
  exact (r04 (r09 (noneLarge hX)))
#print axioms law_QH_X

theorem bad_QH_RE : ¬ (∀ n t : B, R t → E t → H n (Q t)) := by
  intro f
  have fail : ¬ H ⟨4, by decide⟩ (Q ⟨2, by decide⟩) := by unfold H; decide
  exact fail (f ⟨4, by decide⟩ ⟨2, by decide⟩ at_R_4_2 at_E_4_2)
#print axioms bad_QH_RE

theorem at_R_9_3 : R ⟨3, by decide⟩ := (primeSmall ⟨3, by decide⟩ (by decide) (by decide))
#print axioms at_R_9_3

theorem at_O_9_3 : O ⟨3, by decide⟩ := (by unfold O; decide)
#print axioms at_O_9_3

theorem bad_QH_RO : ¬ (∀ n t : B, R t → O t → H n (Q t)) := by
  intro f
  have fail : ¬ H ⟨9, by decide⟩ (Q ⟨3, by decide⟩) := by unfold H; decide
  exact fail (f ⟨9, by decide⟩ ⟨3, by decide⟩ at_R_9_3 at_O_9_3)
#print axioms bad_QH_RO

theorem at_E_16_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_16_4

theorem at_W_16_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_16_4

theorem at_C_16_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_16_4

theorem bad_QH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q t)) := by
  intro f
  have fail : ¬ H ⟨16, by decide⟩ (Q ⟨4, by decide⟩) := by unfold H; decide
  exact fail (f ⟨16, by decide⟩ ⟨4, by decide⟩ at_E_16_4 at_W_16_4 at_C_16_4)
#print axioms bad_QH_EWC

theorem bad_QH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q t)) := by
  intro f
  have fail : ¬ H ⟨362881, by decide⟩ (Q ⟨9, by decide⟩) := by unfold H; decide
  exact fail (f ⟨362881, by decide⟩ ⟨9, by decide⟩ at_O_362881_9 at_W_362881_9 at_C_362881_9)
#print axioms bad_QH_OWC

theorem law_QM_M (n t : B) (hM : M n t) : M n (Q t) := by
  exact (r13 hM)
#print axioms law_QM_M

theorem law_QM_GRE (n t : B) (hG : G n t) (hR : R t) (hE : E t) : M n (Q t) := by
  exact (r13 (twoAll (show n.val = 2 from by have h : n.val ≤ _ := hG; have := n.property; have := (onlyTwo hR hE); omega) (onlyTwo hR hE)))
#print axioms law_QM_GRE

theorem bad_QM_RE : ¬ (∀ n t : B, R t → E t → M n (Q t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (Q ⟨2, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_QM_RE

theorem bad_QM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q t)) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ (Q ⟨3, by decide⟩) := fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_QM_GHXRO

theorem bad_QM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (Q ⟨4, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨4, by decide⟩ at_G_3_4 at_H_3_4 at_E_3_4 at_W_3_4 at_C_3_4)
#print axioms bad_QM_GHEWC

theorem bad_QM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q t)) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ (Q ⟨9, by decide⟩) := fun h => (by decide : ¬ (2 : Nat) ∣ 81) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_QM_GHXOWC

theorem law_QX_X (n t : B) (hX : X n t) : X n (Q t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_QX_X

theorem law_QX_HR (n t : B) (hH : H n t) (hR : R t) : X n (Q t) := by
  have hX : X n t := (primeAbove hH hR)
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_QX_HR

theorem bad_QX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (Q ⟨2, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_QX_GMRE

theorem bad_QX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q t)) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ (Q ⟨3, by decide⟩) := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨3, by decide⟩ at_G_3_3 at_R_3_3 at_O_3_3)
#print axioms bad_QX_GRO

theorem bad_QX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (Q ⟨4, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_QX_GHMEWC

theorem bad_QX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q t)) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ (Q ⟨9, by decide⟩) := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨9, by decide⟩ at_G_3_9 at_H_3_9 at_O_3_9 at_W_3_9 at_C_3_9)
#print axioms bad_QX_GHOWC

theorem bad_QR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q t)) := by
  intro f
  have fail : ¬ R (Q ⟨2, by decide⟩) := fun h => incompatible h (show C (Q ⟨2, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_QR_GMRE

theorem bad_QR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q t)) := by
  intro f
  have fail : ¬ R (Q ⟨3, by decide⟩) := fun h => incompatible h (show C (Q ⟨3, by decide⟩) from ⟨3, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_QR_GHXRO

theorem bad_QR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q t)) := by
  intro f
  have fail : ¬ R (Q ⟨4, by decide⟩) := fun h => incompatible h (show C (Q ⟨4, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_QR_GHMEWC

theorem bad_QR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q t)) := by
  intro f
  have fail : ¬ R (Q ⟨9, by decide⟩) := fun h => incompatible h (show C (Q ⟨9, by decide⟩) from ⟨3, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_QR_GHXOWC

theorem law_QE_M (n t : B) (hM : M n t) : E (Q t) := by
  exact (r21 (r18 hM))
#print axioms law_QE_M

theorem law_QE_E (_n t : B) (hE : E t) : E (Q t) := by
  exact (r21 hE)
#print axioms law_QE_E

theorem bad_QE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q t)) := by
  intro f
  have fail : ¬ E (Q ⟨3, by decide⟩) := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_QE_GHXRO

theorem bad_QE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q t)) := by
  intro f
  have fail : ¬ E (Q ⟨9, by decide⟩) := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_QE_GHXOWC

theorem law_QO_X (n t : B) (hX : X n t) : O (Q t) := by
  exact (r22 (r23 hX))
#print axioms law_QO_X

theorem law_QO_HR (n t : B) (hH : H n t) (hR : R t) : O (Q t) := by
  exact (r22 (r23 (primeAbove hH hR)))
#print axioms law_QO_HR

theorem law_QO_O (_n t : B) (hO : O t) : O (Q t) := by
  exact (r22 hO)
#print axioms law_QO_O

theorem bad_QO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q t)) := by
  intro f
  have fail : ¬ O (Q ⟨2, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_QO_GMRE

theorem bad_QO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q t)) := by
  intro f
  have fail : ¬ O (Q ⟨4, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_QO_GHMEWC

theorem law_QW_nil (_n t : B) : W (Q t) := by
  exact (r25 t)
#print axioms law_QW_nil

theorem law_QC_nil (_n t : B) : C (Q t) := by
  exact (r26 (r25 t))
#print axioms law_QC_nil

theorem law_FG_G (n t : B) (hG : G n t) : G n (F t) := by
  exact (r05 hG)
#print axioms law_FG_G

theorem law_FG_H (n t : B) (hH : H n t) : G n (F t) := by
  exact (r05 (r09 hH))
#print axioms law_FG_H

theorem law_FG_M (n t : B) (hM : M n t) : G n (F t) := by
  exact (r05 (allLarge hM))
#print axioms law_FG_M

theorem law_FG_X (n t : B) (hX : X n t) : G n (F t) := by
  exact (r05 (r09 (noneLarge hX)))
#print axioms law_FG_X

theorem bad_FG_RE : ¬ (∀ n t : B, R t → E t → G n (F t)) := by
  intro f
  have fail : ¬ G ⟨3, by decide⟩ (F ⟨2, by decide⟩) := by unfold G; decide
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_FG_RE

theorem bad_FG_RO : ¬ (∀ n t : B, R t → O t → G n (F t)) := by
  intro f
  have fail : ¬ G ⟨7, by decide⟩ (F ⟨3, by decide⟩) := by unfold G; decide
  exact fail (f ⟨7, by decide⟩ ⟨3, by decide⟩ at_R_7_3 at_O_7_3)
#print axioms bad_FG_RO

theorem at_E_25_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_25_4

theorem at_W_25_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_25_4

theorem at_C_25_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_25_4

theorem bad_FG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F t)) := by
  intro f
  have fail : ¬ G ⟨25, by decide⟩ (F ⟨4, by decide⟩) := by unfold G; decide
  exact fail (f ⟨25, by decide⟩ ⟨4, by decide⟩ at_E_25_4 at_W_25_4 at_C_25_4)
#print axioms bad_FG_EWC

theorem bad_FG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F t)) := by
  intro f
  have fail : ¬ G ⟨362881, by decide⟩ (F ⟨9, by decide⟩) := by unfold G; decide
  exact fail (f ⟨362881, by decide⟩ ⟨9, by decide⟩ at_O_362881_9 at_W_362881_9 at_C_362881_9)
#print axioms bad_FG_OWC

theorem law_FH_H (n t : B) (hH : H n t) : H n (F t) := by
  exact (r07 hH)
#print axioms law_FH_H

theorem law_FH_X (n t : B) (hX : X n t) : H n (F t) := by
  exact (r07 (noneLarge hX))
#print axioms law_FH_X

theorem law_FH_GO (n t : B) (hG : G n t) (hO : O t) : H n (F t) := by
  exact (show H n (F t) from Nat.lt_of_le_of_lt hG (mStrict (factAll t) (Nat.lt_of_lt_of_le (oddBig hO) (show t.val ≤ (F t).val from allLarge (factAll t)))))
#print axioms law_FH_GO

theorem law_FH_GW (n t : B) (hG : G n t) (hW : W t) : H n (F t) := by
  exact (show H n (F t) from Nat.lt_of_le_of_lt hG (mStrict (factAll t) (Nat.lt_of_lt_of_le (compBig (r26 hW)) (show t.val ≤ (F t).val from allLarge (factAll t)))))
#print axioms law_FH_GW

theorem law_FH_MW (n t : B) (hM : M n t) (hW : W t) : H n (F t) := by
  exact (r07 (mStrict hM (compBig (r26 hW))))
#print axioms law_FH_MW

theorem law_FH_GC (n t : B) (hG : G n t) (hC : C t) : H n (F t) := by
  exact (show H n (F t) from Nat.lt_of_le_of_lt hG (mStrict (factAll t) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (F t).val from allLarge (factAll t)))))
#print axioms law_FH_GC

theorem law_FH_MC (n t : B) (hM : M n t) (hC : C t) : H n (F t) := by
  exact (r07 (mStrict hM (compBig hC)))
#print axioms law_FH_MC

theorem bad_FH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F t)) := by
  intro f
  have fail : ¬ H ⟨2, by decide⟩ (F ⟨2, by decide⟩) := by unfold H; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_FH_GMRE

theorem bad_FH_RO : ¬ (∀ n t : B, R t → O t → H n (F t)) := by
  intro f
  have fail : ¬ H ⟨6, by decide⟩ (F ⟨3, by decide⟩) := by unfold H; decide
  exact fail (f ⟨6, by decide⟩ ⟨3, by decide⟩ at_R_6_3 at_O_6_3)
#print axioms bad_FH_RO

theorem at_E_24_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_24_4

theorem at_W_24_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_24_4

theorem at_C_24_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_24_4

theorem bad_FH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F t)) := by
  intro f
  have fail : ¬ H ⟨24, by decide⟩ (F ⟨4, by decide⟩) := by unfold H; decide
  exact fail (f ⟨24, by decide⟩ ⟨4, by decide⟩ at_E_24_4 at_W_24_4 at_C_24_4)
#print axioms bad_FH_EWC

theorem bad_FH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F t)) := by
  intro f
  have fail : ¬ H ⟨362881, by decide⟩ (F ⟨9, by decide⟩) := by unfold H; decide
  exact fail (f ⟨362881, by decide⟩ ⟨9, by decide⟩ at_O_362881_9 at_W_362881_9 at_C_362881_9)
#print axioms bad_FH_OWC

theorem law_FM_G (n t : B) (hG : G n t) : M n (F t) := by
  exact (r10 hG)
#print axioms law_FM_G

theorem law_FM_H (n t : B) (hH : H n t) : M n (F t) := by
  exact (r10 (r09 hH))
#print axioms law_FM_H

theorem law_FM_M (n t : B) (hM : M n t) : M n (F t) := by
  exact (r10 (allLarge hM))
#print axioms law_FM_M

theorem law_FM_X (n t : B) (hX : X n t) : M n (F t) := by
  exact (r10 (r09 (noneLarge hX)))
#print axioms law_FM_X

theorem bad_FM_RE : ¬ (∀ n t : B, R t → E t → M n (F t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (F ⟨2, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_FM_RE

theorem bad_FM_RO : ¬ (∀ n t : B, R t → O t → M n (F t)) := by
  intro f
  have fail : ¬ M ⟨4, by decide⟩ (F ⟨3, by decide⟩) := fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact fail (f ⟨4, by decide⟩ ⟨3, by decide⟩ at_R_4_3 at_O_4_3)
#print axioms bad_FM_RO

theorem bad_FM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F t)) := by
  intro f
  have fail : ¬ M ⟨5, by decide⟩ (F ⟨4, by decide⟩) := fun h => (by decide : ¬ (5 : Nat) ∣ 24) (h 5 (by decide) (by decide))
  exact fail (f ⟨5, by decide⟩ ⟨4, by decide⟩ at_E_5_4 at_W_5_4 at_C_5_4)
#print axioms bad_FM_EWC

theorem bad_FM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F t)) := by
  intro f
  have fail : ¬ M ⟨11, by decide⟩ (F ⟨9, by decide⟩) := fun h => (by decide : ¬ (11 : Nat) ∣ 362880) (h 11 (by decide) (by decide))
  exact fail (f ⟨11, by decide⟩ ⟨9, by decide⟩ at_O_11_9 at_W_11_9 at_C_11_9)
#print axioms bad_FM_OWC

theorem bad_FX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (F ⟨2, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_FX_GMRE

theorem bad_FX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (F ⟨3, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_FX_GHXRO

theorem bad_FX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (F ⟨4, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_FX_GHMEWC

theorem bad_FX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (F ⟨9, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_FX_GHXOWC

theorem law_FR_MR (n t : B) (hM : M n t) (hR : R t) : R (F t) := by
  exact (primeSmall (F t) (by change fact t.val ≤ 5; rw [(onlyTwo hR (r18 hM))]; decide) (by change fact t.val ≠ 4; rw [(onlyTwo hR (r18 hM))]; decide))
#print axioms law_FR_MR

theorem law_FR_RE (_n t : B) (hR : R t) (hE : E t) : R (F t) := by
  exact (primeSmall (F t) (by change fact t.val ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change fact t.val ≠ 4; rw [(onlyTwo hR hE)]; decide))
#print axioms law_FR_RE

theorem bad_FR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F t)) := by
  intro f
  have fail : ¬ R (F ⟨3, by decide⟩) := fun h => incompatible h (show C (F ⟨3, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_FR_GHXRO

theorem bad_FR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F t)) := by
  intro f
  have fail : ¬ R (F ⟨4, by decide⟩) := fun h => incompatible h (show C (F ⟨4, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_FR_GHMEWC

theorem bad_FR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F t)) := by
  intro f
  have fail : ¬ R (F ⟨9, by decide⟩) := fun h => incompatible h (show C (F ⟨9, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_FR_GHXOWC

theorem law_FE_nil (_n t : B) : E (F t) := by
  exact (r18 (factAll t))
#print axioms law_FE_nil

theorem bad_FO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F t)) := by
  intro f
  have fail : ¬ O (F ⟨2, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_FO_GMRE

theorem bad_FO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F t)) := by
  intro f
  have fail : ¬ O (F ⟨3, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_FO_GHXRO

theorem bad_FO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F t)) := by
  intro f
  have fail : ¬ O (F ⟨4, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_FO_GHMEWC

theorem bad_FO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F t)) := by
  intro f
  have fail : ¬ O (F ⟨9, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_FO_GHXOWC

theorem bad_FW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F t)) := by
  intro f
  have fail : ¬ W (F ⟨2, by decide⟩) := nonsquare (F ⟨2, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_FW_GMRE

theorem bad_FW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F t)) := by
  intro f
  have fail : ¬ W (F ⟨3, by decide⟩) := nonsquare (F ⟨3, by decide⟩) 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_FW_GHXRO

theorem bad_FW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F t)) := by
  intro f
  have fail : ¬ W (F ⟨4, by decide⟩) := nonsquare (F ⟨4, by decide⟩) 4 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_FW_GHMEWC

theorem bad_FW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F t)) := by
  intro f
  have fail : ¬ W (F ⟨9, by decide⟩) := nonsquare (F ⟨9, by decide⟩) 602 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_FW_GHXOWC

theorem law_FC_H (n t : B) (hH : H n t) : C (F t) := by
  exact (r27 (r18 (factAll t)) (r07 hH))
#print axioms law_FC_H

theorem law_FC_X (n t : B) (hX : X n t) : C (F t) := by
  exact (r27 (r18 (factAll t)) (r07 (noneLarge hX)))
#print axioms law_FC_X

theorem law_FC_O (_n t : B) (hO : O t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (oddBig hO) (show t.val ≤ (F t).val from allLarge (factAll t))))
#print axioms law_FC_O

theorem law_FC_W (_n t : B) (hW : W t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (compBig (r26 hW)) (show t.val ≤ (F t).val from allLarge (factAll t))))
#print axioms law_FC_W

theorem law_FC_C (_n t : B) (hC : C t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (F t).val from allLarge (factAll t))))
#print axioms law_FC_C

theorem bad_FC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F t)) := by
  intro f
  have fail : ¬ C (F ⟨2, by decide⟩) := fun h => incompatible (primeSmall (F ⟨2, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_FC_GMRE

theorem law_LG_G (n t : B) (hG : G n t) : G n (L t) := by
  exact (r06 hG)
#print axioms law_LG_G

theorem law_LG_H (n t : B) (hH : H n t) : G n (L t) := by
  exact (r06 (r09 hH))
#print axioms law_LG_H

theorem law_LG_M (n t : B) (hM : M n t) : G n (L t) := by
  exact (r06 (allLarge hM))
#print axioms law_LG_M

theorem law_LG_X (n t : B) (hX : X n t) : G n (L t) := by
  exact (r06 (r09 (noneLarge hX)))
#print axioms law_LG_X

theorem bad_LG_RE : ¬ (∀ n t : B, R t → E t → G n (L t)) := by
  intro f
  have fail : ¬ G ⟨3, by decide⟩ (L ⟨2, by decide⟩) := by unfold G; decide
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_LG_RE

theorem bad_LG_RO : ¬ (∀ n t : B, R t → O t → G n (L t)) := by
  intro f
  have fail : ¬ G ⟨7, by decide⟩ (L ⟨3, by decide⟩) := by unfold G; decide
  exact fail (f ⟨7, by decide⟩ ⟨3, by decide⟩ at_R_7_3 at_O_7_3)
#print axioms bad_LG_RO

theorem at_E_13_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_13_4

theorem at_W_13_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_13_4

theorem at_C_13_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_13_4

theorem bad_LG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L t)) := by
  intro f
  have fail : ¬ G ⟨13, by decide⟩ (L ⟨4, by decide⟩) := by unfold G; decide
  exact fail (f ⟨13, by decide⟩ ⟨4, by decide⟩ at_E_13_4 at_W_13_4 at_C_13_4)
#print axioms bad_LG_EWC

theorem bad_LG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L t)) := by
  intro f
  have fail : ¬ G ⟨362881, by decide⟩ (L ⟨9, by decide⟩) := by unfold G; decide
  exact fail (f ⟨362881, by decide⟩ ⟨9, by decide⟩ at_O_362881_9 at_W_362881_9 at_C_362881_9)
#print axioms bad_LG_OWC

theorem law_LH_H (n t : B) (hH : H n t) : H n (L t) := by
  exact (r08 hH)
#print axioms law_LH_H

theorem law_LH_X (n t : B) (hX : X n t) : H n (L t) := by
  exact (r08 (noneLarge hX))
#print axioms law_LH_X

theorem law_LH_GO (n t : B) (hG : G n t) (hO : O t) : H n (L t) := by
  exact (show H n (L t) from Nat.lt_of_le_of_lt hG (mStrict (lcmAll t) (Nat.lt_of_lt_of_le (oddBig hO) (show t.val ≤ (L t).val from allLarge (lcmAll t)))))
#print axioms law_LH_GO

theorem law_LH_GW (n t : B) (hG : G n t) (hW : W t) : H n (L t) := by
  exact (show H n (L t) from Nat.lt_of_le_of_lt hG (mStrict (lcmAll t) (Nat.lt_of_lt_of_le (compBig (r26 hW)) (show t.val ≤ (L t).val from allLarge (lcmAll t)))))
#print axioms law_LH_GW

theorem law_LH_MW (n t : B) (hM : M n t) (hW : W t) : H n (L t) := by
  exact (r08 (mStrict hM (compBig (r26 hW))))
#print axioms law_LH_MW

theorem law_LH_GC (n t : B) (hG : G n t) (hC : C t) : H n (L t) := by
  exact (show H n (L t) from Nat.lt_of_le_of_lt hG (mStrict (lcmAll t) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (L t).val from allLarge (lcmAll t)))))
#print axioms law_LH_GC

theorem law_LH_MC (n t : B) (hM : M n t) (hC : C t) : H n (L t) := by
  exact (r08 (mStrict hM (compBig hC)))
#print axioms law_LH_MC

theorem bad_LH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L t)) := by
  intro f
  have fail : ¬ H ⟨2, by decide⟩ (L ⟨2, by decide⟩) := by unfold H; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_LH_GMRE

theorem bad_LH_RO : ¬ (∀ n t : B, R t → O t → H n (L t)) := by
  intro f
  have fail : ¬ H ⟨6, by decide⟩ (L ⟨3, by decide⟩) := by unfold H; decide
  exact fail (f ⟨6, by decide⟩ ⟨3, by decide⟩ at_R_6_3 at_O_6_3)
#print axioms bad_LH_RO

theorem at_E_12_4 : E ⟨4, by decide⟩ := (by unfold E; decide)
#print axioms at_E_12_4

theorem at_W_12_4 : W ⟨4, by decide⟩ := ⟨2, by decide⟩
#print axioms at_W_12_4

theorem at_C_12_4 : C ⟨4, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_12_4

theorem bad_LH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L t)) := by
  intro f
  have fail : ¬ H ⟨12, by decide⟩ (L ⟨4, by decide⟩) := by unfold H; decide
  exact fail (f ⟨12, by decide⟩ ⟨4, by decide⟩ at_E_12_4 at_W_12_4 at_C_12_4)
#print axioms bad_LH_EWC

theorem bad_LH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L t)) := by
  intro f
  have fail : ¬ H ⟨362881, by decide⟩ (L ⟨9, by decide⟩) := by unfold H; decide
  exact fail (f ⟨362881, by decide⟩ ⟨9, by decide⟩ at_O_362881_9 at_W_362881_9 at_C_362881_9)
#print axioms bad_LH_OWC

theorem law_LM_G (n t : B) (hG : G n t) : M n (L t) := by
  exact (r11 hG)
#print axioms law_LM_G

theorem law_LM_H (n t : B) (hH : H n t) : M n (L t) := by
  exact (r11 (r09 hH))
#print axioms law_LM_H

theorem law_LM_M (n t : B) (hM : M n t) : M n (L t) := by
  exact (r11 (allLarge hM))
#print axioms law_LM_M

theorem law_LM_X (n t : B) (hX : X n t) : M n (L t) := by
  exact (r11 (r09 (noneLarge hX)))
#print axioms law_LM_X

theorem bad_LM_RE : ¬ (∀ n t : B, R t → E t → M n (L t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (L ⟨2, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_LM_RE

theorem bad_LM_RO : ¬ (∀ n t : B, R t → O t → M n (L t)) := by
  intro f
  have fail : ¬ M ⟨4, by decide⟩ (L ⟨3, by decide⟩) := fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact fail (f ⟨4, by decide⟩ ⟨3, by decide⟩ at_R_4_3 at_O_4_3)
#print axioms bad_LM_RO

theorem bad_LM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L t)) := by
  intro f
  have fail : ¬ M ⟨5, by decide⟩ (L ⟨4, by decide⟩) := fun h => (by decide : ¬ (5 : Nat) ∣ 12) (h 5 (by decide) (by decide))
  exact fail (f ⟨5, by decide⟩ ⟨4, by decide⟩ at_E_5_4 at_W_5_4 at_C_5_4)
#print axioms bad_LM_EWC

theorem bad_LM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L t)) := by
  intro f
  have fail : ¬ M ⟨11, by decide⟩ (L ⟨9, by decide⟩) := fun h => (by decide : ¬ (11 : Nat) ∣ 2520) (h 11 (by decide) (by decide))
  exact fail (f ⟨11, by decide⟩ ⟨9, by decide⟩ at_O_11_9 at_W_11_9 at_C_11_9)
#print axioms bad_LM_OWC

theorem bad_LX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (L ⟨2, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_LX_GMRE

theorem bad_LX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (L ⟨3, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_LX_GHXRO

theorem bad_LX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (L ⟨4, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_LX_GHMEWC

theorem bad_LX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (L ⟨9, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_LX_GHXOWC

theorem law_LR_MR (n t : B) (hM : M n t) (hR : R t) : R (L t) := by
  exact (primeSmall (L t) (by change common t.val ≤ 5; rw [(onlyTwo hR (r18 hM))]; decide) (by change common t.val ≠ 4; rw [(onlyTwo hR (r18 hM))]; decide))
#print axioms law_LR_MR

theorem law_LR_RE (_n t : B) (hR : R t) (hE : E t) : R (L t) := by
  exact (primeSmall (L t) (by change common t.val ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change common t.val ≠ 4; rw [(onlyTwo hR hE)]; decide))
#print axioms law_LR_RE

theorem bad_LR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L t)) := by
  intro f
  have fail : ¬ R (L ⟨3, by decide⟩) := fun h => incompatible h (show C (L ⟨3, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_LR_GHXRO

theorem bad_LR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L t)) := by
  intro f
  have fail : ¬ R (L ⟨4, by decide⟩) := fun h => incompatible h (show C (L ⟨4, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_LR_GHMEWC

theorem bad_LR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L t)) := by
  intro f
  have fail : ¬ R (L ⟨9, by decide⟩) := fun h => incompatible h (show C (L ⟨9, by decide⟩) from ⟨2, by decide, by decide, by decide⟩)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_LR_GHXOWC

theorem law_LE_nil (_n t : B) : E (L t) := by
  exact (r18 (lcmAll t))
#print axioms law_LE_nil

theorem bad_LO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L t)) := by
  intro f
  have fail : ¬ O (L ⟨2, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_LO_GMRE

theorem bad_LO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L t)) := by
  intro f
  have fail : ¬ O (L ⟨3, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_LO_GHXRO

theorem bad_LO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L t)) := by
  intro f
  have fail : ¬ O (L ⟨4, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_LO_GHMEWC

theorem bad_LO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L t)) := by
  intro f
  have fail : ¬ O (L ⟨9, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_LO_GHXOWC

theorem bad_LW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L t)) := by
  intro f
  have fail : ¬ W (L ⟨2, by decide⟩) := nonsquare (L ⟨2, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_LW_GMRE

theorem bad_LW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L t)) := by
  intro f
  have fail : ¬ W (L ⟨3, by decide⟩) := nonsquare (L ⟨3, by decide⟩) 2 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_LW_GHXRO

theorem bad_LW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L t)) := by
  intro f
  have fail : ¬ W (L ⟨4, by decide⟩) := nonsquare (L ⟨4, by decide⟩) 3 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_LW_GHMEWC

theorem bad_LW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L t)) := by
  intro f
  have fail : ¬ W (L ⟨9, by decide⟩) := nonsquare (L ⟨9, by decide⟩) 50 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_LW_GHXOWC

theorem law_LC_H (n t : B) (hH : H n t) : C (L t) := by
  exact (r27 (r18 (lcmAll t)) (r08 hH))
#print axioms law_LC_H

theorem law_LC_X (n t : B) (hX : X n t) : C (L t) := by
  exact (r27 (r18 (lcmAll t)) (r08 (noneLarge hX)))
#print axioms law_LC_X

theorem law_LC_O (_n t : B) (hO : O t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (oddBig hO) (show t.val ≤ (L t).val from allLarge (lcmAll t))))
#print axioms law_LC_O

theorem law_LC_W (_n t : B) (hW : W t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (compBig (r26 hW)) (show t.val ≤ (L t).val from allLarge (lcmAll t))))
#print axioms law_LC_W

theorem law_LC_C (_n t : B) (hC : C t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (L t).val from allLarge (lcmAll t))))
#print axioms law_LC_C

theorem bad_LC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L t)) := by
  intro f
  have fail : ¬ C (L ⟨2, by decide⟩) := fun h => incompatible (primeSmall (L ⟨2, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_LC_GMRE

theorem law_PG_X (n t : B) (hX : X n t) : G n (P t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_PG_X

theorem law_PG_GR (n t : B) (hG : G n t) (hR : R t) : G n (P t) := by
  exact (show G n (P t) from by rw [primeFix hR]; exact hG)
#print axioms law_PG_GR

theorem law_PG_HR (n t : B) (hH : H n t) (hR : R t) : G n (P t) := by
  exact (show G n (P t) from by rw [primeFix hR]; exact (r09 hH))
#print axioms law_PG_HR

theorem law_PG_MR (n t : B) (hM : M n t) (hR : R t) : G n (P t) := by
  exact (show G n (P t) from by rw [primeFix hR]; exact (allLarge hM))
#print axioms law_PG_MR

theorem bad_PG_RE : ¬ (∀ n t : B, R t → E t → G n (P t)) := by
  intro f
  have fail : ¬ G ⟨3, by decide⟩ (P ⟨2, by decide⟩) := by unfold G; decide
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_PG_RE

theorem bad_PG_RO : ¬ (∀ n t : B, R t → O t → G n (P t)) := by
  intro f
  have fail : ¬ G ⟨4, by decide⟩ (P ⟨3, by decide⟩) := by unfold G; decide
  exact fail (f ⟨4, by decide⟩ ⟨3, by decide⟩ at_R_4_3 at_O_4_3)
#print axioms bad_PG_RO

theorem at_G_3_36 : G ⟨3, by decide⟩ ⟨36, by decide⟩ := (by unfold G; decide)
#print axioms at_G_3_36

theorem at_H_3_36 : H ⟨3, by decide⟩ ⟨36, by decide⟩ := (by unfold H; decide)
#print axioms at_H_3_36

theorem at_M_3_36 : M ⟨3, by decide⟩ ⟨36, by decide⟩ := (by intro d a b; change d ≤ 3 at b; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide)
#print axioms at_M_3_36

theorem at_E_3_36 : E ⟨36, by decide⟩ := (by unfold E; decide)
#print axioms at_E_3_36

theorem at_W_3_36 : W ⟨36, by decide⟩ := ⟨6, by decide⟩
#print axioms at_W_3_36

theorem at_C_3_36 : C ⟨36, by decide⟩ := ⟨2, by decide, by decide, by decide⟩
#print axioms at_C_3_36

theorem bad_PG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P t)) := by
  intro f
  have fail : ¬ G ⟨3, by decide⟩ (P ⟨36, by decide⟩) := by unfold G; decide
  exact fail (f ⟨3, by decide⟩ ⟨36, by decide⟩ at_G_3_36 at_H_3_36 at_M_3_36 at_E_3_36 at_W_3_36 at_C_3_36)
#print axioms bad_PG_GHMEWC

theorem at_G_4_9 : G ⟨4, by decide⟩ ⟨9, by decide⟩ := (by unfold G; decide)
#print axioms at_G_4_9

theorem at_H_4_9 : H ⟨4, by decide⟩ ⟨9, by decide⟩ := (by unfold H; decide)
#print axioms at_H_4_9

theorem at_O_4_9 : O ⟨9, by decide⟩ := (by unfold O; decide)
#print axioms at_O_4_9

theorem at_W_4_9 : W ⟨9, by decide⟩ := ⟨3, by decide⟩
#print axioms at_W_4_9

theorem at_C_4_9 : C ⟨9, by decide⟩ := ⟨3, by decide, by decide, by decide⟩
#print axioms at_C_4_9

theorem bad_PG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P t)) := by
  intro f
  have fail : ¬ G ⟨4, by decide⟩ (P ⟨9, by decide⟩) := by unfold G; decide
  exact fail (f ⟨4, by decide⟩ ⟨9, by decide⟩ at_G_4_9 at_H_4_9 at_O_4_9 at_W_4_9 at_C_4_9)
#print axioms bad_PG_GHOWC

theorem law_PH_X (n t : B) (hX : X n t) : H n (P t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_PH_X

theorem law_PH_HR (n t : B) (hH : H n t) (hR : R t) : H n (P t) := by
  exact (show H n (P t) from by rw [primeFix hR]; exact hH)
#print axioms law_PH_HR

theorem bad_PH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P t)) := by
  intro f
  have fail : ¬ H ⟨2, by decide⟩ (P ⟨2, by decide⟩) := by unfold H; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_PH_GMRE

theorem bad_PH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P t)) := by
  intro f
  have fail : ¬ H ⟨3, by decide⟩ (P ⟨3, by decide⟩) := by unfold H; decide
  exact fail (f ⟨3, by decide⟩ ⟨3, by decide⟩ at_G_3_3 at_R_3_3 at_O_3_3)
#print axioms bad_PH_GRO

theorem bad_PH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P t)) := by
  intro f
  have fail : ¬ H ⟨2, by decide⟩ (P ⟨4, by decide⟩) := by unfold H; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_PH_GHMEWC

theorem bad_PH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P t)) := by
  intro f
  have fail : ¬ H ⟨3, by decide⟩ (P ⟨9, by decide⟩) := by unfold H; decide
  exact fail (f ⟨3, by decide⟩ ⟨9, by decide⟩ at_G_3_9 at_H_3_9 at_O_3_9 at_W_3_9 at_C_3_9)
#print axioms bad_PH_GHOWC

theorem law_PM_MR (n t : B) (hM : M n t) (hR : R t) : M n (P t) := by
  exact (show M n (P t) from by rw [primeFix hR]; exact hM)
#print axioms law_PM_MR

theorem law_PM_GRE (n t : B) (hG : G n t) (hR : R t) (hE : E t) : M n (P t) := by
  exact (show M n (P t) from by rw [primeFix hR]; exact (twoAll (show n.val = 2 from by have h : n.val ≤ _ := hG; have := n.property; have := (onlyTwo hR hE); omega) (onlyTwo hR hE)))
#print axioms law_PM_GRE

theorem bad_PM_RE : ¬ (∀ n t : B, R t → E t → M n (P t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (P ⟨2, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨2, by decide⟩ at_R_3_2 at_E_3_2)
#print axioms bad_PM_RE

theorem bad_PM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P t)) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ (P ⟨3, by decide⟩) := fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_PM_GHXRO

theorem bad_PM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P t)) := by
  intro f
  have fail : ¬ M ⟨3, by decide⟩ (P ⟨36, by decide⟩) := fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact fail (f ⟨3, by decide⟩ ⟨36, by decide⟩ at_G_3_36 at_H_3_36 at_M_3_36 at_E_3_36 at_W_3_36 at_C_3_36)
#print axioms bad_PM_GHMEWC

theorem bad_PM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P t)) := by
  intro f
  have fail : ¬ M ⟨2, by decide⟩ (P ⟨9, by decide⟩) := fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_PM_GHXOWC

theorem law_PX_X (n t : B) (hX : X n t) : X n (P t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_PX_X

theorem law_PX_HR (n t : B) (hH : H n t) (hR : R t) : X n (P t) := by
  exact (show X n (P t) from by rw [primeFix hR]; exact (primeAbove hH hR))
#print axioms law_PX_HR

theorem bad_PX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (P ⟨2, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_PX_GMRE

theorem bad_PX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P t)) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ (P ⟨3, by decide⟩) := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨3, by decide⟩ at_G_3_3 at_R_3_3 at_O_3_3)
#print axioms bad_PX_GRO

theorem bad_PX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P t)) := by
  intro f
  have fail : ¬ X ⟨2, by decide⟩ (P ⟨4, by decide⟩) := fun h => h 2 (by decide) (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_PX_GHMEWC

theorem bad_PX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P t)) := by
  intro f
  have fail : ¬ X ⟨3, by decide⟩ (P ⟨9, by decide⟩) := fun h => h 3 (by decide) (by decide) (by decide)
  exact fail (f ⟨3, by decide⟩ ⟨9, by decide⟩ at_G_3_9 at_H_3_9 at_O_3_9 at_W_3_9 at_C_3_9)
#print axioms bad_PX_GHOWC

theorem law_PR_nil (_n t : B) : R (P t) := by
  exact (r16 t)
#print axioms law_PR_nil

theorem law_PE_M (n t : B) (hM : M n t) : E (P t) := by
  exact (show E (P t) from by unfold E; rw [leastEven (r18 hM)])
#print axioms law_PE_M

theorem law_PE_E (_n t : B) (hE : E t) : E (P t) := by
  exact (show E (P t) from by unfold E; rw [leastEven hE])
#print axioms law_PE_E

theorem bad_PE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P t)) := by
  intro f
  have fail : ¬ E (P ⟨3, by decide⟩) := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_PE_GHXRO

theorem bad_PE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P t)) := by
  intro f
  have fail : ¬ E (P ⟨9, by decide⟩) := by unfold E; decide
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_PE_GHXOWC

theorem law_PO_X (n t : B) (hX : X n t) : O (P t) := by
  exact (leastOdd (r23 hX))
#print axioms law_PO_X

theorem law_PO_HR (n t : B) (hH : H n t) (hR : R t) : O (P t) := by
  exact (leastOdd (r23 (primeAbove hH hR)))
#print axioms law_PO_HR

theorem law_PO_O (_n t : B) (hO : O t) : O (P t) := by
  exact (leastOdd hO)
#print axioms law_PO_O

theorem bad_PO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P t)) := by
  intro f
  have fail : ¬ O (P ⟨2, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_PO_GMRE

theorem bad_PO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P t)) := by
  intro f
  have fail : ¬ O (P ⟨4, by decide⟩) := by unfold O; decide
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_PO_GHMEWC

theorem bad_PW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P t)) := by
  intro f
  have fail : ¬ W (P ⟨2, by decide⟩) := nonsquare (P ⟨2, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_PW_GMRE

theorem bad_PW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P t)) := by
  intro f
  have fail : ¬ W (P ⟨3, by decide⟩) := nonsquare (P ⟨3, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_PW_GHXRO

theorem bad_PW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P t)) := by
  intro f
  have fail : ¬ W (P ⟨4, by decide⟩) := nonsquare (P ⟨4, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_PW_GHMEWC

theorem bad_PW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P t)) := by
  intro f
  have fail : ¬ W (P ⟨9, by decide⟩) := nonsquare (P ⟨9, by decide⟩) 1 (by decide) (by decide)
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_PW_GHXOWC

theorem bad_PC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P t)) := by
  intro f
  have fail : ¬ C (P ⟨2, by decide⟩) := fun h => incompatible (primeSmall (P ⟨2, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨2, by decide⟩ at_G_2_2 at_M_2_2 at_R_2_2 at_E_2_2)
#print axioms bad_PC_GMRE

theorem bad_PC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P t)) := by
  intro f
  have fail : ¬ C (P ⟨3, by decide⟩) := fun h => incompatible (primeSmall (P ⟨3, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨3, by decide⟩ at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms bad_PC_GHXRO

theorem bad_PC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P t)) := by
  intro f
  have fail : ¬ C (P ⟨4, by decide⟩) := fun h => incompatible (primeSmall (P ⟨4, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨4, by decide⟩ at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms bad_PC_GHMEWC

theorem bad_PC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P t)) := by
  intro f
  have fail : ¬ C (P ⟨9, by decide⟩) := fun h => incompatible (primeSmall (P ⟨9, by decide⟩) (by decide) (by decide)) h
  exact fail (f ⟨2, by decide⟩ ⟨9, by decide⟩ at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms bad_PC_GHXOWC

end ProofNodes
