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
set_option maxRecDepth 4096

theorem restore_3 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hX0 : X n t) : G n t := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  exact hG0
#print axioms restore_3

theorem restore_5 (k14 : ∀ _n t : B, W t → C t) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hM0 : M n t) (hW0 : W t) : H n t := by
  have hC0 : C t := k14 n t hW0
  have hH0 : H n t := k6 n t hM0 hC0
  exact hH0
#print axioms restore_5

theorem restore_11 (k8 : ∀ n t : B, H n t → R t → X n t) (k10 : ∀ n t : B, X n t → O t) (n t : B) (hH0 : H n t) (hR0 : R t) : O t := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hO0 : O t := k10 n t hX0
  exact hO0
#print axioms restore_11

theorem restore_12 (k9 : ∀ n t : B, M n t → E t) (k13 : ∀ n t : B, H n t → E t → C t) (n t : B) (hH0 : H n t) (hM0 : M n t) : C t := by
  have hE0 : E t := k9 n t hM0
  have hC0 : C t := k13 n t hH0 hE0
  exact hC0
#print axioms restore_12

theorem restore_15 (k19 : ∀ n t : B, G n t → H n (S t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hG0 : G n t) : G n (S t) := by
  have hH1 : H n (S t) := k19 n t hG0
  have hG1 : G n (S t) := k1 n (S t) hH1
  exact hG1
#print axioms restore_15

theorem restore_16 (k1 : ∀ n t : B, H n t → G n t) (k19 : ∀ n t : B, G n t → H n (S t)) (n t : B) (hH0 : H n t) : G n (S t) := by
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (S t) := k19 n t hG0
  have hG1 : G n (S t) := k1 n (S t) hH1
  exact hG1
#print axioms restore_16

theorem restore_17 (k2 : ∀ n t : B, M n t → G n t) (k19 : ∀ n t : B, G n t → H n (S t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hM0 : M n t) : G n (S t) := by
  have hG0 : G n t := k2 n t hM0
  have hH1 : H n (S t) := k19 n t hG0
  have hG1 : G n (S t) := k1 n (S t) hH1
  exact hG1
#print axioms restore_17

theorem restore_18 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k19 : ∀ n t : B, G n t → H n (S t)) (n t : B) (hX0 : X n t) : G n (S t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (S t) := k19 n t hG0
  have hG1 : G n (S t) := k1 n (S t) hH1
  exact hG1
#print axioms restore_18

theorem restore_20 (k1 : ∀ n t : B, H n t → G n t) (k19 : ∀ n t : B, G n t → H n (S t)) (n t : B) (hH0 : H n t) : H n (S t) := by
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (S t) := k19 n t hG0
  exact hH1
#print axioms restore_20

theorem restore_21 (k2 : ∀ n t : B, M n t → G n t) (k19 : ∀ n t : B, G n t → H n (S t)) (n t : B) (hM0 : M n t) : H n (S t) := by
  have hG0 : G n t := k2 n t hM0
  have hH1 : H n (S t) := k19 n t hG0
  exact hH1
#print axioms restore_21

theorem restore_22 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k19 : ∀ n t : B, G n t → H n (S t)) (n t : B) (hX0 : X n t) : H n (S t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (S t) := k19 n t hG0
  exact hH1
#print axioms restore_22

theorem restore_24 (k7 : ∀ n t : B, G n t → R t → E t → M n t) (k23 : ∀ n t : B, M n t → X n (S t)) (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S t) := by
  have hM0 : M n t := k7 n t hG0 hR0 hE0
  have hX1 : X n (S t) := k23 n t hM0
  exact hX1
#print axioms restore_24

theorem restore_25 (k9 : ∀ n t : B, M n t → E t) (k26 : ∀ _n t : B, R t → E t → R (S t)) (n t : B) (hM0 : M n t) (hR0 : R t) : R (S t) := by
  have hE0 : E t := k9 n t hM0
  have hR1 : R (S t) := k26 n t hR0 hE0
  exact hR1
#print axioms restore_25

theorem restore_27 (k10 : ∀ n t : B, X n t → O t) (k29 : ∀ _n t : B, O t → E (S t)) (n t : B) (hX0 : X n t) : E (S t) := by
  have hO0 : O t := k10 n t hX0
  have hE1 : E (S t) := k29 n t hO0
  exact hE1
#print axioms restore_27

theorem restore_28 (k8 : ∀ n t : B, H n t → R t → X n t) (k10 : ∀ n t : B, X n t → O t) (k29 : ∀ _n t : B, O t → E (S t)) (n t : B) (hH0 : H n t) (hR0 : R t) : E (S t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hO0 : O t := k10 n t hX0
  have hE1 : E (S t) := k29 n t hO0
  exact hE1
#print axioms restore_28

theorem restore_30 (k9 : ∀ n t : B, M n t → E t) (k31 : ∀ _n t : B, E t → O (S t)) (n t : B) (hM0 : M n t) : O (S t) := by
  have hE0 : E t := k9 n t hM0
  have hO1 : O (S t) := k31 n t hE0
  exact hO1
#print axioms restore_30

theorem restore_32 (k10 : ∀ n t : B, X n t → O t) (k34 : ∀ _n t : B, O t → C (S t)) (n t : B) (hX0 : X n t) : C (S t) := by
  have hO0 : O t := k10 n t hX0
  have hC1 : C (S t) := k34 n t hO0
  exact hC1
#print axioms restore_32

theorem restore_33 (k8 : ∀ n t : B, H n t → R t → X n t) (k10 : ∀ n t : B, X n t → O t) (k34 : ∀ _n t : B, O t → C (S t)) (n t : B) (hH0 : H n t) (hR0 : R t) : C (S t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hO0 : O t := k10 n t hX0
  have hC1 : C (S t) := k34 n t hO0
  exact hC1
#print axioms restore_33

theorem restore_35 (k39 : ∀ n t : B, G n t → H n (D t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hG0 : G n t) : G n (D t) := by
  have hH1 : H n (D t) := k39 n t hG0
  have hG1 : G n (D t) := k1 n (D t) hH1
  exact hG1
#print axioms restore_35

theorem restore_36 (k1 : ∀ n t : B, H n t → G n t) (k39 : ∀ n t : B, G n t → H n (D t)) (n t : B) (hH0 : H n t) : G n (D t) := by
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (D t) := k39 n t hG0
  have hG1 : G n (D t) := k1 n (D t) hH1
  exact hG1
#print axioms restore_36

theorem restore_37 (k2 : ∀ n t : B, M n t → G n t) (k39 : ∀ n t : B, G n t → H n (D t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hM0 : M n t) : G n (D t) := by
  have hG0 : G n t := k2 n t hM0
  have hH1 : H n (D t) := k39 n t hG0
  have hG1 : G n (D t) := k1 n (D t) hH1
  exact hG1
#print axioms restore_37

theorem restore_38 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k39 : ∀ n t : B, G n t → H n (D t)) (n t : B) (hX0 : X n t) : G n (D t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (D t) := k39 n t hG0
  have hG1 : G n (D t) := k1 n (D t) hH1
  exact hG1
#print axioms restore_38

theorem restore_40 (k1 : ∀ n t : B, H n t → G n t) (k39 : ∀ n t : B, G n t → H n (D t)) (n t : B) (hH0 : H n t) : H n (D t) := by
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (D t) := k39 n t hG0
  exact hH1
#print axioms restore_40

theorem restore_41 (k2 : ∀ n t : B, M n t → G n t) (k39 : ∀ n t : B, G n t → H n (D t)) (n t : B) (hM0 : M n t) : H n (D t) := by
  have hG0 : G n t := k2 n t hM0
  have hH1 : H n (D t) := k39 n t hG0
  exact hH1
#print axioms restore_41

theorem restore_42 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k39 : ∀ n t : B, G n t → H n (D t)) (n t : B) (hX0 : X n t) : H n (D t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (D t) := k39 n t hG0
  exact hH1
#print axioms restore_42

theorem restore_44 (k7 : ∀ n t : B, G n t → R t → E t → M n t) (k43 : ∀ n t : B, M n t → M n (D t)) (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D t) := by
  have hM0 : M n t := k7 n t hG0 hR0 hE0
  have hM1 : M n (D t) := k43 n t hM0
  exact hM1
#print axioms restore_44

theorem restore_46 (k9 : ∀ n t : B, M n t → E t) (k47 : ∀ _n t : B, R t → E t → W (D t)) (n t : B) (hM0 : M n t) (hR0 : R t) : W (D t) := by
  have hE0 : E t := k9 n t hM0
  have hW1 : W (D t) := k47 n t hR0 hE0
  exact hW1
#print axioms restore_46

theorem restore_49 (k53 : ∀ n t : B, G n t → H n (Q t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hG0 : G n t) : G n (Q t) := by
  have hH1 : H n (Q t) := k53 n t hG0
  have hG1 : G n (Q t) := k1 n (Q t) hH1
  exact hG1
#print axioms restore_49

theorem restore_50 (k1 : ∀ n t : B, H n t → G n t) (k53 : ∀ n t : B, G n t → H n (Q t)) (n t : B) (hH0 : H n t) : G n (Q t) := by
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (Q t) := k53 n t hG0
  have hG1 : G n (Q t) := k1 n (Q t) hH1
  exact hG1
#print axioms restore_50

theorem restore_51 (k2 : ∀ n t : B, M n t → G n t) (k53 : ∀ n t : B, G n t → H n (Q t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hM0 : M n t) : G n (Q t) := by
  have hG0 : G n t := k2 n t hM0
  have hH1 : H n (Q t) := k53 n t hG0
  have hG1 : G n (Q t) := k1 n (Q t) hH1
  exact hG1
#print axioms restore_51

theorem restore_52 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k53 : ∀ n t : B, G n t → H n (Q t)) (n t : B) (hX0 : X n t) : G n (Q t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (Q t) := k53 n t hG0
  have hG1 : G n (Q t) := k1 n (Q t) hH1
  exact hG1
#print axioms restore_52

theorem restore_54 (k1 : ∀ n t : B, H n t → G n t) (k53 : ∀ n t : B, G n t → H n (Q t)) (n t : B) (hH0 : H n t) : H n (Q t) := by
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (Q t) := k53 n t hG0
  exact hH1
#print axioms restore_54

theorem restore_55 (k2 : ∀ n t : B, M n t → G n t) (k53 : ∀ n t : B, G n t → H n (Q t)) (n t : B) (hM0 : M n t) : H n (Q t) := by
  have hG0 : G n t := k2 n t hM0
  have hH1 : H n (Q t) := k53 n t hG0
  exact hH1
#print axioms restore_55

theorem restore_56 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k53 : ∀ n t : B, G n t → H n (Q t)) (n t : B) (hX0 : X n t) : H n (Q t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hH1 : H n (Q t) := k53 n t hG0
  exact hH1
#print axioms restore_56

theorem restore_58 (k7 : ∀ n t : B, G n t → R t → E t → M n t) (k57 : ∀ n t : B, M n t → M n (Q t)) (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q t) := by
  have hM0 : M n t := k7 n t hG0 hR0 hE0
  have hM1 : M n (Q t) := k57 n t hM0
  exact hM1
#print axioms restore_58

theorem restore_60 (k8 : ∀ n t : B, H n t → R t → X n t) (k59 : ∀ n t : B, X n t → X n (Q t)) (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hX1 : X n (Q t) := k59 n t hX0
  exact hX1
#print axioms restore_60

theorem restore_61 (k9 : ∀ n t : B, M n t → E t) (k62 : ∀ _n t : B, E t → E (Q t)) (n t : B) (hM0 : M n t) : E (Q t) := by
  have hE0 : E t := k9 n t hM0
  have hE1 : E (Q t) := k62 n t hE0
  exact hE1
#print axioms restore_61

theorem restore_63 (k10 : ∀ n t : B, X n t → O t) (k65 : ∀ _n t : B, O t → O (Q t)) (n t : B) (hX0 : X n t) : O (Q t) := by
  have hO0 : O t := k10 n t hX0
  have hO1 : O (Q t) := k65 n t hO0
  exact hO1
#print axioms restore_63

theorem restore_64 (k8 : ∀ n t : B, H n t → R t → X n t) (k10 : ∀ n t : B, X n t → O t) (k65 : ∀ _n t : B, O t → O (Q t)) (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hO0 : O t := k10 n t hX0
  have hO1 : O (Q t) := k65 n t hO0
  exact hO1
#print axioms restore_64

theorem restore_67 (k66 : ∀ _n t : B, W (Q t)) (k14 : ∀ _n t : B, W t → C t) (n t : B) : C (Q t) := by
  have hW1 : W (Q t) := k66 n t
  have hC1 : C (Q t) := k14 n (Q t) hW1
  exact hC1
#print axioms restore_67

theorem restore_68 (k79 : ∀ n t : B, G n t → M n (F t)) (k2 : ∀ n t : B, M n t → G n t) (n t : B) (hG0 : G n t) : G n (F t) := by
  have hM1 : M n (F t) := k79 n t hG0
  have hG1 : G n (F t) := k2 n (F t) hM1
  exact hG1
#print axioms restore_68

theorem restore_69 (k72 : ∀ n t : B, H n t → H n (F t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hH0 : H n t) : G n (F t) := by
  have hH1 : H n (F t) := k72 n t hH0
  have hG1 : G n (F t) := k1 n (F t) hH1
  exact hG1
#print axioms restore_69

theorem restore_70 (k2 : ∀ n t : B, M n t → G n t) (k79 : ∀ n t : B, G n t → M n (F t)) (n t : B) (hM0 : M n t) : G n (F t) := by
  have hG0 : G n t := k2 n t hM0
  have hM1 : M n (F t) := k79 n t hG0
  have hG1 : G n (F t) := k2 n (F t) hM1
  exact hG1
#print axioms restore_70

theorem restore_71 (k4 : ∀ n t : B, X n t → H n t) (k72 : ∀ n t : B, H n t → H n (F t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hX0 : X n t) : G n (F t) := by
  have hH0 : H n t := k4 n t hX0
  have hH1 : H n (F t) := k72 n t hH0
  have hG1 : G n (F t) := k1 n (F t) hH1
  exact hG1
#print axioms restore_71

theorem restore_73 (k4 : ∀ n t : B, X n t → H n t) (k72 : ∀ n t : B, H n t → H n (F t)) (n t : B) (hX0 : X n t) : H n (F t) := by
  have hH0 : H n t := k4 n t hX0
  have hH1 : H n (F t) := k72 n t hH0
  exact hH1
#print axioms restore_73

theorem restore_74 (k79 : ∀ n t : B, G n t → M n (F t)) (k88 : ∀ _n t : B, O t → C (F t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F t) := by
  have hM1 : M n (F t) := k79 n t hG0
  have hC1 : C (F t) := k88 n t hO0
  have hH1 : H n (F t) := k6 n (F t) hM1 hC1
  exact hH1
#print axioms restore_74

theorem restore_75 (k79 : ∀ n t : B, G n t → M n (F t)) (k14 : ∀ _n t : B, W t → C t) (k90 : ∀ _n t : B, C t → C (F t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F t) := by
  have hM1 : M n (F t) := k79 n t hG0
  have hC0 : C t := k14 n t hW0
  have hC1 : C (F t) := k90 n t hC0
  have hH1 : H n (F t) := k6 n (F t) hM1 hC1
  exact hH1
#print axioms restore_75

theorem restore_76 (k14 : ∀ _n t : B, W t → C t) (k6 : ∀ n t : B, M n t → C t → H n t) (k72 : ∀ n t : B, H n t → H n (F t)) (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F t) := by
  have hC0 : C t := k14 n t hW0
  have hH0 : H n t := k6 n t hM0 hC0
  have hH1 : H n (F t) := k72 n t hH0
  exact hH1
#print axioms restore_76

theorem restore_77 (k79 : ∀ n t : B, G n t → M n (F t)) (k90 : ∀ _n t : B, C t → C (F t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F t) := by
  have hM1 : M n (F t) := k79 n t hG0
  have hC1 : C (F t) := k90 n t hC0
  have hH1 : H n (F t) := k6 n (F t) hM1 hC1
  exact hH1
#print axioms restore_77

theorem restore_78 (k6 : ∀ n t : B, M n t → C t → H n t) (k72 : ∀ n t : B, H n t → H n (F t)) (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F t) := by
  have hH0 : H n t := k6 n t hM0 hC0
  have hH1 : H n (F t) := k72 n t hH0
  exact hH1
#print axioms restore_78

theorem restore_80 (k1 : ∀ n t : B, H n t → G n t) (k79 : ∀ n t : B, G n t → M n (F t)) (n t : B) (hH0 : H n t) : M n (F t) := by
  have hG0 : G n t := k1 n t hH0
  have hM1 : M n (F t) := k79 n t hG0
  exact hM1
#print axioms restore_80

theorem restore_81 (k2 : ∀ n t : B, M n t → G n t) (k79 : ∀ n t : B, G n t → M n (F t)) (n t : B) (hM0 : M n t) : M n (F t) := by
  have hG0 : G n t := k2 n t hM0
  have hM1 : M n (F t) := k79 n t hG0
  exact hM1
#print axioms restore_81

theorem restore_82 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k79 : ∀ n t : B, G n t → M n (F t)) (n t : B) (hX0 : X n t) : M n (F t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hM1 : M n (F t) := k79 n t hG0
  exact hM1
#print axioms restore_82

theorem restore_83 (k9 : ∀ n t : B, M n t → E t) (k84 : ∀ _n t : B, R t → E t → R (F t)) (n t : B) (hM0 : M n t) (hR0 : R t) : R (F t) := by
  have hE0 : E t := k9 n t hM0
  have hR1 : R (F t) := k84 n t hR0 hE0
  exact hR1
#print axioms restore_83

theorem restore_86 (k72 : ∀ n t : B, H n t → H n (F t)) (k85 : ∀ _n t : B, E (F t)) (k13 : ∀ n t : B, H n t → E t → C t) (n t : B) (hH0 : H n t) : C (F t) := by
  have hH1 : H n (F t) := k72 n t hH0
  have hE1 : E (F t) := k85 n t
  have hC1 : C (F t) := k13 n (F t) hH1 hE1
  exact hC1
#print axioms restore_86

theorem restore_87 (k10 : ∀ n t : B, X n t → O t) (k88 : ∀ _n t : B, O t → C (F t)) (n t : B) (hX0 : X n t) : C (F t) := by
  have hO0 : O t := k10 n t hX0
  have hC1 : C (F t) := k88 n t hO0
  exact hC1
#print axioms restore_87

theorem restore_89 (k14 : ∀ _n t : B, W t → C t) (k90 : ∀ _n t : B, C t → C (F t)) (n t : B) (hW0 : W t) : C (F t) := by
  have hC0 : C t := k14 n t hW0
  have hC1 : C (F t) := k90 n t hC0
  exact hC1
#print axioms restore_89

theorem restore_91 (k102 : ∀ n t : B, G n t → M n (L t)) (k2 : ∀ n t : B, M n t → G n t) (n t : B) (hG0 : G n t) : G n (L t) := by
  have hM1 : M n (L t) := k102 n t hG0
  have hG1 : G n (L t) := k2 n (L t) hM1
  exact hG1
#print axioms restore_91

theorem restore_92 (k95 : ∀ n t : B, H n t → H n (L t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hH0 : H n t) : G n (L t) := by
  have hH1 : H n (L t) := k95 n t hH0
  have hG1 : G n (L t) := k1 n (L t) hH1
  exact hG1
#print axioms restore_92

theorem restore_93 (k2 : ∀ n t : B, M n t → G n t) (k102 : ∀ n t : B, G n t → M n (L t)) (n t : B) (hM0 : M n t) : G n (L t) := by
  have hG0 : G n t := k2 n t hM0
  have hM1 : M n (L t) := k102 n t hG0
  have hG1 : G n (L t) := k2 n (L t) hM1
  exact hG1
#print axioms restore_93

theorem restore_94 (k4 : ∀ n t : B, X n t → H n t) (k95 : ∀ n t : B, H n t → H n (L t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hX0 : X n t) : G n (L t) := by
  have hH0 : H n t := k4 n t hX0
  have hH1 : H n (L t) := k95 n t hH0
  have hG1 : G n (L t) := k1 n (L t) hH1
  exact hG1
#print axioms restore_94

theorem restore_96 (k4 : ∀ n t : B, X n t → H n t) (k95 : ∀ n t : B, H n t → H n (L t)) (n t : B) (hX0 : X n t) : H n (L t) := by
  have hH0 : H n t := k4 n t hX0
  have hH1 : H n (L t) := k95 n t hH0
  exact hH1
#print axioms restore_96

theorem restore_97 (k102 : ∀ n t : B, G n t → M n (L t)) (k111 : ∀ _n t : B, O t → C (L t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L t) := by
  have hM1 : M n (L t) := k102 n t hG0
  have hC1 : C (L t) := k111 n t hO0
  have hH1 : H n (L t) := k6 n (L t) hM1 hC1
  exact hH1
#print axioms restore_97

theorem restore_98 (k102 : ∀ n t : B, G n t → M n (L t)) (k14 : ∀ _n t : B, W t → C t) (k113 : ∀ _n t : B, C t → C (L t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L t) := by
  have hM1 : M n (L t) := k102 n t hG0
  have hC0 : C t := k14 n t hW0
  have hC1 : C (L t) := k113 n t hC0
  have hH1 : H n (L t) := k6 n (L t) hM1 hC1
  exact hH1
#print axioms restore_98

theorem restore_99 (k14 : ∀ _n t : B, W t → C t) (k6 : ∀ n t : B, M n t → C t → H n t) (k95 : ∀ n t : B, H n t → H n (L t)) (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L t) := by
  have hC0 : C t := k14 n t hW0
  have hH0 : H n t := k6 n t hM0 hC0
  have hH1 : H n (L t) := k95 n t hH0
  exact hH1
#print axioms restore_99

theorem restore_100 (k102 : ∀ n t : B, G n t → M n (L t)) (k113 : ∀ _n t : B, C t → C (L t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L t) := by
  have hM1 : M n (L t) := k102 n t hG0
  have hC1 : C (L t) := k113 n t hC0
  have hH1 : H n (L t) := k6 n (L t) hM1 hC1
  exact hH1
#print axioms restore_100

theorem restore_101 (k6 : ∀ n t : B, M n t → C t → H n t) (k95 : ∀ n t : B, H n t → H n (L t)) (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L t) := by
  have hH0 : H n t := k6 n t hM0 hC0
  have hH1 : H n (L t) := k95 n t hH0
  exact hH1
#print axioms restore_101

theorem restore_103 (k1 : ∀ n t : B, H n t → G n t) (k102 : ∀ n t : B, G n t → M n (L t)) (n t : B) (hH0 : H n t) : M n (L t) := by
  have hG0 : G n t := k1 n t hH0
  have hM1 : M n (L t) := k102 n t hG0
  exact hM1
#print axioms restore_103

theorem restore_104 (k2 : ∀ n t : B, M n t → G n t) (k102 : ∀ n t : B, G n t → M n (L t)) (n t : B) (hM0 : M n t) : M n (L t) := by
  have hG0 : G n t := k2 n t hM0
  have hM1 : M n (L t) := k102 n t hG0
  exact hM1
#print axioms restore_104

theorem restore_105 (k4 : ∀ n t : B, X n t → H n t) (k1 : ∀ n t : B, H n t → G n t) (k102 : ∀ n t : B, G n t → M n (L t)) (n t : B) (hX0 : X n t) : M n (L t) := by
  have hH0 : H n t := k4 n t hX0
  have hG0 : G n t := k1 n t hH0
  have hM1 : M n (L t) := k102 n t hG0
  exact hM1
#print axioms restore_105

theorem restore_106 (k9 : ∀ n t : B, M n t → E t) (k107 : ∀ _n t : B, R t → E t → R (L t)) (n t : B) (hM0 : M n t) (hR0 : R t) : R (L t) := by
  have hE0 : E t := k9 n t hM0
  have hR1 : R (L t) := k107 n t hR0 hE0
  exact hR1
#print axioms restore_106

theorem restore_109 (k95 : ∀ n t : B, H n t → H n (L t)) (k108 : ∀ _n t : B, E (L t)) (k13 : ∀ n t : B, H n t → E t → C t) (n t : B) (hH0 : H n t) : C (L t) := by
  have hH1 : H n (L t) := k95 n t hH0
  have hE1 : E (L t) := k108 n t
  have hC1 : C (L t) := k13 n (L t) hH1 hE1
  exact hC1
#print axioms restore_109

theorem restore_110 (k10 : ∀ n t : B, X n t → O t) (k111 : ∀ _n t : B, O t → C (L t)) (n t : B) (hX0 : X n t) : C (L t) := by
  have hO0 : O t := k10 n t hX0
  have hC1 : C (L t) := k111 n t hO0
  exact hC1
#print axioms restore_110

theorem restore_112 (k14 : ∀ _n t : B, W t → C t) (k113 : ∀ _n t : B, C t → C (L t)) (n t : B) (hW0 : W t) : C (L t) := by
  have hC0 : C t := k14 n t hW0
  have hC1 : C (L t) := k113 n t hC0
  exact hC1
#print axioms restore_112

theorem restore_114 (k118 : ∀ n t : B, X n t → H n (P t)) (k1 : ∀ n t : B, H n t → G n t) (n t : B) (hX0 : X n t) : G n (P t) := by
  have hH1 : H n (P t) := k118 n t hX0
  have hG1 : G n (P t) := k1 n (P t) hH1
  exact hG1
#print axioms restore_114

theorem restore_116 (k1 : ∀ n t : B, H n t → G n t) (k115 : ∀ n t : B, G n t → R t → G n (P t)) (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P t) := by
  have hG0 : G n t := k1 n t hH0
  have hG1 : G n (P t) := k115 n t hG0 hR0
  exact hG1
#print axioms restore_116

theorem restore_117 (k2 : ∀ n t : B, M n t → G n t) (k115 : ∀ n t : B, G n t → R t → G n (P t)) (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P t) := by
  have hG0 : G n t := k2 n t hM0
  have hG1 : G n (P t) := k115 n t hG0 hR0
  exact hG1
#print axioms restore_117

theorem restore_119 (k8 : ∀ n t : B, H n t → R t → X n t) (k118 : ∀ n t : B, X n t → H n (P t)) (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hH1 : H n (P t) := k118 n t hX0
  exact hH1
#print axioms restore_119

theorem restore_120 (k2 : ∀ n t : B, M n t → G n t) (k115 : ∀ n t : B, G n t → R t → G n (P t)) (k124 : ∀ _n t : B, R (P t)) (k9 : ∀ n t : B, M n t → E t) (k126 : ∀ _n t : B, E t → E (P t)) (k7 : ∀ n t : B, G n t → R t → E t → M n t) (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P t) := by
  have hG0 : G n t := k2 n t hM0
  have hG1 : G n (P t) := k115 n t hG0 hR0
  have hR1 : R (P t) := k124 n t
  have hE0 : E t := k9 n t hM0
  have hE1 : E (P t) := k126 n t hE0
  have hM1 : M n (P t) := k7 n (P t) hG1 hR1 hE1
  exact hM1
#print axioms restore_120

theorem restore_121 (k115 : ∀ n t : B, G n t → R t → G n (P t)) (k124 : ∀ _n t : B, R (P t)) (k126 : ∀ _n t : B, E t → E (P t)) (k7 : ∀ n t : B, G n t → R t → E t → M n t) (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P t) := by
  have hG1 : G n (P t) := k115 n t hG0 hR0
  have hR1 : R (P t) := k124 n t
  have hE1 : E (P t) := k126 n t hE0
  have hM1 : M n (P t) := k7 n (P t) hG1 hR1 hE1
  exact hM1
#print axioms restore_121

theorem restore_122 (k118 : ∀ n t : B, X n t → H n (P t)) (k124 : ∀ _n t : B, R (P t)) (k8 : ∀ n t : B, H n t → R t → X n t) (n t : B) (hX0 : X n t) : X n (P t) := by
  have hH1 : H n (P t) := k118 n t hX0
  have hR1 : R (P t) := k124 n t
  have hX1 : X n (P t) := k8 n (P t) hH1 hR1
  exact hX1
#print axioms restore_122

theorem restore_123 (k8 : ∀ n t : B, H n t → R t → X n t) (k118 : ∀ n t : B, X n t → H n (P t)) (k124 : ∀ _n t : B, R (P t)) (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hH1 : H n (P t) := k118 n t hX0
  have hR1 : R (P t) := k124 n t
  have hX1 : X n (P t) := k8 n (P t) hH1 hR1
  exact hX1
#print axioms restore_123

theorem restore_125 (k9 : ∀ n t : B, M n t → E t) (k126 : ∀ _n t : B, E t → E (P t)) (n t : B) (hM0 : M n t) : E (P t) := by
  have hE0 : E t := k9 n t hM0
  have hE1 : E (P t) := k126 n t hE0
  exact hE1
#print axioms restore_125

theorem restore_127 (k10 : ∀ n t : B, X n t → O t) (k129 : ∀ _n t : B, O t → O (P t)) (n t : B) (hX0 : X n t) : O (P t) := by
  have hO0 : O t := k10 n t hX0
  have hO1 : O (P t) := k129 n t hO0
  exact hO1
#print axioms restore_127

theorem restore_128 (k8 : ∀ n t : B, H n t → R t → X n t) (k10 : ∀ n t : B, X n t → O t) (k129 : ∀ _n t : B, O t → O (P t)) (n t : B) (hH0 : H n t) (hR0 : R t) : O (P t) := by
  have hX0 : X n t := k8 n t hH0 hR0
  have hO0 : O t := k10 n t hX0
  have hO1 : O (P t) := k129 n t hO0
  exact hO1
#print axioms restore_128

theorem swap_72 (k1 : ∀ n t : B, H n t → G n t) (k79 : ∀ n t : B, G n t → M n (F t)) (k86 : ∀ n t : B, H n t → C (F t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hH0 : H n t) : H n (F t) := by
  have hG0 : G n t := k1 n t hH0
  have hM1 : M n (F t) := k79 n t hG0
  have hC1 : C (F t) := k86 n t hH0
  have hH1 : H n (F t) := k6 n (F t) hM1 hC1
  exact hH1
#print axioms swap_72

theorem swap_86 (k72 : ∀ n t : B, H n t → H n (F t)) (k85 : ∀ _n t : B, E (F t)) (k13 : ∀ n t : B, H n t → E t → C t) (n t : B) (hH0 : H n t) : C (F t) := by
  have hH1 : H n (F t) := k72 n t hH0
  have hE1 : E (F t) := k85 n t
  have hC1 : C (F t) := k13 n (F t) hH1 hE1
  exact hC1
#print axioms swap_86

theorem swap_95 (k1 : ∀ n t : B, H n t → G n t) (k102 : ∀ n t : B, G n t → M n (L t)) (k109 : ∀ n t : B, H n t → C (L t)) (k6 : ∀ n t : B, M n t → C t → H n t) (n t : B) (hH0 : H n t) : H n (L t) := by
  have hG0 : G n t := k1 n t hH0
  have hM1 : M n (L t) := k102 n t hG0
  have hC1 : C (L t) := k109 n t hH0
  have hH1 : H n (L t) := k6 n (L t) hM1 hC1
  exact hH1
#print axioms swap_95

theorem swap_109 (k95 : ∀ n t : B, H n t → H n (L t)) (k108 : ∀ _n t : B, E (L t)) (k13 : ∀ n t : B, H n t → E t → C t) (n t : B) (hH0 : H n t) : C (L t) := by
  have hH1 : H n (L t) := k95 n t hH0
  have hE1 : E (L t) := k108 n t
  have hC1 : C (L t) := k13 n (L t) hH1 hE1
  exact hC1
#print axioms swap_109

theorem swap_118 (k122 : ∀ n t : B, X n t → X n (P t)) (k4 : ∀ n t : B, X n t → H n t) (n t : B) (hX0 : X n t) : H n (P t) := by
  have hX1 : X n (P t) := k122 n t hX0
  have hH1 : H n (P t) := k4 n (P t) hX1
  exact hH1
#print axioms swap_118

theorem swap_122 (k118 : ∀ n t : B, X n t → H n (P t)) (k124 : ∀ _n t : B, R (P t)) (k8 : ∀ n t : B, H n t → R t → X n t) (n t : B) (hX0 : X n t) : X n (P t) := by
  have hH1 : H n (P t) := k118 n t hX0
  have hR1 : R (P t) := k124 n t
  have hX1 : X n (P t) := k8 n (P t) hH1 hR1
  exact hX1
#print axioms swap_122
end ProofNodes
