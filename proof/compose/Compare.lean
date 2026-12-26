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

namespace ProofNodes
theorem pairDP (t : B) : P (D t) = ⟨2, by decide⟩ := Subtype.ext (leastEven (r17 t))
theorem pairFP (t : B) : P (F t) = ⟨2, by decide⟩ := Subtype.ext (leastEven (r18 (factAll t)))
theorem pairLP (t : B) : P (L t) = ⟨2, by decide⟩ := Subtype.ext (leastEven (r18 (lcmAll t)))
end ProofNodes

namespace ProofNodes
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

theorem ne_I_S : ¬ (∀ t : B, t = (S t)) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_S

theorem ne_I_D : ¬ (∀ t : B, t = (D t)) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_D

theorem ne_I_Q : ¬ (∀ t : B, t = (Q t)) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_Q

theorem ne_I_F : ¬ (∀ t : B, t = (F t)) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (F (⟨3, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_F

theorem ne_I_L : ¬ (∀ t : B, t = (L t)) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (L (⟨3, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_L

theorem ne_I_P : ¬ (∀ t : B, t = (P t)) := by
  intro h
  exact (by decide : (⟨4, by decide⟩ : B).val ≠ (P (⟨4, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_I_P

theorem ne_I_SS : ¬ (∀ t : B, t = (S (S t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_SS

theorem ne_I_SD : ¬ (∀ t : B, t = (D (S t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_SD

theorem ne_I_SQ : ¬ (∀ t : B, t = (Q (S t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_SQ

theorem ne_I_SF : ¬ (∀ t : B, t = (F (S t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_SF

theorem ne_I_SL : ¬ (∀ t : B, t = (L (S t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_SL

theorem ne_I_SP : ¬ (∀ t : B, t = (P (S t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_SP

theorem ne_I_DS : ¬ (∀ t : B, t = (S (D t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_DS

theorem ne_I_DD : ¬ (∀ t : B, t = (D (D t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_DD

theorem ne_I_DQ : ¬ (∀ t : B, t = (Q (D t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_DQ

theorem ne_I_DF : ¬ (∀ t : B, t = (F (D t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_DF

theorem ne_I_DL : ¬ (∀ t : B, t = (L (D t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_DL

theorem ne_I_DP : ¬ (∀ t : B, t = (P (D t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (P (D (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_DP

theorem ne_I_QS : ¬ (∀ t : B, t = (S (Q t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_QS

theorem ne_I_QD : ¬ (∀ t : B, t = (D (Q t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_QD

theorem ne_I_QQ : ¬ (∀ t : B, t = (Q (Q t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_QQ

theorem ne_I_QF : ¬ (∀ t : B, t = (F (Q t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_QF

theorem ne_I_QL : ¬ (∀ t : B, t = (L (Q t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_QL

theorem ne_I_QP : ¬ (∀ t : B, t = (P (Q t))) := by
  intro h
  exact (by decide : (⟨4, by decide⟩ : B).val ≠ (P (Q (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_I_QP

theorem ne_I_FS : ¬ (∀ t : B, t = (S (F t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_FS

theorem ne_I_FD : ¬ (∀ t : B, t = (D (F t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_FD

theorem ne_I_FQ : ¬ (∀ t : B, t = (Q (F t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_FQ

theorem ne_I_FF : ¬ (∀ t : B, t = (F (F t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (F (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_FF

theorem ne_I_FL : ¬ (∀ t : B, t = (L (F t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_FL

theorem ne_I_FP : ¬ (∀ t : B, t = (P (F t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_FP

theorem ne_I_LS : ¬ (∀ t : B, t = (S (L t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_LS

theorem ne_I_LD : ¬ (∀ t : B, t = (D (L t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_LD

theorem ne_I_LQ : ¬ (∀ t : B, t = (Q (L t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_LQ

theorem ne_I_LF : ¬ (∀ t : B, t = (F (L t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_LF

theorem ne_I_LL : ¬ (∀ t : B, t = (L (L t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_LL

theorem ne_I_LP : ¬ (∀ t : B, t = (P (L t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_LP

theorem ne_I_PS : ¬ (∀ t : B, t = (S (P t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_PS

theorem ne_I_PD : ¬ (∀ t : B, t = (D (P t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_PD

theorem ne_I_PQ : ¬ (∀ t : B, t = (Q (P t))) := by
  intro h
  exact (by decide : (⟨2, by decide⟩ : B).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_I_PQ

theorem ne_I_PF : ¬ (∀ t : B, t = (F (P t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_PF

theorem ne_I_PL : ¬ (∀ t : B, t = (L (P t))) := by
  intro h
  exact (by decide : (⟨3, by decide⟩ : B).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_I_PL

theorem ne_I_PP : ¬ (∀ t : B, t = (P (P t))) := by
  intro h
  exact (by decide : (⟨4, by decide⟩ : B).val ≠ (P (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_I_PP

theorem ne_S_D : ¬ (∀ t : B, (S t) = (D t)) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_D

theorem ne_S_Q : ¬ (∀ t : B, (S t) = (Q t)) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_Q

theorem ne_S_F : ¬ (∀ t : B, (S t) = (F t)) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_F

theorem ne_S_L : ¬ (∀ t : B, (S t) = (L t)) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_L

theorem ne_S_P : ¬ (∀ t : B, (S t) = (P t)) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (P (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_P

theorem ne_S_SS : ¬ (∀ t : B, (S t) = (S (S t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (S (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_SS

theorem ne_S_SD : ¬ (∀ t : B, (S t) = (D (S t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_SD

theorem ne_S_SQ : ¬ (∀ t : B, (S t) = (Q (S t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_SQ

theorem ne_S_SF : ¬ (∀ t : B, (S t) = (F (S t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_SF

theorem ne_S_SL : ¬ (∀ t : B, (S t) = (L (S t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_SL

theorem ne_S_SP : ¬ (∀ t : B, (S t) = (P (S t))) := by
  intro h
  exact (by decide : (S (⟨3, by decide⟩ : B)).val ≠ (P (S (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_S_SP

theorem ne_S_DS : ¬ (∀ t : B, (S t) = (S (D t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_DS

theorem ne_S_DD : ¬ (∀ t : B, (S t) = (D (D t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_DD

theorem ne_S_DQ : ¬ (∀ t : B, (S t) = (Q (D t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_DQ

theorem ne_S_DF : ¬ (∀ t : B, (S t) = (F (D t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_DF

theorem ne_S_DL : ¬ (∀ t : B, (S t) = (L (D t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_DL

theorem ne_S_DP : ¬ (∀ t : B, (S t) = (P (D t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_DP

theorem ne_S_QS : ¬ (∀ t : B, (S t) = (S (Q t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_QS

theorem ne_S_QD : ¬ (∀ t : B, (S t) = (D (Q t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_QD

theorem ne_S_QQ : ¬ (∀ t : B, (S t) = (Q (Q t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_QQ

theorem ne_S_QF : ¬ (∀ t : B, (S t) = (F (Q t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_QF

theorem ne_S_QL : ¬ (∀ t : B, (S t) = (L (Q t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_QL

theorem ne_S_QP : ¬ (∀ t : B, (S t) = (P (Q t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_QP

theorem ne_S_FS : ¬ (∀ t : B, (S t) = (S (F t))) := by
  intro h
  exact (by decide : (S (⟨3, by decide⟩ : B)).val ≠ (S (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_S_FS

theorem ne_S_FD : ¬ (∀ t : B, (S t) = (D (F t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_FD

theorem ne_S_FQ : ¬ (∀ t : B, (S t) = (Q (F t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_FQ

theorem ne_S_FF : ¬ (∀ t : B, (S t) = (F (F t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_FF

theorem ne_S_FL : ¬ (∀ t : B, (S t) = (L (F t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_FL

theorem ne_S_FP : ¬ (∀ t : B, (S t) = (P (F t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_FP

theorem ne_S_LS : ¬ (∀ t : B, (S t) = (S (L t))) := by
  intro h
  exact (by decide : (S (⟨3, by decide⟩ : B)).val ≠ (S (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_S_LS

theorem ne_S_LD : ¬ (∀ t : B, (S t) = (D (L t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_LD

theorem ne_S_LQ : ¬ (∀ t : B, (S t) = (Q (L t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_LQ

theorem ne_S_LF : ¬ (∀ t : B, (S t) = (F (L t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_LF

theorem ne_S_LL : ¬ (∀ t : B, (S t) = (L (L t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_LL

theorem ne_S_LP : ¬ (∀ t : B, (S t) = (P (L t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_LP

theorem ne_S_PS : ¬ (∀ t : B, (S t) = (S (P t))) := by
  intro h
  exact (by decide : (S (⟨4, by decide⟩ : B)).val ≠ (S (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_S_PS

theorem ne_S_PD : ¬ (∀ t : B, (S t) = (D (P t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_PD

theorem ne_S_PQ : ¬ (∀ t : B, (S t) = (Q (P t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_PQ

theorem ne_S_PF : ¬ (∀ t : B, (S t) = (F (P t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_PF

theorem ne_S_PL : ¬ (∀ t : B, (S t) = (L (P t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_PL

theorem ne_S_PP : ¬ (∀ t : B, (S t) = (P (P t))) := by
  intro h
  exact (by decide : (S (⟨2, by decide⟩ : B)).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_S_PP

theorem ne_D_Q : ¬ (∀ t : B, (D t) = (Q t)) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (Q (⟨3, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_Q

theorem ne_D_F : ¬ (∀ t : B, (D t) = (F t)) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_F

theorem ne_D_L : ¬ (∀ t : B, (D t) = (L t)) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_L

theorem ne_D_P : ¬ (∀ t : B, (D t) = (P t)) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_P

theorem ne_D_SS : ¬ (∀ t : B, (D t) = (S (S t))) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (S (S (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_SS

theorem ne_D_SD : ¬ (∀ t : B, (D t) = (D (S t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_SD

theorem ne_D_SQ : ¬ (∀ t : B, (D t) = (Q (S t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_SQ

theorem ne_D_SF : ¬ (∀ t : B, (D t) = (F (S t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_SF

theorem ne_D_SL : ¬ (∀ t : B, (D t) = (L (S t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_SL

theorem ne_D_SP : ¬ (∀ t : B, (D t) = (P (S t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_SP

theorem ne_D_DS : ¬ (∀ t : B, (D t) = (S (D t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_DS

theorem ne_D_DD : ¬ (∀ t : B, (D t) = (D (D t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_DD

theorem ne_D_DQ : ¬ (∀ t : B, (D t) = (Q (D t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_DQ

theorem ne_D_DF : ¬ (∀ t : B, (D t) = (F (D t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_DF

theorem ne_D_DL : ¬ (∀ t : B, (D t) = (L (D t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_DL

theorem ne_D_DP : ¬ (∀ t : B, (D t) = (P (D t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_DP

theorem ne_D_QS : ¬ (∀ t : B, (D t) = (S (Q t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_QS

theorem ne_D_QD : ¬ (∀ t : B, (D t) = (D (Q t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_QD

theorem ne_D_QQ : ¬ (∀ t : B, (D t) = (Q (Q t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_QQ

theorem ne_D_QF : ¬ (∀ t : B, (D t) = (F (Q t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_QF

theorem ne_D_QL : ¬ (∀ t : B, (D t) = (L (Q t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_QL

theorem ne_D_QP : ¬ (∀ t : B, (D t) = (P (Q t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_QP

theorem ne_D_FS : ¬ (∀ t : B, (D t) = (S (F t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_FS

theorem ne_D_FD : ¬ (∀ t : B, (D t) = (D (F t))) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (D (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_FD

theorem ne_D_FQ : ¬ (∀ t : B, (D t) = (Q (F t))) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (Q (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_FQ

theorem ne_D_FF : ¬ (∀ t : B, (D t) = (F (F t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_FF

theorem ne_D_FL : ¬ (∀ t : B, (D t) = (L (F t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_FL

theorem ne_D_FP : ¬ (∀ t : B, (D t) = (P (F t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_FP

theorem ne_D_LS : ¬ (∀ t : B, (D t) = (S (L t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_LS

theorem ne_D_LD : ¬ (∀ t : B, (D t) = (D (L t))) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (D (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_LD

theorem ne_D_LQ : ¬ (∀ t : B, (D t) = (Q (L t))) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (Q (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_LQ

theorem ne_D_LF : ¬ (∀ t : B, (D t) = (F (L t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_LF

theorem ne_D_LL : ¬ (∀ t : B, (D t) = (L (L t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_LL

theorem ne_D_LP : ¬ (∀ t : B, (D t) = (P (L t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_LP

theorem ne_D_PS : ¬ (∀ t : B, (D t) = (S (P t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_PS

theorem ne_D_PD : ¬ (∀ t : B, (D t) = (D (P t))) := by
  intro h
  exact (by decide : (D (⟨4, by decide⟩ : B)).val ≠ (D (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_D_PD

theorem ne_D_PQ : ¬ (∀ t : B, (D t) = (Q (P t))) := by
  intro h
  exact (by decide : (D (⟨3, by decide⟩ : B)).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_D_PQ

theorem ne_D_PF : ¬ (∀ t : B, (D t) = (F (P t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_PF

theorem ne_D_PL : ¬ (∀ t : B, (D t) = (L (P t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_PL

theorem ne_D_PP : ¬ (∀ t : B, (D t) = (P (P t))) := by
  intro h
  exact (by decide : (D (⟨2, by decide⟩ : B)).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_D_PP

theorem ne_Q_F : ¬ (∀ t : B, (Q t) = (F t)) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_F

theorem ne_Q_L : ¬ (∀ t : B, (Q t) = (L t)) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_L

theorem ne_Q_P : ¬ (∀ t : B, (Q t) = (P t)) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (⟨2, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_P

theorem ne_Q_SS : ¬ (∀ t : B, (Q t) = (S (S t))) := by
  intro h
  exact (by decide : (Q (⟨3, by decide⟩ : B)).val ≠ (S (S (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_Q_SS

theorem ne_Q_SD : ¬ (∀ t : B, (Q t) = (D (S t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_SD

theorem ne_Q_SQ : ¬ (∀ t : B, (Q t) = (Q (S t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_SQ

theorem ne_Q_SF : ¬ (∀ t : B, (Q t) = (F (S t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_SF

theorem ne_Q_SL : ¬ (∀ t : B, (Q t) = (L (S t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_SL

theorem ne_Q_SP : ¬ (∀ t : B, (Q t) = (P (S t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_SP

theorem ne_Q_DS : ¬ (∀ t : B, (Q t) = (S (D t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_DS

theorem ne_Q_DD : ¬ (∀ t : B, (Q t) = (D (D t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_DD

theorem ne_Q_DQ : ¬ (∀ t : B, (Q t) = (Q (D t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_DQ

theorem ne_Q_DF : ¬ (∀ t : B, (Q t) = (F (D t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_DF

theorem ne_Q_DL : ¬ (∀ t : B, (Q t) = (L (D t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_DL

theorem ne_Q_DP : ¬ (∀ t : B, (Q t) = (P (D t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_DP

theorem ne_Q_QS : ¬ (∀ t : B, (Q t) = (S (Q t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_QS

theorem ne_Q_QD : ¬ (∀ t : B, (Q t) = (D (Q t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_QD

theorem ne_Q_QQ : ¬ (∀ t : B, (Q t) = (Q (Q t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_QQ

theorem ne_Q_QF : ¬ (∀ t : B, (Q t) = (F (Q t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_QF

theorem ne_Q_QL : ¬ (∀ t : B, (Q t) = (L (Q t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_QL

theorem ne_Q_QP : ¬ (∀ t : B, (Q t) = (P (Q t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_QP

theorem ne_Q_FS : ¬ (∀ t : B, (Q t) = (S (F t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_FS

theorem ne_Q_FD : ¬ (∀ t : B, (Q t) = (D (F t))) := by
  intro h
  exact (by decide : (Q (⟨3, by decide⟩ : B)).val ≠ (D (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_Q_FD

theorem ne_Q_FQ : ¬ (∀ t : B, (Q t) = (Q (F t))) := by
  intro h
  exact (by decide : (Q (⟨3, by decide⟩ : B)).val ≠ (Q (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_Q_FQ

theorem ne_Q_FF : ¬ (∀ t : B, (Q t) = (F (F t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_FF

theorem ne_Q_FL : ¬ (∀ t : B, (Q t) = (L (F t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_FL

theorem ne_Q_FP : ¬ (∀ t : B, (Q t) = (P (F t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_FP

theorem ne_Q_LS : ¬ (∀ t : B, (Q t) = (S (L t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_LS

theorem ne_Q_LD : ¬ (∀ t : B, (Q t) = (D (L t))) := by
  intro h
  exact (by decide : (Q (⟨3, by decide⟩ : B)).val ≠ (D (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_Q_LD

theorem ne_Q_LQ : ¬ (∀ t : B, (Q t) = (Q (L t))) := by
  intro h
  exact (by decide : (Q (⟨3, by decide⟩ : B)).val ≠ (Q (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_Q_LQ

theorem ne_Q_LF : ¬ (∀ t : B, (Q t) = (F (L t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_LF

theorem ne_Q_LL : ¬ (∀ t : B, (Q t) = (L (L t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_LL

theorem ne_Q_LP : ¬ (∀ t : B, (Q t) = (P (L t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_LP

theorem ne_Q_PS : ¬ (∀ t : B, (Q t) = (S (P t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_PS

theorem ne_Q_PD : ¬ (∀ t : B, (Q t) = (D (P t))) := by
  intro h
  exact (by decide : (Q (⟨3, by decide⟩ : B)).val ≠ (D (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_Q_PD

theorem ne_Q_PQ : ¬ (∀ t : B, (Q t) = (Q (P t))) := by
  intro h
  exact (by decide : (Q (⟨4, by decide⟩ : B)).val ≠ (Q (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_Q_PQ

theorem ne_Q_PF : ¬ (∀ t : B, (Q t) = (F (P t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_PF

theorem ne_Q_PL : ¬ (∀ t : B, (Q t) = (L (P t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_PL

theorem ne_Q_PP : ¬ (∀ t : B, (Q t) = (P (P t))) := by
  intro h
  exact (by decide : (Q (⟨2, by decide⟩ : B)).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_Q_PP

theorem ne_F_L : ¬ (∀ t : B, (F t) = (L t)) := by
  intro h
  exact (by decide : (F (⟨4, by decide⟩ : B)).val ≠ (L (⟨4, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_F_L

theorem ne_F_P : ¬ (∀ t : B, (F t) = (P t)) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (P (⟨3, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_P

theorem ne_F_SS : ¬ (∀ t : B, (F t) = (S (S t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (S (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_SS

theorem ne_F_SD : ¬ (∀ t : B, (F t) = (D (S t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_SD

theorem ne_F_SQ : ¬ (∀ t : B, (F t) = (Q (S t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_SQ

theorem ne_F_SF : ¬ (∀ t : B, (F t) = (F (S t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_SF

theorem ne_F_SL : ¬ (∀ t : B, (F t) = (L (S t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_SL

theorem ne_F_SP : ¬ (∀ t : B, (F t) = (P (S t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_SP

theorem ne_F_DS : ¬ (∀ t : B, (F t) = (S (D t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_DS

theorem ne_F_DD : ¬ (∀ t : B, (F t) = (D (D t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_DD

theorem ne_F_DQ : ¬ (∀ t : B, (F t) = (Q (D t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_DQ

theorem ne_F_DF : ¬ (∀ t : B, (F t) = (F (D t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_DF

theorem ne_F_DL : ¬ (∀ t : B, (F t) = (L (D t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_DL

theorem ne_F_DP : ¬ (∀ t : B, (F t) = (P (D t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (P (D (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_DP

theorem ne_F_QS : ¬ (∀ t : B, (F t) = (S (Q t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_QS

theorem ne_F_QD : ¬ (∀ t : B, (F t) = (D (Q t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_QD

theorem ne_F_QQ : ¬ (∀ t : B, (F t) = (Q (Q t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_QQ

theorem ne_F_QF : ¬ (∀ t : B, (F t) = (F (Q t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_QF

theorem ne_F_QL : ¬ (∀ t : B, (F t) = (L (Q t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_QL

theorem ne_F_QP : ¬ (∀ t : B, (F t) = (P (Q t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (P (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_QP

theorem ne_F_FS : ¬ (∀ t : B, (F t) = (S (F t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_FS

theorem ne_F_FD : ¬ (∀ t : B, (F t) = (D (F t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_FD

theorem ne_F_FQ : ¬ (∀ t : B, (F t) = (Q (F t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_FQ

theorem ne_F_FF : ¬ (∀ t : B, (F t) = (F (F t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (F (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_FF

theorem ne_F_FL : ¬ (∀ t : B, (F t) = (L (F t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_FL

theorem ne_F_FP : ¬ (∀ t : B, (F t) = (P (F t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_FP

theorem ne_F_LS : ¬ (∀ t : B, (F t) = (S (L t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_LS

theorem ne_F_LD : ¬ (∀ t : B, (F t) = (D (L t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_LD

theorem ne_F_LQ : ¬ (∀ t : B, (F t) = (Q (L t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_LQ

theorem ne_F_LF : ¬ (∀ t : B, (F t) = (F (L t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_LF

theorem ne_F_LL : ¬ (∀ t : B, (F t) = (L (L t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_LL

theorem ne_F_LP : ¬ (∀ t : B, (F t) = (P (L t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_LP

theorem ne_F_PS : ¬ (∀ t : B, (F t) = (S (P t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_PS

theorem ne_F_PD : ¬ (∀ t : B, (F t) = (D (P t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_PD

theorem ne_F_PQ : ¬ (∀ t : B, (F t) = (Q (P t))) := by
  intro h
  exact (by decide : (F (⟨2, by decide⟩ : B)).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_F_PQ

theorem ne_F_PF : ¬ (∀ t : B, (F t) = (F (P t))) := by
  intro h
  exact (by decide : (F (⟨4, by decide⟩ : B)).val ≠ (F (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_F_PF

theorem ne_F_PL : ¬ (∀ t : B, (F t) = (L (P t))) := by
  intro h
  exact (by decide : (F (⟨4, by decide⟩ : B)).val ≠ (L (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_F_PL

theorem ne_F_PP : ¬ (∀ t : B, (F t) = (P (P t))) := by
  intro h
  exact (by decide : (F (⟨3, by decide⟩ : B)).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_F_PP

theorem ne_L_P : ¬ (∀ t : B, (L t) = (P t)) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (P (⟨3, by decide⟩ : B)).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_P

theorem ne_L_SS : ¬ (∀ t : B, (L t) = (S (S t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (S (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_SS

theorem ne_L_SD : ¬ (∀ t : B, (L t) = (D (S t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_SD

theorem ne_L_SQ : ¬ (∀ t : B, (L t) = (Q (S t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_SQ

theorem ne_L_SF : ¬ (∀ t : B, (L t) = (F (S t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_SF

theorem ne_L_SL : ¬ (∀ t : B, (L t) = (L (S t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_SL

theorem ne_L_SP : ¬ (∀ t : B, (L t) = (P (S t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_SP

theorem ne_L_DS : ¬ (∀ t : B, (L t) = (S (D t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_DS

theorem ne_L_DD : ¬ (∀ t : B, (L t) = (D (D t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_DD

theorem ne_L_DQ : ¬ (∀ t : B, (L t) = (Q (D t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_DQ

theorem ne_L_DF : ¬ (∀ t : B, (L t) = (F (D t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_DF

theorem ne_L_DL : ¬ (∀ t : B, (L t) = (L (D t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_DL

theorem ne_L_DP : ¬ (∀ t : B, (L t) = (P (D t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (P (D (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_DP

theorem ne_L_QS : ¬ (∀ t : B, (L t) = (S (Q t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_QS

theorem ne_L_QD : ¬ (∀ t : B, (L t) = (D (Q t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_QD

theorem ne_L_QQ : ¬ (∀ t : B, (L t) = (Q (Q t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_QQ

theorem ne_L_QF : ¬ (∀ t : B, (L t) = (F (Q t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_QF

theorem ne_L_QL : ¬ (∀ t : B, (L t) = (L (Q t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_QL

theorem ne_L_QP : ¬ (∀ t : B, (L t) = (P (Q t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (P (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_QP

theorem ne_L_FS : ¬ (∀ t : B, (L t) = (S (F t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_FS

theorem ne_L_FD : ¬ (∀ t : B, (L t) = (D (F t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_FD

theorem ne_L_FQ : ¬ (∀ t : B, (L t) = (Q (F t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_FQ

theorem ne_L_FF : ¬ (∀ t : B, (L t) = (F (F t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (F (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_FF

theorem ne_L_FL : ¬ (∀ t : B, (L t) = (L (F t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_FL

theorem ne_L_FP : ¬ (∀ t : B, (L t) = (P (F t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_FP

theorem ne_L_LS : ¬ (∀ t : B, (L t) = (S (L t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_LS

theorem ne_L_LD : ¬ (∀ t : B, (L t) = (D (L t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_LD

theorem ne_L_LQ : ¬ (∀ t : B, (L t) = (Q (L t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_LQ

theorem ne_L_LF : ¬ (∀ t : B, (L t) = (F (L t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_LF

theorem ne_L_LL : ¬ (∀ t : B, (L t) = (L (L t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_LL

theorem ne_L_LP : ¬ (∀ t : B, (L t) = (P (L t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_LP

theorem ne_L_PS : ¬ (∀ t : B, (L t) = (S (P t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_PS

theorem ne_L_PD : ¬ (∀ t : B, (L t) = (D (P t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_PD

theorem ne_L_PQ : ¬ (∀ t : B, (L t) = (Q (P t))) := by
  intro h
  exact (by decide : (L (⟨2, by decide⟩ : B)).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_L_PQ

theorem ne_L_PF : ¬ (∀ t : B, (L t) = (F (P t))) := by
  intro h
  exact (by decide : (L (⟨4, by decide⟩ : B)).val ≠ (F (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_L_PF

theorem ne_L_PL : ¬ (∀ t : B, (L t) = (L (P t))) := by
  intro h
  exact (by decide : (L (⟨4, by decide⟩ : B)).val ≠ (L (P (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_L_PL

theorem ne_L_PP : ¬ (∀ t : B, (L t) = (P (P t))) := by
  intro h
  exact (by decide : (L (⟨3, by decide⟩ : B)).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_L_PP

theorem ne_P_SS : ¬ (∀ t : B, (P t) = (S (S t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (S (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_SS

theorem ne_P_SD : ¬ (∀ t : B, (P t) = (D (S t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_SD

theorem ne_P_SQ : ¬ (∀ t : B, (P t) = (Q (S t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_SQ

theorem ne_P_SF : ¬ (∀ t : B, (P t) = (F (S t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_SF

theorem ne_P_SL : ¬ (∀ t : B, (P t) = (L (S t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_SL

theorem ne_P_SP : ¬ (∀ t : B, (P t) = (P (S t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_SP

theorem ne_P_DS : ¬ (∀ t : B, (P t) = (S (D t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_DS

theorem ne_P_DD : ¬ (∀ t : B, (P t) = (D (D t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_DD

theorem ne_P_DQ : ¬ (∀ t : B, (P t) = (Q (D t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_DQ

theorem ne_P_DF : ¬ (∀ t : B, (P t) = (F (D t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_DF

theorem ne_P_DL : ¬ (∀ t : B, (P t) = (L (D t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_DL

theorem ne_P_DP : ¬ (∀ t : B, (P t) = (P (D t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (P (D (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_DP

theorem ne_P_QS : ¬ (∀ t : B, (P t) = (S (Q t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_QS

theorem ne_P_QD : ¬ (∀ t : B, (P t) = (D (Q t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_QD

theorem ne_P_QQ : ¬ (∀ t : B, (P t) = (Q (Q t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_QQ

theorem ne_P_QF : ¬ (∀ t : B, (P t) = (F (Q t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_QF

theorem ne_P_QL : ¬ (∀ t : B, (P t) = (L (Q t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_QL

theorem eq_P_QP : ∀ t : B, (P t) = (P (Q t)) := by
  intro t
  have h₁ : (P t) = P t := rfl
  have h₂ : (P (Q t)) = P t := leastSquare t
  exact h₁.trans h₂.symm
#print axioms eq_P_QP

theorem ne_P_FS : ¬ (∀ t : B, (P t) = (S (F t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_FS

theorem ne_P_FD : ¬ (∀ t : B, (P t) = (D (F t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_FD

theorem ne_P_FQ : ¬ (∀ t : B, (P t) = (Q (F t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_FQ

theorem ne_P_FF : ¬ (∀ t : B, (P t) = (F (F t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (F (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_FF

theorem ne_P_FL : ¬ (∀ t : B, (P t) = (L (F t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_FL

theorem ne_P_FP : ¬ (∀ t : B, (P t) = (P (F t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_FP

theorem ne_P_LS : ¬ (∀ t : B, (P t) = (S (L t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_LS

theorem ne_P_LD : ¬ (∀ t : B, (P t) = (D (L t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_LD

theorem ne_P_LQ : ¬ (∀ t : B, (P t) = (Q (L t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_LQ

theorem ne_P_LF : ¬ (∀ t : B, (P t) = (F (L t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_LF

theorem ne_P_LL : ¬ (∀ t : B, (P t) = (L (L t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_LL

theorem ne_P_LP : ¬ (∀ t : B, (P t) = (P (L t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_LP

theorem ne_P_PS : ¬ (∀ t : B, (P t) = (S (P t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_PS

theorem ne_P_PD : ¬ (∀ t : B, (P t) = (D (P t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_PD

theorem ne_P_PQ : ¬ (∀ t : B, (P t) = (Q (P t))) := by
  intro h
  exact (by decide : (P (⟨2, by decide⟩ : B)).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_P_PQ

theorem ne_P_PF : ¬ (∀ t : B, (P t) = (F (P t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_PF

theorem ne_P_PL : ¬ (∀ t : B, (P t) = (L (P t))) := by
  intro h
  exact (by decide : (P (⟨3, by decide⟩ : B)).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_P_PL

theorem eq_P_PP : ∀ t : B, (P t) = (P (P t)) := by
  intro t
  have h₁ : (P t) = P t := rfl
  have h₂ : (P (P t)) = P t := leastAgain t
  exact h₁.trans h₂.symm
#print axioms eq_P_PP

theorem ne_SS_SD : ¬ (∀ t : B, (S (S t)) = (D (S t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (D (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_SD

theorem ne_SS_SQ : ¬ (∀ t : B, (S (S t)) = (Q (S t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_SQ

theorem ne_SS_SF : ¬ (∀ t : B, (S (S t)) = (F (S t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_SF

theorem ne_SS_SL : ¬ (∀ t : B, (S (S t)) = (L (S t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_SL

theorem ne_SS_SP : ¬ (∀ t : B, (S (S t)) = (P (S t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_SP

theorem ne_SS_DS : ¬ (∀ t : B, (S (S t)) = (S (D t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_DS

theorem ne_SS_DD : ¬ (∀ t : B, (S (S t)) = (D (D t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_DD

theorem ne_SS_DQ : ¬ (∀ t : B, (S (S t)) = (Q (D t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_DQ

theorem ne_SS_DF : ¬ (∀ t : B, (S (S t)) = (F (D t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_DF

theorem ne_SS_DL : ¬ (∀ t : B, (S (S t)) = (L (D t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_DL

theorem ne_SS_DP : ¬ (∀ t : B, (S (S t)) = (P (D t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_DP

theorem ne_SS_QS : ¬ (∀ t : B, (S (S t)) = (S (Q t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_QS

theorem ne_SS_QD : ¬ (∀ t : B, (S (S t)) = (D (Q t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_QD

theorem ne_SS_QQ : ¬ (∀ t : B, (S (S t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_QQ

theorem ne_SS_QF : ¬ (∀ t : B, (S (S t)) = (F (Q t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_QF

theorem ne_SS_QL : ¬ (∀ t : B, (S (S t)) = (L (Q t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_QL

theorem ne_SS_QP : ¬ (∀ t : B, (S (S t)) = (P (Q t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_QP

theorem ne_SS_FS : ¬ (∀ t : B, (S (S t)) = (S (F t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_FS

theorem ne_SS_FD : ¬ (∀ t : B, (S (S t)) = (D (F t))) := by
  intro h
  exact (by decide : (S (S (⟨3, by decide⟩ : B))).val ≠ (D (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SS_FD

theorem ne_SS_FQ : ¬ (∀ t : B, (S (S t)) = (Q (F t))) := by
  intro h
  exact (by decide : (S (S (⟨3, by decide⟩ : B))).val ≠ (Q (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SS_FQ

theorem ne_SS_FF : ¬ (∀ t : B, (S (S t)) = (F (F t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_FF

theorem ne_SS_FL : ¬ (∀ t : B, (S (S t)) = (L (F t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_FL

theorem ne_SS_FP : ¬ (∀ t : B, (S (S t)) = (P (F t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_FP

theorem ne_SS_LS : ¬ (∀ t : B, (S (S t)) = (S (L t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_LS

theorem ne_SS_LD : ¬ (∀ t : B, (S (S t)) = (D (L t))) := by
  intro h
  exact (by decide : (S (S (⟨3, by decide⟩ : B))).val ≠ (D (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SS_LD

theorem ne_SS_LQ : ¬ (∀ t : B, (S (S t)) = (Q (L t))) := by
  intro h
  exact (by decide : (S (S (⟨3, by decide⟩ : B))).val ≠ (Q (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SS_LQ

theorem ne_SS_LF : ¬ (∀ t : B, (S (S t)) = (F (L t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_LF

theorem ne_SS_LL : ¬ (∀ t : B, (S (S t)) = (L (L t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_LL

theorem ne_SS_LP : ¬ (∀ t : B, (S (S t)) = (P (L t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_LP

theorem ne_SS_PS : ¬ (∀ t : B, (S (S t)) = (S (P t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_PS

theorem ne_SS_PD : ¬ (∀ t : B, (S (S t)) = (D (P t))) := by
  intro h
  exact (by decide : (S (S (⟨3, by decide⟩ : B))).val ≠ (D (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SS_PD

theorem ne_SS_PQ : ¬ (∀ t : B, (S (S t)) = (Q (P t))) := by
  intro h
  exact (by decide : (S (S (⟨3, by decide⟩ : B))).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SS_PQ

theorem ne_SS_PF : ¬ (∀ t : B, (S (S t)) = (F (P t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_PF

theorem ne_SS_PL : ¬ (∀ t : B, (S (S t)) = (L (P t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_PL

theorem ne_SS_PP : ¬ (∀ t : B, (S (S t)) = (P (P t))) := by
  intro h
  exact (by decide : (S (S (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SS_PP

theorem ne_SD_SQ : ¬ (∀ t : B, (D (S t)) = (Q (S t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (Q (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_SQ

theorem ne_SD_SF : ¬ (∀ t : B, (D (S t)) = (F (S t))) := by
  intro h
  exact (by decide : (D (S (⟨3, by decide⟩ : B))).val ≠ (F (S (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SD_SF

theorem ne_SD_SL : ¬ (∀ t : B, (D (S t)) = (L (S t))) := by
  intro h
  exact (by decide : (D (S (⟨3, by decide⟩ : B))).val ≠ (L (S (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SD_SL

theorem ne_SD_SP : ¬ (∀ t : B, (D (S t)) = (P (S t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_SP

theorem ne_SD_DS : ¬ (∀ t : B, (D (S t)) = (S (D t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_DS

theorem ne_SD_DD : ¬ (∀ t : B, (D (S t)) = (D (D t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_DD

theorem ne_SD_DQ : ¬ (∀ t : B, (D (S t)) = (Q (D t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_DQ

theorem ne_SD_DF : ¬ (∀ t : B, (D (S t)) = (F (D t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_DF

theorem ne_SD_DL : ¬ (∀ t : B, (D (S t)) = (L (D t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_DL

theorem ne_SD_DP : ¬ (∀ t : B, (D (S t)) = (P (D t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_DP

theorem ne_SD_QS : ¬ (∀ t : B, (D (S t)) = (S (Q t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_QS

theorem ne_SD_QD : ¬ (∀ t : B, (D (S t)) = (D (Q t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_QD

theorem ne_SD_QQ : ¬ (∀ t : B, (D (S t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_QQ

theorem ne_SD_QF : ¬ (∀ t : B, (D (S t)) = (F (Q t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_QF

theorem ne_SD_QL : ¬ (∀ t : B, (D (S t)) = (L (Q t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_QL

theorem ne_SD_QP : ¬ (∀ t : B, (D (S t)) = (P (Q t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_QP

theorem ne_SD_FS : ¬ (∀ t : B, (D (S t)) = (S (F t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_FS

theorem ne_SD_FD : ¬ (∀ t : B, (D (S t)) = (D (F t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_FD

theorem ne_SD_FQ : ¬ (∀ t : B, (D (S t)) = (Q (F t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_FQ

theorem ne_SD_FF : ¬ (∀ t : B, (D (S t)) = (F (F t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_FF

theorem ne_SD_FL : ¬ (∀ t : B, (D (S t)) = (L (F t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_FL

theorem ne_SD_FP : ¬ (∀ t : B, (D (S t)) = (P (F t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_FP

theorem ne_SD_LS : ¬ (∀ t : B, (D (S t)) = (S (L t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_LS

theorem ne_SD_LD : ¬ (∀ t : B, (D (S t)) = (D (L t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_LD

theorem ne_SD_LQ : ¬ (∀ t : B, (D (S t)) = (Q (L t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_LQ

theorem ne_SD_LF : ¬ (∀ t : B, (D (S t)) = (F (L t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_LF

theorem ne_SD_LL : ¬ (∀ t : B, (D (S t)) = (L (L t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_LL

theorem ne_SD_LP : ¬ (∀ t : B, (D (S t)) = (P (L t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_LP

theorem ne_SD_PS : ¬ (∀ t : B, (D (S t)) = (S (P t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_PS

theorem ne_SD_PD : ¬ (∀ t : B, (D (S t)) = (D (P t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_PD

theorem ne_SD_PQ : ¬ (∀ t : B, (D (S t)) = (Q (P t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_PQ

theorem ne_SD_PF : ¬ (∀ t : B, (D (S t)) = (F (P t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_PF

theorem ne_SD_PL : ¬ (∀ t : B, (D (S t)) = (L (P t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_PL

theorem ne_SD_PP : ¬ (∀ t : B, (D (S t)) = (P (P t))) := by
  intro h
  exact (by decide : (D (S (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SD_PP

theorem ne_SQ_SF : ¬ (∀ t : B, (Q (S t)) = (F (S t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (F (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_SF

theorem ne_SQ_SL : ¬ (∀ t : B, (Q (S t)) = (L (S t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (L (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_SL

theorem ne_SQ_SP : ¬ (∀ t : B, (Q (S t)) = (P (S t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_SP

theorem ne_SQ_DS : ¬ (∀ t : B, (Q (S t)) = (S (D t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_DS

theorem ne_SQ_DD : ¬ (∀ t : B, (Q (S t)) = (D (D t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_DD

theorem ne_SQ_DQ : ¬ (∀ t : B, (Q (S t)) = (Q (D t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_DQ

theorem ne_SQ_DF : ¬ (∀ t : B, (Q (S t)) = (F (D t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_DF

theorem ne_SQ_DL : ¬ (∀ t : B, (Q (S t)) = (L (D t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_DL

theorem ne_SQ_DP : ¬ (∀ t : B, (Q (S t)) = (P (D t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_DP

theorem ne_SQ_QS : ¬ (∀ t : B, (Q (S t)) = (S (Q t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_QS

theorem ne_SQ_QD : ¬ (∀ t : B, (Q (S t)) = (D (Q t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_QD

theorem ne_SQ_QQ : ¬ (∀ t : B, (Q (S t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_QQ

theorem ne_SQ_QF : ¬ (∀ t : B, (Q (S t)) = (F (Q t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_QF

theorem ne_SQ_QL : ¬ (∀ t : B, (Q (S t)) = (L (Q t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_QL

theorem ne_SQ_QP : ¬ (∀ t : B, (Q (S t)) = (P (Q t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_QP

theorem ne_SQ_FS : ¬ (∀ t : B, (Q (S t)) = (S (F t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_FS

theorem ne_SQ_FD : ¬ (∀ t : B, (Q (S t)) = (D (F t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_FD

theorem ne_SQ_FQ : ¬ (∀ t : B, (Q (S t)) = (Q (F t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_FQ

theorem ne_SQ_FF : ¬ (∀ t : B, (Q (S t)) = (F (F t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_FF

theorem ne_SQ_FL : ¬ (∀ t : B, (Q (S t)) = (L (F t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_FL

theorem ne_SQ_FP : ¬ (∀ t : B, (Q (S t)) = (P (F t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_FP

theorem ne_SQ_LS : ¬ (∀ t : B, (Q (S t)) = (S (L t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_LS

theorem ne_SQ_LD : ¬ (∀ t : B, (Q (S t)) = (D (L t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_LD

theorem ne_SQ_LQ : ¬ (∀ t : B, (Q (S t)) = (Q (L t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_LQ

theorem ne_SQ_LF : ¬ (∀ t : B, (Q (S t)) = (F (L t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_LF

theorem ne_SQ_LL : ¬ (∀ t : B, (Q (S t)) = (L (L t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_LL

theorem ne_SQ_LP : ¬ (∀ t : B, (Q (S t)) = (P (L t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_LP

theorem ne_SQ_PS : ¬ (∀ t : B, (Q (S t)) = (S (P t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_PS

theorem ne_SQ_PD : ¬ (∀ t : B, (Q (S t)) = (D (P t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_PD

theorem ne_SQ_PQ : ¬ (∀ t : B, (Q (S t)) = (Q (P t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_PQ

theorem ne_SQ_PF : ¬ (∀ t : B, (Q (S t)) = (F (P t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_PF

theorem ne_SQ_PL : ¬ (∀ t : B, (Q (S t)) = (L (P t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_PL

theorem ne_SQ_PP : ¬ (∀ t : B, (Q (S t)) = (P (P t))) := by
  intro h
  exact (by decide : (Q (S (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SQ_PP

theorem ne_SF_SL : ¬ (∀ t : B, (F (S t)) = (L (S t))) := by
  intro h
  exact (by decide : (F (S (⟨3, by decide⟩ : B))).val ≠ (L (S (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SF_SL

theorem ne_SF_SP : ¬ (∀ t : B, (F (S t)) = (P (S t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_SP

theorem ne_SF_DS : ¬ (∀ t : B, (F (S t)) = (S (D t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_DS

theorem ne_SF_DD : ¬ (∀ t : B, (F (S t)) = (D (D t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_DD

theorem ne_SF_DQ : ¬ (∀ t : B, (F (S t)) = (Q (D t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_DQ

theorem ne_SF_DF : ¬ (∀ t : B, (F (S t)) = (F (D t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_DF

theorem ne_SF_DL : ¬ (∀ t : B, (F (S t)) = (L (D t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_DL

theorem ne_SF_DP : ¬ (∀ t : B, (F (S t)) = (P (D t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_DP

theorem ne_SF_QS : ¬ (∀ t : B, (F (S t)) = (S (Q t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_QS

theorem ne_SF_QD : ¬ (∀ t : B, (F (S t)) = (D (Q t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_QD

theorem ne_SF_QQ : ¬ (∀ t : B, (F (S t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_QQ

theorem ne_SF_QF : ¬ (∀ t : B, (F (S t)) = (F (Q t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_QF

theorem ne_SF_QL : ¬ (∀ t : B, (F (S t)) = (L (Q t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_QL

theorem ne_SF_QP : ¬ (∀ t : B, (F (S t)) = (P (Q t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_QP

theorem ne_SF_FS : ¬ (∀ t : B, (F (S t)) = (S (F t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_FS

theorem ne_SF_FD : ¬ (∀ t : B, (F (S t)) = (D (F t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_FD

theorem ne_SF_FQ : ¬ (∀ t : B, (F (S t)) = (Q (F t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_FQ

theorem ne_SF_FF : ¬ (∀ t : B, (F (S t)) = (F (F t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_FF

theorem ne_SF_FL : ¬ (∀ t : B, (F (S t)) = (L (F t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_FL

theorem ne_SF_FP : ¬ (∀ t : B, (F (S t)) = (P (F t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_FP

theorem ne_SF_LS : ¬ (∀ t : B, (F (S t)) = (S (L t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_LS

theorem ne_SF_LD : ¬ (∀ t : B, (F (S t)) = (D (L t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_LD

theorem ne_SF_LQ : ¬ (∀ t : B, (F (S t)) = (Q (L t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_LQ

theorem ne_SF_LF : ¬ (∀ t : B, (F (S t)) = (F (L t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_LF

theorem ne_SF_LL : ¬ (∀ t : B, (F (S t)) = (L (L t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_LL

theorem ne_SF_LP : ¬ (∀ t : B, (F (S t)) = (P (L t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_LP

theorem ne_SF_PS : ¬ (∀ t : B, (F (S t)) = (S (P t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_PS

theorem ne_SF_PD : ¬ (∀ t : B, (F (S t)) = (D (P t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_PD

theorem ne_SF_PQ : ¬ (∀ t : B, (F (S t)) = (Q (P t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_PQ

theorem ne_SF_PF : ¬ (∀ t : B, (F (S t)) = (F (P t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_PF

theorem ne_SF_PL : ¬ (∀ t : B, (F (S t)) = (L (P t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_PL

theorem ne_SF_PP : ¬ (∀ t : B, (F (S t)) = (P (P t))) := by
  intro h
  exact (by decide : (F (S (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SF_PP

theorem ne_SL_SP : ¬ (∀ t : B, (L (S t)) = (P (S t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (P (S (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_SP

theorem ne_SL_DS : ¬ (∀ t : B, (L (S t)) = (S (D t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_DS

theorem ne_SL_DD : ¬ (∀ t : B, (L (S t)) = (D (D t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_DD

theorem ne_SL_DQ : ¬ (∀ t : B, (L (S t)) = (Q (D t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_DQ

theorem ne_SL_DF : ¬ (∀ t : B, (L (S t)) = (F (D t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_DF

theorem ne_SL_DL : ¬ (∀ t : B, (L (S t)) = (L (D t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_DL

theorem ne_SL_DP : ¬ (∀ t : B, (L (S t)) = (P (D t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_DP

theorem ne_SL_QS : ¬ (∀ t : B, (L (S t)) = (S (Q t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_QS

theorem ne_SL_QD : ¬ (∀ t : B, (L (S t)) = (D (Q t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_QD

theorem ne_SL_QQ : ¬ (∀ t : B, (L (S t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_QQ

theorem ne_SL_QF : ¬ (∀ t : B, (L (S t)) = (F (Q t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_QF

theorem ne_SL_QL : ¬ (∀ t : B, (L (S t)) = (L (Q t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_QL

theorem ne_SL_QP : ¬ (∀ t : B, (L (S t)) = (P (Q t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_QP

theorem ne_SL_FS : ¬ (∀ t : B, (L (S t)) = (S (F t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_FS

theorem ne_SL_FD : ¬ (∀ t : B, (L (S t)) = (D (F t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_FD

theorem ne_SL_FQ : ¬ (∀ t : B, (L (S t)) = (Q (F t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_FQ

theorem ne_SL_FF : ¬ (∀ t : B, (L (S t)) = (F (F t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_FF

theorem ne_SL_FL : ¬ (∀ t : B, (L (S t)) = (L (F t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_FL

theorem ne_SL_FP : ¬ (∀ t : B, (L (S t)) = (P (F t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_FP

theorem ne_SL_LS : ¬ (∀ t : B, (L (S t)) = (S (L t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_LS

theorem ne_SL_LD : ¬ (∀ t : B, (L (S t)) = (D (L t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_LD

theorem ne_SL_LQ : ¬ (∀ t : B, (L (S t)) = (Q (L t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_LQ

theorem ne_SL_LF : ¬ (∀ t : B, (L (S t)) = (F (L t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_LF

theorem ne_SL_LL : ¬ (∀ t : B, (L (S t)) = (L (L t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_LL

theorem ne_SL_LP : ¬ (∀ t : B, (L (S t)) = (P (L t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_LP

theorem ne_SL_PS : ¬ (∀ t : B, (L (S t)) = (S (P t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_PS

theorem ne_SL_PD : ¬ (∀ t : B, (L (S t)) = (D (P t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_PD

theorem ne_SL_PQ : ¬ (∀ t : B, (L (S t)) = (Q (P t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_PQ

theorem ne_SL_PF : ¬ (∀ t : B, (L (S t)) = (F (P t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_PF

theorem ne_SL_PL : ¬ (∀ t : B, (L (S t)) = (L (P t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_PL

theorem ne_SL_PP : ¬ (∀ t : B, (L (S t)) = (P (P t))) := by
  intro h
  exact (by decide : (L (S (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SL_PP

theorem ne_SP_DS : ¬ (∀ t : B, (P (S t)) = (S (D t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (S (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_DS

theorem ne_SP_DD : ¬ (∀ t : B, (P (S t)) = (D (D t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_DD

theorem ne_SP_DQ : ¬ (∀ t : B, (P (S t)) = (Q (D t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_DQ

theorem ne_SP_DF : ¬ (∀ t : B, (P (S t)) = (F (D t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_DF

theorem ne_SP_DL : ¬ (∀ t : B, (P (S t)) = (L (D t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_DL

theorem ne_SP_DP : ¬ (∀ t : B, (P (S t)) = (P (D t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_DP

theorem ne_SP_QS : ¬ (∀ t : B, (P (S t)) = (S (Q t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_QS

theorem ne_SP_QD : ¬ (∀ t : B, (P (S t)) = (D (Q t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_QD

theorem ne_SP_QQ : ¬ (∀ t : B, (P (S t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_QQ

theorem ne_SP_QF : ¬ (∀ t : B, (P (S t)) = (F (Q t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_QF

theorem ne_SP_QL : ¬ (∀ t : B, (P (S t)) = (L (Q t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_QL

theorem ne_SP_QP : ¬ (∀ t : B, (P (S t)) = (P (Q t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_QP

theorem ne_SP_FS : ¬ (∀ t : B, (P (S t)) = (S (F t))) := by
  intro h
  exact (by decide : (P (S (⟨3, by decide⟩ : B))).val ≠ (S (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SP_FS

theorem ne_SP_FD : ¬ (∀ t : B, (P (S t)) = (D (F t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_FD

theorem ne_SP_FQ : ¬ (∀ t : B, (P (S t)) = (Q (F t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_FQ

theorem ne_SP_FF : ¬ (∀ t : B, (P (S t)) = (F (F t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_FF

theorem ne_SP_FL : ¬ (∀ t : B, (P (S t)) = (L (F t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_FL

theorem ne_SP_FP : ¬ (∀ t : B, (P (S t)) = (P (F t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_FP

theorem ne_SP_LS : ¬ (∀ t : B, (P (S t)) = (S (L t))) := by
  intro h
  exact (by decide : (P (S (⟨3, by decide⟩ : B))).val ≠ (S (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SP_LS

theorem ne_SP_LD : ¬ (∀ t : B, (P (S t)) = (D (L t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_LD

theorem ne_SP_LQ : ¬ (∀ t : B, (P (S t)) = (Q (L t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_LQ

theorem ne_SP_LF : ¬ (∀ t : B, (P (S t)) = (F (L t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_LF

theorem ne_SP_LL : ¬ (∀ t : B, (P (S t)) = (L (L t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_LL

theorem ne_SP_LP : ¬ (∀ t : B, (P (S t)) = (P (L t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_LP

theorem ne_SP_PS : ¬ (∀ t : B, (P (S t)) = (S (P t))) := by
  intro h
  exact (by decide : (P (S (⟨3, by decide⟩ : B))).val ≠ (S (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_SP_PS

theorem ne_SP_PD : ¬ (∀ t : B, (P (S t)) = (D (P t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_PD

theorem ne_SP_PQ : ¬ (∀ t : B, (P (S t)) = (Q (P t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_PQ

theorem ne_SP_PF : ¬ (∀ t : B, (P (S t)) = (F (P t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_PF

theorem ne_SP_PL : ¬ (∀ t : B, (P (S t)) = (L (P t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_PL

theorem ne_SP_PP : ¬ (∀ t : B, (P (S t)) = (P (P t))) := by
  intro h
  exact (by decide : (P (S (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_SP_PP

theorem ne_DS_DD : ¬ (∀ t : B, (S (D t)) = (D (D t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (D (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_DD

theorem ne_DS_DQ : ¬ (∀ t : B, (S (D t)) = (Q (D t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_DQ

theorem ne_DS_DF : ¬ (∀ t : B, (S (D t)) = (F (D t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_DF

theorem ne_DS_DL : ¬ (∀ t : B, (S (D t)) = (L (D t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_DL

theorem ne_DS_DP : ¬ (∀ t : B, (S (D t)) = (P (D t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_DP

theorem ne_DS_QS : ¬ (∀ t : B, (S (D t)) = (S (Q t))) := by
  intro h
  exact (by decide : (S (D (⟨3, by decide⟩ : B))).val ≠ (S (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DS_QS

theorem ne_DS_QD : ¬ (∀ t : B, (S (D t)) = (D (Q t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_QD

theorem ne_DS_QQ : ¬ (∀ t : B, (S (D t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_QQ

theorem ne_DS_QF : ¬ (∀ t : B, (S (D t)) = (F (Q t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_QF

theorem ne_DS_QL : ¬ (∀ t : B, (S (D t)) = (L (Q t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_QL

theorem ne_DS_QP : ¬ (∀ t : B, (S (D t)) = (P (Q t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_QP

theorem ne_DS_FS : ¬ (∀ t : B, (S (D t)) = (S (F t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_FS

theorem ne_DS_FD : ¬ (∀ t : B, (S (D t)) = (D (F t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_FD

theorem ne_DS_FQ : ¬ (∀ t : B, (S (D t)) = (Q (F t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_FQ

theorem ne_DS_FF : ¬ (∀ t : B, (S (D t)) = (F (F t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_FF

theorem ne_DS_FL : ¬ (∀ t : B, (S (D t)) = (L (F t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_FL

theorem ne_DS_FP : ¬ (∀ t : B, (S (D t)) = (P (F t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_FP

theorem ne_DS_LS : ¬ (∀ t : B, (S (D t)) = (S (L t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_LS

theorem ne_DS_LD : ¬ (∀ t : B, (S (D t)) = (D (L t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_LD

theorem ne_DS_LQ : ¬ (∀ t : B, (S (D t)) = (Q (L t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_LQ

theorem ne_DS_LF : ¬ (∀ t : B, (S (D t)) = (F (L t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_LF

theorem ne_DS_LL : ¬ (∀ t : B, (S (D t)) = (L (L t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_LL

theorem ne_DS_LP : ¬ (∀ t : B, (S (D t)) = (P (L t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_LP

theorem ne_DS_PS : ¬ (∀ t : B, (S (D t)) = (S (P t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_PS

theorem ne_DS_PD : ¬ (∀ t : B, (S (D t)) = (D (P t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_PD

theorem ne_DS_PQ : ¬ (∀ t : B, (S (D t)) = (Q (P t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_PQ

theorem ne_DS_PF : ¬ (∀ t : B, (S (D t)) = (F (P t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_PF

theorem ne_DS_PL : ¬ (∀ t : B, (S (D t)) = (L (P t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_PL

theorem ne_DS_PP : ¬ (∀ t : B, (S (D t)) = (P (P t))) := by
  intro h
  exact (by decide : (S (D (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DS_PP

theorem ne_DD_DQ : ¬ (∀ t : B, (D (D t)) = (Q (D t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (Q (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_DQ

theorem ne_DD_DF : ¬ (∀ t : B, (D (D t)) = (F (D t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_DF

theorem ne_DD_DL : ¬ (∀ t : B, (D (D t)) = (L (D t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_DL

theorem ne_DD_DP : ¬ (∀ t : B, (D (D t)) = (P (D t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_DP

theorem ne_DD_QS : ¬ (∀ t : B, (D (D t)) = (S (Q t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_QS

theorem ne_DD_QD : ¬ (∀ t : B, (D (D t)) = (D (Q t))) := by
  intro h
  exact (by decide : (D (D (⟨3, by decide⟩ : B))).val ≠ (D (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DD_QD

theorem ne_DD_QQ : ¬ (∀ t : B, (D (D t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_QQ

theorem ne_DD_QF : ¬ (∀ t : B, (D (D t)) = (F (Q t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_QF

theorem ne_DD_QL : ¬ (∀ t : B, (D (D t)) = (L (Q t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_QL

theorem ne_DD_QP : ¬ (∀ t : B, (D (D t)) = (P (Q t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_QP

theorem ne_DD_FS : ¬ (∀ t : B, (D (D t)) = (S (F t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_FS

theorem ne_DD_FD : ¬ (∀ t : B, (D (D t)) = (D (F t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_FD

theorem ne_DD_FQ : ¬ (∀ t : B, (D (D t)) = (Q (F t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_FQ

theorem ne_DD_FF : ¬ (∀ t : B, (D (D t)) = (F (F t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_FF

theorem ne_DD_FL : ¬ (∀ t : B, (D (D t)) = (L (F t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_FL

theorem ne_DD_FP : ¬ (∀ t : B, (D (D t)) = (P (F t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_FP

theorem ne_DD_LS : ¬ (∀ t : B, (D (D t)) = (S (L t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_LS

theorem ne_DD_LD : ¬ (∀ t : B, (D (D t)) = (D (L t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_LD

theorem ne_DD_LQ : ¬ (∀ t : B, (D (D t)) = (Q (L t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_LQ

theorem ne_DD_LF : ¬ (∀ t : B, (D (D t)) = (F (L t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_LF

theorem ne_DD_LL : ¬ (∀ t : B, (D (D t)) = (L (L t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_LL

theorem ne_DD_LP : ¬ (∀ t : B, (D (D t)) = (P (L t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_LP

theorem ne_DD_PS : ¬ (∀ t : B, (D (D t)) = (S (P t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_PS

theorem ne_DD_PD : ¬ (∀ t : B, (D (D t)) = (D (P t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_PD

theorem ne_DD_PQ : ¬ (∀ t : B, (D (D t)) = (Q (P t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_PQ

theorem ne_DD_PF : ¬ (∀ t : B, (D (D t)) = (F (P t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_PF

theorem ne_DD_PL : ¬ (∀ t : B, (D (D t)) = (L (P t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_PL

theorem ne_DD_PP : ¬ (∀ t : B, (D (D t)) = (P (P t))) := by
  intro h
  exact (by decide : (D (D (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DD_PP

theorem ne_DQ_DF : ¬ (∀ t : B, (Q (D t)) = (F (D t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (F (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_DF

theorem ne_DQ_DL : ¬ (∀ t : B, (Q (D t)) = (L (D t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_DL

theorem ne_DQ_DP : ¬ (∀ t : B, (Q (D t)) = (P (D t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_DP

theorem ne_DQ_QS : ¬ (∀ t : B, (Q (D t)) = (S (Q t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_QS

theorem ne_DQ_QD : ¬ (∀ t : B, (Q (D t)) = (D (Q t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_QD

theorem ne_DQ_QQ : ¬ (∀ t : B, (Q (D t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (Q (D (⟨3, by decide⟩ : B))).val ≠ (Q (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DQ_QQ

theorem ne_DQ_QF : ¬ (∀ t : B, (Q (D t)) = (F (Q t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_QF

theorem ne_DQ_QL : ¬ (∀ t : B, (Q (D t)) = (L (Q t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_QL

theorem ne_DQ_QP : ¬ (∀ t : B, (Q (D t)) = (P (Q t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_QP

theorem ne_DQ_FS : ¬ (∀ t : B, (Q (D t)) = (S (F t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_FS

theorem ne_DQ_FD : ¬ (∀ t : B, (Q (D t)) = (D (F t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_FD

theorem ne_DQ_FQ : ¬ (∀ t : B, (Q (D t)) = (Q (F t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_FQ

theorem ne_DQ_FF : ¬ (∀ t : B, (Q (D t)) = (F (F t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_FF

theorem ne_DQ_FL : ¬ (∀ t : B, (Q (D t)) = (L (F t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_FL

theorem ne_DQ_FP : ¬ (∀ t : B, (Q (D t)) = (P (F t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_FP

theorem ne_DQ_LS : ¬ (∀ t : B, (Q (D t)) = (S (L t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_LS

theorem ne_DQ_LD : ¬ (∀ t : B, (Q (D t)) = (D (L t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_LD

theorem ne_DQ_LQ : ¬ (∀ t : B, (Q (D t)) = (Q (L t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_LQ

theorem ne_DQ_LF : ¬ (∀ t : B, (Q (D t)) = (F (L t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_LF

theorem ne_DQ_LL : ¬ (∀ t : B, (Q (D t)) = (L (L t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_LL

theorem ne_DQ_LP : ¬ (∀ t : B, (Q (D t)) = (P (L t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_LP

theorem ne_DQ_PS : ¬ (∀ t : B, (Q (D t)) = (S (P t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_PS

theorem ne_DQ_PD : ¬ (∀ t : B, (Q (D t)) = (D (P t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_PD

theorem ne_DQ_PQ : ¬ (∀ t : B, (Q (D t)) = (Q (P t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_PQ

theorem ne_DQ_PF : ¬ (∀ t : B, (Q (D t)) = (F (P t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_PF

theorem ne_DQ_PL : ¬ (∀ t : B, (Q (D t)) = (L (P t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_PL

theorem ne_DQ_PP : ¬ (∀ t : B, (Q (D t)) = (P (P t))) := by
  intro h
  exact (by decide : (Q (D (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DQ_PP

theorem ne_DF_DL : ¬ (∀ t : B, (F (D t)) = (L (D t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (L (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_DL

theorem ne_DF_DP : ¬ (∀ t : B, (F (D t)) = (P (D t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_DP

theorem ne_DF_QS : ¬ (∀ t : B, (F (D t)) = (S (Q t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_QS

theorem ne_DF_QD : ¬ (∀ t : B, (F (D t)) = (D (Q t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_QD

theorem ne_DF_QQ : ¬ (∀ t : B, (F (D t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_QQ

theorem ne_DF_QF : ¬ (∀ t : B, (F (D t)) = (F (Q t))) := by
  intro h
  exact (by decide : (F (D (⟨3, by decide⟩ : B))).val ≠ (F (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DF_QF

theorem ne_DF_QL : ¬ (∀ t : B, (F (D t)) = (L (Q t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_QL

theorem ne_DF_QP : ¬ (∀ t : B, (F (D t)) = (P (Q t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_QP

theorem ne_DF_FS : ¬ (∀ t : B, (F (D t)) = (S (F t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_FS

theorem ne_DF_FD : ¬ (∀ t : B, (F (D t)) = (D (F t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_FD

theorem ne_DF_FQ : ¬ (∀ t : B, (F (D t)) = (Q (F t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_FQ

theorem ne_DF_FF : ¬ (∀ t : B, (F (D t)) = (F (F t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_FF

theorem ne_DF_FL : ¬ (∀ t : B, (F (D t)) = (L (F t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_FL

theorem ne_DF_FP : ¬ (∀ t : B, (F (D t)) = (P (F t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_FP

theorem ne_DF_LS : ¬ (∀ t : B, (F (D t)) = (S (L t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_LS

theorem ne_DF_LD : ¬ (∀ t : B, (F (D t)) = (D (L t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_LD

theorem ne_DF_LQ : ¬ (∀ t : B, (F (D t)) = (Q (L t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_LQ

theorem ne_DF_LF : ¬ (∀ t : B, (F (D t)) = (F (L t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_LF

theorem ne_DF_LL : ¬ (∀ t : B, (F (D t)) = (L (L t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_LL

theorem ne_DF_LP : ¬ (∀ t : B, (F (D t)) = (P (L t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_LP

theorem ne_DF_PS : ¬ (∀ t : B, (F (D t)) = (S (P t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_PS

theorem ne_DF_PD : ¬ (∀ t : B, (F (D t)) = (D (P t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_PD

theorem ne_DF_PQ : ¬ (∀ t : B, (F (D t)) = (Q (P t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_PQ

theorem ne_DF_PF : ¬ (∀ t : B, (F (D t)) = (F (P t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_PF

theorem ne_DF_PL : ¬ (∀ t : B, (F (D t)) = (L (P t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_PL

theorem ne_DF_PP : ¬ (∀ t : B, (F (D t)) = (P (P t))) := by
  intro h
  exact (by decide : (F (D (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DF_PP

theorem ne_DL_DP : ¬ (∀ t : B, (L (D t)) = (P (D t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (P (D (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_DP

theorem ne_DL_QS : ¬ (∀ t : B, (L (D t)) = (S (Q t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_QS

theorem ne_DL_QD : ¬ (∀ t : B, (L (D t)) = (D (Q t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_QD

theorem ne_DL_QQ : ¬ (∀ t : B, (L (D t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_QQ

theorem ne_DL_QF : ¬ (∀ t : B, (L (D t)) = (F (Q t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_QF

theorem ne_DL_QL : ¬ (∀ t : B, (L (D t)) = (L (Q t))) := by
  intro h
  exact (by decide : (L (D (⟨3, by decide⟩ : B))).val ≠ (L (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DL_QL

theorem ne_DL_QP : ¬ (∀ t : B, (L (D t)) = (P (Q t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_QP

theorem ne_DL_FS : ¬ (∀ t : B, (L (D t)) = (S (F t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_FS

theorem ne_DL_FD : ¬ (∀ t : B, (L (D t)) = (D (F t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_FD

theorem ne_DL_FQ : ¬ (∀ t : B, (L (D t)) = (Q (F t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_FQ

theorem ne_DL_FF : ¬ (∀ t : B, (L (D t)) = (F (F t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_FF

theorem ne_DL_FL : ¬ (∀ t : B, (L (D t)) = (L (F t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_FL

theorem ne_DL_FP : ¬ (∀ t : B, (L (D t)) = (P (F t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_FP

theorem ne_DL_LS : ¬ (∀ t : B, (L (D t)) = (S (L t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_LS

theorem ne_DL_LD : ¬ (∀ t : B, (L (D t)) = (D (L t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_LD

theorem ne_DL_LQ : ¬ (∀ t : B, (L (D t)) = (Q (L t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_LQ

theorem ne_DL_LF : ¬ (∀ t : B, (L (D t)) = (F (L t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_LF

theorem ne_DL_LL : ¬ (∀ t : B, (L (D t)) = (L (L t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_LL

theorem ne_DL_LP : ¬ (∀ t : B, (L (D t)) = (P (L t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_LP

theorem ne_DL_PS : ¬ (∀ t : B, (L (D t)) = (S (P t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_PS

theorem ne_DL_PD : ¬ (∀ t : B, (L (D t)) = (D (P t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_PD

theorem ne_DL_PQ : ¬ (∀ t : B, (L (D t)) = (Q (P t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_PQ

theorem ne_DL_PF : ¬ (∀ t : B, (L (D t)) = (F (P t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_PF

theorem ne_DL_PL : ¬ (∀ t : B, (L (D t)) = (L (P t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_PL

theorem ne_DL_PP : ¬ (∀ t : B, (L (D t)) = (P (P t))) := by
  intro h
  exact (by decide : (L (D (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DL_PP

theorem ne_DP_QS : ¬ (∀ t : B, (P (D t)) = (S (Q t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (S (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_QS

theorem ne_DP_QD : ¬ (∀ t : B, (P (D t)) = (D (Q t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_QD

theorem ne_DP_QQ : ¬ (∀ t : B, (P (D t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_QQ

theorem ne_DP_QF : ¬ (∀ t : B, (P (D t)) = (F (Q t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_QF

theorem ne_DP_QL : ¬ (∀ t : B, (P (D t)) = (L (Q t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_QL

theorem ne_DP_QP : ¬ (∀ t : B, (P (D t)) = (P (Q t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (P (Q (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_QP

theorem ne_DP_FS : ¬ (∀ t : B, (P (D t)) = (S (F t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_FS

theorem ne_DP_FD : ¬ (∀ t : B, (P (D t)) = (D (F t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_FD

theorem ne_DP_FQ : ¬ (∀ t : B, (P (D t)) = (Q (F t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_FQ

theorem ne_DP_FF : ¬ (∀ t : B, (P (D t)) = (F (F t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (F (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_FF

theorem ne_DP_FL : ¬ (∀ t : B, (P (D t)) = (L (F t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_FL

theorem eq_DP_FP : ∀ t : B, (P (D t)) = (P (F t)) := by
  intro t
  have h₁ : (P (D t)) = (⟨2, by decide⟩ : B) := pairDP t
  have h₂ : (P (F t)) = (⟨2, by decide⟩ : B) := pairFP t
  exact h₁.trans h₂.symm
#print axioms eq_DP_FP

theorem ne_DP_LS : ¬ (∀ t : B, (P (D t)) = (S (L t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_LS

theorem ne_DP_LD : ¬ (∀ t : B, (P (D t)) = (D (L t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_LD

theorem ne_DP_LQ : ¬ (∀ t : B, (P (D t)) = (Q (L t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_LQ

theorem ne_DP_LF : ¬ (∀ t : B, (P (D t)) = (F (L t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_LF

theorem ne_DP_LL : ¬ (∀ t : B, (P (D t)) = (L (L t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_LL

theorem eq_DP_LP : ∀ t : B, (P (D t)) = (P (L t)) := by
  intro t
  have h₁ : (P (D t)) = (⟨2, by decide⟩ : B) := pairDP t
  have h₂ : (P (L t)) = (⟨2, by decide⟩ : B) := pairLP t
  exact h₁.trans h₂.symm
#print axioms eq_DP_LP

theorem ne_DP_PS : ¬ (∀ t : B, (P (D t)) = (S (P t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_PS

theorem ne_DP_PD : ¬ (∀ t : B, (P (D t)) = (D (P t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_PD

theorem ne_DP_PQ : ¬ (∀ t : B, (P (D t)) = (Q (P t))) := by
  intro h
  exact (by decide : (P (D (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_DP_PQ

theorem ne_DP_PF : ¬ (∀ t : B, (P (D t)) = (F (P t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_PF

theorem ne_DP_PL : ¬ (∀ t : B, (P (D t)) = (L (P t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_PL

theorem ne_DP_PP : ¬ (∀ t : B, (P (D t)) = (P (P t))) := by
  intro h
  exact (by decide : (P (D (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_DP_PP

theorem ne_QS_QD : ¬ (∀ t : B, (S (Q t)) = (D (Q t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (D (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_QD

theorem ne_QS_QQ : ¬ (∀ t : B, (S (Q t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_QQ

theorem ne_QS_QF : ¬ (∀ t : B, (S (Q t)) = (F (Q t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_QF

theorem ne_QS_QL : ¬ (∀ t : B, (S (Q t)) = (L (Q t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_QL

theorem ne_QS_QP : ¬ (∀ t : B, (S (Q t)) = (P (Q t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_QP

theorem ne_QS_FS : ¬ (∀ t : B, (S (Q t)) = (S (F t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_FS

theorem ne_QS_FD : ¬ (∀ t : B, (S (Q t)) = (D (F t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_FD

theorem ne_QS_FQ : ¬ (∀ t : B, (S (Q t)) = (Q (F t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_FQ

theorem ne_QS_FF : ¬ (∀ t : B, (S (Q t)) = (F (F t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_FF

theorem ne_QS_FL : ¬ (∀ t : B, (S (Q t)) = (L (F t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_FL

theorem ne_QS_FP : ¬ (∀ t : B, (S (Q t)) = (P (F t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_FP

theorem ne_QS_LS : ¬ (∀ t : B, (S (Q t)) = (S (L t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_LS

theorem ne_QS_LD : ¬ (∀ t : B, (S (Q t)) = (D (L t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_LD

theorem ne_QS_LQ : ¬ (∀ t : B, (S (Q t)) = (Q (L t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_LQ

theorem ne_QS_LF : ¬ (∀ t : B, (S (Q t)) = (F (L t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_LF

theorem ne_QS_LL : ¬ (∀ t : B, (S (Q t)) = (L (L t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_LL

theorem ne_QS_LP : ¬ (∀ t : B, (S (Q t)) = (P (L t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_LP

theorem ne_QS_PS : ¬ (∀ t : B, (S (Q t)) = (S (P t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_PS

theorem ne_QS_PD : ¬ (∀ t : B, (S (Q t)) = (D (P t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_PD

theorem ne_QS_PQ : ¬ (∀ t : B, (S (Q t)) = (Q (P t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_PQ

theorem ne_QS_PF : ¬ (∀ t : B, (S (Q t)) = (F (P t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_PF

theorem ne_QS_PL : ¬ (∀ t : B, (S (Q t)) = (L (P t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_PL

theorem ne_QS_PP : ¬ (∀ t : B, (S (Q t)) = (P (P t))) := by
  intro h
  exact (by decide : (S (Q (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QS_PP

theorem ne_QD_QQ : ¬ (∀ t : B, (D (Q t)) = (Q (Q t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (Q (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_QQ

theorem ne_QD_QF : ¬ (∀ t : B, (D (Q t)) = (F (Q t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_QF

theorem ne_QD_QL : ¬ (∀ t : B, (D (Q t)) = (L (Q t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_QL

theorem ne_QD_QP : ¬ (∀ t : B, (D (Q t)) = (P (Q t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_QP

theorem ne_QD_FS : ¬ (∀ t : B, (D (Q t)) = (S (F t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_FS

theorem ne_QD_FD : ¬ (∀ t : B, (D (Q t)) = (D (F t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_FD

theorem ne_QD_FQ : ¬ (∀ t : B, (D (Q t)) = (Q (F t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_FQ

theorem ne_QD_FF : ¬ (∀ t : B, (D (Q t)) = (F (F t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_FF

theorem ne_QD_FL : ¬ (∀ t : B, (D (Q t)) = (L (F t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_FL

theorem ne_QD_FP : ¬ (∀ t : B, (D (Q t)) = (P (F t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_FP

theorem ne_QD_LS : ¬ (∀ t : B, (D (Q t)) = (S (L t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_LS

theorem ne_QD_LD : ¬ (∀ t : B, (D (Q t)) = (D (L t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_LD

theorem ne_QD_LQ : ¬ (∀ t : B, (D (Q t)) = (Q (L t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_LQ

theorem ne_QD_LF : ¬ (∀ t : B, (D (Q t)) = (F (L t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_LF

theorem ne_QD_LL : ¬ (∀ t : B, (D (Q t)) = (L (L t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_LL

theorem ne_QD_LP : ¬ (∀ t : B, (D (Q t)) = (P (L t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_LP

theorem ne_QD_PS : ¬ (∀ t : B, (D (Q t)) = (S (P t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_PS

theorem ne_QD_PD : ¬ (∀ t : B, (D (Q t)) = (D (P t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_PD

theorem ne_QD_PQ : ¬ (∀ t : B, (D (Q t)) = (Q (P t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_PQ

theorem ne_QD_PF : ¬ (∀ t : B, (D (Q t)) = (F (P t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_PF

theorem ne_QD_PL : ¬ (∀ t : B, (D (Q t)) = (L (P t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_PL

theorem ne_QD_PP : ¬ (∀ t : B, (D (Q t)) = (P (P t))) := by
  intro h
  exact (by decide : (D (Q (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QD_PP

theorem ne_QQ_QF : ¬ (∀ t : B, (Q (Q t)) = (F (Q t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (F (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_QF

theorem ne_QQ_QL : ¬ (∀ t : B, (Q (Q t)) = (L (Q t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_QL

theorem ne_QQ_QP : ¬ (∀ t : B, (Q (Q t)) = (P (Q t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_QP

theorem ne_QQ_FS : ¬ (∀ t : B, (Q (Q t)) = (S (F t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_FS

theorem ne_QQ_FD : ¬ (∀ t : B, (Q (Q t)) = (D (F t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_FD

theorem ne_QQ_FQ : ¬ (∀ t : B, (Q (Q t)) = (Q (F t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_FQ

theorem ne_QQ_FF : ¬ (∀ t : B, (Q (Q t)) = (F (F t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_FF

theorem ne_QQ_FL : ¬ (∀ t : B, (Q (Q t)) = (L (F t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_FL

theorem ne_QQ_FP : ¬ (∀ t : B, (Q (Q t)) = (P (F t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_FP

theorem ne_QQ_LS : ¬ (∀ t : B, (Q (Q t)) = (S (L t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_LS

theorem ne_QQ_LD : ¬ (∀ t : B, (Q (Q t)) = (D (L t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_LD

theorem ne_QQ_LQ : ¬ (∀ t : B, (Q (Q t)) = (Q (L t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_LQ

theorem ne_QQ_LF : ¬ (∀ t : B, (Q (Q t)) = (F (L t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_LF

theorem ne_QQ_LL : ¬ (∀ t : B, (Q (Q t)) = (L (L t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_LL

theorem ne_QQ_LP : ¬ (∀ t : B, (Q (Q t)) = (P (L t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_LP

theorem ne_QQ_PS : ¬ (∀ t : B, (Q (Q t)) = (S (P t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_PS

theorem ne_QQ_PD : ¬ (∀ t : B, (Q (Q t)) = (D (P t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_PD

theorem ne_QQ_PQ : ¬ (∀ t : B, (Q (Q t)) = (Q (P t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_PQ

theorem ne_QQ_PF : ¬ (∀ t : B, (Q (Q t)) = (F (P t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_PF

theorem ne_QQ_PL : ¬ (∀ t : B, (Q (Q t)) = (L (P t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_PL

theorem ne_QQ_PP : ¬ (∀ t : B, (Q (Q t)) = (P (P t))) := by
  intro h
  exact (by decide : (Q (Q (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QQ_PP

theorem ne_QF_QL : ¬ (∀ t : B, (F (Q t)) = (L (Q t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (L (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_QL

theorem ne_QF_QP : ¬ (∀ t : B, (F (Q t)) = (P (Q t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_QP

theorem ne_QF_FS : ¬ (∀ t : B, (F (Q t)) = (S (F t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_FS

theorem ne_QF_FD : ¬ (∀ t : B, (F (Q t)) = (D (F t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_FD

theorem ne_QF_FQ : ¬ (∀ t : B, (F (Q t)) = (Q (F t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_FQ

theorem ne_QF_FF : ¬ (∀ t : B, (F (Q t)) = (F (F t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_FF

theorem ne_QF_FL : ¬ (∀ t : B, (F (Q t)) = (L (F t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_FL

theorem ne_QF_FP : ¬ (∀ t : B, (F (Q t)) = (P (F t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_FP

theorem ne_QF_LS : ¬ (∀ t : B, (F (Q t)) = (S (L t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_LS

theorem ne_QF_LD : ¬ (∀ t : B, (F (Q t)) = (D (L t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_LD

theorem ne_QF_LQ : ¬ (∀ t : B, (F (Q t)) = (Q (L t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_LQ

theorem ne_QF_LF : ¬ (∀ t : B, (F (Q t)) = (F (L t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_LF

theorem ne_QF_LL : ¬ (∀ t : B, (F (Q t)) = (L (L t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_LL

theorem ne_QF_LP : ¬ (∀ t : B, (F (Q t)) = (P (L t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_LP

theorem ne_QF_PS : ¬ (∀ t : B, (F (Q t)) = (S (P t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_PS

theorem ne_QF_PD : ¬ (∀ t : B, (F (Q t)) = (D (P t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_PD

theorem ne_QF_PQ : ¬ (∀ t : B, (F (Q t)) = (Q (P t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_PQ

theorem ne_QF_PF : ¬ (∀ t : B, (F (Q t)) = (F (P t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_PF

theorem ne_QF_PL : ¬ (∀ t : B, (F (Q t)) = (L (P t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_PL

theorem ne_QF_PP : ¬ (∀ t : B, (F (Q t)) = (P (P t))) := by
  intro h
  exact (by decide : (F (Q (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QF_PP

theorem ne_QL_QP : ¬ (∀ t : B, (L (Q t)) = (P (Q t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (P (Q (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_QP

theorem ne_QL_FS : ¬ (∀ t : B, (L (Q t)) = (S (F t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_FS

theorem ne_QL_FD : ¬ (∀ t : B, (L (Q t)) = (D (F t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_FD

theorem ne_QL_FQ : ¬ (∀ t : B, (L (Q t)) = (Q (F t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_FQ

theorem ne_QL_FF : ¬ (∀ t : B, (L (Q t)) = (F (F t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_FF

theorem ne_QL_FL : ¬ (∀ t : B, (L (Q t)) = (L (F t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_FL

theorem ne_QL_FP : ¬ (∀ t : B, (L (Q t)) = (P (F t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_FP

theorem ne_QL_LS : ¬ (∀ t : B, (L (Q t)) = (S (L t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_LS

theorem ne_QL_LD : ¬ (∀ t : B, (L (Q t)) = (D (L t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_LD

theorem ne_QL_LQ : ¬ (∀ t : B, (L (Q t)) = (Q (L t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_LQ

theorem ne_QL_LF : ¬ (∀ t : B, (L (Q t)) = (F (L t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_LF

theorem ne_QL_LL : ¬ (∀ t : B, (L (Q t)) = (L (L t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_LL

theorem ne_QL_LP : ¬ (∀ t : B, (L (Q t)) = (P (L t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_LP

theorem ne_QL_PS : ¬ (∀ t : B, (L (Q t)) = (S (P t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_PS

theorem ne_QL_PD : ¬ (∀ t : B, (L (Q t)) = (D (P t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_PD

theorem ne_QL_PQ : ¬ (∀ t : B, (L (Q t)) = (Q (P t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_PQ

theorem ne_QL_PF : ¬ (∀ t : B, (L (Q t)) = (F (P t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_PF

theorem ne_QL_PL : ¬ (∀ t : B, (L (Q t)) = (L (P t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_PL

theorem ne_QL_PP : ¬ (∀ t : B, (L (Q t)) = (P (P t))) := by
  intro h
  exact (by decide : (L (Q (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QL_PP

theorem ne_QP_FS : ¬ (∀ t : B, (P (Q t)) = (S (F t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (S (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_FS

theorem ne_QP_FD : ¬ (∀ t : B, (P (Q t)) = (D (F t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_FD

theorem ne_QP_FQ : ¬ (∀ t : B, (P (Q t)) = (Q (F t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_FQ

theorem ne_QP_FF : ¬ (∀ t : B, (P (Q t)) = (F (F t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (F (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_FF

theorem ne_QP_FL : ¬ (∀ t : B, (P (Q t)) = (L (F t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_FL

theorem ne_QP_FP : ¬ (∀ t : B, (P (Q t)) = (P (F t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_FP

theorem ne_QP_LS : ¬ (∀ t : B, (P (Q t)) = (S (L t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_LS

theorem ne_QP_LD : ¬ (∀ t : B, (P (Q t)) = (D (L t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_LD

theorem ne_QP_LQ : ¬ (∀ t : B, (P (Q t)) = (Q (L t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_LQ

theorem ne_QP_LF : ¬ (∀ t : B, (P (Q t)) = (F (L t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_LF

theorem ne_QP_LL : ¬ (∀ t : B, (P (Q t)) = (L (L t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_LL

theorem ne_QP_LP : ¬ (∀ t : B, (P (Q t)) = (P (L t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_LP

theorem ne_QP_PS : ¬ (∀ t : B, (P (Q t)) = (S (P t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_PS

theorem ne_QP_PD : ¬ (∀ t : B, (P (Q t)) = (D (P t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_PD

theorem ne_QP_PQ : ¬ (∀ t : B, (P (Q t)) = (Q (P t))) := by
  intro h
  exact (by decide : (P (Q (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_QP_PQ

theorem ne_QP_PF : ¬ (∀ t : B, (P (Q t)) = (F (P t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_PF

theorem ne_QP_PL : ¬ (∀ t : B, (P (Q t)) = (L (P t))) := by
  intro h
  exact (by decide : (P (Q (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_QP_PL

theorem eq_QP_PP : ∀ t : B, (P (Q t)) = (P (P t)) := by
  intro t
  have h₁ : (P (Q t)) = P t := leastSquare t
  have h₂ : (P (P t)) = P t := leastAgain t
  exact h₁.trans h₂.symm
#print axioms eq_QP_PP

theorem ne_FS_FD : ¬ (∀ t : B, (S (F t)) = (D (F t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (D (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_FD

theorem ne_FS_FQ : ¬ (∀ t : B, (S (F t)) = (Q (F t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (Q (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_FQ

theorem ne_FS_FF : ¬ (∀ t : B, (S (F t)) = (F (F t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_FF

theorem ne_FS_FL : ¬ (∀ t : B, (S (F t)) = (L (F t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_FL

theorem ne_FS_FP : ¬ (∀ t : B, (S (F t)) = (P (F t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_FP

theorem ne_FS_LS : ¬ (∀ t : B, (S (F t)) = (S (L t))) := by
  intro h
  exact (by decide : (S (F (⟨4, by decide⟩ : B))).val ≠ (S (L (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_FS_LS

theorem ne_FS_LD : ¬ (∀ t : B, (S (F t)) = (D (L t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_LD

theorem ne_FS_LQ : ¬ (∀ t : B, (S (F t)) = (Q (L t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_LQ

theorem ne_FS_LF : ¬ (∀ t : B, (S (F t)) = (F (L t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_LF

theorem ne_FS_LL : ¬ (∀ t : B, (S (F t)) = (L (L t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_LL

theorem ne_FS_LP : ¬ (∀ t : B, (S (F t)) = (P (L t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_LP

theorem ne_FS_PS : ¬ (∀ t : B, (S (F t)) = (S (P t))) := by
  intro h
  exact (by decide : (S (F (⟨3, by decide⟩ : B))).val ≠ (S (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FS_PS

theorem ne_FS_PD : ¬ (∀ t : B, (S (F t)) = (D (P t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_PD

theorem ne_FS_PQ : ¬ (∀ t : B, (S (F t)) = (Q (P t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_PQ

theorem ne_FS_PF : ¬ (∀ t : B, (S (F t)) = (F (P t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_PF

theorem ne_FS_PL : ¬ (∀ t : B, (S (F t)) = (L (P t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_PL

theorem ne_FS_PP : ¬ (∀ t : B, (S (F t)) = (P (P t))) := by
  intro h
  exact (by decide : (S (F (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FS_PP

theorem ne_FD_FQ : ¬ (∀ t : B, (D (F t)) = (Q (F t))) := by
  intro h
  exact (by decide : (D (F (⟨3, by decide⟩ : B))).val ≠ (Q (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FD_FQ

theorem ne_FD_FF : ¬ (∀ t : B, (D (F t)) = (F (F t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_FF

theorem ne_FD_FL : ¬ (∀ t : B, (D (F t)) = (L (F t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_FL

theorem ne_FD_FP : ¬ (∀ t : B, (D (F t)) = (P (F t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_FP

theorem ne_FD_LS : ¬ (∀ t : B, (D (F t)) = (S (L t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_LS

theorem ne_FD_LD : ¬ (∀ t : B, (D (F t)) = (D (L t))) := by
  intro h
  exact (by decide : (D (F (⟨4, by decide⟩ : B))).val ≠ (D (L (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_FD_LD

theorem ne_FD_LQ : ¬ (∀ t : B, (D (F t)) = (Q (L t))) := by
  intro h
  exact (by decide : (D (F (⟨3, by decide⟩ : B))).val ≠ (Q (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FD_LQ

theorem ne_FD_LF : ¬ (∀ t : B, (D (F t)) = (F (L t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_LF

theorem ne_FD_LL : ¬ (∀ t : B, (D (F t)) = (L (L t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_LL

theorem ne_FD_LP : ¬ (∀ t : B, (D (F t)) = (P (L t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_LP

theorem ne_FD_PS : ¬ (∀ t : B, (D (F t)) = (S (P t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_PS

theorem ne_FD_PD : ¬ (∀ t : B, (D (F t)) = (D (P t))) := by
  intro h
  exact (by decide : (D (F (⟨3, by decide⟩ : B))).val ≠ (D (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FD_PD

theorem ne_FD_PQ : ¬ (∀ t : B, (D (F t)) = (Q (P t))) := by
  intro h
  exact (by decide : (D (F (⟨3, by decide⟩ : B))).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FD_PQ

theorem ne_FD_PF : ¬ (∀ t : B, (D (F t)) = (F (P t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_PF

theorem ne_FD_PL : ¬ (∀ t : B, (D (F t)) = (L (P t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_PL

theorem ne_FD_PP : ¬ (∀ t : B, (D (F t)) = (P (P t))) := by
  intro h
  exact (by decide : (D (F (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FD_PP

theorem ne_FQ_FF : ¬ (∀ t : B, (Q (F t)) = (F (F t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (F (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_FF

theorem ne_FQ_FL : ¬ (∀ t : B, (Q (F t)) = (L (F t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (L (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_FL

theorem ne_FQ_FP : ¬ (∀ t : B, (Q (F t)) = (P (F t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (P (F (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_FP

theorem ne_FQ_LS : ¬ (∀ t : B, (Q (F t)) = (S (L t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_LS

theorem ne_FQ_LD : ¬ (∀ t : B, (Q (F t)) = (D (L t))) := by
  intro h
  exact (by decide : (Q (F (⟨3, by decide⟩ : B))).val ≠ (D (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FQ_LD

theorem ne_FQ_LQ : ¬ (∀ t : B, (Q (F t)) = (Q (L t))) := by
  intro h
  exact (by decide : (Q (F (⟨4, by decide⟩ : B))).val ≠ (Q (L (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_FQ_LQ

theorem ne_FQ_LF : ¬ (∀ t : B, (Q (F t)) = (F (L t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_LF

theorem ne_FQ_LL : ¬ (∀ t : B, (Q (F t)) = (L (L t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_LL

theorem ne_FQ_LP : ¬ (∀ t : B, (Q (F t)) = (P (L t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_LP

theorem ne_FQ_PS : ¬ (∀ t : B, (Q (F t)) = (S (P t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_PS

theorem ne_FQ_PD : ¬ (∀ t : B, (Q (F t)) = (D (P t))) := by
  intro h
  exact (by decide : (Q (F (⟨3, by decide⟩ : B))).val ≠ (D (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FQ_PD

theorem ne_FQ_PQ : ¬ (∀ t : B, (Q (F t)) = (Q (P t))) := by
  intro h
  exact (by decide : (Q (F (⟨3, by decide⟩ : B))).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FQ_PQ

theorem ne_FQ_PF : ¬ (∀ t : B, (Q (F t)) = (F (P t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_PF

theorem ne_FQ_PL : ¬ (∀ t : B, (Q (F t)) = (L (P t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_PL

theorem ne_FQ_PP : ¬ (∀ t : B, (Q (F t)) = (P (P t))) := by
  intro h
  exact (by decide : (Q (F (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FQ_PP

theorem ne_FF_FL : ¬ (∀ t : B, (F (F t)) = (L (F t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (L (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_FL

theorem ne_FF_FP : ¬ (∀ t : B, (F (F t)) = (P (F t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_FP

theorem ne_FF_LS : ¬ (∀ t : B, (F (F t)) = (S (L t))) := by
  intro h
  exact (by decide : (F (F (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FF_LS

theorem ne_FF_LD : ¬ (∀ t : B, (F (F t)) = (D (L t))) := by
  intro h
  exact (by decide : (F (F (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FF_LD

theorem ne_FF_LQ : ¬ (∀ t : B, (F (F t)) = (Q (L t))) := by
  intro h
  exact (by decide : (F (F (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FF_LQ

theorem ne_FF_LF : ¬ (∀ t : B, (F (F t)) = (F (L t))) := by
  intro h
  exact (by decide : (F (F (⟨4, by decide⟩ : B))).val ≠ (F (L (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_FF_LF

theorem ne_FF_LL : ¬ (∀ t : B, (F (F t)) = (L (L t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_LL

theorem ne_FF_LP : ¬ (∀ t : B, (F (F t)) = (P (L t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_LP

theorem ne_FF_PS : ¬ (∀ t : B, (F (F t)) = (S (P t))) := by
  intro h
  exact (by decide : (F (F (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FF_PS

theorem ne_FF_PD : ¬ (∀ t : B, (F (F t)) = (D (P t))) := by
  intro h
  exact (by decide : (F (F (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FF_PD

theorem ne_FF_PQ : ¬ (∀ t : B, (F (F t)) = (Q (P t))) := by
  intro h
  exact (by decide : (F (F (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FF_PQ

theorem ne_FF_PF : ¬ (∀ t : B, (F (F t)) = (F (P t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_PF

theorem ne_FF_PL : ¬ (∀ t : B, (F (F t)) = (L (P t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_PL

theorem ne_FF_PP : ¬ (∀ t : B, (F (F t)) = (P (P t))) := by
  intro h
  exact (by decide : (F (F (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FF_PP

theorem ne_FL_FP : ¬ (∀ t : B, (L (F t)) = (P (F t))) := by
  intro h
  exact (by decide : (L (F (⟨3, by decide⟩ : B))).val ≠ (P (F (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FL_FP

theorem ne_FL_LS : ¬ (∀ t : B, (L (F t)) = (S (L t))) := by
  intro h
  exact (by decide : (L (F (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FL_LS

theorem ne_FL_LD : ¬ (∀ t : B, (L (F t)) = (D (L t))) := by
  intro h
  exact (by decide : (L (F (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FL_LD

theorem ne_FL_LQ : ¬ (∀ t : B, (L (F t)) = (Q (L t))) := by
  intro h
  exact (by decide : (L (F (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FL_LQ

theorem ne_FL_LF : ¬ (∀ t : B, (L (F t)) = (F (L t))) := by
  intro h
  exact (by decide : (L (F (⟨3, by decide⟩ : B))).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FL_LF

theorem ne_FL_LL : ¬ (∀ t : B, (L (F t)) = (L (L t))) := by
  intro h
  exact (by decide : (L (F (⟨4, by decide⟩ : B))).val ≠ (L (L (⟨4, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨4, by decide⟩ : B)))
#print axioms ne_FL_LL

theorem ne_FL_LP : ¬ (∀ t : B, (L (F t)) = (P (L t))) := by
  intro h
  exact (by decide : (L (F (⟨3, by decide⟩ : B))).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FL_LP

theorem ne_FL_PS : ¬ (∀ t : B, (L (F t)) = (S (P t))) := by
  intro h
  exact (by decide : (L (F (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FL_PS

theorem ne_FL_PD : ¬ (∀ t : B, (L (F t)) = (D (P t))) := by
  intro h
  exact (by decide : (L (F (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FL_PD

theorem ne_FL_PQ : ¬ (∀ t : B, (L (F t)) = (Q (P t))) := by
  intro h
  exact (by decide : (L (F (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FL_PQ

theorem ne_FL_PF : ¬ (∀ t : B, (L (F t)) = (F (P t))) := by
  intro h
  exact (by decide : (L (F (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FL_PF

theorem ne_FL_PL : ¬ (∀ t : B, (L (F t)) = (L (P t))) := by
  intro h
  exact (by decide : (L (F (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FL_PL

theorem ne_FL_PP : ¬ (∀ t : B, (L (F t)) = (P (P t))) := by
  intro h
  exact (by decide : (L (F (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FL_PP

theorem ne_FP_LS : ¬ (∀ t : B, (P (F t)) = (S (L t))) := by
  intro h
  exact (by decide : (P (F (⟨2, by decide⟩ : B))).val ≠ (S (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FP_LS

theorem ne_FP_LD : ¬ (∀ t : B, (P (F t)) = (D (L t))) := by
  intro h
  exact (by decide : (P (F (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FP_LD

theorem ne_FP_LQ : ¬ (∀ t : B, (P (F t)) = (Q (L t))) := by
  intro h
  exact (by decide : (P (F (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FP_LQ

theorem ne_FP_LF : ¬ (∀ t : B, (P (F t)) = (F (L t))) := by
  intro h
  exact (by decide : (P (F (⟨3, by decide⟩ : B))).val ≠ (F (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FP_LF

theorem ne_FP_LL : ¬ (∀ t : B, (P (F t)) = (L (L t))) := by
  intro h
  exact (by decide : (P (F (⟨3, by decide⟩ : B))).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FP_LL

theorem eq_FP_LP : ∀ t : B, (P (F t)) = (P (L t)) := by
  intro t
  have h₁ : (P (F t)) = (⟨2, by decide⟩ : B) := pairFP t
  have h₂ : (P (L t)) = (⟨2, by decide⟩ : B) := pairLP t
  exact h₁.trans h₂.symm
#print axioms eq_FP_LP

theorem ne_FP_PS : ¬ (∀ t : B, (P (F t)) = (S (P t))) := by
  intro h
  exact (by decide : (P (F (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FP_PS

theorem ne_FP_PD : ¬ (∀ t : B, (P (F t)) = (D (P t))) := by
  intro h
  exact (by decide : (P (F (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FP_PD

theorem ne_FP_PQ : ¬ (∀ t : B, (P (F t)) = (Q (P t))) := by
  intro h
  exact (by decide : (P (F (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_FP_PQ

theorem ne_FP_PF : ¬ (∀ t : B, (P (F t)) = (F (P t))) := by
  intro h
  exact (by decide : (P (F (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FP_PF

theorem ne_FP_PL : ¬ (∀ t : B, (P (F t)) = (L (P t))) := by
  intro h
  exact (by decide : (P (F (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FP_PL

theorem ne_FP_PP : ¬ (∀ t : B, (P (F t)) = (P (P t))) := by
  intro h
  exact (by decide : (P (F (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_FP_PP

theorem ne_LS_LD : ¬ (∀ t : B, (S (L t)) = (D (L t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (D (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_LD

theorem ne_LS_LQ : ¬ (∀ t : B, (S (L t)) = (Q (L t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (Q (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_LQ

theorem ne_LS_LF : ¬ (∀ t : B, (S (L t)) = (F (L t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_LF

theorem ne_LS_LL : ¬ (∀ t : B, (S (L t)) = (L (L t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_LL

theorem ne_LS_LP : ¬ (∀ t : B, (S (L t)) = (P (L t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_LP

theorem ne_LS_PS : ¬ (∀ t : B, (S (L t)) = (S (P t))) := by
  intro h
  exact (by decide : (S (L (⟨3, by decide⟩ : B))).val ≠ (S (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LS_PS

theorem ne_LS_PD : ¬ (∀ t : B, (S (L t)) = (D (P t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_PD

theorem ne_LS_PQ : ¬ (∀ t : B, (S (L t)) = (Q (P t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_PQ

theorem ne_LS_PF : ¬ (∀ t : B, (S (L t)) = (F (P t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_PF

theorem ne_LS_PL : ¬ (∀ t : B, (S (L t)) = (L (P t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_PL

theorem ne_LS_PP : ¬ (∀ t : B, (S (L t)) = (P (P t))) := by
  intro h
  exact (by decide : (S (L (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LS_PP

theorem ne_LD_LQ : ¬ (∀ t : B, (D (L t)) = (Q (L t))) := by
  intro h
  exact (by decide : (D (L (⟨3, by decide⟩ : B))).val ≠ (Q (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LD_LQ

theorem ne_LD_LF : ¬ (∀ t : B, (D (L t)) = (F (L t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_LF

theorem ne_LD_LL : ¬ (∀ t : B, (D (L t)) = (L (L t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_LL

theorem ne_LD_LP : ¬ (∀ t : B, (D (L t)) = (P (L t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_LP

theorem ne_LD_PS : ¬ (∀ t : B, (D (L t)) = (S (P t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_PS

theorem ne_LD_PD : ¬ (∀ t : B, (D (L t)) = (D (P t))) := by
  intro h
  exact (by decide : (D (L (⟨3, by decide⟩ : B))).val ≠ (D (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LD_PD

theorem ne_LD_PQ : ¬ (∀ t : B, (D (L t)) = (Q (P t))) := by
  intro h
  exact (by decide : (D (L (⟨3, by decide⟩ : B))).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LD_PQ

theorem ne_LD_PF : ¬ (∀ t : B, (D (L t)) = (F (P t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_PF

theorem ne_LD_PL : ¬ (∀ t : B, (D (L t)) = (L (P t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_PL

theorem ne_LD_PP : ¬ (∀ t : B, (D (L t)) = (P (P t))) := by
  intro h
  exact (by decide : (D (L (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LD_PP

theorem ne_LQ_LF : ¬ (∀ t : B, (Q (L t)) = (F (L t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (F (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_LF

theorem ne_LQ_LL : ¬ (∀ t : B, (Q (L t)) = (L (L t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (L (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_LL

theorem ne_LQ_LP : ¬ (∀ t : B, (Q (L t)) = (P (L t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (P (L (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_LP

theorem ne_LQ_PS : ¬ (∀ t : B, (Q (L t)) = (S (P t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_PS

theorem ne_LQ_PD : ¬ (∀ t : B, (Q (L t)) = (D (P t))) := by
  intro h
  exact (by decide : (Q (L (⟨3, by decide⟩ : B))).val ≠ (D (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LQ_PD

theorem ne_LQ_PQ : ¬ (∀ t : B, (Q (L t)) = (Q (P t))) := by
  intro h
  exact (by decide : (Q (L (⟨3, by decide⟩ : B))).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LQ_PQ

theorem ne_LQ_PF : ¬ (∀ t : B, (Q (L t)) = (F (P t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_PF

theorem ne_LQ_PL : ¬ (∀ t : B, (Q (L t)) = (L (P t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_PL

theorem ne_LQ_PP : ¬ (∀ t : B, (Q (L t)) = (P (P t))) := by
  intro h
  exact (by decide : (Q (L (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LQ_PP

theorem ne_LF_LL : ¬ (∀ t : B, (F (L t)) = (L (L t))) := by
  intro h
  exact (by decide : (F (L (⟨3, by decide⟩ : B))).val ≠ (L (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LF_LL

theorem ne_LF_LP : ¬ (∀ t : B, (F (L t)) = (P (L t))) := by
  intro h
  exact (by decide : (F (L (⟨3, by decide⟩ : B))).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LF_LP

theorem ne_LF_PS : ¬ (∀ t : B, (F (L t)) = (S (P t))) := by
  intro h
  exact (by decide : (F (L (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LF_PS

theorem ne_LF_PD : ¬ (∀ t : B, (F (L t)) = (D (P t))) := by
  intro h
  exact (by decide : (F (L (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LF_PD

theorem ne_LF_PQ : ¬ (∀ t : B, (F (L t)) = (Q (P t))) := by
  intro h
  exact (by decide : (F (L (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LF_PQ

theorem ne_LF_PF : ¬ (∀ t : B, (F (L t)) = (F (P t))) := by
  intro h
  exact (by decide : (F (L (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LF_PF

theorem ne_LF_PL : ¬ (∀ t : B, (F (L t)) = (L (P t))) := by
  intro h
  exact (by decide : (F (L (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LF_PL

theorem ne_LF_PP : ¬ (∀ t : B, (F (L t)) = (P (P t))) := by
  intro h
  exact (by decide : (F (L (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LF_PP

theorem ne_LL_LP : ¬ (∀ t : B, (L (L t)) = (P (L t))) := by
  intro h
  exact (by decide : (L (L (⟨3, by decide⟩ : B))).val ≠ (P (L (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LL_LP

theorem ne_LL_PS : ¬ (∀ t : B, (L (L t)) = (S (P t))) := by
  intro h
  exact (by decide : (L (L (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LL_PS

theorem ne_LL_PD : ¬ (∀ t : B, (L (L t)) = (D (P t))) := by
  intro h
  exact (by decide : (L (L (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LL_PD

theorem ne_LL_PQ : ¬ (∀ t : B, (L (L t)) = (Q (P t))) := by
  intro h
  exact (by decide : (L (L (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LL_PQ

theorem ne_LL_PF : ¬ (∀ t : B, (L (L t)) = (F (P t))) := by
  intro h
  exact (by decide : (L (L (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LL_PF

theorem ne_LL_PL : ¬ (∀ t : B, (L (L t)) = (L (P t))) := by
  intro h
  exact (by decide : (L (L (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LL_PL

theorem ne_LL_PP : ¬ (∀ t : B, (L (L t)) = (P (P t))) := by
  intro h
  exact (by decide : (L (L (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LL_PP

theorem ne_LP_PS : ¬ (∀ t : B, (P (L t)) = (S (P t))) := by
  intro h
  exact (by decide : (P (L (⟨2, by decide⟩ : B))).val ≠ (S (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LP_PS

theorem ne_LP_PD : ¬ (∀ t : B, (P (L t)) = (D (P t))) := by
  intro h
  exact (by decide : (P (L (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LP_PD

theorem ne_LP_PQ : ¬ (∀ t : B, (P (L t)) = (Q (P t))) := by
  intro h
  exact (by decide : (P (L (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_LP_PQ

theorem ne_LP_PF : ¬ (∀ t : B, (P (L t)) = (F (P t))) := by
  intro h
  exact (by decide : (P (L (⟨3, by decide⟩ : B))).val ≠ (F (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LP_PF

theorem ne_LP_PL : ¬ (∀ t : B, (P (L t)) = (L (P t))) := by
  intro h
  exact (by decide : (P (L (⟨3, by decide⟩ : B))).val ≠ (L (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LP_PL

theorem ne_LP_PP : ¬ (∀ t : B, (P (L t)) = (P (P t))) := by
  intro h
  exact (by decide : (P (L (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_LP_PP

theorem ne_PS_PD : ¬ (∀ t : B, (S (P t)) = (D (P t))) := by
  intro h
  exact (by decide : (S (P (⟨2, by decide⟩ : B))).val ≠ (D (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PS_PD

theorem ne_PS_PQ : ¬ (∀ t : B, (S (P t)) = (Q (P t))) := by
  intro h
  exact (by decide : (S (P (⟨2, by decide⟩ : B))).val ≠ (Q (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PS_PQ

theorem ne_PS_PF : ¬ (∀ t : B, (S (P t)) = (F (P t))) := by
  intro h
  exact (by decide : (S (P (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PS_PF

theorem ne_PS_PL : ¬ (∀ t : B, (S (P t)) = (L (P t))) := by
  intro h
  exact (by decide : (S (P (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PS_PL

theorem ne_PS_PP : ¬ (∀ t : B, (S (P t)) = (P (P t))) := by
  intro h
  exact (by decide : (S (P (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PS_PP

theorem ne_PD_PQ : ¬ (∀ t : B, (D (P t)) = (Q (P t))) := by
  intro h
  exact (by decide : (D (P (⟨3, by decide⟩ : B))).val ≠ (Q (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_PD_PQ

theorem ne_PD_PF : ¬ (∀ t : B, (D (P t)) = (F (P t))) := by
  intro h
  exact (by decide : (D (P (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PD_PF

theorem ne_PD_PL : ¬ (∀ t : B, (D (P t)) = (L (P t))) := by
  intro h
  exact (by decide : (D (P (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PD_PL

theorem ne_PD_PP : ¬ (∀ t : B, (D (P t)) = (P (P t))) := by
  intro h
  exact (by decide : (D (P (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PD_PP

theorem ne_PQ_PF : ¬ (∀ t : B, (Q (P t)) = (F (P t))) := by
  intro h
  exact (by decide : (Q (P (⟨2, by decide⟩ : B))).val ≠ (F (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PQ_PF

theorem ne_PQ_PL : ¬ (∀ t : B, (Q (P t)) = (L (P t))) := by
  intro h
  exact (by decide : (Q (P (⟨2, by decide⟩ : B))).val ≠ (L (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PQ_PL

theorem ne_PQ_PP : ¬ (∀ t : B, (Q (P t)) = (P (P t))) := by
  intro h
  exact (by decide : (Q (P (⟨2, by decide⟩ : B))).val ≠ (P (P (⟨2, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨2, by decide⟩ : B)))
#print axioms ne_PQ_PP

theorem ne_PF_PL : ¬ (∀ t : B, (F (P t)) = (L (P t))) := by
  intro h
  exact (by decide : (F (P (⟨5, by decide⟩ : B))).val ≠ (L (P (⟨5, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨5, by decide⟩ : B)))
#print axioms ne_PF_PL

theorem ne_PF_PP : ¬ (∀ t : B, (F (P t)) = (P (P t))) := by
  intro h
  exact (by decide : (F (P (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_PF_PP

theorem ne_PL_PP : ¬ (∀ t : B, (L (P t)) = (P (P t))) := by
  intro h
  exact (by decide : (L (P (⟨3, by decide⟩ : B))).val ≠ (P (P (⟨3, by decide⟩ : B))).val) (congrArg Subtype.val (h (⟨3, by decide⟩ : B)))
#print axioms ne_PL_PP
end ProofNodes
