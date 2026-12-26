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
set_option linter.unusedSimpArgs false

theorem law_SG_G (n t : B) (hG : G n t) : G n (S t) := by
  exact (r09 (r02 hG))
#print axioms law_SG_G

theorem law_SX_M (n t : B) (hM : M n t) : X n (S t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_SX_M

theorem law_SR_RE (_n t : B) (hR : R t) (hE : E t) : R (S t) := by
  exact (primeSmall (S t) (by change t.val+1 ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change t.val+1 ≠ 4; rw [(onlyTwo hR hE)]; decide))
#print axioms law_SR_RE

theorem law_SO_E (_n t : B) (hE : E t) : O (S t) := by
  exact (r19 hE)
#print axioms law_SO_E

theorem law_DG_G (n t : B) (hG : G n t) : G n (D t) := by
  exact (r09 (r03 hG))
#print axioms law_DG_G

theorem law_DM_M (n t : B) (hM : M n t) : M n (D t) := by
  exact (r12 hM)
#print axioms law_DM_M

theorem law_DE_nil (_n t : B) : E (D t) := by
  exact (r17 t)
#print axioms law_DE_nil

theorem law_DW_RE (_n t : B) (hR : R t) (hE : E t) : W (D t) := by
  exact (show W (D t) from ⟨2, by change 2 * t.val = 2*2; rw [(onlyTwo hR hE)]⟩)
#print axioms law_DW_RE

theorem law_DC_nil (_n t : B) : C (D t) := by
  exact (r28 t)
#print axioms law_DC_nil

theorem law_QG_G (n t : B) (hG : G n t) : G n (Q t) := by
  exact (r09 (r04 hG))
#print axioms law_QG_G

theorem law_QH_G (n t : B) (hG : G n t) : H n (Q t) := by
  exact (r04 hG)
#print axioms law_QH_G

theorem law_QM_M (n t : B) (hM : M n t) : M n (Q t) := by
  exact (r13 hM)
#print axioms law_QM_M

theorem law_QX_X (n t : B) (hX : X n t) : X n (Q t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_QX_X

theorem law_QE_E (_n t : B) (hE : E t) : E (Q t) := by
  exact (r21 hE)
#print axioms law_QE_E

theorem law_QW_nil (_n t : B) : W (Q t) := by
  exact (r25 t)
#print axioms law_QW_nil

theorem law_QC_nil (_n t : B) : C (Q t) := by
  exact (r26 (r25 t))
#print axioms law_QC_nil

theorem law_FG_G (n t : B) (hG : G n t) : G n (F t) := by
  exact (r05 hG)
#print axioms law_FG_G

theorem law_FM_G (n t : B) (hG : G n t) : M n (F t) := by
  exact (r10 hG)
#print axioms law_FM_G

theorem law_FR_RE (_n t : B) (hR : R t) (hE : E t) : R (F t) := by
  exact (primeSmall (F t) (by change fact t.val ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change fact t.val ≠ 4; rw [(onlyTwo hR hE)]; decide))
#print axioms law_FR_RE

theorem law_FE_nil (_n t : B) : E (F t) := by
  exact (r18 (factAll t))
#print axioms law_FE_nil

theorem law_FC_W (_n t : B) (hW : W t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (compBig (r26 hW)) (show t.val ≤ (F t).val from allLarge (factAll t))))
#print axioms law_FC_W

theorem law_FC_C (_n t : B) (hC : C t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (F t).val from allLarge (factAll t))))
#print axioms law_FC_C

theorem law_LG_G (n t : B) (hG : G n t) : G n (L t) := by
  exact (r06 hG)
#print axioms law_LG_G

theorem law_LM_G (n t : B) (hG : G n t) : M n (L t) := by
  exact (r11 hG)
#print axioms law_LM_G

theorem law_LR_RE (_n t : B) (hR : R t) (hE : E t) : R (L t) := by
  exact (primeSmall (L t) (by change common t.val ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change common t.val ≠ 4; rw [(onlyTwo hR hE)]; decide))
#print axioms law_LR_RE

theorem law_LE_nil (_n t : B) : E (L t) := by
  exact (r18 (lcmAll t))
#print axioms law_LE_nil

theorem law_LC_W (_n t : B) (hW : W t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (compBig (r26 hW)) (show t.val ≤ (L t).val from allLarge (lcmAll t))))
#print axioms law_LC_W

theorem law_LC_C (_n t : B) (hC : C t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (L t).val from allLarge (lcmAll t))))
#print axioms law_LC_C

theorem law_PH_X (n t : B) (hX : X n t) : H n (P t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_PH_X

theorem law_PX_X (n t : B) (hX : X n t) : X n (P t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms law_PX_X

theorem law_PR_nil (_n t : B) : R (P t) := by
  exact (r16 t)
#print axioms law_PR_nil

theorem law_PE_M (n t : B) (hM : M n t) : E (P t) := by
  exact (show E (P t) from by unfold E; rw [leastEven (r18 hM)])
#print axioms law_PE_M

theorem law_PE_E (_n t : B) (hE : E t) : E (P t) := by
  exact (show E (P t) from by unfold E; rw [leastEven hE])
#print axioms law_PE_E

theorem law_PO_O (_n t : B) (hO : O t) : O (P t) := by
  exact (leastOdd hO)
#print axioms law_PO_O

theorem cert_HR_FSP (n : B) : H n (P (S (F n))) ∧ R (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hXFS : X n (S (F n)) := law_SX_M n (F n) hMF
  have hHFSP : H n (P (S (F n))) := law_PH_X n (S (F n)) hXFS
  have hRFSP : R (P (S (F n))) := law_PR_nil n (S (F n))
  exact ⟨hHFSP, hRFSP⟩
#print axioms cert_HR_FSP

theorem cert_HR_LSP (n : B) : H n (P (S (L n))) ∧ R (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hXLS : X n (S (L n)) := law_SX_M n (L n) hML
  have hHLSP : H n (P (S (L n))) := law_PH_X n (S (L n)) hXLS
  have hRLSP : R (P (S (L n))) := law_PR_nil n (S (L n))
  exact ⟨hHLSP, hRLSP⟩
#print axioms cert_HR_LSP

theorem cert_HR_SFSP (n : B) : H n (P (S (F (S n)))) ∧ R (P (S (F (S n)))) := by
  have hG : G n n := r01 n
  have hGS : G n (S n) := law_SG_G n n hG
  have hMSF : M n (F (S n)) := law_FM_G n (S n) hGS
  have hXSFS : X n (S (F (S n))) := law_SX_M n (F (S n)) hMSF
  have hHSFSP : H n (P (S (F (S n)))) := law_PH_X n (S (F (S n))) hXSFS
  have hRSFSP : R (P (S (F (S n)))) := law_PR_nil n (S (F (S n)))
  exact ⟨hHSFSP, hRSFSP⟩
#print axioms cert_HR_SFSP

theorem cert_HR_SLSP (n : B) : H n (P (S (L (S n)))) ∧ R (P (S (L (S n)))) := by
  have hG : G n n := r01 n
  have hGS : G n (S n) := law_SG_G n n hG
  have hMSL : M n (L (S n)) := law_LM_G n (S n) hGS
  have hXSLS : X n (S (L (S n))) := law_SX_M n (L (S n)) hMSL
  have hHSLSP : H n (P (S (L (S n)))) := law_PH_X n (S (L (S n))) hXSLS
  have hRSLSP : R (P (S (L (S n)))) := law_PR_nil n (S (L (S n)))
  exact ⟨hHSLSP, hRSLSP⟩
#print axioms cert_HR_SLSP

theorem cert_HR_DFSP (n : B) : H n (P (S (F (D n)))) ∧ R (P (S (F (D n)))) := by
  have hG : G n n := r01 n
  have hGD : G n (D n) := law_DG_G n n hG
  have hMDF : M n (F (D n)) := law_FM_G n (D n) hGD
  have hXDFS : X n (S (F (D n))) := law_SX_M n (F (D n)) hMDF
  have hHDFSP : H n (P (S (F (D n)))) := law_PH_X n (S (F (D n))) hXDFS
  have hRDFSP : R (P (S (F (D n)))) := law_PR_nil n (S (F (D n)))
  exact ⟨hHDFSP, hRDFSP⟩
#print axioms cert_HR_DFSP

theorem cert_HR_DLSP (n : B) : H n (P (S (L (D n)))) ∧ R (P (S (L (D n)))) := by
  have hG : G n n := r01 n
  have hGD : G n (D n) := law_DG_G n n hG
  have hMDL : M n (L (D n)) := law_LM_G n (D n) hGD
  have hXDLS : X n (S (L (D n))) := law_SX_M n (L (D n)) hMDL
  have hHDLSP : H n (P (S (L (D n)))) := law_PH_X n (S (L (D n))) hXDLS
  have hRDLSP : R (P (S (L (D n)))) := law_PR_nil n (S (L (D n)))
  exact ⟨hHDLSP, hRDLSP⟩
#print axioms cert_HR_DLSP

theorem cert_HR_QFSP (n : B) : H n (P (S (F (Q n)))) ∧ R (P (S (F (Q n)))) := by
  have hG : G n n := r01 n
  have hGQ : G n (Q n) := law_QG_G n n hG
  have hMQF : M n (F (Q n)) := law_FM_G n (Q n) hGQ
  have hXQFS : X n (S (F (Q n))) := law_SX_M n (F (Q n)) hMQF
  have hHQFSP : H n (P (S (F (Q n)))) := law_PH_X n (S (F (Q n))) hXQFS
  have hRQFSP : R (P (S (F (Q n)))) := law_PR_nil n (S (F (Q n)))
  exact ⟨hHQFSP, hRQFSP⟩
#print axioms cert_HR_QFSP

theorem cert_HR_QLSP (n : B) : H n (P (S (L (Q n)))) ∧ R (P (S (L (Q n)))) := by
  have hG : G n n := r01 n
  have hGQ : G n (Q n) := law_QG_G n n hG
  have hMQL : M n (L (Q n)) := law_LM_G n (Q n) hGQ
  have hXQLS : X n (S (L (Q n))) := law_SX_M n (L (Q n)) hMQL
  have hHQLSP : H n (P (S (L (Q n)))) := law_PH_X n (S (L (Q n))) hXQLS
  have hRQLSP : R (P (S (L (Q n)))) := law_PR_nil n (S (L (Q n)))
  exact ⟨hHQLSP, hRQLSP⟩
#print axioms cert_HR_QLSP

theorem cert_HR_FSQP (n : B) : H n (P (Q (S (F n)))) ∧ R (P (Q (S (F n)))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hXFS : X n (S (F n)) := law_SX_M n (F n) hMF
  have hXFSQ : X n (Q (S (F n))) := law_QX_X n (S (F n)) hXFS
  have hHFSQP : H n (P (Q (S (F n)))) := law_PH_X n (Q (S (F n))) hXFSQ
  have hRFSQP : R (P (Q (S (F n)))) := law_PR_nil n (Q (S (F n)))
  exact ⟨hHFSQP, hRFSQP⟩
#print axioms cert_HR_FSQP

theorem cert_HR_FSPP (n : B) : H n (P (P (S (F n)))) ∧ R (P (P (S (F n)))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hXFS : X n (S (F n)) := law_SX_M n (F n) hMF
  have hXFSP : X n (P (S (F n))) := law_PX_X n (S (F n)) hXFS
  have hHFSPP : H n (P (P (S (F n)))) := law_PH_X n (P (S (F n))) hXFSP
  have hRFSPP : R (P (P (S (F n)))) := law_PR_nil n (P (S (F n)))
  exact ⟨hHFSPP, hRFSPP⟩
#print axioms cert_HR_FSPP

theorem cert_HR_FDSP (n : B) : H n (P (S (D (F n)))) ∧ R (P (S (D (F n)))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hMFD : M n (D (F n)) := law_DM_M n (F n) hMF
  have hXFDS : X n (S (D (F n))) := law_SX_M n (D (F n)) hMFD
  have hHFDSP : H n (P (S (D (F n)))) := law_PH_X n (S (D (F n))) hXFDS
  have hRFDSP : R (P (S (D (F n)))) := law_PR_nil n (S (D (F n)))
  exact ⟨hHFDSP, hRFDSP⟩
#print axioms cert_HR_FDSP

theorem cert_HR_FQSP (n : B) : H n (P (S (Q (F n)))) ∧ R (P (S (Q (F n)))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hMFQ : M n (Q (F n)) := law_QM_M n (F n) hMF
  have hXFQS : X n (S (Q (F n))) := law_SX_M n (Q (F n)) hMFQ
  have hHFQSP : H n (P (S (Q (F n)))) := law_PH_X n (S (Q (F n))) hXFQS
  have hRFQSP : R (P (S (Q (F n)))) := law_PR_nil n (S (Q (F n)))
  exact ⟨hHFQSP, hRFQSP⟩
#print axioms cert_HR_FQSP

theorem cert_HR_FFSP (n : B) : H n (P (S (F (F n)))) ∧ R (P (S (F (F n)))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := law_FG_G n n hG
  have hMFF : M n (F (F n)) := law_FM_G n (F n) hGF
  have hXFFS : X n (S (F (F n))) := law_SX_M n (F (F n)) hMFF
  have hHFFSP : H n (P (S (F (F n)))) := law_PH_X n (S (F (F n))) hXFFS
  have hRFFSP : R (P (S (F (F n)))) := law_PR_nil n (S (F (F n)))
  exact ⟨hHFFSP, hRFFSP⟩
#print axioms cert_HR_FFSP

theorem cert_HR_FLSP (n : B) : H n (P (S (L (F n)))) ∧ R (P (S (L (F n)))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := law_FG_G n n hG
  have hMFL : M n (L (F n)) := law_LM_G n (F n) hGF
  have hXFLS : X n (S (L (F n))) := law_SX_M n (L (F n)) hMFL
  have hHFLSP : H n (P (S (L (F n)))) := law_PH_X n (S (L (F n))) hXFLS
  have hRFLSP : R (P (S (L (F n)))) := law_PR_nil n (S (L (F n)))
  exact ⟨hHFLSP, hRFLSP⟩
#print axioms cert_HR_FLSP

theorem cert_HR_LSQP (n : B) : H n (P (Q (S (L n)))) ∧ R (P (Q (S (L n)))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hXLS : X n (S (L n)) := law_SX_M n (L n) hML
  have hXLSQ : X n (Q (S (L n))) := law_QX_X n (S (L n)) hXLS
  have hHLSQP : H n (P (Q (S (L n)))) := law_PH_X n (Q (S (L n))) hXLSQ
  have hRLSQP : R (P (Q (S (L n)))) := law_PR_nil n (Q (S (L n)))
  exact ⟨hHLSQP, hRLSQP⟩
#print axioms cert_HR_LSQP

theorem cert_HR_LSPP (n : B) : H n (P (P (S (L n)))) ∧ R (P (P (S (L n)))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hXLS : X n (S (L n)) := law_SX_M n (L n) hML
  have hXLSP : X n (P (S (L n))) := law_PX_X n (S (L n)) hXLS
  have hHLSPP : H n (P (P (S (L n)))) := law_PH_X n (P (S (L n))) hXLSP
  have hRLSPP : R (P (P (S (L n)))) := law_PR_nil n (P (S (L n)))
  exact ⟨hHLSPP, hRLSPP⟩
#print axioms cert_HR_LSPP

theorem cert_HR_LDSP (n : B) : H n (P (S (D (L n)))) ∧ R (P (S (D (L n)))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hMLD : M n (D (L n)) := law_DM_M n (L n) hML
  have hXLDS : X n (S (D (L n))) := law_SX_M n (D (L n)) hMLD
  have hHLDSP : H n (P (S (D (L n)))) := law_PH_X n (S (D (L n))) hXLDS
  have hRLDSP : R (P (S (D (L n)))) := law_PR_nil n (S (D (L n)))
  exact ⟨hHLDSP, hRLDSP⟩
#print axioms cert_HR_LDSP

theorem cert_HR_LQSP (n : B) : H n (P (S (Q (L n)))) ∧ R (P (S (Q (L n)))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hMLQ : M n (Q (L n)) := law_QM_M n (L n) hML
  have hXLQS : X n (S (Q (L n))) := law_SX_M n (Q (L n)) hMLQ
  have hHLQSP : H n (P (S (Q (L n)))) := law_PH_X n (S (Q (L n))) hXLQS
  have hRLQSP : R (P (S (Q (L n)))) := law_PR_nil n (S (Q (L n)))
  exact ⟨hHLQSP, hRLQSP⟩
#print axioms cert_HR_LQSP

theorem cert_HR_LFSP (n : B) : H n (P (S (F (L n)))) ∧ R (P (S (F (L n)))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := law_LG_G n n hG
  have hMLF : M n (F (L n)) := law_FM_G n (L n) hGL
  have hXLFS : X n (S (F (L n))) := law_SX_M n (F (L n)) hMLF
  have hHLFSP : H n (P (S (F (L n)))) := law_PH_X n (S (F (L n))) hXLFS
  have hRLFSP : R (P (S (F (L n)))) := law_PR_nil n (S (F (L n)))
  exact ⟨hHLFSP, hRLFSP⟩
#print axioms cert_HR_LFSP

theorem cert_HR_LLSP (n : B) : H n (P (S (L (L n)))) ∧ R (P (S (L (L n)))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := law_LG_G n n hG
  have hMLL : M n (L (L n)) := law_LM_G n (L n) hGL
  have hXLLS : X n (S (L (L n))) := law_SX_M n (L (L n)) hMLL
  have hHLLSP : H n (P (S (L (L n)))) := law_PH_X n (S (L (L n))) hXLLS
  have hRLLSP : R (P (S (L (L n)))) := law_PR_nil n (S (L (L n)))
  exact ⟨hHLLSP, hRLLSP⟩
#print axioms cert_HR_LLSP

theorem cert_HXCW_FSQ (n : B) : H n (Q (S (F n))) ∧ X n (Q (S (F n))) ∧ C (Q (S (F n))) ∧ W (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := law_FG_G n n hG
  have hGFS : G n (S (F n)) := law_SG_G n (F n) hGF
  have hHFSQ : H n (Q (S (F n))) := law_QH_G n (S (F n)) hGFS
  have hMF : M n (F n) := law_FM_G n n hG
  have hXFS : X n (S (F n)) := law_SX_M n (F n) hMF
  have hXFSQ : X n (Q (S (F n))) := law_QX_X n (S (F n)) hXFS
  have hCFSQ : C (Q (S (F n))) := law_QC_nil n (S (F n))
  have hWFSQ : W (Q (S (F n))) := law_QW_nil n (S (F n))
  exact ⟨hHFSQ, hXFSQ, hCFSQ, hWFSQ⟩
#print axioms cert_HXCW_FSQ

theorem cert_HXCW_LSQ (n : B) : H n (Q (S (L n))) ∧ X n (Q (S (L n))) ∧ C (Q (S (L n))) ∧ W (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := law_LG_G n n hG
  have hGLS : G n (S (L n)) := law_SG_G n (L n) hGL
  have hHLSQ : H n (Q (S (L n))) := law_QH_G n (S (L n)) hGLS
  have hML : M n (L n) := law_LM_G n n hG
  have hXLS : X n (S (L n)) := law_SX_M n (L n) hML
  have hXLSQ : X n (Q (S (L n))) := law_QX_X n (S (L n)) hXLS
  have hCLSQ : C (Q (S (L n))) := law_QC_nil n (S (L n))
  have hWLSQ : W (Q (S (L n))) := law_QW_nil n (S (L n))
  exact ⟨hHLSQ, hXLSQ, hCLSQ, hWLSQ⟩
#print axioms cert_HXCW_LSQ

theorem cert_X_FSQ (n : B) : X n (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hXFS : X n (S (F n)) := law_SX_M n (F n) hMF
  have hXFSQ : X n (Q (S (F n))) := law_QX_X n (S (F n)) hXFS
  exact hXFSQ
#print axioms cert_X_FSQ

theorem cert_X_FSP (n : B) : X n (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hXFS : X n (S (F n)) := law_SX_M n (F n) hMF
  have hXFSP : X n (P (S (F n))) := law_PX_X n (S (F n)) hXFS
  exact hXFSP
#print axioms cert_X_FSP

theorem cert_X_LSQ (n : B) : X n (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hXLS : X n (S (L n)) := law_SX_M n (L n) hML
  have hXLSQ : X n (Q (S (L n))) := law_QX_X n (S (L n)) hXLS
  exact hXLSQ
#print axioms cert_X_LSQ

theorem cert_X_LSP (n : B) : X n (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hXLS : X n (S (L n)) := law_SX_M n (L n) hML
  have hXLSP : X n (P (S (L n))) := law_PX_X n (S (L n)) hXLS
  exact hXLSP
#print axioms cert_X_LSP

theorem cert_R_DPS (n : B) : R (S (P (D n))) := by
  have hRDP : R (P (D n)) := law_PR_nil n (D n)
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hRDPS : R (S (P (D n))) := law_SR_RE n (P (D n)) hRDP hEDP
  exact hRDPS
#print axioms cert_R_DPS

theorem cert_R_DPF (n : B) : R (F (P (D n))) := by
  have hRDP : R (P (D n)) := law_PR_nil n (D n)
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hRDPF : R (F (P (D n))) := law_FR_RE n (P (D n)) hRDP hEDP
  exact hRDPF
#print axioms cert_R_DPF

theorem cert_R_DPL (n : B) : R (L (P (D n))) := by
  have hRDP : R (P (D n)) := law_PR_nil n (D n)
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hRDPL : R (L (P (D n))) := law_LR_RE n (P (D n)) hRDP hEDP
  exact hRDPL
#print axioms cert_R_DPL

theorem cert_R_FPS (n : B) : R (S (P (F n))) := by
  have hRFP : R (P (F n)) := law_PR_nil n (F n)
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hRFPS : R (S (P (F n))) := law_SR_RE n (P (F n)) hRFP hEFP
  exact hRFPS
#print axioms cert_R_FPS

theorem cert_R_FPF (n : B) : R (F (P (F n))) := by
  have hRFP : R (P (F n)) := law_PR_nil n (F n)
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hRFPF : R (F (P (F n))) := law_FR_RE n (P (F n)) hRFP hEFP
  exact hRFPF
#print axioms cert_R_FPF

theorem cert_R_FPL (n : B) : R (L (P (F n))) := by
  have hRFP : R (P (F n)) := law_PR_nil n (F n)
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hRFPL : R (L (P (F n))) := law_LR_RE n (P (F n)) hRFP hEFP
  exact hRFPL
#print axioms cert_R_FPL

theorem cert_R_LPS (n : B) : R (S (P (L n))) := by
  have hRLP : R (P (L n)) := law_PR_nil n (L n)
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hRLPS : R (S (P (L n))) := law_SR_RE n (P (L n)) hRLP hELP
  exact hRLPS
#print axioms cert_R_LPS

theorem cert_R_LPF (n : B) : R (F (P (L n))) := by
  have hRLP : R (P (L n)) := law_PR_nil n (L n)
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hRLPF : R (F (P (L n))) := law_FR_RE n (P (L n)) hRLP hELP
  exact hRLPF
#print axioms cert_R_LPF

theorem cert_R_LPL (n : B) : R (L (P (L n))) := by
  have hRLP : R (P (L n)) := law_PR_nil n (L n)
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hRLPL : R (L (P (L n))) := law_LR_RE n (P (L n)) hRLP hELP
  exact hRLPL
#print axioms cert_R_LPL

theorem cert_E_DP (n : B) : E (P (D n)) := by
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  exact hEDP
#print axioms cert_E_DP

theorem cert_E_FP (n : B) : E (P (F n)) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  exact hEFP
#print axioms cert_E_FP

theorem cert_E_LP (n : B) : E (P (L n)) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  exact hELP
#print axioms cert_E_LP

theorem cert_E_PF (n : B) : E (F (P n)) := by
  have hEPF : E (F (P n)) := law_FE_nil n (P n)
  exact hEPF
#print axioms cert_E_PF

theorem cert_E_PL (n : B) : E (L (P n)) := by
  have hEPL : E (L (P n)) := law_LE_nil n (P n)
  exact hEPL
#print axioms cert_E_PL

theorem cert_E_SDP (n : B) : E (P (D (S n))) := by
  have hESD : E (D (S n)) := law_DE_nil n (S n)
  have hESDP : E (P (D (S n))) := law_PE_E n (D (S n)) hESD
  exact hESDP
#print axioms cert_E_SDP

theorem cert_E_SFP (n : B) : E (P (F (S n))) := by
  have hG : G n n := r01 n
  have hGS : G n (S n) := law_SG_G n n hG
  have hMSF : M n (F (S n)) := law_FM_G n (S n) hGS
  have hESFP : E (P (F (S n))) := law_PE_M n (F (S n)) hMSF
  exact hESFP
#print axioms cert_E_SFP

theorem cert_E_SLP (n : B) : E (P (L (S n))) := by
  have hG : G n n := r01 n
  have hGS : G n (S n) := law_SG_G n n hG
  have hMSL : M n (L (S n)) := law_LM_G n (S n) hGS
  have hESLP : E (P (L (S n))) := law_PE_M n (L (S n)) hMSL
  exact hESLP
#print axioms cert_E_SLP

theorem cert_E_SPF (n : B) : E (F (P (S n))) := by
  have hESPF : E (F (P (S n))) := law_FE_nil n (P (S n))
  exact hESPF
#print axioms cert_E_SPF

theorem cert_E_SPL (n : B) : E (L (P (S n))) := by
  have hESPL : E (L (P (S n))) := law_LE_nil n (P (S n))
  exact hESPL
#print axioms cert_E_SPL

theorem cert_E_DDP (n : B) : E (P (D (D n))) := by
  have hEDD : E (D (D n)) := law_DE_nil n (D n)
  have hEDDP : E (P (D (D n))) := law_PE_E n (D (D n)) hEDD
  exact hEDDP
#print axioms cert_E_DDP

theorem cert_E_DQP (n : B) : E (P (Q (D n))) := by
  have hED : E (D n) := law_DE_nil n n
  have hEDQ : E (Q (D n)) := law_QE_E n (D n) hED
  have hEDQP : E (P (Q (D n))) := law_PE_E n (Q (D n)) hEDQ
  exact hEDQP
#print axioms cert_E_DQP

theorem cert_E_DFP (n : B) : E (P (F (D n))) := by
  have hG : G n n := r01 n
  have hGD : G n (D n) := law_DG_G n n hG
  have hMDF : M n (F (D n)) := law_FM_G n (D n) hGD
  have hEDFP : E (P (F (D n))) := law_PE_M n (F (D n)) hMDF
  exact hEDFP
#print axioms cert_E_DFP

theorem cert_E_DLP (n : B) : E (P (L (D n))) := by
  have hG : G n n := r01 n
  have hGD : G n (D n) := law_DG_G n n hG
  have hMDL : M n (L (D n)) := law_LM_G n (D n) hGD
  have hEDLP : E (P (L (D n))) := law_PE_M n (L (D n)) hMDL
  exact hEDLP
#print axioms cert_E_DLP

theorem cert_E_DPQ (n : B) : E (Q (P (D n))) := by
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hEDPQ : E (Q (P (D n))) := law_QE_E n (P (D n)) hEDP
  exact hEDPQ
#print axioms cert_E_DPQ

theorem cert_E_DPF (n : B) : E (F (P (D n))) := by
  have hEDPF : E (F (P (D n))) := law_FE_nil n (P (D n))
  exact hEDPF
#print axioms cert_E_DPF

theorem cert_E_DPL (n : B) : E (L (P (D n))) := by
  have hEDPL : E (L (P (D n))) := law_LE_nil n (P (D n))
  exact hEDPL
#print axioms cert_E_DPL

theorem cert_E_DPP (n : B) : E (P (P (D n))) := by
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hEDPP : E (P (P (D n))) := law_PE_E n (P (D n)) hEDP
  exact hEDPP
#print axioms cert_E_DPP

theorem cert_E_QDP (n : B) : E (P (D (Q n))) := by
  have hEQD : E (D (Q n)) := law_DE_nil n (Q n)
  have hEQDP : E (P (D (Q n))) := law_PE_E n (D (Q n)) hEQD
  exact hEQDP
#print axioms cert_E_QDP

theorem cert_E_QFP (n : B) : E (P (F (Q n))) := by
  have hG : G n n := r01 n
  have hGQ : G n (Q n) := law_QG_G n n hG
  have hMQF : M n (F (Q n)) := law_FM_G n (Q n) hGQ
  have hEQFP : E (P (F (Q n))) := law_PE_M n (F (Q n)) hMQF
  exact hEQFP
#print axioms cert_E_QFP

theorem cert_E_QLP (n : B) : E (P (L (Q n))) := by
  have hG : G n n := r01 n
  have hGQ : G n (Q n) := law_QG_G n n hG
  have hMQL : M n (L (Q n)) := law_LM_G n (Q n) hGQ
  have hEQLP : E (P (L (Q n))) := law_PE_M n (L (Q n)) hMQL
  exact hEQLP
#print axioms cert_E_QLP

theorem cert_E_QPF (n : B) : E (F (P (Q n))) := by
  have hEQPF : E (F (P (Q n))) := law_FE_nil n (P (Q n))
  exact hEQPF
#print axioms cert_E_QPF

theorem cert_E_QPL (n : B) : E (L (P (Q n))) := by
  have hEQPL : E (L (P (Q n))) := law_LE_nil n (P (Q n))
  exact hEQPL
#print axioms cert_E_QPL

theorem cert_E_FDP (n : B) : E (P (D (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hMFD : M n (D (F n)) := law_DM_M n (F n) hMF
  have hEFDP : E (P (D (F n))) := law_PE_M n (D (F n)) hMFD
  exact hEFDP
#print axioms cert_E_FDP

theorem cert_E_FQP (n : B) : E (P (Q (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hMFQ : M n (Q (F n)) := law_QM_M n (F n) hMF
  have hEFQP : E (P (Q (F n))) := law_PE_M n (Q (F n)) hMFQ
  exact hEFQP
#print axioms cert_E_FQP

theorem cert_E_FFP (n : B) : E (P (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := law_FG_G n n hG
  have hMFF : M n (F (F n)) := law_FM_G n (F n) hGF
  have hEFFP : E (P (F (F n))) := law_PE_M n (F (F n)) hMFF
  exact hEFFP
#print axioms cert_E_FFP

theorem cert_E_FLP (n : B) : E (P (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := law_FG_G n n hG
  have hMFL : M n (L (F n)) := law_LM_G n (F n) hGF
  have hEFLP : E (P (L (F n))) := law_PE_M n (L (F n)) hMFL
  exact hEFLP
#print axioms cert_E_FLP

theorem cert_E_FPQ (n : B) : E (Q (P (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hEFPQ : E (Q (P (F n))) := law_QE_E n (P (F n)) hEFP
  exact hEFPQ
#print axioms cert_E_FPQ

theorem cert_E_FPF (n : B) : E (F (P (F n))) := by
  have hEFPF : E (F (P (F n))) := law_FE_nil n (P (F n))
  exact hEFPF
#print axioms cert_E_FPF

theorem cert_E_FPL (n : B) : E (L (P (F n))) := by
  have hEFPL : E (L (P (F n))) := law_LE_nil n (P (F n))
  exact hEFPL
#print axioms cert_E_FPL

theorem cert_E_FPP (n : B) : E (P (P (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hEFPP : E (P (P (F n))) := law_PE_E n (P (F n)) hEFP
  exact hEFPP
#print axioms cert_E_FPP

theorem cert_E_LDP (n : B) : E (P (D (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hMLD : M n (D (L n)) := law_DM_M n (L n) hML
  have hELDP : E (P (D (L n))) := law_PE_M n (D (L n)) hMLD
  exact hELDP
#print axioms cert_E_LDP

theorem cert_E_LQP (n : B) : E (P (Q (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hMLQ : M n (Q (L n)) := law_QM_M n (L n) hML
  have hELQP : E (P (Q (L n))) := law_PE_M n (Q (L n)) hMLQ
  exact hELQP
#print axioms cert_E_LQP

theorem cert_E_LFP (n : B) : E (P (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := law_LG_G n n hG
  have hMLF : M n (F (L n)) := law_FM_G n (L n) hGL
  have hELFP : E (P (F (L n))) := law_PE_M n (F (L n)) hMLF
  exact hELFP
#print axioms cert_E_LFP

theorem cert_E_LLP (n : B) : E (P (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := law_LG_G n n hG
  have hMLL : M n (L (L n)) := law_LM_G n (L n) hGL
  have hELLP : E (P (L (L n))) := law_PE_M n (L (L n)) hMLL
  exact hELLP
#print axioms cert_E_LLP

theorem cert_E_LPQ (n : B) : E (Q (P (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hELPQ : E (Q (P (L n))) := law_QE_E n (P (L n)) hELP
  exact hELPQ
#print axioms cert_E_LPQ

theorem cert_E_LPF (n : B) : E (F (P (L n))) := by
  have hELPF : E (F (P (L n))) := law_FE_nil n (P (L n))
  exact hELPF
#print axioms cert_E_LPF

theorem cert_E_LPL (n : B) : E (L (P (L n))) := by
  have hELPL : E (L (P (L n))) := law_LE_nil n (P (L n))
  exact hELPL
#print axioms cert_E_LPL

theorem cert_E_LPP (n : B) : E (P (P (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hELPP : E (P (P (L n))) := law_PE_E n (P (L n)) hELP
  exact hELPP
#print axioms cert_E_LPP

theorem cert_E_PSF (n : B) : E (F (S (P n))) := by
  have hEPSF : E (F (S (P n))) := law_FE_nil n (S (P n))
  exact hEPSF
#print axioms cert_E_PSF

theorem cert_E_PSL (n : B) : E (L (S (P n))) := by
  have hEPSL : E (L (S (P n))) := law_LE_nil n (S (P n))
  exact hEPSL
#print axioms cert_E_PSL

theorem cert_E_PDF (n : B) : E (F (D (P n))) := by
  have hEPDF : E (F (D (P n))) := law_FE_nil n (D (P n))
  exact hEPDF
#print axioms cert_E_PDF

theorem cert_E_PDL (n : B) : E (L (D (P n))) := by
  have hEPDL : E (L (D (P n))) := law_LE_nil n (D (P n))
  exact hEPDL
#print axioms cert_E_PDL

theorem cert_E_PDP (n : B) : E (P (D (P n))) := by
  have hEPD : E (D (P n)) := law_DE_nil n (P n)
  have hEPDP : E (P (D (P n))) := law_PE_E n (D (P n)) hEPD
  exact hEPDP
#print axioms cert_E_PDP

theorem cert_E_PQF (n : B) : E (F (Q (P n))) := by
  have hEPQF : E (F (Q (P n))) := law_FE_nil n (Q (P n))
  exact hEPQF
#print axioms cert_E_PQF

theorem cert_E_PQL (n : B) : E (L (Q (P n))) := by
  have hEPQL : E (L (Q (P n))) := law_LE_nil n (Q (P n))
  exact hEPQL
#print axioms cert_E_PQL

theorem cert_E_PFQ (n : B) : E (Q (F (P n))) := by
  have hEPF : E (F (P n)) := law_FE_nil n (P n)
  have hEPFQ : E (Q (F (P n))) := law_QE_E n (F (P n)) hEPF
  exact hEPFQ
#print axioms cert_E_PFQ

theorem cert_E_PFF (n : B) : E (F (F (P n))) := by
  have hEPFF : E (F (F (P n))) := law_FE_nil n (F (P n))
  exact hEPFF
#print axioms cert_E_PFF

theorem cert_E_PFL (n : B) : E (L (F (P n))) := by
  have hEPFL : E (L (F (P n))) := law_LE_nil n (F (P n))
  exact hEPFL
#print axioms cert_E_PFL

theorem cert_E_PFP (n : B) : E (P (F (P n))) := by
  have hEPF : E (F (P n)) := law_FE_nil n (P n)
  have hEPFP : E (P (F (P n))) := law_PE_E n (F (P n)) hEPF
  exact hEPFP
#print axioms cert_E_PFP

theorem cert_E_PLQ (n : B) : E (Q (L (P n))) := by
  have hEPL : E (L (P n)) := law_LE_nil n (P n)
  have hEPLQ : E (Q (L (P n))) := law_QE_E n (L (P n)) hEPL
  exact hEPLQ
#print axioms cert_E_PLQ

theorem cert_E_PLF (n : B) : E (F (L (P n))) := by
  have hEPLF : E (F (L (P n))) := law_FE_nil n (L (P n))
  exact hEPLF
#print axioms cert_E_PLF

theorem cert_E_PLL (n : B) : E (L (L (P n))) := by
  have hEPLL : E (L (L (P n))) := law_LE_nil n (L (P n))
  exact hEPLL
#print axioms cert_E_PLL

theorem cert_E_PLP (n : B) : E (P (L (P n))) := by
  have hEPL : E (L (P n)) := law_LE_nil n (P n)
  have hEPLP : E (P (L (P n))) := law_PE_E n (L (P n)) hEPL
  exact hEPLP
#print axioms cert_E_PLP

theorem cert_E_PPF (n : B) : E (F (P (P n))) := by
  have hEPPF : E (F (P (P n))) := law_FE_nil n (P (P n))
  exact hEPPF
#print axioms cert_E_PPF

theorem cert_E_PPL (n : B) : E (L (P (P n))) := by
  have hEPPL : E (L (P (P n))) := law_LE_nil n (P (P n))
  exact hEPPL
#print axioms cert_E_PPL

theorem cert_O_DSP (n : B) : O (P (S (D n))) := by
  have hED : E (D n) := law_DE_nil n n
  have hODS : O (S (D n)) := law_SO_E n (D n) hED
  have hODSP : O (P (S (D n))) := law_PO_O n (S (D n)) hODS
  exact hODSP
#print axioms cert_O_DSP

theorem cert_O_DPS (n : B) : O (S (P (D n))) := by
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hODPS : O (S (P (D n))) := law_SO_E n (P (D n)) hEDP
  exact hODPS
#print axioms cert_O_DPS

theorem cert_O_FPS (n : B) : O (S (P (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hOFPS : O (S (P (F n))) := law_SO_E n (P (F n)) hEFP
  exact hOFPS
#print axioms cert_O_FPS

theorem cert_O_LPS (n : B) : O (S (P (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hOLPS : O (S (P (L n))) := law_SO_E n (P (L n)) hELP
  exact hOLPS
#print axioms cert_O_LPS

theorem cert_O_PFS (n : B) : O (S (F (P n))) := by
  have hEPF : E (F (P n)) := law_FE_nil n (P n)
  have hOPFS : O (S (F (P n))) := law_SO_E n (F (P n)) hEPF
  exact hOPFS
#print axioms cert_O_PFS

theorem cert_O_PLS (n : B) : O (S (L (P n))) := by
  have hEPL : E (L (P n)) := law_LE_nil n (P n)
  have hOPLS : O (S (L (P n))) := law_SO_E n (L (P n)) hEPL
  exact hOPLS
#print axioms cert_O_PLS

theorem cert_W_DPD (n : B) : W (D (P (D n))) := by
  have hRDP : R (P (D n)) := law_PR_nil n (D n)
  have hED : E (D n) := law_DE_nil n n
  have hEDP : E (P (D n)) := law_PE_E n (D n) hED
  have hWDPD : W (D (P (D n))) := law_DW_RE n (P (D n)) hRDP hEDP
  exact hWDPD
#print axioms cert_W_DPD

theorem cert_W_FPD (n : B) : W (D (P (F n))) := by
  have hRFP : R (P (F n)) := law_PR_nil n (F n)
  have hG : G n n := r01 n
  have hMF : M n (F n) := law_FM_G n n hG
  have hEFP : E (P (F n)) := law_PE_M n (F n) hMF
  have hWFPD : W (D (P (F n))) := law_DW_RE n (P (F n)) hRFP hEFP
  exact hWFPD
#print axioms cert_W_FPD

theorem cert_W_LPD (n : B) : W (D (P (L n))) := by
  have hRLP : R (P (L n)) := law_PR_nil n (L n)
  have hG : G n n := r01 n
  have hML : M n (L n) := law_LM_G n n hG
  have hELP : E (P (L n)) := law_PE_M n (L n) hML
  have hWLPD : W (D (P (L n))) := law_DW_RE n (P (L n)) hRLP hELP
  exact hWLPD
#print axioms cert_W_LPD

theorem cert_C_PDF (n : B) : C (F (D (P n))) := by
  have hCPD : C (D (P n)) := law_DC_nil n (P n)
  have hCPDF : C (F (D (P n))) := law_FC_C n (D (P n)) hCPD
  exact hCPDF
#print axioms cert_C_PDF

theorem cert_C_PDL (n : B) : C (L (D (P n))) := by
  have hCPD : C (D (P n)) := law_DC_nil n (P n)
  have hCPDL : C (L (D (P n))) := law_LC_C n (D (P n)) hCPD
  exact hCPDL
#print axioms cert_C_PDL

theorem cert_C_PQF (n : B) : C (F (Q (P n))) := by
  have hWPQ : W (Q (P n)) := law_QW_nil n (P n)
  have hCPQF : C (F (Q (P n))) := law_FC_W n (Q (P n)) hWPQ
  exact hCPQF
#print axioms cert_C_PQF

theorem cert_C_PQL (n : B) : C (L (Q (P n))) := by
  have hWPQ : W (Q (P n)) := law_QW_nil n (P n)
  have hCPQL : C (L (Q (P n))) := law_LC_W n (Q (P n)) hWPQ
  exact hCPQL
#print axioms cert_C_PQL

theorem unbounded_prime_FSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FSP n
  exact ⟨(P (S (F n))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FSP

theorem unbounded_prime_LSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LSP n
  exact ⟨(P (S (L n))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LSP

theorem unbounded_prime_SFSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_SFSP n
  exact ⟨(P (S (F (S n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_SFSP

theorem unbounded_prime_SLSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_SLSP n
  exact ⟨(P (S (L (S n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_SLSP

theorem unbounded_prime_DFSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_DFSP n
  exact ⟨(P (S (F (D n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_DFSP

theorem unbounded_prime_DLSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_DLSP n
  exact ⟨(P (S (L (D n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_DLSP

theorem unbounded_prime_QFSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_QFSP n
  exact ⟨(P (S (F (Q n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_QFSP

theorem unbounded_prime_QLSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_QLSP n
  exact ⟨(P (S (L (Q n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_QLSP

theorem unbounded_prime_FSQP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FSQP n
  exact ⟨(P (Q (S (F n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FSQP

theorem unbounded_prime_FSPP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FSPP n
  exact ⟨(P (P (S (F n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FSPP

theorem unbounded_prime_FDSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FDSP n
  exact ⟨(P (S (D (F n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FDSP

theorem unbounded_prime_FQSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FQSP n
  exact ⟨(P (S (Q (F n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FQSP

theorem unbounded_prime_FFSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FFSP n
  exact ⟨(P (S (F (F n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FFSP

theorem unbounded_prime_FLSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_FLSP n
  exact ⟨(P (S (L (F n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_FLSP

theorem unbounded_prime_LSQP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LSQP n
  exact ⟨(P (Q (S (L n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LSQP

theorem unbounded_prime_LSPP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LSPP n
  exact ⟨(P (P (S (L n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LSPP

theorem unbounded_prime_LDSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LDSP n
  exact ⟨(P (S (D (L n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LDSP

theorem unbounded_prime_LQSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LQSP n
  exact ⟨(P (S (Q (L n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LQSP

theorem unbounded_prime_LFSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LFSP n
  exact ⟨(P (S (F (L n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LFSP

theorem unbounded_prime_LLSP (a : Nat) : ∃ x : Nat, a < x ∧ Prime x := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HR_LLSP n
  exact ⟨(P (S (L (L n)))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, result⟩
#print axioms unbounded_prime_LLSP

theorem unbounded_square_FSQ (a : Nat) : ∃ x : Nat, a < x ∧ (∀ d : Nat, 2 ≤ d → d ≤ a → ¬ d ∣ x) ∧ (∃ b : Nat, x = b*b) ∧ (∃ d : Nat, 2 ≤ d ∧ d < x ∧ d ∣ x) := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HXCW_FSQ n
  exact ⟨(Q (S (F n))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, (fun d lo hi => result.1 d lo (Nat.le_trans hi (Nat.le_max_left a 2))), result.2.2, result.2.1⟩
#print axioms unbounded_square_FSQ

theorem unbounded_square_LSQ (a : Nat) : ∃ x : Nat, a < x ∧ (∀ d : Nat, 2 ≤ d → d ≤ a → ¬ d ∣ x) ∧ (∃ b : Nat, x = b*b) ∧ (∃ d : Nat, 2 ≤ d ∧ d < x ∧ d ∣ x) := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, result⟩ := cert_HXCW_LSQ n
  exact ⟨(Q (S (L n))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, (fun d lo hi => result.1 d lo (Nat.le_trans hi (Nat.le_max_left a 2))), result.2.2, result.2.1⟩
#print axioms unbounded_square_LSQ

theorem same_FSQP (n : B) : (P (Q (S (F n)))) = (P (S (F n))) := leastSquare (S (F n))
#print axioms same_FSQP

theorem same_FSPP (n : B) : (P (P (S (F n)))) = (P (S (F n))) := leastAgain (S (F n))
#print axioms same_FSPP

theorem same_LSQP (n : B) : (P (Q (S (L n)))) = (P (S (L n))) := leastSquare (S (L n))
#print axioms same_LSQP

theorem same_LSPP (n : B) : (P (P (S (L n)))) = (P (S (L n))) := leastAgain (S (L n))
#print axioms same_LSPP

end ProofNodes
