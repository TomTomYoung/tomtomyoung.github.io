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

theorem law_IG_H (n t : B) (hH : H n t) : G n t := by
  exact (r09 hH)

theorem law_IG_M (n t : B) (hM : M n t) : G n t := by
  exact (allLarge hM)

theorem law_IH_X (n t : B) (hX : X n t) : H n t := by
  exact (noneLarge hX)

theorem law_IH_MC (n t : B) (hM : M n t) (hC : C t) : H n t := by
  exact (mStrict hM (compBig hC))

theorem law_IM_GRE (n t : B) (hG : G n t) (hR : R t) (hE : E t) : M n t := by
  exact (twoAll (show n.val = 2 from by have h : n.val ≤ _ := hG; have := n.property; have := (onlyTwo hR hE); omega) (onlyTwo hR hE))

theorem law_IX_HR (n t : B) (hH : H n t) (hR : R t) : X n t := by
  exact (primeAbove hH hR)

theorem law_IE_M (n t : B) (hM : M n t) : E t := by
  exact (r18 hM)

theorem law_IO_X (n t : B) (hX : X n t) : O t := by
  exact (r23 hX)

theorem law_IC_HE (n t : B) (hH : H n t) (hE : E t) : C t := by
  exact (r27 hE hH)

theorem law_IC_W (_n t : B) (hW : W t) : C t := by
  exact (r26 hW)

theorem law_SH_G (n t : B) (hG : G n t) : H n (S t) := by
  exact (r02 hG)

theorem law_SX_M (n t : B) (hM : M n t) : X n (S t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]

theorem law_SR_RE (_n t : B) (hR : R t) (hE : E t) : R (S t) := by
  exact (primeSmall (S t) (by change t.val+1 ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change t.val+1 ≠ 4; rw [(onlyTwo hR hE)]; decide))

theorem law_SE_O (_n t : B) (hO : O t) : E (S t) := by
  exact (r20 hO)

theorem law_SO_E (_n t : B) (hE : E t) : O (S t) := by
  exact (r19 hE)

theorem law_SC_O (_n t : B) (hO : O t) : C (S t) := by
  exact (evenBig (r20 hO) (show 2 < (S t).val from Nat.lt_succ_of_le t.property))

theorem law_DH_G (n t : B) (hG : G n t) : H n (D t) := by
  exact (r03 hG)

theorem law_DM_M (n t : B) (hM : M n t) : M n (D t) := by
  exact (r12 hM)

theorem law_DE_nil (_n t : B) : E (D t) := by
  exact (r17 t)

theorem law_DW_RE (_n t : B) (hR : R t) (hE : E t) : W (D t) := by
  exact (show W (D t) from ⟨2, by change 2 * t.val = 2*2; rw [(onlyTwo hR hE)]⟩)

theorem law_DC_nil (_n t : B) : C (D t) := by
  exact (r28 t)

theorem law_QH_G (n t : B) (hG : G n t) : H n (Q t) := by
  exact (r04 hG)

theorem law_QM_M (n t : B) (hM : M n t) : M n (Q t) := by
  exact (r13 hM)

theorem law_QX_X (n t : B) (hX : X n t) : X n (Q t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]

theorem law_QE_E (_n t : B) (hE : E t) : E (Q t) := by
  exact (r21 hE)

theorem law_QO_O (_n t : B) (hO : O t) : O (Q t) := by
  exact (r22 hO)

theorem law_QW_nil (_n t : B) : W (Q t) := by
  exact (r25 t)

theorem law_FH_H (n t : B) (hH : H n t) : H n (F t) := by
  exact (r07 hH)

theorem law_FM_G (n t : B) (hG : G n t) : M n (F t) := by
  exact (r10 hG)

theorem law_FR_RE (_n t : B) (hR : R t) (hE : E t) : R (F t) := by
  exact (primeSmall (F t) (by change fact t.val ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change fact t.val ≠ 4; rw [(onlyTwo hR hE)]; decide))

theorem law_FE_nil (_n t : B) : E (F t) := by
  exact (r18 (factAll t))

theorem law_FC_O (_n t : B) (hO : O t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (oddBig hO) (show t.val ≤ (F t).val from allLarge (factAll t))))

theorem law_FC_C (_n t : B) (hC : C t) : C (F t) := by
  exact (evenBig (r18 (factAll t)) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (F t).val from allLarge (factAll t))))

theorem law_LH_H (n t : B) (hH : H n t) : H n (L t) := by
  exact (r08 hH)

theorem law_LM_G (n t : B) (hG : G n t) : M n (L t) := by
  exact (r11 hG)

theorem law_LR_RE (_n t : B) (hR : R t) (hE : E t) : R (L t) := by
  exact (primeSmall (L t) (by change common t.val ≤ 5; rw [(onlyTwo hR hE)]; decide) (by change common t.val ≠ 4; rw [(onlyTwo hR hE)]; decide))

theorem law_LE_nil (_n t : B) : E (L t) := by
  exact (r18 (lcmAll t))

theorem law_LC_O (_n t : B) (hO : O t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (oddBig hO) (show t.val ≤ (L t).val from allLarge (lcmAll t))))

theorem law_LC_C (_n t : B) (hC : C t) : C (L t) := by
  exact (evenBig (r18 (lcmAll t)) (Nat.lt_of_lt_of_le (compBig hC) (show t.val ≤ (L t).val from allLarge (lcmAll t))))

theorem law_PG_GR (n t : B) (hG : G n t) (hR : R t) : G n (P t) := by
  exact (show G n (P t) from by rw [primeFix hR]; exact hG)

theorem law_PH_X (n t : B) (hX : X n t) : H n (P t) := by
  have hp := (P t).property
  have dv : (P t).val ∣ t.val := (leastSpec t.property).2.1
  have div : ∀ d : Nat, d ∣ (P t).val → d ∣ t.val := fun _ h => Nat.dvd_trans h dv
  have sq : X n t → ∀ d : Nat, 2 ≤ d → d ≤ n.val → d ∣ (Q t).val → d ∣ t.val :=
    fun x _ h l b => (coprimeAt x h l).dvd_of_dvd_mul_right b
  simp only [H, G, M, X, S] at *
  grind [Nat.dvd_add_right, Nat.dvd_one]

theorem law_PR_nil (_n t : B) : R (P t) := by
  exact (r16 t)

theorem law_PE_E (_n t : B) (hE : E t) : E (P t) := by
  exact (show E (P t) from by unfold E; rw [leastEven hE])

theorem law_PO_O (_n t : B) (hO : O t) : O (P t) := by
  exact (leastOdd hO)
end ProofNodes

namespace ProofNodes
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

theorem pair_SSG_G (n t : B) (hG0 : G n t) : G n (S (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  exact hG2
#print axioms pair_SSG_G

theorem pair_SSG_H (n t : B) (hH0 : H n t) : G n (S (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  exact hG2
#print axioms pair_SSG_H

theorem pair_SSG_M (n t : B) (hM0 : M n t) : G n (S (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  exact hG2
#print axioms pair_SSG_M

theorem pair_SSG_X (n t : B) (hX0 : X n t) : G n (S (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  exact hG2
#print axioms pair_SSG_X

theorem pair_SSH_G (n t : B) (hG0 : G n t) : H n (S (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  exact hH2
#print axioms pair_SSH_G

theorem pair_SSH_H (n t : B) (hH0 : H n t) : H n (S (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  exact hH2
#print axioms pair_SSH_H

theorem pair_SSH_M (n t : B) (hM0 : M n t) : H n (S (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  exact hH2
#print axioms pair_SSH_M

theorem pair_SSH_X (n t : B) (hX0 : X n t) : H n (S (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  exact hH2
#print axioms pair_SSH_X

theorem pair_SSE_M (n t : B) (hM0 : M n t) : E (S (S t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  exact hE2
#print axioms pair_SSE_M

theorem pair_SSE_E (n t : B) (hE0 : E t) : E (S (S t)) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  exact hE2
#print axioms pair_SSE_E

theorem pair_SSO_X (n t : B) (hX0 : X n t) : O (S (S t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  exact hO2
#print axioms pair_SSO_X

theorem pair_SSO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (S (S t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  exact hO2
#print axioms pair_SSO_HR

theorem pair_SSO_O (n t : B) (hO0 : O t) : O (S (S t)) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  exact hO2
#print axioms pair_SSO_O

theorem pair_SSC_M (n t : B) (hM0 : M n t) : C (S (S t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (S (S t)) := law_SC_O n (S t) hO1
  exact hC2
#print axioms pair_SSC_M

theorem pair_SSC_E (n t : B) (hE0 : E t) : C (S (S t)) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (S (S t)) := law_SC_O n (S t) hO1
  exact hC2
#print axioms pair_SSC_E

theorem pair_SDG_G (n t : B) (hG0 : G n t) : G n (D (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  exact hG2
#print axioms pair_SDG_G

theorem pair_SDG_H (n t : B) (hH0 : H n t) : G n (D (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  exact hG2
#print axioms pair_SDG_H

theorem pair_SDG_M (n t : B) (hM0 : M n t) : G n (D (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  exact hG2
#print axioms pair_SDG_M

theorem pair_SDG_X (n t : B) (hX0 : X n t) : G n (D (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  exact hG2
#print axioms pair_SDG_X

theorem pair_SDH_G (n t : B) (hG0 : G n t) : H n (D (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  exact hH2
#print axioms pair_SDH_G

theorem pair_SDH_H (n t : B) (hH0 : H n t) : H n (D (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  exact hH2
#print axioms pair_SDH_H

theorem pair_SDH_M (n t : B) (hM0 : M n t) : H n (D (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  exact hH2
#print axioms pair_SDH_M

theorem pair_SDH_X (n t : B) (hX0 : X n t) : H n (D (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  exact hH2
#print axioms pair_SDH_X

theorem pair_SDE_nil (n t : B) : E (D (S t)) := by
  have hE2 : E (D (S t)) := law_DE_nil n (S t)
  exact hE2
#print axioms pair_SDE_nil

theorem pair_SDC_nil (n t : B) : C (D (S t)) := by
  have hC2 : C (D (S t)) := law_DC_nil n (S t)
  exact hC2
#print axioms pair_SDC_nil

theorem pair_SQG_G (n t : B) (hG0 : G n t) : G n (Q (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  exact hG2
#print axioms pair_SQG_G

theorem pair_SQG_H (n t : B) (hH0 : H n t) : G n (Q (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  exact hG2
#print axioms pair_SQG_H

theorem pair_SQG_M (n t : B) (hM0 : M n t) : G n (Q (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  exact hG2
#print axioms pair_SQG_M

theorem pair_SQG_X (n t : B) (hX0 : X n t) : G n (Q (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  exact hG2
#print axioms pair_SQG_X

theorem pair_SQH_G (n t : B) (hG0 : G n t) : H n (Q (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  exact hH2
#print axioms pair_SQH_G

theorem pair_SQH_H (n t : B) (hH0 : H n t) : H n (Q (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  exact hH2
#print axioms pair_SQH_H

theorem pair_SQH_M (n t : B) (hM0 : M n t) : H n (Q (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  exact hH2
#print axioms pair_SQH_M

theorem pair_SQH_X (n t : B) (hX0 : X n t) : H n (Q (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  exact hH2
#print axioms pair_SQH_X

theorem pair_SQX_M (n t : B) (hM0 : M n t) : X n (Q (S t)) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  exact hX2
#print axioms pair_SQX_M

theorem pair_SQX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (Q (S t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  exact hX2
#print axioms pair_SQX_GRE

theorem pair_SQE_X (n t : B) (hX0 : X n t) : E (Q (S t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  exact hE2
#print axioms pair_SQE_X

theorem pair_SQE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (Q (S t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  exact hE2
#print axioms pair_SQE_HR

theorem pair_SQE_O (n t : B) (hO0 : O t) : E (Q (S t)) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  exact hE2
#print axioms pair_SQE_O

theorem pair_SQO_M (n t : B) (hM0 : M n t) : O (Q (S t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  exact hO2
#print axioms pair_SQO_M

theorem pair_SQO_E (n t : B) (hE0 : E t) : O (Q (S t)) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  exact hO2
#print axioms pair_SQO_E

theorem pair_SQW_nil (n t : B) : W (Q (S t)) := by
  have hW2 : W (Q (S t)) := law_QW_nil n (S t)
  exact hW2
#print axioms pair_SQW_nil

theorem pair_SQC_nil (n t : B) : C (Q (S t)) := by
  have hW2 : W (Q (S t)) := law_QW_nil n (S t)
  have hC2 : C (Q (S t)) := law_IC_W n (Q (S t)) hW2
  exact hC2
#print axioms pair_SQC_nil

theorem pair_SFG_G (n t : B) (hG0 : G n t) : G n (F (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  exact hG2
#print axioms pair_SFG_G

theorem pair_SFG_H (n t : B) (hH0 : H n t) : G n (F (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  exact hG2
#print axioms pair_SFG_H

theorem pair_SFG_M (n t : B) (hM0 : M n t) : G n (F (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  exact hG2
#print axioms pair_SFG_M

theorem pair_SFG_X (n t : B) (hX0 : X n t) : G n (F (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  exact hG2
#print axioms pair_SFG_X

theorem pair_SFH_G (n t : B) (hG0 : G n t) : H n (F (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  exact hH2
#print axioms pair_SFH_G

theorem pair_SFH_H (n t : B) (hH0 : H n t) : H n (F (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  exact hH2
#print axioms pair_SFH_H

theorem pair_SFH_M (n t : B) (hM0 : M n t) : H n (F (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  exact hH2
#print axioms pair_SFH_M

theorem pair_SFH_X (n t : B) (hX0 : X n t) : H n (F (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  exact hH2
#print axioms pair_SFH_X

theorem pair_SFM_G (n t : B) (hG0 : G n t) : M n (F (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  exact hM2
#print axioms pair_SFM_G

theorem pair_SFM_H (n t : B) (hH0 : H n t) : M n (F (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  exact hM2
#print axioms pair_SFM_H

theorem pair_SFM_M (n t : B) (hM0 : M n t) : M n (F (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  exact hM2
#print axioms pair_SFM_M

theorem pair_SFM_X (n t : B) (hX0 : X n t) : M n (F (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  exact hM2
#print axioms pair_SFM_X

theorem pair_SFE_nil (n t : B) : E (F (S t)) := by
  have hE2 : E (F (S t)) := law_FE_nil n (S t)
  exact hE2
#print axioms pair_SFE_nil

theorem pair_SFC_G (n t : B) (hG0 : G n t) : C (F (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hE2 : E (F (S t)) := law_FE_nil n (S t)
  have hC2 : C (F (S t)) := law_IC_HE n (F (S t)) hH2 hE2
  exact hC2
#print axioms pair_SFC_G

theorem pair_SFC_H (n t : B) (hH0 : H n t) : C (F (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hE2 : E (F (S t)) := law_FE_nil n (S t)
  have hC2 : C (F (S t)) := law_IC_HE n (F (S t)) hH2 hE2
  exact hC2
#print axioms pair_SFC_H

theorem pair_SFC_M (n t : B) (hM0 : M n t) : C (F (S t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (F (S t)) := law_FC_O n (S t) hO1
  exact hC2
#print axioms pair_SFC_M

theorem pair_SFC_X (n t : B) (hX0 : X n t) : C (F (S t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (F (S t)) := law_FC_C n (S t) hC1
  exact hC2
#print axioms pair_SFC_X

theorem pair_SFC_E (n t : B) (hE0 : E t) : C (F (S t)) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (F (S t)) := law_FC_O n (S t) hO1
  exact hC2
#print axioms pair_SFC_E

theorem pair_SFC_O (n t : B) (hO0 : O t) : C (F (S t)) := by
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (F (S t)) := law_FC_C n (S t) hC1
  exact hC2
#print axioms pair_SFC_O

theorem pair_SLG_G (n t : B) (hG0 : G n t) : G n (L (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  exact hG2
#print axioms pair_SLG_G

theorem pair_SLG_H (n t : B) (hH0 : H n t) : G n (L (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  exact hG2
#print axioms pair_SLG_H

theorem pair_SLG_M (n t : B) (hM0 : M n t) : G n (L (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  exact hG2
#print axioms pair_SLG_M

theorem pair_SLG_X (n t : B) (hX0 : X n t) : G n (L (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  exact hG2
#print axioms pair_SLG_X

theorem pair_SLH_G (n t : B) (hG0 : G n t) : H n (L (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  exact hH2
#print axioms pair_SLH_G

theorem pair_SLH_H (n t : B) (hH0 : H n t) : H n (L (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  exact hH2
#print axioms pair_SLH_H

theorem pair_SLH_M (n t : B) (hM0 : M n t) : H n (L (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  exact hH2
#print axioms pair_SLH_M

theorem pair_SLH_X (n t : B) (hX0 : X n t) : H n (L (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  exact hH2
#print axioms pair_SLH_X

theorem pair_SLM_G (n t : B) (hG0 : G n t) : M n (L (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  exact hM2
#print axioms pair_SLM_G

theorem pair_SLM_H (n t : B) (hH0 : H n t) : M n (L (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  exact hM2
#print axioms pair_SLM_H

theorem pair_SLM_M (n t : B) (hM0 : M n t) : M n (L (S t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  exact hM2
#print axioms pair_SLM_M

theorem pair_SLM_X (n t : B) (hX0 : X n t) : M n (L (S t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  exact hM2
#print axioms pair_SLM_X

theorem pair_SLE_nil (n t : B) : E (L (S t)) := by
  have hE2 : E (L (S t)) := law_LE_nil n (S t)
  exact hE2
#print axioms pair_SLE_nil

theorem pair_SLC_G (n t : B) (hG0 : G n t) : C (L (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hE2 : E (L (S t)) := law_LE_nil n (S t)
  have hC2 : C (L (S t)) := law_IC_HE n (L (S t)) hH2 hE2
  exact hC2
#print axioms pair_SLC_G

theorem pair_SLC_H (n t : B) (hH0 : H n t) : C (L (S t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hE2 : E (L (S t)) := law_LE_nil n (S t)
  have hC2 : C (L (S t)) := law_IC_HE n (L (S t)) hH2 hE2
  exact hC2
#print axioms pair_SLC_H

theorem pair_SLC_M (n t : B) (hM0 : M n t) : C (L (S t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (L (S t)) := law_LC_O n (S t) hO1
  exact hC2
#print axioms pair_SLC_M

theorem pair_SLC_X (n t : B) (hX0 : X n t) : C (L (S t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (L (S t)) := law_LC_C n (S t) hC1
  exact hC2
#print axioms pair_SLC_X

theorem pair_SLC_E (n t : B) (hE0 : E t) : C (L (S t)) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (L (S t)) := law_LC_O n (S t) hO1
  exact hC2
#print axioms pair_SLC_E

theorem pair_SLC_O (n t : B) (hO0 : O t) : C (L (S t)) := by
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (L (S t)) := law_LC_C n (S t) hC1
  exact hC2
#print axioms pair_SLC_O

theorem pair_SPG_M (n t : B) (hM0 : M n t) : G n (P (S t)) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  exact hG2
#print axioms pair_SPG_M

theorem pair_SPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (S t)) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  exact hG2
#print axioms pair_SPG_GRE

theorem pair_SPH_M (n t : B) (hM0 : M n t) : H n (P (S t)) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  exact hH2
#print axioms pair_SPH_M

theorem pair_SPH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (P (S t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  exact hH2
#print axioms pair_SPH_GRE

theorem pair_SPX_M (n t : B) (hM0 : M n t) : X n (P (S t)) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  exact hX2
#print axioms pair_SPX_M

theorem pair_SPX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (P (S t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  exact hX2
#print axioms pair_SPX_GRE

theorem pair_SPR_nil (n t : B) : R (P (S t)) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  exact hR2
#print axioms pair_SPR_nil

theorem pair_SPE_X (n t : B) (hX0 : X n t) : E (P (S t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  exact hE2
#print axioms pair_SPE_X

theorem pair_SPE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (P (S t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  exact hE2
#print axioms pair_SPE_HR

theorem pair_SPE_O (n t : B) (hO0 : O t) : E (P (S t)) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  exact hE2
#print axioms pair_SPE_O

theorem pair_SPO_M (n t : B) (hM0 : M n t) : O (P (S t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  exact hO2
#print axioms pair_SPO_M

theorem pair_SPO_E (n t : B) (hE0 : E t) : O (P (S t)) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  exact hO2
#print axioms pair_SPO_E

theorem pair_DSG_G (n t : B) (hG0 : G n t) : G n (S (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  exact hG2
#print axioms pair_DSG_G

theorem pair_DSG_H (n t : B) (hH0 : H n t) : G n (S (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  exact hG2
#print axioms pair_DSG_H

theorem pair_DSG_M (n t : B) (hM0 : M n t) : G n (S (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  exact hG2
#print axioms pair_DSG_M

theorem pair_DSG_X (n t : B) (hX0 : X n t) : G n (S (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  exact hG2
#print axioms pair_DSG_X

theorem pair_DSH_G (n t : B) (hG0 : G n t) : H n (S (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  exact hH2
#print axioms pair_DSH_G

theorem pair_DSH_H (n t : B) (hH0 : H n t) : H n (S (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  exact hH2
#print axioms pair_DSH_H

theorem pair_DSH_M (n t : B) (hM0 : M n t) : H n (S (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  exact hH2
#print axioms pair_DSH_M

theorem pair_DSH_X (n t : B) (hX0 : X n t) : H n (S (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  exact hH2
#print axioms pair_DSH_X

theorem pair_DSX_M (n t : B) (hM0 : M n t) : X n (S (D t)) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  exact hX2
#print axioms pair_DSX_M

theorem pair_DSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (D t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  exact hX2
#print axioms pair_DSX_GRE

theorem pair_DSO_nil (n t : B) : O (S (D t)) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  exact hO2
#print axioms pair_DSO_nil

theorem pair_DDG_G (n t : B) (hG0 : G n t) : G n (D (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  exact hG2
#print axioms pair_DDG_G

theorem pair_DDG_H (n t : B) (hH0 : H n t) : G n (D (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  exact hG2
#print axioms pair_DDG_H

theorem pair_DDG_M (n t : B) (hM0 : M n t) : G n (D (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  exact hG2
#print axioms pair_DDG_M

theorem pair_DDG_X (n t : B) (hX0 : X n t) : G n (D (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  exact hG2
#print axioms pair_DDG_X

theorem pair_DDH_G (n t : B) (hG0 : G n t) : H n (D (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  exact hH2
#print axioms pair_DDH_G

theorem pair_DDH_H (n t : B) (hH0 : H n t) : H n (D (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  exact hH2
#print axioms pair_DDH_H

theorem pair_DDH_M (n t : B) (hM0 : M n t) : H n (D (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  exact hH2
#print axioms pair_DDH_M

theorem pair_DDH_X (n t : B) (hX0 : X n t) : H n (D (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  exact hH2
#print axioms pair_DDH_X

theorem pair_DDM_M (n t : B) (hM0 : M n t) : M n (D (D t)) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  exact hM2
#print axioms pair_DDM_M

theorem pair_DDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (D t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  exact hM2
#print axioms pair_DDM_GRE

theorem pair_DDE_nil (n t : B) : E (D (D t)) := by
  have hE2 : E (D (D t)) := law_DE_nil n (D t)
  exact hE2
#print axioms pair_DDE_nil

theorem pair_DDC_nil (n t : B) : C (D (D t)) := by
  have hC2 : C (D (D t)) := law_DC_nil n (D t)
  exact hC2
#print axioms pair_DDC_nil

theorem pair_DQG_G (n t : B) (hG0 : G n t) : G n (Q (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  exact hG2
#print axioms pair_DQG_G

theorem pair_DQG_H (n t : B) (hH0 : H n t) : G n (Q (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  exact hG2
#print axioms pair_DQG_H

theorem pair_DQG_M (n t : B) (hM0 : M n t) : G n (Q (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  exact hG2
#print axioms pair_DQG_M

theorem pair_DQG_X (n t : B) (hX0 : X n t) : G n (Q (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  exact hG2
#print axioms pair_DQG_X

theorem pair_DQH_G (n t : B) (hG0 : G n t) : H n (Q (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  exact hH2
#print axioms pair_DQH_G

theorem pair_DQH_H (n t : B) (hH0 : H n t) : H n (Q (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  exact hH2
#print axioms pair_DQH_H

theorem pair_DQH_M (n t : B) (hM0 : M n t) : H n (Q (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  exact hH2
#print axioms pair_DQH_M

theorem pair_DQH_X (n t : B) (hX0 : X n t) : H n (Q (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  exact hH2
#print axioms pair_DQH_X

theorem pair_DQM_M (n t : B) (hM0 : M n t) : M n (Q (D t)) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  exact hM2
#print axioms pair_DQM_M

theorem pair_DQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (D t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  exact hM2
#print axioms pair_DQM_GRE

theorem pair_DQE_nil (n t : B) : E (Q (D t)) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (Q (D t)) := law_QE_E n (D t) hE1
  exact hE2
#print axioms pair_DQE_nil

theorem pair_DQW_nil (n t : B) : W (Q (D t)) := by
  have hW2 : W (Q (D t)) := law_QW_nil n (D t)
  exact hW2
#print axioms pair_DQW_nil

theorem pair_DQC_nil (n t : B) : C (Q (D t)) := by
  have hW2 : W (Q (D t)) := law_QW_nil n (D t)
  have hC2 : C (Q (D t)) := law_IC_W n (Q (D t)) hW2
  exact hC2
#print axioms pair_DQC_nil

theorem pair_DFG_G (n t : B) (hG0 : G n t) : G n (F (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  exact hG2
#print axioms pair_DFG_G

theorem pair_DFG_H (n t : B) (hH0 : H n t) : G n (F (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  exact hG2
#print axioms pair_DFG_H

theorem pair_DFG_M (n t : B) (hM0 : M n t) : G n (F (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  exact hG2
#print axioms pair_DFG_M

theorem pair_DFG_X (n t : B) (hX0 : X n t) : G n (F (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  exact hG2
#print axioms pair_DFG_X

theorem pair_DFH_G (n t : B) (hG0 : G n t) : H n (F (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  exact hH2
#print axioms pair_DFH_G

theorem pair_DFH_H (n t : B) (hH0 : H n t) : H n (F (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  exact hH2
#print axioms pair_DFH_H

theorem pair_DFH_M (n t : B) (hM0 : M n t) : H n (F (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  exact hH2
#print axioms pair_DFH_M

theorem pair_DFH_X (n t : B) (hX0 : X n t) : H n (F (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  exact hH2
#print axioms pair_DFH_X

theorem pair_DFM_G (n t : B) (hG0 : G n t) : M n (F (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  exact hM2
#print axioms pair_DFM_G

theorem pair_DFM_H (n t : B) (hH0 : H n t) : M n (F (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  exact hM2
#print axioms pair_DFM_H

theorem pair_DFM_M (n t : B) (hM0 : M n t) : M n (F (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  exact hM2
#print axioms pair_DFM_M

theorem pair_DFM_X (n t : B) (hX0 : X n t) : M n (F (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  exact hM2
#print axioms pair_DFM_X

theorem pair_DFE_nil (n t : B) : E (F (D t)) := by
  have hE2 : E (F (D t)) := law_FE_nil n (D t)
  exact hE2
#print axioms pair_DFE_nil

theorem pair_DFC_nil (n t : B) : C (F (D t)) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  exact hC2
#print axioms pair_DFC_nil

theorem pair_DLG_G (n t : B) (hG0 : G n t) : G n (L (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  exact hG2
#print axioms pair_DLG_G

theorem pair_DLG_H (n t : B) (hH0 : H n t) : G n (L (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  exact hG2
#print axioms pair_DLG_H

theorem pair_DLG_M (n t : B) (hM0 : M n t) : G n (L (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  exact hG2
#print axioms pair_DLG_M

theorem pair_DLG_X (n t : B) (hX0 : X n t) : G n (L (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  exact hG2
#print axioms pair_DLG_X

theorem pair_DLH_G (n t : B) (hG0 : G n t) : H n (L (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  exact hH2
#print axioms pair_DLH_G

theorem pair_DLH_H (n t : B) (hH0 : H n t) : H n (L (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  exact hH2
#print axioms pair_DLH_H

theorem pair_DLH_M (n t : B) (hM0 : M n t) : H n (L (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  exact hH2
#print axioms pair_DLH_M

theorem pair_DLH_X (n t : B) (hX0 : X n t) : H n (L (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  exact hH2
#print axioms pair_DLH_X

theorem pair_DLM_G (n t : B) (hG0 : G n t) : M n (L (D t)) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  exact hM2
#print axioms pair_DLM_G

theorem pair_DLM_H (n t : B) (hH0 : H n t) : M n (L (D t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  exact hM2
#print axioms pair_DLM_H

theorem pair_DLM_M (n t : B) (hM0 : M n t) : M n (L (D t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  exact hM2
#print axioms pair_DLM_M

theorem pair_DLM_X (n t : B) (hX0 : X n t) : M n (L (D t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  exact hM2
#print axioms pair_DLM_X

theorem pair_DLE_nil (n t : B) : E (L (D t)) := by
  have hE2 : E (L (D t)) := law_LE_nil n (D t)
  exact hE2
#print axioms pair_DLE_nil

theorem pair_DLC_nil (n t : B) : C (L (D t)) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  exact hC2
#print axioms pair_DLC_nil

theorem pair_DPR_nil (n t : B) : R (P (D t)) := by
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  exact hR2
#print axioms pair_DPR_nil

theorem pair_DPE_nil (n t : B) : E (P (D t)) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  exact hE2
#print axioms pair_DPE_nil

theorem pair_QSG_G (n t : B) (hG0 : G n t) : G n (S (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  exact hG2
#print axioms pair_QSG_G

theorem pair_QSG_H (n t : B) (hH0 : H n t) : G n (S (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  exact hG2
#print axioms pair_QSG_H

theorem pair_QSG_M (n t : B) (hM0 : M n t) : G n (S (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  exact hG2
#print axioms pair_QSG_M

theorem pair_QSG_X (n t : B) (hX0 : X n t) : G n (S (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  exact hG2
#print axioms pair_QSG_X

theorem pair_QSH_G (n t : B) (hG0 : G n t) : H n (S (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  exact hH2
#print axioms pair_QSH_G

theorem pair_QSH_H (n t : B) (hH0 : H n t) : H n (S (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  exact hH2
#print axioms pair_QSH_H

theorem pair_QSH_M (n t : B) (hM0 : M n t) : H n (S (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  exact hH2
#print axioms pair_QSH_M

theorem pair_QSH_X (n t : B) (hX0 : X n t) : H n (S (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  exact hH2
#print axioms pair_QSH_X

theorem pair_QSX_M (n t : B) (hM0 : M n t) : X n (S (Q t)) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  exact hX2
#print axioms pair_QSX_M

theorem pair_QSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (Q t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  exact hX2
#print axioms pair_QSX_GRE

theorem pair_QSE_X (n t : B) (hX0 : X n t) : E (S (Q t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  exact hE2
#print axioms pair_QSE_X

theorem pair_QSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  exact hE2
#print axioms pair_QSE_HR

theorem pair_QSE_O (n t : B) (hO0 : O t) : E (S (Q t)) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  exact hE2
#print axioms pair_QSE_O

theorem pair_QSO_M (n t : B) (hM0 : M n t) : O (S (Q t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  exact hO2
#print axioms pair_QSO_M

theorem pair_QSO_E (n t : B) (hE0 : E t) : O (S (Q t)) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  exact hO2
#print axioms pair_QSO_E

theorem pair_QSC_X (n t : B) (hX0 : X n t) : C (S (Q t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (S (Q t)) := law_SC_O n (Q t) hO1
  exact hC2
#print axioms pair_QSC_X

theorem pair_QSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (S (Q t)) := law_SC_O n (Q t) hO1
  exact hC2
#print axioms pair_QSC_HR

theorem pair_QSC_O (n t : B) (hO0 : O t) : C (S (Q t)) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (S (Q t)) := law_SC_O n (Q t) hO1
  exact hC2
#print axioms pair_QSC_O

theorem pair_QDG_G (n t : B) (hG0 : G n t) : G n (D (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  exact hG2
#print axioms pair_QDG_G

theorem pair_QDG_H (n t : B) (hH0 : H n t) : G n (D (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  exact hG2
#print axioms pair_QDG_H

theorem pair_QDG_M (n t : B) (hM0 : M n t) : G n (D (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  exact hG2
#print axioms pair_QDG_M

theorem pair_QDG_X (n t : B) (hX0 : X n t) : G n (D (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  exact hG2
#print axioms pair_QDG_X

theorem pair_QDH_G (n t : B) (hG0 : G n t) : H n (D (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  exact hH2
#print axioms pair_QDH_G

theorem pair_QDH_H (n t : B) (hH0 : H n t) : H n (D (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  exact hH2
#print axioms pair_QDH_H

theorem pair_QDH_M (n t : B) (hM0 : M n t) : H n (D (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  exact hH2
#print axioms pair_QDH_M

theorem pair_QDH_X (n t : B) (hX0 : X n t) : H n (D (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  exact hH2
#print axioms pair_QDH_X

theorem pair_QDM_M (n t : B) (hM0 : M n t) : M n (D (Q t)) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  exact hM2
#print axioms pair_QDM_M

theorem pair_QDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (Q t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  exact hM2
#print axioms pair_QDM_GRE

theorem pair_QDE_nil (n t : B) : E (D (Q t)) := by
  have hE2 : E (D (Q t)) := law_DE_nil n (Q t)
  exact hE2
#print axioms pair_QDE_nil

theorem pair_QDC_nil (n t : B) : C (D (Q t)) := by
  have hC2 : C (D (Q t)) := law_DC_nil n (Q t)
  exact hC2
#print axioms pair_QDC_nil

theorem pair_QQG_G (n t : B) (hG0 : G n t) : G n (Q (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  exact hG2
#print axioms pair_QQG_G

theorem pair_QQG_H (n t : B) (hH0 : H n t) : G n (Q (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  exact hG2
#print axioms pair_QQG_H

theorem pair_QQG_M (n t : B) (hM0 : M n t) : G n (Q (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  exact hG2
#print axioms pair_QQG_M

theorem pair_QQG_X (n t : B) (hX0 : X n t) : G n (Q (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  exact hG2
#print axioms pair_QQG_X

theorem pair_QQH_G (n t : B) (hG0 : G n t) : H n (Q (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  exact hH2
#print axioms pair_QQH_G

theorem pair_QQH_H (n t : B) (hH0 : H n t) : H n (Q (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  exact hH2
#print axioms pair_QQH_H

theorem pair_QQH_M (n t : B) (hM0 : M n t) : H n (Q (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  exact hH2
#print axioms pair_QQH_M

theorem pair_QQH_X (n t : B) (hX0 : X n t) : H n (Q (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  exact hH2
#print axioms pair_QQH_X

theorem pair_QQM_M (n t : B) (hM0 : M n t) : M n (Q (Q t)) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  exact hM2
#print axioms pair_QQM_M

theorem pair_QQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (Q t)) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  exact hM2
#print axioms pair_QQM_GRE

theorem pair_QQX_X (n t : B) (hX0 : X n t) : X n (Q (Q t)) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  exact hX2
#print axioms pair_QQX_X

theorem pair_QQX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  exact hX2
#print axioms pair_QQX_HR

theorem pair_QQE_M (n t : B) (hM0 : M n t) : E (Q (Q t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  exact hE2
#print axioms pair_QQE_M

theorem pair_QQE_E (n t : B) (hE0 : E t) : E (Q (Q t)) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  exact hE2
#print axioms pair_QQE_E

theorem pair_QQO_X (n t : B) (hX0 : X n t) : O (Q (Q t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  exact hO2
#print axioms pair_QQO_X

theorem pair_QQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  exact hO2
#print axioms pair_QQO_HR

theorem pair_QQO_O (n t : B) (hO0 : O t) : O (Q (Q t)) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  exact hO2
#print axioms pair_QQO_O

theorem pair_QQW_nil (n t : B) : W (Q (Q t)) := by
  have hW2 : W (Q (Q t)) := law_QW_nil n (Q t)
  exact hW2
#print axioms pair_QQW_nil

theorem pair_QQC_nil (n t : B) : C (Q (Q t)) := by
  have hW2 : W (Q (Q t)) := law_QW_nil n (Q t)
  have hC2 : C (Q (Q t)) := law_IC_W n (Q (Q t)) hW2
  exact hC2
#print axioms pair_QQC_nil

theorem pair_QFG_G (n t : B) (hG0 : G n t) : G n (F (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  exact hG2
#print axioms pair_QFG_G

theorem pair_QFG_H (n t : B) (hH0 : H n t) : G n (F (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  exact hG2
#print axioms pair_QFG_H

theorem pair_QFG_M (n t : B) (hM0 : M n t) : G n (F (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  exact hG2
#print axioms pair_QFG_M

theorem pair_QFG_X (n t : B) (hX0 : X n t) : G n (F (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  exact hG2
#print axioms pair_QFG_X

theorem pair_QFH_G (n t : B) (hG0 : G n t) : H n (F (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  exact hH2
#print axioms pair_QFH_G

theorem pair_QFH_H (n t : B) (hH0 : H n t) : H n (F (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  exact hH2
#print axioms pair_QFH_H

theorem pair_QFH_M (n t : B) (hM0 : M n t) : H n (F (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  exact hH2
#print axioms pair_QFH_M

theorem pair_QFH_X (n t : B) (hX0 : X n t) : H n (F (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  exact hH2
#print axioms pair_QFH_X

theorem pair_QFM_G (n t : B) (hG0 : G n t) : M n (F (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  exact hM2
#print axioms pair_QFM_G

theorem pair_QFM_H (n t : B) (hH0 : H n t) : M n (F (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  exact hM2
#print axioms pair_QFM_H

theorem pair_QFM_M (n t : B) (hM0 : M n t) : M n (F (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  exact hM2
#print axioms pair_QFM_M

theorem pair_QFM_X (n t : B) (hX0 : X n t) : M n (F (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  exact hM2
#print axioms pair_QFM_X

theorem pair_QFE_nil (n t : B) : E (F (Q t)) := by
  have hE2 : E (F (Q t)) := law_FE_nil n (Q t)
  exact hE2
#print axioms pair_QFE_nil

theorem pair_QFC_nil (n t : B) : C (F (Q t)) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hC1 : C (Q t) := law_IC_W n (Q t) hW1
  have hC2 : C (F (Q t)) := law_FC_C n (Q t) hC1
  exact hC2
#print axioms pair_QFC_nil

theorem pair_QLG_G (n t : B) (hG0 : G n t) : G n (L (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  exact hG2
#print axioms pair_QLG_G

theorem pair_QLG_H (n t : B) (hH0 : H n t) : G n (L (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  exact hG2
#print axioms pair_QLG_H

theorem pair_QLG_M (n t : B) (hM0 : M n t) : G n (L (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  exact hG2
#print axioms pair_QLG_M

theorem pair_QLG_X (n t : B) (hX0 : X n t) : G n (L (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  exact hG2
#print axioms pair_QLG_X

theorem pair_QLH_G (n t : B) (hG0 : G n t) : H n (L (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  exact hH2
#print axioms pair_QLH_G

theorem pair_QLH_H (n t : B) (hH0 : H n t) : H n (L (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  exact hH2
#print axioms pair_QLH_H

theorem pair_QLH_M (n t : B) (hM0 : M n t) : H n (L (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  exact hH2
#print axioms pair_QLH_M

theorem pair_QLH_X (n t : B) (hX0 : X n t) : H n (L (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  exact hH2
#print axioms pair_QLH_X

theorem pair_QLM_G (n t : B) (hG0 : G n t) : M n (L (Q t)) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  exact hM2
#print axioms pair_QLM_G

theorem pair_QLM_H (n t : B) (hH0 : H n t) : M n (L (Q t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  exact hM2
#print axioms pair_QLM_H

theorem pair_QLM_M (n t : B) (hM0 : M n t) : M n (L (Q t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  exact hM2
#print axioms pair_QLM_M

theorem pair_QLM_X (n t : B) (hX0 : X n t) : M n (L (Q t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  exact hM2
#print axioms pair_QLM_X

theorem pair_QLE_nil (n t : B) : E (L (Q t)) := by
  have hE2 : E (L (Q t)) := law_LE_nil n (Q t)
  exact hE2
#print axioms pair_QLE_nil

theorem pair_QLC_nil (n t : B) : C (L (Q t)) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hC1 : C (Q t) := law_IC_W n (Q t) hW1
  have hC2 : C (L (Q t)) := law_LC_C n (Q t) hC1
  exact hC2
#print axioms pair_QLC_nil

theorem pair_QPG_X (n t : B) (hX0 : X n t) : G n (P (Q t)) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  exact hG2
#print axioms pair_QPG_X

theorem pair_QPG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  exact hG2
#print axioms pair_QPG_HR

theorem pair_QPH_X (n t : B) (hX0 : X n t) : H n (P (Q t)) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  exact hH2
#print axioms pair_QPH_X

theorem pair_QPH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  exact hH2
#print axioms pair_QPH_HR

theorem pair_QPX_X (n t : B) (hX0 : X n t) : X n (P (Q t)) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  exact hX2
#print axioms pair_QPX_X

theorem pair_QPX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  exact hX2
#print axioms pair_QPX_HR

theorem pair_QPR_nil (n t : B) : R (P (Q t)) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  exact hR2
#print axioms pair_QPR_nil

theorem pair_QPE_M (n t : B) (hM0 : M n t) : E (P (Q t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  exact hE2
#print axioms pair_QPE_M

theorem pair_QPE_E (n t : B) (hE0 : E t) : E (P (Q t)) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  exact hE2
#print axioms pair_QPE_E

theorem pair_QPO_X (n t : B) (hX0 : X n t) : O (P (Q t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  exact hO2
#print axioms pair_QPO_X

theorem pair_QPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (Q t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  exact hO2
#print axioms pair_QPO_HR

theorem pair_QPO_O (n t : B) (hO0 : O t) : O (P (Q t)) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  exact hO2
#print axioms pair_QPO_O

theorem pair_FSG_G (n t : B) (hG0 : G n t) : G n (S (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  exact hG2
#print axioms pair_FSG_G

theorem pair_FSG_H (n t : B) (hH0 : H n t) : G n (S (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  exact hG2
#print axioms pair_FSG_H

theorem pair_FSG_M (n t : B) (hM0 : M n t) : G n (S (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  exact hG2
#print axioms pair_FSG_M

theorem pair_FSG_X (n t : B) (hX0 : X n t) : G n (S (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  exact hG2
#print axioms pair_FSG_X

theorem pair_FSH_G (n t : B) (hG0 : G n t) : H n (S (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  exact hH2
#print axioms pair_FSH_G

theorem pair_FSH_H (n t : B) (hH0 : H n t) : H n (S (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  exact hH2
#print axioms pair_FSH_H

theorem pair_FSH_M (n t : B) (hM0 : M n t) : H n (S (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  exact hH2
#print axioms pair_FSH_M

theorem pair_FSH_X (n t : B) (hX0 : X n t) : H n (S (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  exact hH2
#print axioms pair_FSH_X

theorem pair_FSX_G (n t : B) (hG0 : G n t) : X n (S (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  exact hX2
#print axioms pair_FSX_G

theorem pair_FSX_H (n t : B) (hH0 : H n t) : X n (S (F t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  exact hX2
#print axioms pair_FSX_H

theorem pair_FSX_M (n t : B) (hM0 : M n t) : X n (S (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  exact hX2
#print axioms pair_FSX_M

theorem pair_FSX_X (n t : B) (hX0 : X n t) : X n (S (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  exact hX2
#print axioms pair_FSX_X

theorem pair_FSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (F t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (S (F t)) := law_SR_RE n (F t) hR1 hE1
  exact hR2
#print axioms pair_FSR_MR

theorem pair_FSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (F t)) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (S (F t)) := law_SR_RE n (F t) hR1 hE1
  exact hR2
#print axioms pair_FSR_RE

theorem pair_FSO_nil (n t : B) : O (S (F t)) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  exact hO2
#print axioms pair_FSO_nil

theorem pair_FDG_G (n t : B) (hG0 : G n t) : G n (D (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  exact hG2
#print axioms pair_FDG_G

theorem pair_FDG_H (n t : B) (hH0 : H n t) : G n (D (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  exact hG2
#print axioms pair_FDG_H

theorem pair_FDG_M (n t : B) (hM0 : M n t) : G n (D (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  exact hG2
#print axioms pair_FDG_M

theorem pair_FDG_X (n t : B) (hX0 : X n t) : G n (D (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  exact hG2
#print axioms pair_FDG_X

theorem pair_FDH_G (n t : B) (hG0 : G n t) : H n (D (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  exact hH2
#print axioms pair_FDH_G

theorem pair_FDH_H (n t : B) (hH0 : H n t) : H n (D (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  exact hH2
#print axioms pair_FDH_H

theorem pair_FDH_M (n t : B) (hM0 : M n t) : H n (D (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  exact hH2
#print axioms pair_FDH_M

theorem pair_FDH_X (n t : B) (hX0 : X n t) : H n (D (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  exact hH2
#print axioms pair_FDH_X

theorem pair_FDM_G (n t : B) (hG0 : G n t) : M n (D (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  exact hM2
#print axioms pair_FDM_G

theorem pair_FDM_H (n t : B) (hH0 : H n t) : M n (D (F t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  exact hM2
#print axioms pair_FDM_H

theorem pair_FDM_M (n t : B) (hM0 : M n t) : M n (D (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  exact hM2
#print axioms pair_FDM_M

theorem pair_FDM_X (n t : B) (hX0 : X n t) : M n (D (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  exact hM2
#print axioms pair_FDM_X

theorem pair_FDE_nil (n t : B) : E (D (F t)) := by
  have hE2 : E (D (F t)) := law_DE_nil n (F t)
  exact hE2
#print axioms pair_FDE_nil

theorem pair_FDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (F t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hW2 : W (D (F t)) := law_DW_RE n (F t) hR1 hE1
  exact hW2
#print axioms pair_FDW_MR

theorem pair_FDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (F t)) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hW2 : W (D (F t)) := law_DW_RE n (F t) hR1 hE1
  exact hW2
#print axioms pair_FDW_RE

theorem pair_FDC_nil (n t : B) : C (D (F t)) := by
  have hC2 : C (D (F t)) := law_DC_nil n (F t)
  exact hC2
#print axioms pair_FDC_nil

theorem pair_FQG_G (n t : B) (hG0 : G n t) : G n (Q (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  exact hG2
#print axioms pair_FQG_G

theorem pair_FQG_H (n t : B) (hH0 : H n t) : G n (Q (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  exact hG2
#print axioms pair_FQG_H

theorem pair_FQG_M (n t : B) (hM0 : M n t) : G n (Q (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  exact hG2
#print axioms pair_FQG_M

theorem pair_FQG_X (n t : B) (hX0 : X n t) : G n (Q (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  exact hG2
#print axioms pair_FQG_X

theorem pair_FQH_G (n t : B) (hG0 : G n t) : H n (Q (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  exact hH2
#print axioms pair_FQH_G

theorem pair_FQH_H (n t : B) (hH0 : H n t) : H n (Q (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  exact hH2
#print axioms pair_FQH_H

theorem pair_FQH_M (n t : B) (hM0 : M n t) : H n (Q (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  exact hH2
#print axioms pair_FQH_M

theorem pair_FQH_X (n t : B) (hX0 : X n t) : H n (Q (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  exact hH2
#print axioms pair_FQH_X

theorem pair_FQM_G (n t : B) (hG0 : G n t) : M n (Q (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  exact hM2
#print axioms pair_FQM_G

theorem pair_FQM_H (n t : B) (hH0 : H n t) : M n (Q (F t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  exact hM2
#print axioms pair_FQM_H

theorem pair_FQM_M (n t : B) (hM0 : M n t) : M n (Q (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  exact hM2
#print axioms pair_FQM_M

theorem pair_FQM_X (n t : B) (hX0 : X n t) : M n (Q (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  exact hM2
#print axioms pair_FQM_X

theorem pair_FQE_nil (n t : B) : E (Q (F t)) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  exact hE2
#print axioms pair_FQE_nil

theorem pair_FQW_nil (n t : B) : W (Q (F t)) := by
  have hW2 : W (Q (F t)) := law_QW_nil n (F t)
  exact hW2
#print axioms pair_FQW_nil

theorem pair_FQC_nil (n t : B) : C (Q (F t)) := by
  have hW2 : W (Q (F t)) := law_QW_nil n (F t)
  have hC2 : C (Q (F t)) := law_IC_W n (Q (F t)) hW2
  exact hC2
#print axioms pair_FQC_nil

theorem pair_FFG_G (n t : B) (hG0 : G n t) : G n (F (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  exact hG2
#print axioms pair_FFG_G

theorem pair_FFG_H (n t : B) (hH0 : H n t) : G n (F (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  exact hG2
#print axioms pair_FFG_H

theorem pair_FFG_M (n t : B) (hM0 : M n t) : G n (F (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  exact hG2
#print axioms pair_FFG_M

theorem pair_FFG_X (n t : B) (hX0 : X n t) : G n (F (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  exact hG2
#print axioms pair_FFG_X

theorem pair_FFH_H (n t : B) (hH0 : H n t) : H n (F (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_H

theorem pair_FFH_X (n t : B) (hX0 : X n t) : H n (F (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_X

theorem pair_FFH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_GO

theorem pair_FFH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_GW

theorem pair_FFH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F (F t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_MW

theorem pair_FFH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_GC

theorem pair_FFH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F (F t)) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  exact hH2
#print axioms pair_FFH_MC

theorem pair_FFM_G (n t : B) (hG0 : G n t) : M n (F (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  exact hM2
#print axioms pair_FFM_G

theorem pair_FFM_H (n t : B) (hH0 : H n t) : M n (F (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  exact hM2
#print axioms pair_FFM_H

theorem pair_FFM_M (n t : B) (hM0 : M n t) : M n (F (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  exact hM2
#print axioms pair_FFM_M

theorem pair_FFM_X (n t : B) (hX0 : X n t) : M n (F (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  exact hM2
#print axioms pair_FFM_X

theorem pair_FFR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (F (F t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  exact hR2
#print axioms pair_FFR_MR

theorem pair_FFR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (F (F t)) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  exact hR2
#print axioms pair_FFR_RE

theorem pair_FFE_nil (n t : B) : E (F (F t)) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  exact hE2
#print axioms pair_FFE_nil

theorem pair_FFC_H (n t : B) (hH0 : H n t) : C (F (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hE1 : E (F t) := law_FE_nil n t
  have hC1 : C (F t) := law_IC_HE n (F t) hH1 hE1
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  exact hC2
#print axioms pair_FFC_H

theorem pair_FFC_X (n t : B) (hX0 : X n t) : C (F (F t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  exact hC2
#print axioms pair_FFC_X

theorem pair_FFC_O (n t : B) (hO0 : O t) : C (F (F t)) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  exact hC2
#print axioms pair_FFC_O

theorem pair_FFC_W (n t : B) (hW0 : W t) : C (F (F t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  exact hC2
#print axioms pair_FFC_W

theorem pair_FFC_C (n t : B) (hC0 : C t) : C (F (F t)) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  exact hC2
#print axioms pair_FFC_C

theorem pair_FLG_G (n t : B) (hG0 : G n t) : G n (L (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  exact hG2
#print axioms pair_FLG_G

theorem pair_FLG_H (n t : B) (hH0 : H n t) : G n (L (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  exact hG2
#print axioms pair_FLG_H

theorem pair_FLG_M (n t : B) (hM0 : M n t) : G n (L (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  exact hG2
#print axioms pair_FLG_M

theorem pair_FLG_X (n t : B) (hX0 : X n t) : G n (L (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  exact hG2
#print axioms pair_FLG_X

theorem pair_FLH_H (n t : B) (hH0 : H n t) : H n (L (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_H

theorem pair_FLH_X (n t : B) (hX0 : X n t) : H n (L (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_X

theorem pair_FLH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_GO

theorem pair_FLH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_GW

theorem pair_FLH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L (F t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_MW

theorem pair_FLH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_GC

theorem pair_FLH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L (F t)) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  exact hH2
#print axioms pair_FLH_MC

theorem pair_FLM_G (n t : B) (hG0 : G n t) : M n (L (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  exact hM2
#print axioms pair_FLM_G

theorem pair_FLM_H (n t : B) (hH0 : H n t) : M n (L (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  exact hM2
#print axioms pair_FLM_H

theorem pair_FLM_M (n t : B) (hM0 : M n t) : M n (L (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  exact hM2
#print axioms pair_FLM_M

theorem pair_FLM_X (n t : B) (hX0 : X n t) : M n (L (F t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  exact hM2
#print axioms pair_FLM_X

theorem pair_FLR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (L (F t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  exact hR2
#print axioms pair_FLR_MR

theorem pair_FLR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (L (F t)) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  exact hR2
#print axioms pair_FLR_RE

theorem pair_FLE_nil (n t : B) : E (L (F t)) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  exact hE2
#print axioms pair_FLE_nil

theorem pair_FLC_H (n t : B) (hH0 : H n t) : C (L (F t)) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hE1 : E (F t) := law_FE_nil n t
  have hC1 : C (F t) := law_IC_HE n (F t) hH1 hE1
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  exact hC2
#print axioms pair_FLC_H

theorem pair_FLC_X (n t : B) (hX0 : X n t) : C (L (F t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  exact hC2
#print axioms pair_FLC_X

theorem pair_FLC_O (n t : B) (hO0 : O t) : C (L (F t)) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  exact hC2
#print axioms pair_FLC_O

theorem pair_FLC_W (n t : B) (hW0 : W t) : C (L (F t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  exact hC2
#print axioms pair_FLC_W

theorem pair_FLC_C (n t : B) (hC0 : C t) : C (L (F t)) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  exact hC2
#print axioms pair_FLC_C

theorem pair_FPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  exact hG2
#print axioms pair_FPG_MR

theorem pair_FPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  exact hG2
#print axioms pair_FPG_GRE

theorem pair_FPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  exact hM2
#print axioms pair_FPM_MR

theorem pair_FPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F t)) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  exact hM2
#print axioms pair_FPM_GRE

theorem pair_FPR_nil (n t : B) : R (P (F t)) := by
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  exact hR2
#print axioms pair_FPR_nil

theorem pair_FPE_nil (n t : B) : E (P (F t)) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  exact hE2
#print axioms pair_FPE_nil

theorem pair_LSG_G (n t : B) (hG0 : G n t) : G n (S (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  exact hG2
#print axioms pair_LSG_G

theorem pair_LSG_H (n t : B) (hH0 : H n t) : G n (S (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  exact hG2
#print axioms pair_LSG_H

theorem pair_LSG_M (n t : B) (hM0 : M n t) : G n (S (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  exact hG2
#print axioms pair_LSG_M

theorem pair_LSG_X (n t : B) (hX0 : X n t) : G n (S (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  exact hG2
#print axioms pair_LSG_X

theorem pair_LSH_G (n t : B) (hG0 : G n t) : H n (S (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  exact hH2
#print axioms pair_LSH_G

theorem pair_LSH_H (n t : B) (hH0 : H n t) : H n (S (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  exact hH2
#print axioms pair_LSH_H

theorem pair_LSH_M (n t : B) (hM0 : M n t) : H n (S (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  exact hH2
#print axioms pair_LSH_M

theorem pair_LSH_X (n t : B) (hX0 : X n t) : H n (S (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  exact hH2
#print axioms pair_LSH_X

theorem pair_LSX_G (n t : B) (hG0 : G n t) : X n (S (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  exact hX2
#print axioms pair_LSX_G

theorem pair_LSX_H (n t : B) (hH0 : H n t) : X n (S (L t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  exact hX2
#print axioms pair_LSX_H

theorem pair_LSX_M (n t : B) (hM0 : M n t) : X n (S (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  exact hX2
#print axioms pair_LSX_M

theorem pair_LSX_X (n t : B) (hX0 : X n t) : X n (S (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  exact hX2
#print axioms pair_LSX_X

theorem pair_LSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (L t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (S (L t)) := law_SR_RE n (L t) hR1 hE1
  exact hR2
#print axioms pair_LSR_MR

theorem pair_LSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (L t)) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (S (L t)) := law_SR_RE n (L t) hR1 hE1
  exact hR2
#print axioms pair_LSR_RE

theorem pair_LSO_nil (n t : B) : O (S (L t)) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  exact hO2
#print axioms pair_LSO_nil

theorem pair_LDG_G (n t : B) (hG0 : G n t) : G n (D (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  exact hG2
#print axioms pair_LDG_G

theorem pair_LDG_H (n t : B) (hH0 : H n t) : G n (D (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  exact hG2
#print axioms pair_LDG_H

theorem pair_LDG_M (n t : B) (hM0 : M n t) : G n (D (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  exact hG2
#print axioms pair_LDG_M

theorem pair_LDG_X (n t : B) (hX0 : X n t) : G n (D (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  exact hG2
#print axioms pair_LDG_X

theorem pair_LDH_G (n t : B) (hG0 : G n t) : H n (D (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  exact hH2
#print axioms pair_LDH_G

theorem pair_LDH_H (n t : B) (hH0 : H n t) : H n (D (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  exact hH2
#print axioms pair_LDH_H

theorem pair_LDH_M (n t : B) (hM0 : M n t) : H n (D (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  exact hH2
#print axioms pair_LDH_M

theorem pair_LDH_X (n t : B) (hX0 : X n t) : H n (D (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  exact hH2
#print axioms pair_LDH_X

theorem pair_LDM_G (n t : B) (hG0 : G n t) : M n (D (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  exact hM2
#print axioms pair_LDM_G

theorem pair_LDM_H (n t : B) (hH0 : H n t) : M n (D (L t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  exact hM2
#print axioms pair_LDM_H

theorem pair_LDM_M (n t : B) (hM0 : M n t) : M n (D (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  exact hM2
#print axioms pair_LDM_M

theorem pair_LDM_X (n t : B) (hX0 : X n t) : M n (D (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  exact hM2
#print axioms pair_LDM_X

theorem pair_LDE_nil (n t : B) : E (D (L t)) := by
  have hE2 : E (D (L t)) := law_DE_nil n (L t)
  exact hE2
#print axioms pair_LDE_nil

theorem pair_LDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (L t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hW2 : W (D (L t)) := law_DW_RE n (L t) hR1 hE1
  exact hW2
#print axioms pair_LDW_MR

theorem pair_LDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (L t)) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hW2 : W (D (L t)) := law_DW_RE n (L t) hR1 hE1
  exact hW2
#print axioms pair_LDW_RE

theorem pair_LDC_nil (n t : B) : C (D (L t)) := by
  have hC2 : C (D (L t)) := law_DC_nil n (L t)
  exact hC2
#print axioms pair_LDC_nil

theorem pair_LQG_G (n t : B) (hG0 : G n t) : G n (Q (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  exact hG2
#print axioms pair_LQG_G

theorem pair_LQG_H (n t : B) (hH0 : H n t) : G n (Q (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  exact hG2
#print axioms pair_LQG_H

theorem pair_LQG_M (n t : B) (hM0 : M n t) : G n (Q (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  exact hG2
#print axioms pair_LQG_M

theorem pair_LQG_X (n t : B) (hX0 : X n t) : G n (Q (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  exact hG2
#print axioms pair_LQG_X

theorem pair_LQH_G (n t : B) (hG0 : G n t) : H n (Q (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  exact hH2
#print axioms pair_LQH_G

theorem pair_LQH_H (n t : B) (hH0 : H n t) : H n (Q (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  exact hH2
#print axioms pair_LQH_H

theorem pair_LQH_M (n t : B) (hM0 : M n t) : H n (Q (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  exact hH2
#print axioms pair_LQH_M

theorem pair_LQH_X (n t : B) (hX0 : X n t) : H n (Q (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  exact hH2
#print axioms pair_LQH_X

theorem pair_LQM_G (n t : B) (hG0 : G n t) : M n (Q (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  exact hM2
#print axioms pair_LQM_G

theorem pair_LQM_H (n t : B) (hH0 : H n t) : M n (Q (L t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  exact hM2
#print axioms pair_LQM_H

theorem pair_LQM_M (n t : B) (hM0 : M n t) : M n (Q (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  exact hM2
#print axioms pair_LQM_M

theorem pair_LQM_X (n t : B) (hX0 : X n t) : M n (Q (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  exact hM2
#print axioms pair_LQM_X

theorem pair_LQE_nil (n t : B) : E (Q (L t)) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  exact hE2
#print axioms pair_LQE_nil

theorem pair_LQW_nil (n t : B) : W (Q (L t)) := by
  have hW2 : W (Q (L t)) := law_QW_nil n (L t)
  exact hW2
#print axioms pair_LQW_nil

theorem pair_LQC_nil (n t : B) : C (Q (L t)) := by
  have hW2 : W (Q (L t)) := law_QW_nil n (L t)
  have hC2 : C (Q (L t)) := law_IC_W n (Q (L t)) hW2
  exact hC2
#print axioms pair_LQC_nil

theorem pair_LFG_G (n t : B) (hG0 : G n t) : G n (F (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  exact hG2
#print axioms pair_LFG_G

theorem pair_LFG_H (n t : B) (hH0 : H n t) : G n (F (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  exact hG2
#print axioms pair_LFG_H

theorem pair_LFG_M (n t : B) (hM0 : M n t) : G n (F (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  exact hG2
#print axioms pair_LFG_M

theorem pair_LFG_X (n t : B) (hX0 : X n t) : G n (F (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  exact hG2
#print axioms pair_LFG_X

theorem pair_LFH_H (n t : B) (hH0 : H n t) : H n (F (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_H

theorem pair_LFH_X (n t : B) (hX0 : X n t) : H n (F (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_X

theorem pair_LFH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_GO

theorem pair_LFH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_GW

theorem pair_LFH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F (L t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_MW

theorem pair_LFH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_GC

theorem pair_LFH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F (L t)) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  exact hH2
#print axioms pair_LFH_MC

theorem pair_LFM_G (n t : B) (hG0 : G n t) : M n (F (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  exact hM2
#print axioms pair_LFM_G

theorem pair_LFM_H (n t : B) (hH0 : H n t) : M n (F (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  exact hM2
#print axioms pair_LFM_H

theorem pair_LFM_M (n t : B) (hM0 : M n t) : M n (F (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  exact hM2
#print axioms pair_LFM_M

theorem pair_LFM_X (n t : B) (hX0 : X n t) : M n (F (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  exact hM2
#print axioms pair_LFM_X

theorem pair_LFR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (F (L t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  exact hR2
#print axioms pair_LFR_MR

theorem pair_LFR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (F (L t)) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  exact hR2
#print axioms pair_LFR_RE

theorem pair_LFE_nil (n t : B) : E (F (L t)) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  exact hE2
#print axioms pair_LFE_nil

theorem pair_LFC_H (n t : B) (hH0 : H n t) : C (F (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hE1 : E (L t) := law_LE_nil n t
  have hC1 : C (L t) := law_IC_HE n (L t) hH1 hE1
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  exact hC2
#print axioms pair_LFC_H

theorem pair_LFC_X (n t : B) (hX0 : X n t) : C (F (L t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  exact hC2
#print axioms pair_LFC_X

theorem pair_LFC_O (n t : B) (hO0 : O t) : C (F (L t)) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  exact hC2
#print axioms pair_LFC_O

theorem pair_LFC_W (n t : B) (hW0 : W t) : C (F (L t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  exact hC2
#print axioms pair_LFC_W

theorem pair_LFC_C (n t : B) (hC0 : C t) : C (F (L t)) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  exact hC2
#print axioms pair_LFC_C

theorem pair_LLG_G (n t : B) (hG0 : G n t) : G n (L (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  exact hG2
#print axioms pair_LLG_G

theorem pair_LLG_H (n t : B) (hH0 : H n t) : G n (L (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  exact hG2
#print axioms pair_LLG_H

theorem pair_LLG_M (n t : B) (hM0 : M n t) : G n (L (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  exact hG2
#print axioms pair_LLG_M

theorem pair_LLG_X (n t : B) (hX0 : X n t) : G n (L (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  exact hG2
#print axioms pair_LLG_X

theorem pair_LLH_H (n t : B) (hH0 : H n t) : H n (L (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_H

theorem pair_LLH_X (n t : B) (hX0 : X n t) : H n (L (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_X

theorem pair_LLH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_GO

theorem pair_LLH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_GW

theorem pair_LLH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L (L t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_MW

theorem pair_LLH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_GC

theorem pair_LLH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L (L t)) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  exact hH2
#print axioms pair_LLH_MC

theorem pair_LLM_G (n t : B) (hG0 : G n t) : M n (L (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  exact hM2
#print axioms pair_LLM_G

theorem pair_LLM_H (n t : B) (hH0 : H n t) : M n (L (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  exact hM2
#print axioms pair_LLM_H

theorem pair_LLM_M (n t : B) (hM0 : M n t) : M n (L (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  exact hM2
#print axioms pair_LLM_M

theorem pair_LLM_X (n t : B) (hX0 : X n t) : M n (L (L t)) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  exact hM2
#print axioms pair_LLM_X

theorem pair_LLR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (L (L t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  exact hR2
#print axioms pair_LLR_MR

theorem pair_LLR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (L (L t)) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  exact hR2
#print axioms pair_LLR_RE

theorem pair_LLE_nil (n t : B) : E (L (L t)) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  exact hE2
#print axioms pair_LLE_nil

theorem pair_LLC_H (n t : B) (hH0 : H n t) : C (L (L t)) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hE1 : E (L t) := law_LE_nil n t
  have hC1 : C (L t) := law_IC_HE n (L t) hH1 hE1
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  exact hC2
#print axioms pair_LLC_H

theorem pair_LLC_X (n t : B) (hX0 : X n t) : C (L (L t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  exact hC2
#print axioms pair_LLC_X

theorem pair_LLC_O (n t : B) (hO0 : O t) : C (L (L t)) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  exact hC2
#print axioms pair_LLC_O

theorem pair_LLC_W (n t : B) (hW0 : W t) : C (L (L t)) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  exact hC2
#print axioms pair_LLC_W

theorem pair_LLC_C (n t : B) (hC0 : C t) : C (L (L t)) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  exact hC2
#print axioms pair_LLC_C

theorem pair_LPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  exact hG2
#print axioms pair_LPG_MR

theorem pair_LPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  exact hG2
#print axioms pair_LPG_GRE

theorem pair_LPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  exact hM2
#print axioms pair_LPM_MR

theorem pair_LPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L t)) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  exact hM2
#print axioms pair_LPM_GRE

theorem pair_LPR_nil (n t : B) : R (P (L t)) := by
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  exact hR2
#print axioms pair_LPR_nil

theorem pair_LPE_nil (n t : B) : E (P (L t)) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  exact hE2
#print axioms pair_LPE_nil

theorem pair_PSG_X (n t : B) (hX0 : X n t) : G n (S (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  exact hG2
#print axioms pair_PSG_X

theorem pair_PSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  exact hG2
#print axioms pair_PSG_GR

theorem pair_PSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  exact hG2
#print axioms pair_PSG_HR

theorem pair_PSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  exact hG2
#print axioms pair_PSG_MR

theorem pair_PSH_X (n t : B) (hX0 : X n t) : H n (S (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  exact hH2
#print axioms pair_PSH_X

theorem pair_PSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  exact hH2
#print axioms pair_PSH_GR

theorem pair_PSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  exact hH2
#print axioms pair_PSH_HR

theorem pair_PSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  exact hH2
#print axioms pair_PSH_MR

theorem pair_PSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  exact hX2
#print axioms pair_PSX_MR

theorem pair_PSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  exact hX2
#print axioms pair_PSX_GRE

theorem pair_PSR_M (n t : B) (hM0 : M n t) : R (S (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (S (P t)) := law_SR_RE n (P t) hR1 hE1
  exact hR2
#print axioms pair_PSR_M

theorem pair_PSR_E (n t : B) (hE0 : E t) : R (S (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (S (P t)) := law_SR_RE n (P t) hR1 hE1
  exact hR2
#print axioms pair_PSR_E

theorem pair_PSE_X (n t : B) (hX0 : X n t) : E (S (P t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  exact hE2
#print axioms pair_PSE_X

theorem pair_PSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  exact hE2
#print axioms pair_PSE_HR

theorem pair_PSE_O (n t : B) (hO0 : O t) : E (S (P t)) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  exact hE2
#print axioms pair_PSE_O

theorem pair_PSO_M (n t : B) (hM0 : M n t) : O (S (P t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  exact hO2
#print axioms pair_PSO_M

theorem pair_PSO_E (n t : B) (hE0 : E t) : O (S (P t)) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  exact hO2
#print axioms pair_PSO_E

theorem pair_PSC_X (n t : B) (hX0 : X n t) : C (S (P t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (S (P t)) := law_SC_O n (P t) hO1
  exact hC2
#print axioms pair_PSC_X

theorem pair_PSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (S (P t)) := law_SC_O n (P t) hO1
  exact hC2
#print axioms pair_PSC_HR

theorem pair_PSC_O (n t : B) (hO0 : O t) : C (S (P t)) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (S (P t)) := law_SC_O n (P t) hO1
  exact hC2
#print axioms pair_PSC_O

theorem pair_PDG_X (n t : B) (hX0 : X n t) : G n (D (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  exact hG2
#print axioms pair_PDG_X

theorem pair_PDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  exact hG2
#print axioms pair_PDG_GR

theorem pair_PDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  exact hG2
#print axioms pair_PDG_HR

theorem pair_PDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  exact hG2
#print axioms pair_PDG_MR

theorem pair_PDH_X (n t : B) (hX0 : X n t) : H n (D (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  exact hH2
#print axioms pair_PDH_X

theorem pair_PDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  exact hH2
#print axioms pair_PDH_GR

theorem pair_PDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  exact hH2
#print axioms pair_PDH_HR

theorem pair_PDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  exact hH2
#print axioms pair_PDH_MR

theorem pair_PDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  exact hM2
#print axioms pair_PDM_MR

theorem pair_PDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  exact hM2
#print axioms pair_PDM_GRE

theorem pair_PDE_nil (n t : B) : E (D (P t)) := by
  have hE2 : E (D (P t)) := law_DE_nil n (P t)
  exact hE2
#print axioms pair_PDE_nil

theorem pair_PDW_M (n t : B) (hM0 : M n t) : W (D (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hW2 : W (D (P t)) := law_DW_RE n (P t) hR1 hE1
  exact hW2
#print axioms pair_PDW_M

theorem pair_PDW_E (n t : B) (hE0 : E t) : W (D (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hW2 : W (D (P t)) := law_DW_RE n (P t) hR1 hE1
  exact hW2
#print axioms pair_PDW_E

theorem pair_PDC_nil (n t : B) : C (D (P t)) := by
  have hC2 : C (D (P t)) := law_DC_nil n (P t)
  exact hC2
#print axioms pair_PDC_nil

theorem pair_PQG_X (n t : B) (hX0 : X n t) : G n (Q (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  exact hG2
#print axioms pair_PQG_X

theorem pair_PQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  exact hG2
#print axioms pair_PQG_GR

theorem pair_PQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  exact hG2
#print axioms pair_PQG_HR

theorem pair_PQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  exact hG2
#print axioms pair_PQG_MR

theorem pair_PQH_X (n t : B) (hX0 : X n t) : H n (Q (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  exact hH2
#print axioms pair_PQH_X

theorem pair_PQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  exact hH2
#print axioms pair_PQH_GR

theorem pair_PQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  exact hH2
#print axioms pair_PQH_HR

theorem pair_PQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  exact hH2
#print axioms pair_PQH_MR

theorem pair_PQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  exact hM2
#print axioms pair_PQM_MR

theorem pair_PQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  exact hM2
#print axioms pair_PQM_GRE

theorem pair_PQX_X (n t : B) (hX0 : X n t) : X n (Q (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  exact hX2
#print axioms pair_PQX_X

theorem pair_PQX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  exact hX2
#print axioms pair_PQX_HR

theorem pair_PQE_M (n t : B) (hM0 : M n t) : E (Q (P t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  exact hE2
#print axioms pair_PQE_M

theorem pair_PQE_E (n t : B) (hE0 : E t) : E (Q (P t)) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  exact hE2
#print axioms pair_PQE_E

theorem pair_PQO_X (n t : B) (hX0 : X n t) : O (Q (P t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  exact hO2
#print axioms pair_PQO_X

theorem pair_PQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  exact hO2
#print axioms pair_PQO_HR

theorem pair_PQO_O (n t : B) (hO0 : O t) : O (Q (P t)) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  exact hO2
#print axioms pair_PQO_O

theorem pair_PQW_nil (n t : B) : W (Q (P t)) := by
  have hW2 : W (Q (P t)) := law_QW_nil n (P t)
  exact hW2
#print axioms pair_PQW_nil

theorem pair_PQC_nil (n t : B) : C (Q (P t)) := by
  have hW2 : W (Q (P t)) := law_QW_nil n (P t)
  have hC2 : C (Q (P t)) := law_IC_W n (Q (P t)) hW2
  exact hC2
#print axioms pair_PQC_nil

theorem pair_PFG_X (n t : B) (hX0 : X n t) : G n (F (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  exact hG2
#print axioms pair_PFG_X

theorem pair_PFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  exact hG2
#print axioms pair_PFG_GR

theorem pair_PFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  exact hG2
#print axioms pair_PFG_HR

theorem pair_PFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  exact hG2
#print axioms pair_PFG_MR

theorem pair_PFH_X (n t : B) (hX0 : X n t) : H n (F (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  exact hH2
#print axioms pair_PFH_X

theorem pair_PFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  exact hH2
#print axioms pair_PFH_HR

theorem pair_PFH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (F (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hH2 : H n (F (P t)) := law_IH_MC n (F (P t)) hM2 hC2
  exact hH2
#print axioms pair_PFH_GRO

theorem pair_PFM_X (n t : B) (hX0 : X n t) : M n (F (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  exact hM2
#print axioms pair_PFM_X

theorem pair_PFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  exact hM2
#print axioms pair_PFM_GR

theorem pair_PFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  exact hM2
#print axioms pair_PFM_HR

theorem pair_PFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  exact hM2
#print axioms pair_PFM_MR

theorem pair_PFR_M (n t : B) (hM0 : M n t) : R (F (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  exact hR2
#print axioms pair_PFR_M

theorem pair_PFR_E (n t : B) (hE0 : E t) : R (F (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  exact hR2
#print axioms pair_PFR_E

theorem pair_PFE_nil (n t : B) : E (F (P t)) := by
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  exact hE2
#print axioms pair_PFE_nil

theorem pair_PFC_X (n t : B) (hX0 : X n t) : C (F (P t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  exact hC2
#print axioms pair_PFC_X

theorem pair_PFC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (F (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  exact hC2
#print axioms pair_PFC_HR

theorem pair_PFC_O (n t : B) (hO0 : O t) : C (F (P t)) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  exact hC2
#print axioms pair_PFC_O

theorem pair_PLG_X (n t : B) (hX0 : X n t) : G n (L (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  exact hG2
#print axioms pair_PLG_X

theorem pair_PLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  exact hG2
#print axioms pair_PLG_GR

theorem pair_PLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  exact hG2
#print axioms pair_PLG_HR

theorem pair_PLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  exact hG2
#print axioms pair_PLG_MR

theorem pair_PLH_X (n t : B) (hX0 : X n t) : H n (L (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  exact hH2
#print axioms pair_PLH_X

theorem pair_PLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  exact hH2
#print axioms pair_PLH_HR

theorem pair_PLH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (L (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hH2 : H n (L (P t)) := law_IH_MC n (L (P t)) hM2 hC2
  exact hH2
#print axioms pair_PLH_GRO

theorem pair_PLM_X (n t : B) (hX0 : X n t) : M n (L (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  exact hM2
#print axioms pair_PLM_X

theorem pair_PLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  exact hM2
#print axioms pair_PLM_GR

theorem pair_PLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  exact hM2
#print axioms pair_PLM_HR

theorem pair_PLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  exact hM2
#print axioms pair_PLM_MR

theorem pair_PLR_M (n t : B) (hM0 : M n t) : R (L (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  exact hR2
#print axioms pair_PLR_M

theorem pair_PLR_E (n t : B) (hE0 : E t) : R (L (P t)) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  exact hR2
#print axioms pair_PLR_E

theorem pair_PLE_nil (n t : B) : E (L (P t)) := by
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  exact hE2
#print axioms pair_PLE_nil

theorem pair_PLC_X (n t : B) (hX0 : X n t) : C (L (P t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  exact hC2
#print axioms pair_PLC_X

theorem pair_PLC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (L (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  exact hC2
#print axioms pair_PLC_HR

theorem pair_PLC_O (n t : B) (hO0 : O t) : C (L (P t)) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  exact hC2
#print axioms pair_PLC_O

theorem pair_PPG_X (n t : B) (hX0 : X n t) : G n (P (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  exact hG2
#print axioms pair_PPG_X

theorem pair_PPG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (P (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  exact hG2
#print axioms pair_PPG_GR

theorem pair_PPG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P (P t)) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  exact hG2
#print axioms pair_PPG_HR

theorem pair_PPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  exact hG2
#print axioms pair_PPG_MR

theorem pair_PPH_X (n t : B) (hX0 : X n t) : H n (P (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  exact hH2
#print axioms pair_PPH_X

theorem pair_PPH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  exact hH2
#print axioms pair_PPH_HR

theorem pair_PPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (P t)) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  exact hM2
#print axioms pair_PPM_MR

theorem pair_PPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (P t)) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  exact hM2
#print axioms pair_PPM_GRE

theorem pair_PPX_X (n t : B) (hX0 : X n t) : X n (P (P t)) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  exact hX2
#print axioms pair_PPX_X

theorem pair_PPX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  exact hX2
#print axioms pair_PPX_HR

theorem pair_PPR_nil (n t : B) : R (P (P t)) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  exact hR2
#print axioms pair_PPR_nil

theorem pair_PPE_M (n t : B) (hM0 : M n t) : E (P (P t)) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  exact hE2
#print axioms pair_PPE_M

theorem pair_PPE_E (n t : B) (hE0 : E t) : E (P (P t)) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  exact hE2
#print axioms pair_PPE_E

theorem pair_PPO_X (n t : B) (hX0 : X n t) : O (P (P t)) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  exact hO2
#print axioms pair_PPO_X

theorem pair_PPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (P t)) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  exact hO2
#print axioms pair_PPO_HR

theorem pair_PPO_O (n t : B) (hO0 : O t) : O (P (P t)) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  exact hO2
#print axioms pair_PPO_O
end ProofNodes
