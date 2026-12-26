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
set_option maxRecDepth 4096

theorem add_SSW_RE (_n t : B) (hR0 : R t) (hE0 : E t) : W (S (S t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨2, by decide⟩
#print axioms add_SSW_RE

theorem add_DSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (D t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeSmall _ (by decide) (by decide)
#print axioms add_DSR_RE

theorem add_QSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (Q t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeSmall _ (by decide) (by decide)
#print axioms add_QSR_RE

theorem add_SSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (S t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have hn : n.val = 2 := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    have := onlyTwo hR0 hE0
    omega
  intro d hd le
  have h : d = 2 := by omega
  rw [h, et]
  decide
#print axioms add_SSM_GRE

theorem add_SDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have hn : n.val = 2 := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    have := onlyTwo hR0 hE0
    omega
  intro d hd le
  have h : d = 2 := by omega
  rw [h, et]
  decide
#print axioms add_SDM_GRE

theorem add_DPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have hn : n.val = 2 := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    have := onlyTwo hR0 hE0
    omega
  unfold G
  rw [hn, et]
  decide
#print axioms add_DPG_GRE

theorem add_DPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have hn : n.val = 2 := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    have := onlyTwo hR0 hE0
    omega
  intro d hd le
  have h : d = 2 := by omega
  rw [h, et]
  decide
#print axioms add_DPM_GRE

theorem add_QPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (Q t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have hn : n.val = 2 := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    have := onlyTwo hR0 hE0
    omega
  unfold G
  rw [hn, et]
  decide
#print axioms add_QPG_GRE

theorem add_QPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (Q t)) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have hn : n.val = 2 := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    have := onlyTwo hR0 hE0
    omega
  intro d hd le
  have h : d = 2 := by omega
  rw [h, et]
  decide
#print axioms add_QPM_GRE

theorem add_SFC_nil (_n t : B) : C (F (S t)) := by
  have h := factAll (S t)
  have ge : (S t).val ≤ (F (S t)).val := allLarge h
  exact evenBig (r18 h) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le t.property) ge)
#print axioms add_SFC_nil

theorem add_SLC_nil (_n t : B) : C (L (S t)) := by
  have h := lcmAll (S t)
  have ge : (S t).val ≤ (L (S t)).val := allLarge h
  exact evenBig (r18 h) (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le t.property) ge)
#print axioms add_SLC_nil

theorem add_DDW_W (_n t : B) (hW0 : W t) : W (D (D t)) := by
  obtain ⟨a, ha⟩ := hW0
  refine ⟨2*a, ?_⟩
  change 2 * (2 * t.val) = (2*a)*(2*a)
  rw [ha]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
#print axioms add_DDW_W

theorem add_QPG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (P (Q t)) := by
  rw [leastSquare, primeFix hR0]
  exact hG0
#print axioms add_QPG_GR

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

end ProofNodes
namespace ProofNodes
-- This checks only explicit small constants needed for counterexamples.
-- An integer with a proper factor has one at most its square root.
def noSmall (a : Nat) : Nat → Bool
  | 0 => true
  | r+1 => (a % (r+2) != 0) && noSmall a r

theorem rangeFree {a : Nat} (r : Nat) (ok : noSmall a r = true) :
    ∀ d : Nat, 2 ≤ d → d ≤ r+1 → ¬ d ∣ a := by
  induction r with
  | zero => intro d hd le; omega
  | succ r ih =>
    rw [noSmall, Bool.and_eq_true] at ok
    intro d hd le dv
    by_cases h : d = r+2
    · subst d
      have := Nat.mod_eq_zero_of_dvd dv
      simp [this] at ok
    · exact ih ok.2 d hd (by omega) dv

theorem primeCert (a r : Nat) (ha : 2 ≤ a) (lt : a < (r+2)*(r+2))
    (ok : noSmall a r = true) : Prime a := by
  refine ⟨ha, ?_⟩
  intro d hd
  by_cases e : d = 1
  · exact Or.inl e
  right
  obtain ⟨k, hk⟩ := hd
  by_cases one : k = 1
  · rw [one, Nat.mul_one] at hk; exact hk.symm
  have dp : 0 < d := Nat.pos_of_dvd_of_pos (show d ∣ a from ⟨k,hk⟩) (by omega)
  have div : k ∣ a := ⟨d, hk.trans (Nat.mul_comm _ _)⟩
  have kp : 0 < k := Nat.pos_of_dvd_of_pos div (by omega)
  have dmin : r + 2 ≤ d := Nat.le_of_not_gt fun l =>
    rangeFree r ok d (by omega) (by omega) ⟨k,hk⟩
  have kmin : r + 2 ≤ k := Nat.le_of_not_gt fun l =>
    rangeFree r ok k (by omega) (by omega) div
  exact False.elim ((Nat.not_le_of_lt lt) (hk.symm ▸ Nat.mul_le_mul dmin kmin))

theorem copOfPrime {p u : Nat} (hp : Prime p) (h : ¬ p ∣ u) : Nat.Coprime p u := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p u) with one | same
  · exact one
  · exact False.elim (h (same ▸ Nat.gcd_dvd_right p u))

theorem beforePrime {p : Nat} (hp : Prime p) (n : Nat) (lt : n < p) :
    Nat.Coprime p (fact n) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    rw [fact]
    exact (ih (by omega)).mul_right (copOfPrime hp (Nat.not_dvd_of_pos_of_lt (by omega) lt))

theorem once {p : Nat} (hp : Prime p) (n : Nat) (lt : n < p + p) :
    ¬ p*p ∣ fact n := by
  have lo := hp.1
  induction n with
  | zero =>
    intro h
    have := Nat.dvd_one.mp (Nat.dvd_trans (Nat.dvd_mul_right p p) (show p*p ∣ 1 from h))
    omega
  | succ n ih =>
    rw [fact]
    intro h
    by_cases e : n+1 = p
    · rw [e] at h
      have := (beforePrime hp n (by omega)).eq_one_of_dvd (Nat.dvd_of_mul_dvd_mul_right (by omega) h)
      omega
    have nd : ¬ p ∣ n+1 := by
      intro d
      have := Nat.le_of_dvd (show 0 < n+1 by omega) d
      have le : p ≤ n+1-p := Nat.le_of_dvd (by omega) (Nat.dvd_sub d (Nat.dvd_refl p))
      omega
    have co := copOfPrime hp nd
    exact ih (by omega) ((co.mul_left co).dvd_of_dvd_mul_right h)

theorem squareBlock {a p : Nat} (hp : Prime p) (lt : a < p+p) (y : B)
    (left : p ∣ y.val) (right : y.val ∣ fact a) : ¬ W y := by
  rintro ⟨b,h⟩
  rw [h] at left right
  have pb : p ∣ b := by
    by_cases z : p ∣ b
    · exact z
    · exact (copOfPrime hp z).dvd_of_dvd_mul_right left
  exact once hp a lt (Nat.dvd_trans (Nat.mul_dvd_mul pb pb) right)

theorem blockedF (t : B) {p : Nat} (hp : Prime p) (le : p ≤ t.val) (hi : t.val < p+p) :
    ¬ W (F t) := by
  have := hp.1
  exact squareBlock hp hi (F t) (divFact (by omega) le) (Nat.dvd_refl _)
theorem blockedL (t : B) {p : Nat} (hp : Prime p) (le : p ≤ t.val) (hi : t.val < p+p) :
    ¬ W (L t) := by
  have := hp.1
  exact squareBlock hp hi (L t) (divCommon (by omega) le)
    (commonLeast (fun _ h l => divFact h l))

theorem beyondG (y : B) : ¬ G (S y) y := Nat.not_succ_le_self _
theorem beyondH (y : B) : ¬ H (S y) y := fun h => beyondG y (r09 h)
theorem beyondM (y : B) : ¬ M (S y) y := fun h => beyondG y (allLarge h)
theorem beyondX (y : B) : ¬ X (S y) y := fun h => beyondH y (noneLarge h)
end ProofNodes
