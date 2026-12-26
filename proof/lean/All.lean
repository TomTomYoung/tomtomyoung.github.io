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
theorem r14 (h : M n t) : X n (S t) := by
  intro d hd le divides
  have one : d ∣ 1 := (Nat.dvd_add_right (h d hd le)).mp divides
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) (by omega) one
theorem r15 (h : X n t) : H n (P t) := by
  apply Nat.lt_of_not_ge
  intro le
  exact h (P t).val (P t).property le (leastSpec t.property).2.1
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

namespace ProofNodes

theorem cert_HCE_D (n : B) : H n (D n) ∧ C (D n) ∧ E (D n) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hED : E (D n) := r17 n
  have hCD : C (D n) := r27 hED hHD
  exact ⟨hHD, hCD, hED⟩
#print axioms cert_HCE_D

theorem cert_HCE_DD (n : B) : H n (D (D n)) ∧ C (D (D n)) ∧ E (D (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hEDD : E (D (D n)) := r17 (D n)
  have hCDD : C (D (D n)) := r27 hEDD hHDD
  exact ⟨hHDD, hCDD, hEDD⟩
#print axioms cert_HCE_DD

theorem cert_HCE_DDD (n : B) : H n (D (D (D n))) ∧ C (D (D (D n))) ∧ E (D (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDD : H n (D (D (D n))) := r03 hGDD
  have hEDDD : E (D (D (D n))) := r17 (D (D n))
  have hCDDD : C (D (D (D n))) := r27 hEDDD hHDDD
  exact ⟨hHDDD, hCDDD, hEDDD⟩
#print axioms cert_HCE_DDD

theorem cert_HCE_DDF (n : B) : H n (F (D (D n))) ∧ C (F (D (D n))) ∧ E (F (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDF : H n (F (D (D n))) := r07 hHDD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hMDDF : M n (F (D (D n))) := r10 hGDD
  have hEDDF : E (F (D (D n))) := r18 hMDDF
  have hCDDF : C (F (D (D n))) := r27 hEDDF hHDDF
  exact ⟨hHDDF, hCDDF, hEDDF⟩
#print axioms cert_HCE_DDF

theorem cert_HCE_DDL (n : B) : H n (L (D (D n))) ∧ C (L (D (D n))) ∧ E (L (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDL : H n (L (D (D n))) := r08 hHDD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hMDDL : M n (L (D (D n))) := r11 hGDD
  have hEDDL : E (L (D (D n))) := r18 hMDDL
  have hCDDL : C (L (D (D n))) := r27 hEDDL hHDDL
  exact ⟨hHDDL, hCDDL, hEDDL⟩
#print axioms cert_HCE_DDL

theorem cert_HCE_DDQ (n : B) : H n (Q (D (D n))) ∧ C (Q (D (D n))) ∧ E (Q (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDQ : H n (Q (D (D n))) := r04 hGDD
  have hWDDQ : W (Q (D (D n))) := r25 (D (D n))
  have hCDDQ : C (Q (D (D n))) := r26 hWDDQ
  have hEDD : E (D (D n)) := r17 (D n)
  have hEDDQ : E (Q (D (D n))) := r21 hEDD
  exact ⟨hHDDQ, hCDDQ, hEDDQ⟩
#print axioms cert_HCE_DDQ

theorem cert_HCE_DF (n : B) : H n (F (D n)) ∧ C (F (D n)) ∧ E (F (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hGD : G n (D n) := r09 hHD
  have hMDF : M n (F (D n)) := r10 hGD
  have hEDF : E (F (D n)) := r18 hMDF
  have hCDF : C (F (D n)) := r27 hEDF hHDF
  exact ⟨hHDF, hCDF, hEDF⟩
#print axioms cert_HCE_DF

theorem cert_HCE_DFD (n : B) : H n (D (F (D n))) ∧ C (D (F (D n))) ∧ E (D (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFD : H n (D (F (D n))) := r03 hGDF
  have hEDFD : E (D (F (D n))) := r17 (F (D n))
  have hCDFD : C (D (F (D n))) := r27 hEDFD hHDFD
  exact ⟨hHDFD, hCDFD, hEDFD⟩
#print axioms cert_HCE_DFD

theorem cert_HCE_DFF (n : B) : H n (F (F (D n))) ∧ C (F (F (D n))) ∧ E (F (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFF : H n (F (F (D n))) := r07 hHDF
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hMDFF : M n (F (F (D n))) := r10 hGDF
  have hEDFF : E (F (F (D n))) := r18 hMDFF
  have hCDFF : C (F (F (D n))) := r27 hEDFF hHDFF
  exact ⟨hHDFF, hCDFF, hEDFF⟩
#print axioms cert_HCE_DFF

theorem cert_HCE_DFL (n : B) : H n (L (F (D n))) ∧ C (L (F (D n))) ∧ E (L (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFL : H n (L (F (D n))) := r08 hHDF
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hMDFL : M n (L (F (D n))) := r11 hGDF
  have hEDFL : E (L (F (D n))) := r18 hMDFL
  have hCDFL : C (L (F (D n))) := r27 hEDFL hHDFL
  exact ⟨hHDFL, hCDFL, hEDFL⟩
#print axioms cert_HCE_DFL

theorem cert_HCE_DFQ (n : B) : H n (Q (F (D n))) ∧ C (Q (F (D n))) ∧ E (Q (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFQ : H n (Q (F (D n))) := r04 hGDF
  have hWDFQ : W (Q (F (D n))) := r25 (F (D n))
  have hCDFQ : C (Q (F (D n))) := r26 hWDFQ
  have hMDF : M n (F (D n)) := r10 hGD
  have hMDFQ : M n (Q (F (D n))) := r13 hMDF
  have hEDFQ : E (Q (F (D n))) := r18 hMDFQ
  exact ⟨hHDFQ, hCDFQ, hEDFQ⟩
#print axioms cert_HCE_DFQ

theorem cert_HCE_DL (n : B) : H n (L (D n)) ∧ C (L (D n)) ∧ E (L (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hGD : G n (D n) := r09 hHD
  have hMDL : M n (L (D n)) := r11 hGD
  have hEDL : E (L (D n)) := r18 hMDL
  have hCDL : C (L (D n)) := r27 hEDL hHDL
  exact ⟨hHDL, hCDL, hEDL⟩
#print axioms cert_HCE_DL

theorem cert_HCE_DLD (n : B) : H n (D (L (D n))) ∧ C (D (L (D n))) ∧ E (D (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLD : H n (D (L (D n))) := r03 hGDL
  have hEDLD : E (D (L (D n))) := r17 (L (D n))
  have hCDLD : C (D (L (D n))) := r27 hEDLD hHDLD
  exact ⟨hHDLD, hCDLD, hEDLD⟩
#print axioms cert_HCE_DLD

theorem cert_HCE_DLF (n : B) : H n (F (L (D n))) ∧ C (F (L (D n))) ∧ E (F (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLF : H n (F (L (D n))) := r07 hHDL
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hMDLF : M n (F (L (D n))) := r10 hGDL
  have hEDLF : E (F (L (D n))) := r18 hMDLF
  have hCDLF : C (F (L (D n))) := r27 hEDLF hHDLF
  exact ⟨hHDLF, hCDLF, hEDLF⟩
#print axioms cert_HCE_DLF

theorem cert_HCE_DLL (n : B) : H n (L (L (D n))) ∧ C (L (L (D n))) ∧ E (L (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLL : H n (L (L (D n))) := r08 hHDL
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hMDLL : M n (L (L (D n))) := r11 hGDL
  have hEDLL : E (L (L (D n))) := r18 hMDLL
  have hCDLL : C (L (L (D n))) := r27 hEDLL hHDLL
  exact ⟨hHDLL, hCDLL, hEDLL⟩
#print axioms cert_HCE_DLL

theorem cert_HCE_DLQ (n : B) : H n (Q (L (D n))) ∧ C (Q (L (D n))) ∧ E (Q (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLQ : H n (Q (L (D n))) := r04 hGDL
  have hWDLQ : W (Q (L (D n))) := r25 (L (D n))
  have hCDLQ : C (Q (L (D n))) := r26 hWDLQ
  have hMDL : M n (L (D n)) := r11 hGD
  have hMDLQ : M n (Q (L (D n))) := r13 hMDL
  have hEDLQ : E (Q (L (D n))) := r18 hMDLQ
  exact ⟨hHDLQ, hCDLQ, hEDLQ⟩
#print axioms cert_HCE_DLQ

theorem cert_HCE_DQ (n : B) : H n (Q (D n)) ∧ C (Q (D n)) ∧ E (Q (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hWDQ : W (Q (D n)) := r25 (D n)
  have hCDQ : C (Q (D n)) := r26 hWDQ
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  exact ⟨hHDQ, hCDQ, hEDQ⟩
#print axioms cert_HCE_DQ

theorem cert_HCE_DQD (n : B) : H n (D (Q (D n))) ∧ C (D (Q (D n))) ∧ E (D (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQD : H n (D (Q (D n))) := r03 hGDQ
  have hEDQD : E (D (Q (D n))) := r17 (Q (D n))
  have hCDQD : C (D (Q (D n))) := r27 hEDQD hHDQD
  exact ⟨hHDQD, hCDQD, hEDQD⟩
#print axioms cert_HCE_DQD

theorem cert_HCE_DQF (n : B) : H n (F (Q (D n))) ∧ C (F (Q (D n))) ∧ E (F (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQF : H n (F (Q (D n))) := r07 hHDQ
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hMDQF : M n (F (Q (D n))) := r10 hGDQ
  have hEDQF : E (F (Q (D n))) := r18 hMDQF
  have hCDQF : C (F (Q (D n))) := r27 hEDQF hHDQF
  exact ⟨hHDQF, hCDQF, hEDQF⟩
#print axioms cert_HCE_DQF

theorem cert_HCE_DQL (n : B) : H n (L (Q (D n))) ∧ C (L (Q (D n))) ∧ E (L (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQL : H n (L (Q (D n))) := r08 hHDQ
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hMDQL : M n (L (Q (D n))) := r11 hGDQ
  have hEDQL : E (L (Q (D n))) := r18 hMDQL
  have hCDQL : C (L (Q (D n))) := r27 hEDQL hHDQL
  exact ⟨hHDQL, hCDQL, hEDQL⟩
#print axioms cert_HCE_DQL

theorem cert_HCE_DQQ (n : B) : H n (Q (Q (D n))) ∧ C (Q (Q (D n))) ∧ E (Q (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQQ : H n (Q (Q (D n))) := r04 hGDQ
  have hWDQQ : W (Q (Q (D n))) := r25 (Q (D n))
  have hCDQQ : C (Q (Q (D n))) := r26 hWDQQ
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  have hEDQQ : E (Q (Q (D n))) := r21 hEDQ
  exact ⟨hHDQQ, hCDQQ, hEDQQ⟩
#print axioms cert_HCE_DQQ

theorem cert_HCE_DSD (n : B) : H n (D (S (D n))) ∧ C (D (S (D n))) ∧ E (D (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSD : H n (D (S (D n))) := r03 hGDS
  have hEDSD : E (D (S (D n))) := r17 (S (D n))
  have hCDSD : C (D (S (D n))) := r27 hEDSD hHDSD
  exact ⟨hHDSD, hCDSD, hEDSD⟩
#print axioms cert_HCE_DSD

theorem cert_HCE_DSF (n : B) : H n (F (S (D n))) ∧ C (F (S (D n))) ∧ E (F (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSF : H n (F (S (D n))) := r07 hHDS
  have hGDS : G n (S (D n)) := r09 hHDS
  have hMDSF : M n (F (S (D n))) := r10 hGDS
  have hEDSF : E (F (S (D n))) := r18 hMDSF
  have hCDSF : C (F (S (D n))) := r27 hEDSF hHDSF
  exact ⟨hHDSF, hCDSF, hEDSF⟩
#print axioms cert_HCE_DSF

theorem cert_HCE_DSL (n : B) : H n (L (S (D n))) ∧ C (L (S (D n))) ∧ E (L (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSL : H n (L (S (D n))) := r08 hHDS
  have hGDS : G n (S (D n)) := r09 hHDS
  have hMDSL : M n (L (S (D n))) := r11 hGDS
  have hEDSL : E (L (S (D n))) := r18 hMDSL
  have hCDSL : C (L (S (D n))) := r27 hEDSL hHDSL
  exact ⟨hHDSL, hCDSL, hEDSL⟩
#print axioms cert_HCE_DSL

theorem cert_HCE_DSS (n : B) : H n (S (S (D n))) ∧ C (S (S (D n))) ∧ E (S (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSS : H n (S (S (D n))) := r02 hGDS
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  have hEDSS : E (S (S (D n))) := r20 hODS
  have hCDSS : C (S (S (D n))) := r27 hEDSS hHDSS
  exact ⟨hHDSS, hCDSS, hEDSS⟩
#print axioms cert_HCE_DSS

theorem cert_HCE_FD (n : B) : H n (D (F n)) ∧ C (D (F n)) ∧ E (D (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hEFD : E (D (F n)) := r17 (F n)
  have hCFD : C (D (F n)) := r27 hEFD hHFD
  exact ⟨hHFD, hCFD, hEFD⟩
#print axioms cert_HCE_FD

theorem cert_HCE_FDD (n : B) : H n (D (D (F n))) ∧ C (D (D (F n))) ∧ E (D (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDD : H n (D (D (F n))) := r03 hGFD
  have hEFDD : E (D (D (F n))) := r17 (D (F n))
  have hCFDD : C (D (D (F n))) := r27 hEFDD hHFDD
  exact ⟨hHFDD, hCFDD, hEFDD⟩
#print axioms cert_HCE_FDD

theorem cert_HCE_FDF (n : B) : H n (F (D (F n))) ∧ C (F (D (F n))) ∧ E (F (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDF : H n (F (D (F n))) := r07 hHFD
  have hGFD : G n (D (F n)) := r09 hHFD
  have hMFDF : M n (F (D (F n))) := r10 hGFD
  have hEFDF : E (F (D (F n))) := r18 hMFDF
  have hCFDF : C (F (D (F n))) := r27 hEFDF hHFDF
  exact ⟨hHFDF, hCFDF, hEFDF⟩
#print axioms cert_HCE_FDF

theorem cert_HCE_FDL (n : B) : H n (L (D (F n))) ∧ C (L (D (F n))) ∧ E (L (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDL : H n (L (D (F n))) := r08 hHFD
  have hGFD : G n (D (F n)) := r09 hHFD
  have hMFDL : M n (L (D (F n))) := r11 hGFD
  have hEFDL : E (L (D (F n))) := r18 hMFDL
  have hCFDL : C (L (D (F n))) := r27 hEFDL hHFDL
  exact ⟨hHFDL, hCFDL, hEFDL⟩
#print axioms cert_HCE_FDL

theorem cert_HCE_FDQ (n : B) : H n (Q (D (F n))) ∧ C (Q (D (F n))) ∧ E (Q (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDQ : H n (Q (D (F n))) := r04 hGFD
  have hWFDQ : W (Q (D (F n))) := r25 (D (F n))
  have hCFDQ : C (Q (D (F n))) := r26 hWFDQ
  have hMF : M n (F n) := r10 hG
  have hMFD : M n (D (F n)) := r12 hMF
  have hMFDQ : M n (Q (D (F n))) := r13 hMFD
  have hEFDQ : E (Q (D (F n))) := r18 hMFDQ
  exact ⟨hHFDQ, hCFDQ, hEFDQ⟩
#print axioms cert_HCE_FDQ

theorem cert_HCE_FFD (n : B) : H n (D (F (F n))) ∧ C (D (F (F n))) ∧ E (D (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFD : H n (D (F (F n))) := r03 hGFF
  have hEFFD : E (D (F (F n))) := r17 (F (F n))
  have hCFFD : C (D (F (F n))) := r27 hEFFD hHFFD
  exact ⟨hHFFD, hCFFD, hEFFD⟩
#print axioms cert_HCE_FFD

theorem cert_HCE_FFQ (n : B) : H n (Q (F (F n))) ∧ C (Q (F (F n))) ∧ E (Q (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFQ : H n (Q (F (F n))) := r04 hGFF
  have hWFFQ : W (Q (F (F n))) := r25 (F (F n))
  have hCFFQ : C (Q (F (F n))) := r26 hWFFQ
  have hMFF : M n (F (F n)) := r10 hGF
  have hMFFQ : M n (Q (F (F n))) := r13 hMFF
  have hEFFQ : E (Q (F (F n))) := r18 hMFFQ
  exact ⟨hHFFQ, hCFFQ, hEFFQ⟩
#print axioms cert_HCE_FFQ

theorem cert_HCE_FLD (n : B) : H n (D (L (F n))) ∧ C (D (L (F n))) ∧ E (D (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLD : H n (D (L (F n))) := r03 hGFL
  have hEFLD : E (D (L (F n))) := r17 (L (F n))
  have hCFLD : C (D (L (F n))) := r27 hEFLD hHFLD
  exact ⟨hHFLD, hCFLD, hEFLD⟩
#print axioms cert_HCE_FLD

theorem cert_HCE_FLQ (n : B) : H n (Q (L (F n))) ∧ C (Q (L (F n))) ∧ E (Q (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLQ : H n (Q (L (F n))) := r04 hGFL
  have hWFLQ : W (Q (L (F n))) := r25 (L (F n))
  have hCFLQ : C (Q (L (F n))) := r26 hWFLQ
  have hMFL : M n (L (F n)) := r11 hGF
  have hMFLQ : M n (Q (L (F n))) := r13 hMFL
  have hEFLQ : E (Q (L (F n))) := r18 hMFLQ
  exact ⟨hHFLQ, hCFLQ, hEFLQ⟩
#print axioms cert_HCE_FLQ

theorem cert_HCE_FQ (n : B) : H n (Q (F n)) ∧ C (Q (F n)) ∧ E (Q (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hWFQ : W (Q (F n)) := r25 (F n)
  have hCFQ : C (Q (F n)) := r26 hWFQ
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hEFQ : E (Q (F n)) := r18 hMFQ
  exact ⟨hHFQ, hCFQ, hEFQ⟩
#print axioms cert_HCE_FQ

theorem cert_HCE_FQD (n : B) : H n (D (Q (F n))) ∧ C (D (Q (F n))) ∧ E (D (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQD : H n (D (Q (F n))) := r03 hGFQ
  have hEFQD : E (D (Q (F n))) := r17 (Q (F n))
  have hCFQD : C (D (Q (F n))) := r27 hEFQD hHFQD
  exact ⟨hHFQD, hCFQD, hEFQD⟩
#print axioms cert_HCE_FQD

theorem cert_HCE_FQF (n : B) : H n (F (Q (F n))) ∧ C (F (Q (F n))) ∧ E (F (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQF : H n (F (Q (F n))) := r07 hHFQ
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hMFQF : M n (F (Q (F n))) := r10 hGFQ
  have hEFQF : E (F (Q (F n))) := r18 hMFQF
  have hCFQF : C (F (Q (F n))) := r27 hEFQF hHFQF
  exact ⟨hHFQF, hCFQF, hEFQF⟩
#print axioms cert_HCE_FQF

theorem cert_HCE_FQL (n : B) : H n (L (Q (F n))) ∧ C (L (Q (F n))) ∧ E (L (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQL : H n (L (Q (F n))) := r08 hHFQ
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hMFQL : M n (L (Q (F n))) := r11 hGFQ
  have hEFQL : E (L (Q (F n))) := r18 hMFQL
  have hCFQL : C (L (Q (F n))) := r27 hEFQL hHFQL
  exact ⟨hHFQL, hCFQL, hEFQL⟩
#print axioms cert_HCE_FQL

theorem cert_HCE_FQQ (n : B) : H n (Q (Q (F n))) ∧ C (Q (Q (F n))) ∧ E (Q (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQQ : H n (Q (Q (F n))) := r04 hGFQ
  have hWFQQ : W (Q (Q (F n))) := r25 (Q (F n))
  have hCFQQ : C (Q (Q (F n))) := r26 hWFQQ
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hMFQQ : M n (Q (Q (F n))) := r13 hMFQ
  have hEFQQ : E (Q (Q (F n))) := r18 hMFQQ
  exact ⟨hHFQQ, hCFQQ, hEFQQ⟩
#print axioms cert_HCE_FQQ

theorem cert_HCE_FSD (n : B) : H n (D (S (F n))) ∧ C (D (S (F n))) ∧ E (D (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSD : H n (D (S (F n))) := r03 hGFS
  have hEFSD : E (D (S (F n))) := r17 (S (F n))
  have hCFSD : C (D (S (F n))) := r27 hEFSD hHFSD
  exact ⟨hHFSD, hCFSD, hEFSD⟩
#print axioms cert_HCE_FSD

theorem cert_HCE_FSF (n : B) : H n (F (S (F n))) ∧ C (F (S (F n))) ∧ E (F (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSF : H n (F (S (F n))) := r07 hHFS
  have hGFS : G n (S (F n)) := r09 hHFS
  have hMFSF : M n (F (S (F n))) := r10 hGFS
  have hEFSF : E (F (S (F n))) := r18 hMFSF
  have hCFSF : C (F (S (F n))) := r27 hEFSF hHFSF
  exact ⟨hHFSF, hCFSF, hEFSF⟩
#print axioms cert_HCE_FSF

theorem cert_HCE_FSL (n : B) : H n (L (S (F n))) ∧ C (L (S (F n))) ∧ E (L (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSL : H n (L (S (F n))) := r08 hHFS
  have hGFS : G n (S (F n)) := r09 hHFS
  have hMFSL : M n (L (S (F n))) := r11 hGFS
  have hEFSL : E (L (S (F n))) := r18 hMFSL
  have hCFSL : C (L (S (F n))) := r27 hEFSL hHFSL
  exact ⟨hHFSL, hCFSL, hEFSL⟩
#print axioms cert_HCE_FSL

theorem cert_HCE_FSS (n : B) : H n (S (S (F n))) ∧ C (S (S (F n))) ∧ E (S (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSS : H n (S (S (F n))) := r02 hGFS
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  have hEFSS : E (S (S (F n))) := r20 hOFS
  have hCFSS : C (S (S (F n))) := r27 hEFSS hHFSS
  exact ⟨hHFSS, hCFSS, hEFSS⟩
#print axioms cert_HCE_FSS

theorem cert_HCE_LD (n : B) : H n (D (L n)) ∧ C (D (L n)) ∧ E (D (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hELD : E (D (L n)) := r17 (L n)
  have hCLD : C (D (L n)) := r27 hELD hHLD
  exact ⟨hHLD, hCLD, hELD⟩
#print axioms cert_HCE_LD

theorem cert_HCE_LDD (n : B) : H n (D (D (L n))) ∧ C (D (D (L n))) ∧ E (D (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDD : H n (D (D (L n))) := r03 hGLD
  have hELDD : E (D (D (L n))) := r17 (D (L n))
  have hCLDD : C (D (D (L n))) := r27 hELDD hHLDD
  exact ⟨hHLDD, hCLDD, hELDD⟩
#print axioms cert_HCE_LDD

theorem cert_HCE_LDF (n : B) : H n (F (D (L n))) ∧ C (F (D (L n))) ∧ E (F (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDF : H n (F (D (L n))) := r07 hHLD
  have hGLD : G n (D (L n)) := r09 hHLD
  have hMLDF : M n (F (D (L n))) := r10 hGLD
  have hELDF : E (F (D (L n))) := r18 hMLDF
  have hCLDF : C (F (D (L n))) := r27 hELDF hHLDF
  exact ⟨hHLDF, hCLDF, hELDF⟩
#print axioms cert_HCE_LDF

theorem cert_HCE_LDL (n : B) : H n (L (D (L n))) ∧ C (L (D (L n))) ∧ E (L (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDL : H n (L (D (L n))) := r08 hHLD
  have hGLD : G n (D (L n)) := r09 hHLD
  have hMLDL : M n (L (D (L n))) := r11 hGLD
  have hELDL : E (L (D (L n))) := r18 hMLDL
  have hCLDL : C (L (D (L n))) := r27 hELDL hHLDL
  exact ⟨hHLDL, hCLDL, hELDL⟩
#print axioms cert_HCE_LDL

theorem cert_HCE_LDQ (n : B) : H n (Q (D (L n))) ∧ C (Q (D (L n))) ∧ E (Q (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDQ : H n (Q (D (L n))) := r04 hGLD
  have hWLDQ : W (Q (D (L n))) := r25 (D (L n))
  have hCLDQ : C (Q (D (L n))) := r26 hWLDQ
  have hML : M n (L n) := r11 hG
  have hMLD : M n (D (L n)) := r12 hML
  have hMLDQ : M n (Q (D (L n))) := r13 hMLD
  have hELDQ : E (Q (D (L n))) := r18 hMLDQ
  exact ⟨hHLDQ, hCLDQ, hELDQ⟩
#print axioms cert_HCE_LDQ

theorem cert_HCE_LFD (n : B) : H n (D (F (L n))) ∧ C (D (F (L n))) ∧ E (D (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFD : H n (D (F (L n))) := r03 hGLF
  have hELFD : E (D (F (L n))) := r17 (F (L n))
  have hCLFD : C (D (F (L n))) := r27 hELFD hHLFD
  exact ⟨hHLFD, hCLFD, hELFD⟩
#print axioms cert_HCE_LFD

theorem cert_HCE_LFQ (n : B) : H n (Q (F (L n))) ∧ C (Q (F (L n))) ∧ E (Q (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFQ : H n (Q (F (L n))) := r04 hGLF
  have hWLFQ : W (Q (F (L n))) := r25 (F (L n))
  have hCLFQ : C (Q (F (L n))) := r26 hWLFQ
  have hMLF : M n (F (L n)) := r10 hGL
  have hMLFQ : M n (Q (F (L n))) := r13 hMLF
  have hELFQ : E (Q (F (L n))) := r18 hMLFQ
  exact ⟨hHLFQ, hCLFQ, hELFQ⟩
#print axioms cert_HCE_LFQ

theorem cert_HCE_LLD (n : B) : H n (D (L (L n))) ∧ C (D (L (L n))) ∧ E (D (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLD : H n (D (L (L n))) := r03 hGLL
  have hELLD : E (D (L (L n))) := r17 (L (L n))
  have hCLLD : C (D (L (L n))) := r27 hELLD hHLLD
  exact ⟨hHLLD, hCLLD, hELLD⟩
#print axioms cert_HCE_LLD

theorem cert_HCE_LLQ (n : B) : H n (Q (L (L n))) ∧ C (Q (L (L n))) ∧ E (Q (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLQ : H n (Q (L (L n))) := r04 hGLL
  have hWLLQ : W (Q (L (L n))) := r25 (L (L n))
  have hCLLQ : C (Q (L (L n))) := r26 hWLLQ
  have hMLL : M n (L (L n)) := r11 hGL
  have hMLLQ : M n (Q (L (L n))) := r13 hMLL
  have hELLQ : E (Q (L (L n))) := r18 hMLLQ
  exact ⟨hHLLQ, hCLLQ, hELLQ⟩
#print axioms cert_HCE_LLQ

theorem cert_HCE_LQ (n : B) : H n (Q (L n)) ∧ C (Q (L n)) ∧ E (Q (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hWLQ : W (Q (L n)) := r25 (L n)
  have hCLQ : C (Q (L n)) := r26 hWLQ
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hELQ : E (Q (L n)) := r18 hMLQ
  exact ⟨hHLQ, hCLQ, hELQ⟩
#print axioms cert_HCE_LQ

theorem cert_HCE_LQD (n : B) : H n (D (Q (L n))) ∧ C (D (Q (L n))) ∧ E (D (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQD : H n (D (Q (L n))) := r03 hGLQ
  have hELQD : E (D (Q (L n))) := r17 (Q (L n))
  have hCLQD : C (D (Q (L n))) := r27 hELQD hHLQD
  exact ⟨hHLQD, hCLQD, hELQD⟩
#print axioms cert_HCE_LQD

theorem cert_HCE_LQF (n : B) : H n (F (Q (L n))) ∧ C (F (Q (L n))) ∧ E (F (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQF : H n (F (Q (L n))) := r07 hHLQ
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hMLQF : M n (F (Q (L n))) := r10 hGLQ
  have hELQF : E (F (Q (L n))) := r18 hMLQF
  have hCLQF : C (F (Q (L n))) := r27 hELQF hHLQF
  exact ⟨hHLQF, hCLQF, hELQF⟩
#print axioms cert_HCE_LQF

theorem cert_HCE_LQL (n : B) : H n (L (Q (L n))) ∧ C (L (Q (L n))) ∧ E (L (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQL : H n (L (Q (L n))) := r08 hHLQ
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hMLQL : M n (L (Q (L n))) := r11 hGLQ
  have hELQL : E (L (Q (L n))) := r18 hMLQL
  have hCLQL : C (L (Q (L n))) := r27 hELQL hHLQL
  exact ⟨hHLQL, hCLQL, hELQL⟩
#print axioms cert_HCE_LQL

theorem cert_HCE_LQQ (n : B) : H n (Q (Q (L n))) ∧ C (Q (Q (L n))) ∧ E (Q (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQQ : H n (Q (Q (L n))) := r04 hGLQ
  have hWLQQ : W (Q (Q (L n))) := r25 (Q (L n))
  have hCLQQ : C (Q (Q (L n))) := r26 hWLQQ
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hMLQQ : M n (Q (Q (L n))) := r13 hMLQ
  have hELQQ : E (Q (Q (L n))) := r18 hMLQQ
  exact ⟨hHLQQ, hCLQQ, hELQQ⟩
#print axioms cert_HCE_LQQ

theorem cert_HCE_LSD (n : B) : H n (D (S (L n))) ∧ C (D (S (L n))) ∧ E (D (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSD : H n (D (S (L n))) := r03 hGLS
  have hELSD : E (D (S (L n))) := r17 (S (L n))
  have hCLSD : C (D (S (L n))) := r27 hELSD hHLSD
  exact ⟨hHLSD, hCLSD, hELSD⟩
#print axioms cert_HCE_LSD

theorem cert_HCE_LSF (n : B) : H n (F (S (L n))) ∧ C (F (S (L n))) ∧ E (F (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSF : H n (F (S (L n))) := r07 hHLS
  have hGLS : G n (S (L n)) := r09 hHLS
  have hMLSF : M n (F (S (L n))) := r10 hGLS
  have hELSF : E (F (S (L n))) := r18 hMLSF
  have hCLSF : C (F (S (L n))) := r27 hELSF hHLSF
  exact ⟨hHLSF, hCLSF, hELSF⟩
#print axioms cert_HCE_LSF

theorem cert_HCE_LSL (n : B) : H n (L (S (L n))) ∧ C (L (S (L n))) ∧ E (L (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSL : H n (L (S (L n))) := r08 hHLS
  have hGLS : G n (S (L n)) := r09 hHLS
  have hMLSL : M n (L (S (L n))) := r11 hGLS
  have hELSL : E (L (S (L n))) := r18 hMLSL
  have hCLSL : C (L (S (L n))) := r27 hELSL hHLSL
  exact ⟨hHLSL, hCLSL, hELSL⟩
#print axioms cert_HCE_LSL

theorem cert_HCE_LSS (n : B) : H n (S (S (L n))) ∧ C (S (S (L n))) ∧ E (S (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSS : H n (S (S (L n))) := r02 hGLS
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  have hELSS : E (S (S (L n))) := r20 hOLS
  have hCLSS : C (S (S (L n))) := r27 hELSS hHLSS
  exact ⟨hHLSS, hCLSS, hELSS⟩
#print axioms cert_HCE_LSS

theorem cert_HCE_QD (n : B) : H n (D (Q n)) ∧ C (D (Q n)) ∧ E (D (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hEQD : E (D (Q n)) := r17 (Q n)
  have hCQD : C (D (Q n)) := r27 hEQD hHQD
  exact ⟨hHQD, hCQD, hEQD⟩
#print axioms cert_HCE_QD

theorem cert_HCE_QDD (n : B) : H n (D (D (Q n))) ∧ C (D (D (Q n))) ∧ E (D (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDD : H n (D (D (Q n))) := r03 hGQD
  have hEQDD : E (D (D (Q n))) := r17 (D (Q n))
  have hCQDD : C (D (D (Q n))) := r27 hEQDD hHQDD
  exact ⟨hHQDD, hCQDD, hEQDD⟩
#print axioms cert_HCE_QDD

theorem cert_HCE_QDF (n : B) : H n (F (D (Q n))) ∧ C (F (D (Q n))) ∧ E (F (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDF : H n (F (D (Q n))) := r07 hHQD
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hMQDF : M n (F (D (Q n))) := r10 hGQD
  have hEQDF : E (F (D (Q n))) := r18 hMQDF
  have hCQDF : C (F (D (Q n))) := r27 hEQDF hHQDF
  exact ⟨hHQDF, hCQDF, hEQDF⟩
#print axioms cert_HCE_QDF

theorem cert_HCE_QDL (n : B) : H n (L (D (Q n))) ∧ C (L (D (Q n))) ∧ E (L (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDL : H n (L (D (Q n))) := r08 hHQD
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hMQDL : M n (L (D (Q n))) := r11 hGQD
  have hEQDL : E (L (D (Q n))) := r18 hMQDL
  have hCQDL : C (L (D (Q n))) := r27 hEQDL hHQDL
  exact ⟨hHQDL, hCQDL, hEQDL⟩
#print axioms cert_HCE_QDL

theorem cert_HCE_QDQ (n : B) : H n (Q (D (Q n))) ∧ C (Q (D (Q n))) ∧ E (Q (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDQ : H n (Q (D (Q n))) := r04 hGQD
  have hWQDQ : W (Q (D (Q n))) := r25 (D (Q n))
  have hCQDQ : C (Q (D (Q n))) := r26 hWQDQ
  have hEQD : E (D (Q n)) := r17 (Q n)
  have hEQDQ : E (Q (D (Q n))) := r21 hEQD
  exact ⟨hHQDQ, hCQDQ, hEQDQ⟩
#print axioms cert_HCE_QDQ

theorem cert_HCE_QF (n : B) : H n (F (Q n)) ∧ C (F (Q n)) ∧ E (F (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hGQ : G n (Q n) := r09 hHQ
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hEQF : E (F (Q n)) := r18 hMQF
  have hCQF : C (F (Q n)) := r27 hEQF hHQF
  exact ⟨hHQF, hCQF, hEQF⟩
#print axioms cert_HCE_QF

theorem cert_HCE_QFD (n : B) : H n (D (F (Q n))) ∧ C (D (F (Q n))) ∧ E (D (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFD : H n (D (F (Q n))) := r03 hGQF
  have hEQFD : E (D (F (Q n))) := r17 (F (Q n))
  have hCQFD : C (D (F (Q n))) := r27 hEQFD hHQFD
  exact ⟨hHQFD, hCQFD, hEQFD⟩
#print axioms cert_HCE_QFD

theorem cert_HCE_QFF (n : B) : H n (F (F (Q n))) ∧ C (F (F (Q n))) ∧ E (F (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFF : H n (F (F (Q n))) := r07 hHQF
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hMQFF : M n (F (F (Q n))) := r10 hGQF
  have hEQFF : E (F (F (Q n))) := r18 hMQFF
  have hCQFF : C (F (F (Q n))) := r27 hEQFF hHQFF
  exact ⟨hHQFF, hCQFF, hEQFF⟩
#print axioms cert_HCE_QFF

theorem cert_HCE_QFL (n : B) : H n (L (F (Q n))) ∧ C (L (F (Q n))) ∧ E (L (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFL : H n (L (F (Q n))) := r08 hHQF
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hMQFL : M n (L (F (Q n))) := r11 hGQF
  have hEQFL : E (L (F (Q n))) := r18 hMQFL
  have hCQFL : C (L (F (Q n))) := r27 hEQFL hHQFL
  exact ⟨hHQFL, hCQFL, hEQFL⟩
#print axioms cert_HCE_QFL

theorem cert_HCE_QFQ (n : B) : H n (Q (F (Q n))) ∧ C (Q (F (Q n))) ∧ E (Q (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFQ : H n (Q (F (Q n))) := r04 hGQF
  have hWQFQ : W (Q (F (Q n))) := r25 (F (Q n))
  have hCQFQ : C (Q (F (Q n))) := r26 hWQFQ
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hMQFQ : M n (Q (F (Q n))) := r13 hMQF
  have hEQFQ : E (Q (F (Q n))) := r18 hMQFQ
  exact ⟨hHQFQ, hCQFQ, hEQFQ⟩
#print axioms cert_HCE_QFQ

theorem cert_HCE_QL (n : B) : H n (L (Q n)) ∧ C (L (Q n)) ∧ E (L (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hGQ : G n (Q n) := r09 hHQ
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hEQL : E (L (Q n)) := r18 hMQL
  have hCQL : C (L (Q n)) := r27 hEQL hHQL
  exact ⟨hHQL, hCQL, hEQL⟩
#print axioms cert_HCE_QL

theorem cert_HCE_QLD (n : B) : H n (D (L (Q n))) ∧ C (D (L (Q n))) ∧ E (D (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLD : H n (D (L (Q n))) := r03 hGQL
  have hEQLD : E (D (L (Q n))) := r17 (L (Q n))
  have hCQLD : C (D (L (Q n))) := r27 hEQLD hHQLD
  exact ⟨hHQLD, hCQLD, hEQLD⟩
#print axioms cert_HCE_QLD

theorem cert_HCE_QLF (n : B) : H n (F (L (Q n))) ∧ C (F (L (Q n))) ∧ E (F (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLF : H n (F (L (Q n))) := r07 hHQL
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hMQLF : M n (F (L (Q n))) := r10 hGQL
  have hEQLF : E (F (L (Q n))) := r18 hMQLF
  have hCQLF : C (F (L (Q n))) := r27 hEQLF hHQLF
  exact ⟨hHQLF, hCQLF, hEQLF⟩
#print axioms cert_HCE_QLF

theorem cert_HCE_QLL (n : B) : H n (L (L (Q n))) ∧ C (L (L (Q n))) ∧ E (L (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLL : H n (L (L (Q n))) := r08 hHQL
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hMQLL : M n (L (L (Q n))) := r11 hGQL
  have hEQLL : E (L (L (Q n))) := r18 hMQLL
  have hCQLL : C (L (L (Q n))) := r27 hEQLL hHQLL
  exact ⟨hHQLL, hCQLL, hEQLL⟩
#print axioms cert_HCE_QLL

theorem cert_HCE_QLQ (n : B) : H n (Q (L (Q n))) ∧ C (Q (L (Q n))) ∧ E (Q (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLQ : H n (Q (L (Q n))) := r04 hGQL
  have hWQLQ : W (Q (L (Q n))) := r25 (L (Q n))
  have hCQLQ : C (Q (L (Q n))) := r26 hWQLQ
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hMQLQ : M n (Q (L (Q n))) := r13 hMQL
  have hEQLQ : E (Q (L (Q n))) := r18 hMQLQ
  exact ⟨hHQLQ, hCQLQ, hEQLQ⟩
#print axioms cert_HCE_QLQ

theorem cert_HCE_QQD (n : B) : H n (D (Q (Q n))) ∧ C (D (Q (Q n))) ∧ E (D (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQD : H n (D (Q (Q n))) := r03 hGQQ
  have hEQQD : E (D (Q (Q n))) := r17 (Q (Q n))
  have hCQQD : C (D (Q (Q n))) := r27 hEQQD hHQQD
  exact ⟨hHQQD, hCQQD, hEQQD⟩
#print axioms cert_HCE_QQD

theorem cert_HCE_QQF (n : B) : H n (F (Q (Q n))) ∧ C (F (Q (Q n))) ∧ E (F (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQF : H n (F (Q (Q n))) := r07 hHQQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hMQQF : M n (F (Q (Q n))) := r10 hGQQ
  have hEQQF : E (F (Q (Q n))) := r18 hMQQF
  have hCQQF : C (F (Q (Q n))) := r27 hEQQF hHQQF
  exact ⟨hHQQF, hCQQF, hEQQF⟩
#print axioms cert_HCE_QQF

theorem cert_HCE_QQL (n : B) : H n (L (Q (Q n))) ∧ C (L (Q (Q n))) ∧ E (L (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQL : H n (L (Q (Q n))) := r08 hHQQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hMQQL : M n (L (Q (Q n))) := r11 hGQQ
  have hEQQL : E (L (Q (Q n))) := r18 hMQQL
  have hCQQL : C (L (Q (Q n))) := r27 hEQQL hHQQL
  exact ⟨hHQQL, hCQQL, hEQQL⟩
#print axioms cert_HCE_QQL

theorem cert_HCE_QSD (n : B) : H n (D (S (Q n))) ∧ C (D (S (Q n))) ∧ E (D (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSD : H n (D (S (Q n))) := r03 hGQS
  have hEQSD : E (D (S (Q n))) := r17 (S (Q n))
  have hCQSD : C (D (S (Q n))) := r27 hEQSD hHQSD
  exact ⟨hHQSD, hCQSD, hEQSD⟩
#print axioms cert_HCE_QSD

theorem cert_HCE_QSF (n : B) : H n (F (S (Q n))) ∧ C (F (S (Q n))) ∧ E (F (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSF : H n (F (S (Q n))) := r07 hHQS
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hMQSF : M n (F (S (Q n))) := r10 hGQS
  have hEQSF : E (F (S (Q n))) := r18 hMQSF
  have hCQSF : C (F (S (Q n))) := r27 hEQSF hHQSF
  exact ⟨hHQSF, hCQSF, hEQSF⟩
#print axioms cert_HCE_QSF

theorem cert_HCE_QSL (n : B) : H n (L (S (Q n))) ∧ C (L (S (Q n))) ∧ E (L (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSL : H n (L (S (Q n))) := r08 hHQS
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hMQSL : M n (L (S (Q n))) := r11 hGQS
  have hEQSL : E (L (S (Q n))) := r18 hMQSL
  have hCQSL : C (L (S (Q n))) := r27 hEQSL hHQSL
  exact ⟨hHQSL, hCQSL, hEQSL⟩
#print axioms cert_HCE_QSL

theorem cert_HCE_SD (n : B) : H n (D (S n)) ∧ C (D (S n)) ∧ E (D (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hESD : E (D (S n)) := r17 (S n)
  have hCSD : C (D (S n)) := r27 hESD hHSD
  exact ⟨hHSD, hCSD, hESD⟩
#print axioms cert_HCE_SD

theorem cert_HCE_SDD (n : B) : H n (D (D (S n))) ∧ C (D (D (S n))) ∧ E (D (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDD : H n (D (D (S n))) := r03 hGSD
  have hESDD : E (D (D (S n))) := r17 (D (S n))
  have hCSDD : C (D (D (S n))) := r27 hESDD hHSDD
  exact ⟨hHSDD, hCSDD, hESDD⟩
#print axioms cert_HCE_SDD

theorem cert_HCE_SDF (n : B) : H n (F (D (S n))) ∧ C (F (D (S n))) ∧ E (F (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDF : H n (F (D (S n))) := r07 hHSD
  have hGSD : G n (D (S n)) := r09 hHSD
  have hMSDF : M n (F (D (S n))) := r10 hGSD
  have hESDF : E (F (D (S n))) := r18 hMSDF
  have hCSDF : C (F (D (S n))) := r27 hESDF hHSDF
  exact ⟨hHSDF, hCSDF, hESDF⟩
#print axioms cert_HCE_SDF

theorem cert_HCE_SDL (n : B) : H n (L (D (S n))) ∧ C (L (D (S n))) ∧ E (L (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDL : H n (L (D (S n))) := r08 hHSD
  have hGSD : G n (D (S n)) := r09 hHSD
  have hMSDL : M n (L (D (S n))) := r11 hGSD
  have hESDL : E (L (D (S n))) := r18 hMSDL
  have hCSDL : C (L (D (S n))) := r27 hESDL hHSDL
  exact ⟨hHSDL, hCSDL, hESDL⟩
#print axioms cert_HCE_SDL

theorem cert_HCE_SDQ (n : B) : H n (Q (D (S n))) ∧ C (Q (D (S n))) ∧ E (Q (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDQ : H n (Q (D (S n))) := r04 hGSD
  have hWSDQ : W (Q (D (S n))) := r25 (D (S n))
  have hCSDQ : C (Q (D (S n))) := r26 hWSDQ
  have hESD : E (D (S n)) := r17 (S n)
  have hESDQ : E (Q (D (S n))) := r21 hESD
  exact ⟨hHSDQ, hCSDQ, hESDQ⟩
#print axioms cert_HCE_SDQ

theorem cert_HCE_SF (n : B) : H n (F (S n)) ∧ C (F (S n)) ∧ E (F (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hGS : G n (S n) := r09 hHS
  have hMSF : M n (F (S n)) := r10 hGS
  have hESF : E (F (S n)) := r18 hMSF
  have hCSF : C (F (S n)) := r27 hESF hHSF
  exact ⟨hHSF, hCSF, hESF⟩
#print axioms cert_HCE_SF

theorem cert_HCE_SFD (n : B) : H n (D (F (S n))) ∧ C (D (F (S n))) ∧ E (D (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFD : H n (D (F (S n))) := r03 hGSF
  have hESFD : E (D (F (S n))) := r17 (F (S n))
  have hCSFD : C (D (F (S n))) := r27 hESFD hHSFD
  exact ⟨hHSFD, hCSFD, hESFD⟩
#print axioms cert_HCE_SFD

theorem cert_HCE_SFF (n : B) : H n (F (F (S n))) ∧ C (F (F (S n))) ∧ E (F (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFF : H n (F (F (S n))) := r07 hHSF
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hMSFF : M n (F (F (S n))) := r10 hGSF
  have hESFF : E (F (F (S n))) := r18 hMSFF
  have hCSFF : C (F (F (S n))) := r27 hESFF hHSFF
  exact ⟨hHSFF, hCSFF, hESFF⟩
#print axioms cert_HCE_SFF

theorem cert_HCE_SFL (n : B) : H n (L (F (S n))) ∧ C (L (F (S n))) ∧ E (L (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFL : H n (L (F (S n))) := r08 hHSF
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hMSFL : M n (L (F (S n))) := r11 hGSF
  have hESFL : E (L (F (S n))) := r18 hMSFL
  have hCSFL : C (L (F (S n))) := r27 hESFL hHSFL
  exact ⟨hHSFL, hCSFL, hESFL⟩
#print axioms cert_HCE_SFL

theorem cert_HCE_SFQ (n : B) : H n (Q (F (S n))) ∧ C (Q (F (S n))) ∧ E (Q (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFQ : H n (Q (F (S n))) := r04 hGSF
  have hWSFQ : W (Q (F (S n))) := r25 (F (S n))
  have hCSFQ : C (Q (F (S n))) := r26 hWSFQ
  have hMSF : M n (F (S n)) := r10 hGS
  have hMSFQ : M n (Q (F (S n))) := r13 hMSF
  have hESFQ : E (Q (F (S n))) := r18 hMSFQ
  exact ⟨hHSFQ, hCSFQ, hESFQ⟩
#print axioms cert_HCE_SFQ

theorem cert_HCE_SL (n : B) : H n (L (S n)) ∧ C (L (S n)) ∧ E (L (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hGS : G n (S n) := r09 hHS
  have hMSL : M n (L (S n)) := r11 hGS
  have hESL : E (L (S n)) := r18 hMSL
  have hCSL : C (L (S n)) := r27 hESL hHSL
  exact ⟨hHSL, hCSL, hESL⟩
#print axioms cert_HCE_SL

theorem cert_HCE_SLD (n : B) : H n (D (L (S n))) ∧ C (D (L (S n))) ∧ E (D (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLD : H n (D (L (S n))) := r03 hGSL
  have hESLD : E (D (L (S n))) := r17 (L (S n))
  have hCSLD : C (D (L (S n))) := r27 hESLD hHSLD
  exact ⟨hHSLD, hCSLD, hESLD⟩
#print axioms cert_HCE_SLD

theorem cert_HCE_SLF (n : B) : H n (F (L (S n))) ∧ C (F (L (S n))) ∧ E (F (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLF : H n (F (L (S n))) := r07 hHSL
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hMSLF : M n (F (L (S n))) := r10 hGSL
  have hESLF : E (F (L (S n))) := r18 hMSLF
  have hCSLF : C (F (L (S n))) := r27 hESLF hHSLF
  exact ⟨hHSLF, hCSLF, hESLF⟩
#print axioms cert_HCE_SLF

theorem cert_HCE_SLL (n : B) : H n (L (L (S n))) ∧ C (L (L (S n))) ∧ E (L (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLL : H n (L (L (S n))) := r08 hHSL
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hMSLL : M n (L (L (S n))) := r11 hGSL
  have hESLL : E (L (L (S n))) := r18 hMSLL
  have hCSLL : C (L (L (S n))) := r27 hESLL hHSLL
  exact ⟨hHSLL, hCSLL, hESLL⟩
#print axioms cert_HCE_SLL

theorem cert_HCE_SLQ (n : B) : H n (Q (L (S n))) ∧ C (Q (L (S n))) ∧ E (Q (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLQ : H n (Q (L (S n))) := r04 hGSL
  have hWSLQ : W (Q (L (S n))) := r25 (L (S n))
  have hCSLQ : C (Q (L (S n))) := r26 hWSLQ
  have hMSL : M n (L (S n)) := r11 hGS
  have hMSLQ : M n (Q (L (S n))) := r13 hMSL
  have hESLQ : E (Q (L (S n))) := r18 hMSLQ
  exact ⟨hHSLQ, hCSLQ, hESLQ⟩
#print axioms cert_HCE_SLQ

theorem cert_HCE_SQD (n : B) : H n (D (Q (S n))) ∧ C (D (Q (S n))) ∧ E (D (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQD : H n (D (Q (S n))) := r03 hGSQ
  have hESQD : E (D (Q (S n))) := r17 (Q (S n))
  have hCSQD : C (D (Q (S n))) := r27 hESQD hHSQD
  exact ⟨hHSQD, hCSQD, hESQD⟩
#print axioms cert_HCE_SQD

theorem cert_HCE_SQF (n : B) : H n (F (Q (S n))) ∧ C (F (Q (S n))) ∧ E (F (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQF : H n (F (Q (S n))) := r07 hHSQ
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hMSQF : M n (F (Q (S n))) := r10 hGSQ
  have hESQF : E (F (Q (S n))) := r18 hMSQF
  have hCSQF : C (F (Q (S n))) := r27 hESQF hHSQF
  exact ⟨hHSQF, hCSQF, hESQF⟩
#print axioms cert_HCE_SQF

theorem cert_HCE_SQL (n : B) : H n (L (Q (S n))) ∧ C (L (Q (S n))) ∧ E (L (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQL : H n (L (Q (S n))) := r08 hHSQ
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hMSQL : M n (L (Q (S n))) := r11 hGSQ
  have hESQL : E (L (Q (S n))) := r18 hMSQL
  have hCSQL : C (L (Q (S n))) := r27 hESQL hHSQL
  exact ⟨hHSQL, hCSQL, hESQL⟩
#print axioms cert_HCE_SQL

theorem cert_HCE_SSD (n : B) : H n (D (S (S n))) ∧ C (D (S (S n))) ∧ E (D (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSD : H n (D (S (S n))) := r03 hGSS
  have hESSD : E (D (S (S n))) := r17 (S (S n))
  have hCSSD : C (D (S (S n))) := r27 hESSD hHSSD
  exact ⟨hHSSD, hCSSD, hESSD⟩
#print axioms cert_HCE_SSD

theorem cert_HCE_SSF (n : B) : H n (F (S (S n))) ∧ C (F (S (S n))) ∧ E (F (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSF : H n (F (S (S n))) := r07 hHSS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hMSSF : M n (F (S (S n))) := r10 hGSS
  have hESSF : E (F (S (S n))) := r18 hMSSF
  have hCSSF : C (F (S (S n))) := r27 hESSF hHSSF
  exact ⟨hHSSF, hCSSF, hESSF⟩
#print axioms cert_HCE_SSF

theorem cert_HCE_SSL (n : B) : H n (L (S (S n))) ∧ C (L (S (S n))) ∧ E (L (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSL : H n (L (S (S n))) := r08 hHSS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hMSSL : M n (L (S (S n))) := r11 hGSS
  have hESSL : E (L (S (S n))) := r18 hMSSL
  have hCSSL : C (L (S (S n))) := r27 hESSL hHSSL
  exact ⟨hHSSL, hCSSL, hESSL⟩
#print axioms cert_HCE_SSL

theorem cert_HCO_DSQ (n : B) : H n (Q (S (D n))) ∧ C (Q (S (D n))) ∧ O (Q (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSQ : H n (Q (S (D n))) := r04 hGDS
  have hWDSQ : W (Q (S (D n))) := r25 (S (D n))
  have hCDSQ : C (Q (S (D n))) := r26 hWDSQ
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  have hODSQ : O (Q (S (D n))) := r22 hODS
  exact ⟨hHDSQ, hCDSQ, hODSQ⟩
#print axioms cert_HCO_DSQ

theorem cert_HCO_FSQ (n : B) : H n (Q (S (F n))) ∧ C (Q (S (F n))) ∧ O (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSQ : H n (Q (S (F n))) := r04 hGFS
  have hWFSQ : W (Q (S (F n))) := r25 (S (F n))
  have hCFSQ : C (Q (S (F n))) := r26 hWFSQ
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  have hOFSQ : O (Q (S (F n))) := r22 hOFS
  exact ⟨hHFSQ, hCFSQ, hOFSQ⟩
#print axioms cert_HCO_FSQ

theorem cert_HCO_LSQ (n : B) : H n (Q (S (L n))) ∧ C (Q (S (L n))) ∧ O (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSQ : H n (Q (S (L n))) := r04 hGLS
  have hWLSQ : W (Q (S (L n))) := r25 (S (L n))
  have hCLSQ : C (Q (S (L n))) := r26 hWLSQ
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  have hOLSQ : O (Q (S (L n))) := r22 hOLS
  exact ⟨hHLSQ, hCLSQ, hOLSQ⟩
#print axioms cert_HCO_LSQ

theorem cert_HC_D (n : B) : H n (D n) ∧ C (D n) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hED : E (D n) := r17 n
  have hCD : C (D n) := r27 hED hHD
  exact ⟨hHD, hCD⟩
#print axioms cert_HC_D

theorem cert_HC_DD (n : B) : H n (D (D n)) ∧ C (D (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hEDD : E (D (D n)) := r17 (D n)
  have hCDD : C (D (D n)) := r27 hEDD hHDD
  exact ⟨hHDD, hCDD⟩
#print axioms cert_HC_DD

theorem cert_HC_DDD (n : B) : H n (D (D (D n))) ∧ C (D (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDD : H n (D (D (D n))) := r03 hGDD
  have hEDDD : E (D (D (D n))) := r17 (D (D n))
  have hCDDD : C (D (D (D n))) := r27 hEDDD hHDDD
  exact ⟨hHDDD, hCDDD⟩
#print axioms cert_HC_DDD

theorem cert_HC_DDF (n : B) : H n (F (D (D n))) ∧ C (F (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDF : H n (F (D (D n))) := r07 hHDD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hMDDF : M n (F (D (D n))) := r10 hGDD
  have hEDDF : E (F (D (D n))) := r18 hMDDF
  have hCDDF : C (F (D (D n))) := r27 hEDDF hHDDF
  exact ⟨hHDDF, hCDDF⟩
#print axioms cert_HC_DDF

theorem cert_HC_DDL (n : B) : H n (L (D (D n))) ∧ C (L (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDL : H n (L (D (D n))) := r08 hHDD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hMDDL : M n (L (D (D n))) := r11 hGDD
  have hEDDL : E (L (D (D n))) := r18 hMDDL
  have hCDDL : C (L (D (D n))) := r27 hEDDL hHDDL
  exact ⟨hHDDL, hCDDL⟩
#print axioms cert_HC_DDL

theorem cert_HC_DDQ (n : B) : H n (Q (D (D n))) ∧ C (Q (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDQ : H n (Q (D (D n))) := r04 hGDD
  have hWDDQ : W (Q (D (D n))) := r25 (D (D n))
  have hCDDQ : C (Q (D (D n))) := r26 hWDDQ
  exact ⟨hHDDQ, hCDDQ⟩
#print axioms cert_HC_DDQ

theorem cert_HC_DF (n : B) : H n (F (D n)) ∧ C (F (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hGD : G n (D n) := r09 hHD
  have hMDF : M n (F (D n)) := r10 hGD
  have hEDF : E (F (D n)) := r18 hMDF
  have hCDF : C (F (D n)) := r27 hEDF hHDF
  exact ⟨hHDF, hCDF⟩
#print axioms cert_HC_DF

theorem cert_HC_DFD (n : B) : H n (D (F (D n))) ∧ C (D (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFD : H n (D (F (D n))) := r03 hGDF
  have hEDFD : E (D (F (D n))) := r17 (F (D n))
  have hCDFD : C (D (F (D n))) := r27 hEDFD hHDFD
  exact ⟨hHDFD, hCDFD⟩
#print axioms cert_HC_DFD

theorem cert_HC_DFF (n : B) : H n (F (F (D n))) ∧ C (F (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFF : H n (F (F (D n))) := r07 hHDF
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hMDFF : M n (F (F (D n))) := r10 hGDF
  have hEDFF : E (F (F (D n))) := r18 hMDFF
  have hCDFF : C (F (F (D n))) := r27 hEDFF hHDFF
  exact ⟨hHDFF, hCDFF⟩
#print axioms cert_HC_DFF

theorem cert_HC_DFL (n : B) : H n (L (F (D n))) ∧ C (L (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFL : H n (L (F (D n))) := r08 hHDF
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hMDFL : M n (L (F (D n))) := r11 hGDF
  have hEDFL : E (L (F (D n))) := r18 hMDFL
  have hCDFL : C (L (F (D n))) := r27 hEDFL hHDFL
  exact ⟨hHDFL, hCDFL⟩
#print axioms cert_HC_DFL

theorem cert_HC_DFQ (n : B) : H n (Q (F (D n))) ∧ C (Q (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFQ : H n (Q (F (D n))) := r04 hGDF
  have hWDFQ : W (Q (F (D n))) := r25 (F (D n))
  have hCDFQ : C (Q (F (D n))) := r26 hWDFQ
  exact ⟨hHDFQ, hCDFQ⟩
#print axioms cert_HC_DFQ

theorem cert_HC_DL (n : B) : H n (L (D n)) ∧ C (L (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hGD : G n (D n) := r09 hHD
  have hMDL : M n (L (D n)) := r11 hGD
  have hEDL : E (L (D n)) := r18 hMDL
  have hCDL : C (L (D n)) := r27 hEDL hHDL
  exact ⟨hHDL, hCDL⟩
#print axioms cert_HC_DL

theorem cert_HC_DLD (n : B) : H n (D (L (D n))) ∧ C (D (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLD : H n (D (L (D n))) := r03 hGDL
  have hEDLD : E (D (L (D n))) := r17 (L (D n))
  have hCDLD : C (D (L (D n))) := r27 hEDLD hHDLD
  exact ⟨hHDLD, hCDLD⟩
#print axioms cert_HC_DLD

theorem cert_HC_DLF (n : B) : H n (F (L (D n))) ∧ C (F (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLF : H n (F (L (D n))) := r07 hHDL
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hMDLF : M n (F (L (D n))) := r10 hGDL
  have hEDLF : E (F (L (D n))) := r18 hMDLF
  have hCDLF : C (F (L (D n))) := r27 hEDLF hHDLF
  exact ⟨hHDLF, hCDLF⟩
#print axioms cert_HC_DLF

theorem cert_HC_DLL (n : B) : H n (L (L (D n))) ∧ C (L (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLL : H n (L (L (D n))) := r08 hHDL
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hMDLL : M n (L (L (D n))) := r11 hGDL
  have hEDLL : E (L (L (D n))) := r18 hMDLL
  have hCDLL : C (L (L (D n))) := r27 hEDLL hHDLL
  exact ⟨hHDLL, hCDLL⟩
#print axioms cert_HC_DLL

theorem cert_HC_DLQ (n : B) : H n (Q (L (D n))) ∧ C (Q (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLQ : H n (Q (L (D n))) := r04 hGDL
  have hWDLQ : W (Q (L (D n))) := r25 (L (D n))
  have hCDLQ : C (Q (L (D n))) := r26 hWDLQ
  exact ⟨hHDLQ, hCDLQ⟩
#print axioms cert_HC_DLQ

theorem cert_HC_DQ (n : B) : H n (Q (D n)) ∧ C (Q (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hWDQ : W (Q (D n)) := r25 (D n)
  have hCDQ : C (Q (D n)) := r26 hWDQ
  exact ⟨hHDQ, hCDQ⟩
#print axioms cert_HC_DQ

theorem cert_HC_DQD (n : B) : H n (D (Q (D n))) ∧ C (D (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQD : H n (D (Q (D n))) := r03 hGDQ
  have hEDQD : E (D (Q (D n))) := r17 (Q (D n))
  have hCDQD : C (D (Q (D n))) := r27 hEDQD hHDQD
  exact ⟨hHDQD, hCDQD⟩
#print axioms cert_HC_DQD

theorem cert_HC_DQF (n : B) : H n (F (Q (D n))) ∧ C (F (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQF : H n (F (Q (D n))) := r07 hHDQ
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hMDQF : M n (F (Q (D n))) := r10 hGDQ
  have hEDQF : E (F (Q (D n))) := r18 hMDQF
  have hCDQF : C (F (Q (D n))) := r27 hEDQF hHDQF
  exact ⟨hHDQF, hCDQF⟩
#print axioms cert_HC_DQF

theorem cert_HC_DQL (n : B) : H n (L (Q (D n))) ∧ C (L (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQL : H n (L (Q (D n))) := r08 hHDQ
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hMDQL : M n (L (Q (D n))) := r11 hGDQ
  have hEDQL : E (L (Q (D n))) := r18 hMDQL
  have hCDQL : C (L (Q (D n))) := r27 hEDQL hHDQL
  exact ⟨hHDQL, hCDQL⟩
#print axioms cert_HC_DQL

theorem cert_HC_DQQ (n : B) : H n (Q (Q (D n))) ∧ C (Q (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQQ : H n (Q (Q (D n))) := r04 hGDQ
  have hWDQQ : W (Q (Q (D n))) := r25 (Q (D n))
  have hCDQQ : C (Q (Q (D n))) := r26 hWDQQ
  exact ⟨hHDQQ, hCDQQ⟩
#print axioms cert_HC_DQQ

theorem cert_HC_DSD (n : B) : H n (D (S (D n))) ∧ C (D (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSD : H n (D (S (D n))) := r03 hGDS
  have hEDSD : E (D (S (D n))) := r17 (S (D n))
  have hCDSD : C (D (S (D n))) := r27 hEDSD hHDSD
  exact ⟨hHDSD, hCDSD⟩
#print axioms cert_HC_DSD

theorem cert_HC_DSF (n : B) : H n (F (S (D n))) ∧ C (F (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSF : H n (F (S (D n))) := r07 hHDS
  have hGDS : G n (S (D n)) := r09 hHDS
  have hMDSF : M n (F (S (D n))) := r10 hGDS
  have hEDSF : E (F (S (D n))) := r18 hMDSF
  have hCDSF : C (F (S (D n))) := r27 hEDSF hHDSF
  exact ⟨hHDSF, hCDSF⟩
#print axioms cert_HC_DSF

theorem cert_HC_DSL (n : B) : H n (L (S (D n))) ∧ C (L (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSL : H n (L (S (D n))) := r08 hHDS
  have hGDS : G n (S (D n)) := r09 hHDS
  have hMDSL : M n (L (S (D n))) := r11 hGDS
  have hEDSL : E (L (S (D n))) := r18 hMDSL
  have hCDSL : C (L (S (D n))) := r27 hEDSL hHDSL
  exact ⟨hHDSL, hCDSL⟩
#print axioms cert_HC_DSL

theorem cert_HC_DSQ (n : B) : H n (Q (S (D n))) ∧ C (Q (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSQ : H n (Q (S (D n))) := r04 hGDS
  have hWDSQ : W (Q (S (D n))) := r25 (S (D n))
  have hCDSQ : C (Q (S (D n))) := r26 hWDSQ
  exact ⟨hHDSQ, hCDSQ⟩
#print axioms cert_HC_DSQ

theorem cert_HC_DSS (n : B) : H n (S (S (D n))) ∧ C (S (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSS : H n (S (S (D n))) := r02 hGDS
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  have hEDSS : E (S (S (D n))) := r20 hODS
  have hCDSS : C (S (S (D n))) := r27 hEDSS hHDSS
  exact ⟨hHDSS, hCDSS⟩
#print axioms cert_HC_DSS

theorem cert_HC_FD (n : B) : H n (D (F n)) ∧ C (D (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hEFD : E (D (F n)) := r17 (F n)
  have hCFD : C (D (F n)) := r27 hEFD hHFD
  exact ⟨hHFD, hCFD⟩
#print axioms cert_HC_FD

theorem cert_HC_FDD (n : B) : H n (D (D (F n))) ∧ C (D (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDD : H n (D (D (F n))) := r03 hGFD
  have hEFDD : E (D (D (F n))) := r17 (D (F n))
  have hCFDD : C (D (D (F n))) := r27 hEFDD hHFDD
  exact ⟨hHFDD, hCFDD⟩
#print axioms cert_HC_FDD

theorem cert_HC_FDF (n : B) : H n (F (D (F n))) ∧ C (F (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDF : H n (F (D (F n))) := r07 hHFD
  have hGFD : G n (D (F n)) := r09 hHFD
  have hMFDF : M n (F (D (F n))) := r10 hGFD
  have hEFDF : E (F (D (F n))) := r18 hMFDF
  have hCFDF : C (F (D (F n))) := r27 hEFDF hHFDF
  exact ⟨hHFDF, hCFDF⟩
#print axioms cert_HC_FDF

theorem cert_HC_FDL (n : B) : H n (L (D (F n))) ∧ C (L (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDL : H n (L (D (F n))) := r08 hHFD
  have hGFD : G n (D (F n)) := r09 hHFD
  have hMFDL : M n (L (D (F n))) := r11 hGFD
  have hEFDL : E (L (D (F n))) := r18 hMFDL
  have hCFDL : C (L (D (F n))) := r27 hEFDL hHFDL
  exact ⟨hHFDL, hCFDL⟩
#print axioms cert_HC_FDL

theorem cert_HC_FDQ (n : B) : H n (Q (D (F n))) ∧ C (Q (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDQ : H n (Q (D (F n))) := r04 hGFD
  have hWFDQ : W (Q (D (F n))) := r25 (D (F n))
  have hCFDQ : C (Q (D (F n))) := r26 hWFDQ
  exact ⟨hHFDQ, hCFDQ⟩
#print axioms cert_HC_FDQ

theorem cert_HC_FFD (n : B) : H n (D (F (F n))) ∧ C (D (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFD : H n (D (F (F n))) := r03 hGFF
  have hEFFD : E (D (F (F n))) := r17 (F (F n))
  have hCFFD : C (D (F (F n))) := r27 hEFFD hHFFD
  exact ⟨hHFFD, hCFFD⟩
#print axioms cert_HC_FFD

theorem cert_HC_FFQ (n : B) : H n (Q (F (F n))) ∧ C (Q (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFQ : H n (Q (F (F n))) := r04 hGFF
  have hWFFQ : W (Q (F (F n))) := r25 (F (F n))
  have hCFFQ : C (Q (F (F n))) := r26 hWFFQ
  exact ⟨hHFFQ, hCFFQ⟩
#print axioms cert_HC_FFQ

theorem cert_HC_FLD (n : B) : H n (D (L (F n))) ∧ C (D (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLD : H n (D (L (F n))) := r03 hGFL
  have hEFLD : E (D (L (F n))) := r17 (L (F n))
  have hCFLD : C (D (L (F n))) := r27 hEFLD hHFLD
  exact ⟨hHFLD, hCFLD⟩
#print axioms cert_HC_FLD

theorem cert_HC_FLQ (n : B) : H n (Q (L (F n))) ∧ C (Q (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLQ : H n (Q (L (F n))) := r04 hGFL
  have hWFLQ : W (Q (L (F n))) := r25 (L (F n))
  have hCFLQ : C (Q (L (F n))) := r26 hWFLQ
  exact ⟨hHFLQ, hCFLQ⟩
#print axioms cert_HC_FLQ

theorem cert_HC_FQ (n : B) : H n (Q (F n)) ∧ C (Q (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hWFQ : W (Q (F n)) := r25 (F n)
  have hCFQ : C (Q (F n)) := r26 hWFQ
  exact ⟨hHFQ, hCFQ⟩
#print axioms cert_HC_FQ

theorem cert_HC_FQD (n : B) : H n (D (Q (F n))) ∧ C (D (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQD : H n (D (Q (F n))) := r03 hGFQ
  have hEFQD : E (D (Q (F n))) := r17 (Q (F n))
  have hCFQD : C (D (Q (F n))) := r27 hEFQD hHFQD
  exact ⟨hHFQD, hCFQD⟩
#print axioms cert_HC_FQD

theorem cert_HC_FQF (n : B) : H n (F (Q (F n))) ∧ C (F (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQF : H n (F (Q (F n))) := r07 hHFQ
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hMFQF : M n (F (Q (F n))) := r10 hGFQ
  have hEFQF : E (F (Q (F n))) := r18 hMFQF
  have hCFQF : C (F (Q (F n))) := r27 hEFQF hHFQF
  exact ⟨hHFQF, hCFQF⟩
#print axioms cert_HC_FQF

theorem cert_HC_FQL (n : B) : H n (L (Q (F n))) ∧ C (L (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQL : H n (L (Q (F n))) := r08 hHFQ
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hMFQL : M n (L (Q (F n))) := r11 hGFQ
  have hEFQL : E (L (Q (F n))) := r18 hMFQL
  have hCFQL : C (L (Q (F n))) := r27 hEFQL hHFQL
  exact ⟨hHFQL, hCFQL⟩
#print axioms cert_HC_FQL

theorem cert_HC_FQQ (n : B) : H n (Q (Q (F n))) ∧ C (Q (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQQ : H n (Q (Q (F n))) := r04 hGFQ
  have hWFQQ : W (Q (Q (F n))) := r25 (Q (F n))
  have hCFQQ : C (Q (Q (F n))) := r26 hWFQQ
  exact ⟨hHFQQ, hCFQQ⟩
#print axioms cert_HC_FQQ

theorem cert_HC_FSD (n : B) : H n (D (S (F n))) ∧ C (D (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSD : H n (D (S (F n))) := r03 hGFS
  have hEFSD : E (D (S (F n))) := r17 (S (F n))
  have hCFSD : C (D (S (F n))) := r27 hEFSD hHFSD
  exact ⟨hHFSD, hCFSD⟩
#print axioms cert_HC_FSD

theorem cert_HC_FSF (n : B) : H n (F (S (F n))) ∧ C (F (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSF : H n (F (S (F n))) := r07 hHFS
  have hGFS : G n (S (F n)) := r09 hHFS
  have hMFSF : M n (F (S (F n))) := r10 hGFS
  have hEFSF : E (F (S (F n))) := r18 hMFSF
  have hCFSF : C (F (S (F n))) := r27 hEFSF hHFSF
  exact ⟨hHFSF, hCFSF⟩
#print axioms cert_HC_FSF

theorem cert_HC_FSL (n : B) : H n (L (S (F n))) ∧ C (L (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSL : H n (L (S (F n))) := r08 hHFS
  have hGFS : G n (S (F n)) := r09 hHFS
  have hMFSL : M n (L (S (F n))) := r11 hGFS
  have hEFSL : E (L (S (F n))) := r18 hMFSL
  have hCFSL : C (L (S (F n))) := r27 hEFSL hHFSL
  exact ⟨hHFSL, hCFSL⟩
#print axioms cert_HC_FSL

theorem cert_HC_FSQ (n : B) : H n (Q (S (F n))) ∧ C (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSQ : H n (Q (S (F n))) := r04 hGFS
  have hWFSQ : W (Q (S (F n))) := r25 (S (F n))
  have hCFSQ : C (Q (S (F n))) := r26 hWFSQ
  exact ⟨hHFSQ, hCFSQ⟩
#print axioms cert_HC_FSQ

theorem cert_HC_FSS (n : B) : H n (S (S (F n))) ∧ C (S (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSS : H n (S (S (F n))) := r02 hGFS
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  have hEFSS : E (S (S (F n))) := r20 hOFS
  have hCFSS : C (S (S (F n))) := r27 hEFSS hHFSS
  exact ⟨hHFSS, hCFSS⟩
#print axioms cert_HC_FSS

theorem cert_HC_LD (n : B) : H n (D (L n)) ∧ C (D (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hELD : E (D (L n)) := r17 (L n)
  have hCLD : C (D (L n)) := r27 hELD hHLD
  exact ⟨hHLD, hCLD⟩
#print axioms cert_HC_LD

theorem cert_HC_LDD (n : B) : H n (D (D (L n))) ∧ C (D (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDD : H n (D (D (L n))) := r03 hGLD
  have hELDD : E (D (D (L n))) := r17 (D (L n))
  have hCLDD : C (D (D (L n))) := r27 hELDD hHLDD
  exact ⟨hHLDD, hCLDD⟩
#print axioms cert_HC_LDD

theorem cert_HC_LDF (n : B) : H n (F (D (L n))) ∧ C (F (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDF : H n (F (D (L n))) := r07 hHLD
  have hGLD : G n (D (L n)) := r09 hHLD
  have hMLDF : M n (F (D (L n))) := r10 hGLD
  have hELDF : E (F (D (L n))) := r18 hMLDF
  have hCLDF : C (F (D (L n))) := r27 hELDF hHLDF
  exact ⟨hHLDF, hCLDF⟩
#print axioms cert_HC_LDF

theorem cert_HC_LDL (n : B) : H n (L (D (L n))) ∧ C (L (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDL : H n (L (D (L n))) := r08 hHLD
  have hGLD : G n (D (L n)) := r09 hHLD
  have hMLDL : M n (L (D (L n))) := r11 hGLD
  have hELDL : E (L (D (L n))) := r18 hMLDL
  have hCLDL : C (L (D (L n))) := r27 hELDL hHLDL
  exact ⟨hHLDL, hCLDL⟩
#print axioms cert_HC_LDL

theorem cert_HC_LDQ (n : B) : H n (Q (D (L n))) ∧ C (Q (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDQ : H n (Q (D (L n))) := r04 hGLD
  have hWLDQ : W (Q (D (L n))) := r25 (D (L n))
  have hCLDQ : C (Q (D (L n))) := r26 hWLDQ
  exact ⟨hHLDQ, hCLDQ⟩
#print axioms cert_HC_LDQ

theorem cert_HC_LFD (n : B) : H n (D (F (L n))) ∧ C (D (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFD : H n (D (F (L n))) := r03 hGLF
  have hELFD : E (D (F (L n))) := r17 (F (L n))
  have hCLFD : C (D (F (L n))) := r27 hELFD hHLFD
  exact ⟨hHLFD, hCLFD⟩
#print axioms cert_HC_LFD

theorem cert_HC_LFQ (n : B) : H n (Q (F (L n))) ∧ C (Q (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFQ : H n (Q (F (L n))) := r04 hGLF
  have hWLFQ : W (Q (F (L n))) := r25 (F (L n))
  have hCLFQ : C (Q (F (L n))) := r26 hWLFQ
  exact ⟨hHLFQ, hCLFQ⟩
#print axioms cert_HC_LFQ

theorem cert_HC_LLD (n : B) : H n (D (L (L n))) ∧ C (D (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLD : H n (D (L (L n))) := r03 hGLL
  have hELLD : E (D (L (L n))) := r17 (L (L n))
  have hCLLD : C (D (L (L n))) := r27 hELLD hHLLD
  exact ⟨hHLLD, hCLLD⟩
#print axioms cert_HC_LLD

theorem cert_HC_LLQ (n : B) : H n (Q (L (L n))) ∧ C (Q (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLQ : H n (Q (L (L n))) := r04 hGLL
  have hWLLQ : W (Q (L (L n))) := r25 (L (L n))
  have hCLLQ : C (Q (L (L n))) := r26 hWLLQ
  exact ⟨hHLLQ, hCLLQ⟩
#print axioms cert_HC_LLQ

theorem cert_HC_LQ (n : B) : H n (Q (L n)) ∧ C (Q (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hWLQ : W (Q (L n)) := r25 (L n)
  have hCLQ : C (Q (L n)) := r26 hWLQ
  exact ⟨hHLQ, hCLQ⟩
#print axioms cert_HC_LQ

theorem cert_HC_LQD (n : B) : H n (D (Q (L n))) ∧ C (D (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQD : H n (D (Q (L n))) := r03 hGLQ
  have hELQD : E (D (Q (L n))) := r17 (Q (L n))
  have hCLQD : C (D (Q (L n))) := r27 hELQD hHLQD
  exact ⟨hHLQD, hCLQD⟩
#print axioms cert_HC_LQD

theorem cert_HC_LQF (n : B) : H n (F (Q (L n))) ∧ C (F (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQF : H n (F (Q (L n))) := r07 hHLQ
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hMLQF : M n (F (Q (L n))) := r10 hGLQ
  have hELQF : E (F (Q (L n))) := r18 hMLQF
  have hCLQF : C (F (Q (L n))) := r27 hELQF hHLQF
  exact ⟨hHLQF, hCLQF⟩
#print axioms cert_HC_LQF

theorem cert_HC_LQL (n : B) : H n (L (Q (L n))) ∧ C (L (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQL : H n (L (Q (L n))) := r08 hHLQ
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hMLQL : M n (L (Q (L n))) := r11 hGLQ
  have hELQL : E (L (Q (L n))) := r18 hMLQL
  have hCLQL : C (L (Q (L n))) := r27 hELQL hHLQL
  exact ⟨hHLQL, hCLQL⟩
#print axioms cert_HC_LQL

theorem cert_HC_LQQ (n : B) : H n (Q (Q (L n))) ∧ C (Q (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQQ : H n (Q (Q (L n))) := r04 hGLQ
  have hWLQQ : W (Q (Q (L n))) := r25 (Q (L n))
  have hCLQQ : C (Q (Q (L n))) := r26 hWLQQ
  exact ⟨hHLQQ, hCLQQ⟩
#print axioms cert_HC_LQQ

theorem cert_HC_LSD (n : B) : H n (D (S (L n))) ∧ C (D (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSD : H n (D (S (L n))) := r03 hGLS
  have hELSD : E (D (S (L n))) := r17 (S (L n))
  have hCLSD : C (D (S (L n))) := r27 hELSD hHLSD
  exact ⟨hHLSD, hCLSD⟩
#print axioms cert_HC_LSD

theorem cert_HC_LSF (n : B) : H n (F (S (L n))) ∧ C (F (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSF : H n (F (S (L n))) := r07 hHLS
  have hGLS : G n (S (L n)) := r09 hHLS
  have hMLSF : M n (F (S (L n))) := r10 hGLS
  have hELSF : E (F (S (L n))) := r18 hMLSF
  have hCLSF : C (F (S (L n))) := r27 hELSF hHLSF
  exact ⟨hHLSF, hCLSF⟩
#print axioms cert_HC_LSF

theorem cert_HC_LSL (n : B) : H n (L (S (L n))) ∧ C (L (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSL : H n (L (S (L n))) := r08 hHLS
  have hGLS : G n (S (L n)) := r09 hHLS
  have hMLSL : M n (L (S (L n))) := r11 hGLS
  have hELSL : E (L (S (L n))) := r18 hMLSL
  have hCLSL : C (L (S (L n))) := r27 hELSL hHLSL
  exact ⟨hHLSL, hCLSL⟩
#print axioms cert_HC_LSL

theorem cert_HC_LSQ (n : B) : H n (Q (S (L n))) ∧ C (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSQ : H n (Q (S (L n))) := r04 hGLS
  have hWLSQ : W (Q (S (L n))) := r25 (S (L n))
  have hCLSQ : C (Q (S (L n))) := r26 hWLSQ
  exact ⟨hHLSQ, hCLSQ⟩
#print axioms cert_HC_LSQ

theorem cert_HC_LSS (n : B) : H n (S (S (L n))) ∧ C (S (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSS : H n (S (S (L n))) := r02 hGLS
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  have hELSS : E (S (S (L n))) := r20 hOLS
  have hCLSS : C (S (S (L n))) := r27 hELSS hHLSS
  exact ⟨hHLSS, hCLSS⟩
#print axioms cert_HC_LSS

theorem cert_HC_Q (n : B) : H n (Q n) ∧ C (Q n) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hWQ : W (Q n) := r25 n
  have hCQ : C (Q n) := r26 hWQ
  exact ⟨hHQ, hCQ⟩
#print axioms cert_HC_Q

theorem cert_HC_QD (n : B) : H n (D (Q n)) ∧ C (D (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hEQD : E (D (Q n)) := r17 (Q n)
  have hCQD : C (D (Q n)) := r27 hEQD hHQD
  exact ⟨hHQD, hCQD⟩
#print axioms cert_HC_QD

theorem cert_HC_QDD (n : B) : H n (D (D (Q n))) ∧ C (D (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDD : H n (D (D (Q n))) := r03 hGQD
  have hEQDD : E (D (D (Q n))) := r17 (D (Q n))
  have hCQDD : C (D (D (Q n))) := r27 hEQDD hHQDD
  exact ⟨hHQDD, hCQDD⟩
#print axioms cert_HC_QDD

theorem cert_HC_QDF (n : B) : H n (F (D (Q n))) ∧ C (F (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDF : H n (F (D (Q n))) := r07 hHQD
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hMQDF : M n (F (D (Q n))) := r10 hGQD
  have hEQDF : E (F (D (Q n))) := r18 hMQDF
  have hCQDF : C (F (D (Q n))) := r27 hEQDF hHQDF
  exact ⟨hHQDF, hCQDF⟩
#print axioms cert_HC_QDF

theorem cert_HC_QDL (n : B) : H n (L (D (Q n))) ∧ C (L (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDL : H n (L (D (Q n))) := r08 hHQD
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hMQDL : M n (L (D (Q n))) := r11 hGQD
  have hEQDL : E (L (D (Q n))) := r18 hMQDL
  have hCQDL : C (L (D (Q n))) := r27 hEQDL hHQDL
  exact ⟨hHQDL, hCQDL⟩
#print axioms cert_HC_QDL

theorem cert_HC_QDQ (n : B) : H n (Q (D (Q n))) ∧ C (Q (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDQ : H n (Q (D (Q n))) := r04 hGQD
  have hWQDQ : W (Q (D (Q n))) := r25 (D (Q n))
  have hCQDQ : C (Q (D (Q n))) := r26 hWQDQ
  exact ⟨hHQDQ, hCQDQ⟩
#print axioms cert_HC_QDQ

theorem cert_HC_QF (n : B) : H n (F (Q n)) ∧ C (F (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hGQ : G n (Q n) := r09 hHQ
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hEQF : E (F (Q n)) := r18 hMQF
  have hCQF : C (F (Q n)) := r27 hEQF hHQF
  exact ⟨hHQF, hCQF⟩
#print axioms cert_HC_QF

theorem cert_HC_QFD (n : B) : H n (D (F (Q n))) ∧ C (D (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFD : H n (D (F (Q n))) := r03 hGQF
  have hEQFD : E (D (F (Q n))) := r17 (F (Q n))
  have hCQFD : C (D (F (Q n))) := r27 hEQFD hHQFD
  exact ⟨hHQFD, hCQFD⟩
#print axioms cert_HC_QFD

theorem cert_HC_QFF (n : B) : H n (F (F (Q n))) ∧ C (F (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFF : H n (F (F (Q n))) := r07 hHQF
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hMQFF : M n (F (F (Q n))) := r10 hGQF
  have hEQFF : E (F (F (Q n))) := r18 hMQFF
  have hCQFF : C (F (F (Q n))) := r27 hEQFF hHQFF
  exact ⟨hHQFF, hCQFF⟩
#print axioms cert_HC_QFF

theorem cert_HC_QFL (n : B) : H n (L (F (Q n))) ∧ C (L (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFL : H n (L (F (Q n))) := r08 hHQF
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hMQFL : M n (L (F (Q n))) := r11 hGQF
  have hEQFL : E (L (F (Q n))) := r18 hMQFL
  have hCQFL : C (L (F (Q n))) := r27 hEQFL hHQFL
  exact ⟨hHQFL, hCQFL⟩
#print axioms cert_HC_QFL

theorem cert_HC_QFQ (n : B) : H n (Q (F (Q n))) ∧ C (Q (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFQ : H n (Q (F (Q n))) := r04 hGQF
  have hWQFQ : W (Q (F (Q n))) := r25 (F (Q n))
  have hCQFQ : C (Q (F (Q n))) := r26 hWQFQ
  exact ⟨hHQFQ, hCQFQ⟩
#print axioms cert_HC_QFQ

theorem cert_HC_QL (n : B) : H n (L (Q n)) ∧ C (L (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hGQ : G n (Q n) := r09 hHQ
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hEQL : E (L (Q n)) := r18 hMQL
  have hCQL : C (L (Q n)) := r27 hEQL hHQL
  exact ⟨hHQL, hCQL⟩
#print axioms cert_HC_QL

theorem cert_HC_QLD (n : B) : H n (D (L (Q n))) ∧ C (D (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLD : H n (D (L (Q n))) := r03 hGQL
  have hEQLD : E (D (L (Q n))) := r17 (L (Q n))
  have hCQLD : C (D (L (Q n))) := r27 hEQLD hHQLD
  exact ⟨hHQLD, hCQLD⟩
#print axioms cert_HC_QLD

theorem cert_HC_QLF (n : B) : H n (F (L (Q n))) ∧ C (F (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLF : H n (F (L (Q n))) := r07 hHQL
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hMQLF : M n (F (L (Q n))) := r10 hGQL
  have hEQLF : E (F (L (Q n))) := r18 hMQLF
  have hCQLF : C (F (L (Q n))) := r27 hEQLF hHQLF
  exact ⟨hHQLF, hCQLF⟩
#print axioms cert_HC_QLF

theorem cert_HC_QLL (n : B) : H n (L (L (Q n))) ∧ C (L (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLL : H n (L (L (Q n))) := r08 hHQL
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hMQLL : M n (L (L (Q n))) := r11 hGQL
  have hEQLL : E (L (L (Q n))) := r18 hMQLL
  have hCQLL : C (L (L (Q n))) := r27 hEQLL hHQLL
  exact ⟨hHQLL, hCQLL⟩
#print axioms cert_HC_QLL

theorem cert_HC_QLQ (n : B) : H n (Q (L (Q n))) ∧ C (Q (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLQ : H n (Q (L (Q n))) := r04 hGQL
  have hWQLQ : W (Q (L (Q n))) := r25 (L (Q n))
  have hCQLQ : C (Q (L (Q n))) := r26 hWQLQ
  exact ⟨hHQLQ, hCQLQ⟩
#print axioms cert_HC_QLQ

theorem cert_HC_QQ (n : B) : H n (Q (Q n)) ∧ C (Q (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hWQQ : W (Q (Q n)) := r25 (Q n)
  have hCQQ : C (Q (Q n)) := r26 hWQQ
  exact ⟨hHQQ, hCQQ⟩
#print axioms cert_HC_QQ

theorem cert_HC_QQD (n : B) : H n (D (Q (Q n))) ∧ C (D (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQD : H n (D (Q (Q n))) := r03 hGQQ
  have hEQQD : E (D (Q (Q n))) := r17 (Q (Q n))
  have hCQQD : C (D (Q (Q n))) := r27 hEQQD hHQQD
  exact ⟨hHQQD, hCQQD⟩
#print axioms cert_HC_QQD

theorem cert_HC_QQF (n : B) : H n (F (Q (Q n))) ∧ C (F (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQF : H n (F (Q (Q n))) := r07 hHQQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hMQQF : M n (F (Q (Q n))) := r10 hGQQ
  have hEQQF : E (F (Q (Q n))) := r18 hMQQF
  have hCQQF : C (F (Q (Q n))) := r27 hEQQF hHQQF
  exact ⟨hHQQF, hCQQF⟩
#print axioms cert_HC_QQF

theorem cert_HC_QQL (n : B) : H n (L (Q (Q n))) ∧ C (L (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQL : H n (L (Q (Q n))) := r08 hHQQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hMQQL : M n (L (Q (Q n))) := r11 hGQQ
  have hEQQL : E (L (Q (Q n))) := r18 hMQQL
  have hCQQL : C (L (Q (Q n))) := r27 hEQQL hHQQL
  exact ⟨hHQQL, hCQQL⟩
#print axioms cert_HC_QQL

theorem cert_HC_QQQ (n : B) : H n (Q (Q (Q n))) ∧ C (Q (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQQ : H n (Q (Q (Q n))) := r04 hGQQ
  have hWQQQ : W (Q (Q (Q n))) := r25 (Q (Q n))
  have hCQQQ : C (Q (Q (Q n))) := r26 hWQQQ
  exact ⟨hHQQQ, hCQQQ⟩
#print axioms cert_HC_QQQ

theorem cert_HC_QSD (n : B) : H n (D (S (Q n))) ∧ C (D (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSD : H n (D (S (Q n))) := r03 hGQS
  have hEQSD : E (D (S (Q n))) := r17 (S (Q n))
  have hCQSD : C (D (S (Q n))) := r27 hEQSD hHQSD
  exact ⟨hHQSD, hCQSD⟩
#print axioms cert_HC_QSD

theorem cert_HC_QSF (n : B) : H n (F (S (Q n))) ∧ C (F (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSF : H n (F (S (Q n))) := r07 hHQS
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hMQSF : M n (F (S (Q n))) := r10 hGQS
  have hEQSF : E (F (S (Q n))) := r18 hMQSF
  have hCQSF : C (F (S (Q n))) := r27 hEQSF hHQSF
  exact ⟨hHQSF, hCQSF⟩
#print axioms cert_HC_QSF

theorem cert_HC_QSL (n : B) : H n (L (S (Q n))) ∧ C (L (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSL : H n (L (S (Q n))) := r08 hHQS
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hMQSL : M n (L (S (Q n))) := r11 hGQS
  have hEQSL : E (L (S (Q n))) := r18 hMQSL
  have hCQSL : C (L (S (Q n))) := r27 hEQSL hHQSL
  exact ⟨hHQSL, hCQSL⟩
#print axioms cert_HC_QSL

theorem cert_HC_QSQ (n : B) : H n (Q (S (Q n))) ∧ C (Q (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSQ : H n (Q (S (Q n))) := r04 hGQS
  have hWQSQ : W (Q (S (Q n))) := r25 (S (Q n))
  have hCQSQ : C (Q (S (Q n))) := r26 hWQSQ
  exact ⟨hHQSQ, hCQSQ⟩
#print axioms cert_HC_QSQ

theorem cert_HC_SD (n : B) : H n (D (S n)) ∧ C (D (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hESD : E (D (S n)) := r17 (S n)
  have hCSD : C (D (S n)) := r27 hESD hHSD
  exact ⟨hHSD, hCSD⟩
#print axioms cert_HC_SD

theorem cert_HC_SDD (n : B) : H n (D (D (S n))) ∧ C (D (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDD : H n (D (D (S n))) := r03 hGSD
  have hESDD : E (D (D (S n))) := r17 (D (S n))
  have hCSDD : C (D (D (S n))) := r27 hESDD hHSDD
  exact ⟨hHSDD, hCSDD⟩
#print axioms cert_HC_SDD

theorem cert_HC_SDF (n : B) : H n (F (D (S n))) ∧ C (F (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDF : H n (F (D (S n))) := r07 hHSD
  have hGSD : G n (D (S n)) := r09 hHSD
  have hMSDF : M n (F (D (S n))) := r10 hGSD
  have hESDF : E (F (D (S n))) := r18 hMSDF
  have hCSDF : C (F (D (S n))) := r27 hESDF hHSDF
  exact ⟨hHSDF, hCSDF⟩
#print axioms cert_HC_SDF

theorem cert_HC_SDL (n : B) : H n (L (D (S n))) ∧ C (L (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDL : H n (L (D (S n))) := r08 hHSD
  have hGSD : G n (D (S n)) := r09 hHSD
  have hMSDL : M n (L (D (S n))) := r11 hGSD
  have hESDL : E (L (D (S n))) := r18 hMSDL
  have hCSDL : C (L (D (S n))) := r27 hESDL hHSDL
  exact ⟨hHSDL, hCSDL⟩
#print axioms cert_HC_SDL

theorem cert_HC_SDQ (n : B) : H n (Q (D (S n))) ∧ C (Q (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDQ : H n (Q (D (S n))) := r04 hGSD
  have hWSDQ : W (Q (D (S n))) := r25 (D (S n))
  have hCSDQ : C (Q (D (S n))) := r26 hWSDQ
  exact ⟨hHSDQ, hCSDQ⟩
#print axioms cert_HC_SDQ

theorem cert_HC_SF (n : B) : H n (F (S n)) ∧ C (F (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hGS : G n (S n) := r09 hHS
  have hMSF : M n (F (S n)) := r10 hGS
  have hESF : E (F (S n)) := r18 hMSF
  have hCSF : C (F (S n)) := r27 hESF hHSF
  exact ⟨hHSF, hCSF⟩
#print axioms cert_HC_SF

theorem cert_HC_SFD (n : B) : H n (D (F (S n))) ∧ C (D (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFD : H n (D (F (S n))) := r03 hGSF
  have hESFD : E (D (F (S n))) := r17 (F (S n))
  have hCSFD : C (D (F (S n))) := r27 hESFD hHSFD
  exact ⟨hHSFD, hCSFD⟩
#print axioms cert_HC_SFD

theorem cert_HC_SFF (n : B) : H n (F (F (S n))) ∧ C (F (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFF : H n (F (F (S n))) := r07 hHSF
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hMSFF : M n (F (F (S n))) := r10 hGSF
  have hESFF : E (F (F (S n))) := r18 hMSFF
  have hCSFF : C (F (F (S n))) := r27 hESFF hHSFF
  exact ⟨hHSFF, hCSFF⟩
#print axioms cert_HC_SFF

theorem cert_HC_SFL (n : B) : H n (L (F (S n))) ∧ C (L (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFL : H n (L (F (S n))) := r08 hHSF
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hMSFL : M n (L (F (S n))) := r11 hGSF
  have hESFL : E (L (F (S n))) := r18 hMSFL
  have hCSFL : C (L (F (S n))) := r27 hESFL hHSFL
  exact ⟨hHSFL, hCSFL⟩
#print axioms cert_HC_SFL

theorem cert_HC_SFQ (n : B) : H n (Q (F (S n))) ∧ C (Q (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFQ : H n (Q (F (S n))) := r04 hGSF
  have hWSFQ : W (Q (F (S n))) := r25 (F (S n))
  have hCSFQ : C (Q (F (S n))) := r26 hWSFQ
  exact ⟨hHSFQ, hCSFQ⟩
#print axioms cert_HC_SFQ

theorem cert_HC_SL (n : B) : H n (L (S n)) ∧ C (L (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hGS : G n (S n) := r09 hHS
  have hMSL : M n (L (S n)) := r11 hGS
  have hESL : E (L (S n)) := r18 hMSL
  have hCSL : C (L (S n)) := r27 hESL hHSL
  exact ⟨hHSL, hCSL⟩
#print axioms cert_HC_SL

theorem cert_HC_SLD (n : B) : H n (D (L (S n))) ∧ C (D (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLD : H n (D (L (S n))) := r03 hGSL
  have hESLD : E (D (L (S n))) := r17 (L (S n))
  have hCSLD : C (D (L (S n))) := r27 hESLD hHSLD
  exact ⟨hHSLD, hCSLD⟩
#print axioms cert_HC_SLD

theorem cert_HC_SLF (n : B) : H n (F (L (S n))) ∧ C (F (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLF : H n (F (L (S n))) := r07 hHSL
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hMSLF : M n (F (L (S n))) := r10 hGSL
  have hESLF : E (F (L (S n))) := r18 hMSLF
  have hCSLF : C (F (L (S n))) := r27 hESLF hHSLF
  exact ⟨hHSLF, hCSLF⟩
#print axioms cert_HC_SLF

theorem cert_HC_SLL (n : B) : H n (L (L (S n))) ∧ C (L (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLL : H n (L (L (S n))) := r08 hHSL
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hMSLL : M n (L (L (S n))) := r11 hGSL
  have hESLL : E (L (L (S n))) := r18 hMSLL
  have hCSLL : C (L (L (S n))) := r27 hESLL hHSLL
  exact ⟨hHSLL, hCSLL⟩
#print axioms cert_HC_SLL

theorem cert_HC_SLQ (n : B) : H n (Q (L (S n))) ∧ C (Q (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLQ : H n (Q (L (S n))) := r04 hGSL
  have hWSLQ : W (Q (L (S n))) := r25 (L (S n))
  have hCSLQ : C (Q (L (S n))) := r26 hWSLQ
  exact ⟨hHSLQ, hCSLQ⟩
#print axioms cert_HC_SLQ

theorem cert_HC_SQ (n : B) : H n (Q (S n)) ∧ C (Q (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hWSQ : W (Q (S n)) := r25 (S n)
  have hCSQ : C (Q (S n)) := r26 hWSQ
  exact ⟨hHSQ, hCSQ⟩
#print axioms cert_HC_SQ

theorem cert_HC_SQD (n : B) : H n (D (Q (S n))) ∧ C (D (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQD : H n (D (Q (S n))) := r03 hGSQ
  have hESQD : E (D (Q (S n))) := r17 (Q (S n))
  have hCSQD : C (D (Q (S n))) := r27 hESQD hHSQD
  exact ⟨hHSQD, hCSQD⟩
#print axioms cert_HC_SQD

theorem cert_HC_SQF (n : B) : H n (F (Q (S n))) ∧ C (F (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQF : H n (F (Q (S n))) := r07 hHSQ
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hMSQF : M n (F (Q (S n))) := r10 hGSQ
  have hESQF : E (F (Q (S n))) := r18 hMSQF
  have hCSQF : C (F (Q (S n))) := r27 hESQF hHSQF
  exact ⟨hHSQF, hCSQF⟩
#print axioms cert_HC_SQF

theorem cert_HC_SQL (n : B) : H n (L (Q (S n))) ∧ C (L (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQL : H n (L (Q (S n))) := r08 hHSQ
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hMSQL : M n (L (Q (S n))) := r11 hGSQ
  have hESQL : E (L (Q (S n))) := r18 hMSQL
  have hCSQL : C (L (Q (S n))) := r27 hESQL hHSQL
  exact ⟨hHSQL, hCSQL⟩
#print axioms cert_HC_SQL

theorem cert_HC_SQQ (n : B) : H n (Q (Q (S n))) ∧ C (Q (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQQ : H n (Q (Q (S n))) := r04 hGSQ
  have hWSQQ : W (Q (Q (S n))) := r25 (Q (S n))
  have hCSQQ : C (Q (Q (S n))) := r26 hWSQQ
  exact ⟨hHSQQ, hCSQQ⟩
#print axioms cert_HC_SQQ

theorem cert_HC_SSD (n : B) : H n (D (S (S n))) ∧ C (D (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSD : H n (D (S (S n))) := r03 hGSS
  have hESSD : E (D (S (S n))) := r17 (S (S n))
  have hCSSD : C (D (S (S n))) := r27 hESSD hHSSD
  exact ⟨hHSSD, hCSSD⟩
#print axioms cert_HC_SSD

theorem cert_HC_SSF (n : B) : H n (F (S (S n))) ∧ C (F (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSF : H n (F (S (S n))) := r07 hHSS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hMSSF : M n (F (S (S n))) := r10 hGSS
  have hESSF : E (F (S (S n))) := r18 hMSSF
  have hCSSF : C (F (S (S n))) := r27 hESSF hHSSF
  exact ⟨hHSSF, hCSSF⟩
#print axioms cert_HC_SSF

theorem cert_HC_SSL (n : B) : H n (L (S (S n))) ∧ C (L (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSL : H n (L (S (S n))) := r08 hHSS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hMSSL : M n (L (S (S n))) := r11 hGSS
  have hESSL : E (L (S (S n))) := r18 hMSSL
  have hCSSL : C (L (S (S n))) := r27 hESSL hHSSL
  exact ⟨hHSSL, hCSSL⟩
#print axioms cert_HC_SSL

theorem cert_HC_SSQ (n : B) : H n (Q (S (S n))) ∧ C (Q (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSQ : H n (Q (S (S n))) := r04 hGSS
  have hWSSQ : W (Q (S (S n))) := r25 (S (S n))
  have hCSSQ : C (Q (S (S n))) := r26 hWSSQ
  exact ⟨hHSSQ, hCSSQ⟩
#print axioms cert_HC_SSQ

theorem cert_HE_D (n : B) : H n (D n) ∧ E (D n) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hED : E (D n) := r17 n
  exact ⟨hHD, hED⟩
#print axioms cert_HE_D

theorem cert_HE_DD (n : B) : H n (D (D n)) ∧ E (D (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hEDD : E (D (D n)) := r17 (D n)
  exact ⟨hHDD, hEDD⟩
#print axioms cert_HE_DD

theorem cert_HE_DDD (n : B) : H n (D (D (D n))) ∧ E (D (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDD : H n (D (D (D n))) := r03 hGDD
  have hEDDD : E (D (D (D n))) := r17 (D (D n))
  exact ⟨hHDDD, hEDDD⟩
#print axioms cert_HE_DDD

theorem cert_HE_DDF (n : B) : H n (F (D (D n))) ∧ E (F (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDF : H n (F (D (D n))) := r07 hHDD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hMDDF : M n (F (D (D n))) := r10 hGDD
  have hEDDF : E (F (D (D n))) := r18 hMDDF
  exact ⟨hHDDF, hEDDF⟩
#print axioms cert_HE_DDF

theorem cert_HE_DDL (n : B) : H n (L (D (D n))) ∧ E (L (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDL : H n (L (D (D n))) := r08 hHDD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hMDDL : M n (L (D (D n))) := r11 hGDD
  have hEDDL : E (L (D (D n))) := r18 hMDDL
  exact ⟨hHDDL, hEDDL⟩
#print axioms cert_HE_DDL

theorem cert_HE_DDQ (n : B) : H n (Q (D (D n))) ∧ E (Q (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDQ : H n (Q (D (D n))) := r04 hGDD
  have hEDD : E (D (D n)) := r17 (D n)
  have hEDDQ : E (Q (D (D n))) := r21 hEDD
  exact ⟨hHDDQ, hEDDQ⟩
#print axioms cert_HE_DDQ

theorem cert_HE_DF (n : B) : H n (F (D n)) ∧ E (F (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hGD : G n (D n) := r09 hHD
  have hMDF : M n (F (D n)) := r10 hGD
  have hEDF : E (F (D n)) := r18 hMDF
  exact ⟨hHDF, hEDF⟩
#print axioms cert_HE_DF

theorem cert_HE_DFD (n : B) : H n (D (F (D n))) ∧ E (D (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFD : H n (D (F (D n))) := r03 hGDF
  have hEDFD : E (D (F (D n))) := r17 (F (D n))
  exact ⟨hHDFD, hEDFD⟩
#print axioms cert_HE_DFD

theorem cert_HE_DFF (n : B) : H n (F (F (D n))) ∧ E (F (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFF : H n (F (F (D n))) := r07 hHDF
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hMDFF : M n (F (F (D n))) := r10 hGDF
  have hEDFF : E (F (F (D n))) := r18 hMDFF
  exact ⟨hHDFF, hEDFF⟩
#print axioms cert_HE_DFF

theorem cert_HE_DFL (n : B) : H n (L (F (D n))) ∧ E (L (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFL : H n (L (F (D n))) := r08 hHDF
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hMDFL : M n (L (F (D n))) := r11 hGDF
  have hEDFL : E (L (F (D n))) := r18 hMDFL
  exact ⟨hHDFL, hEDFL⟩
#print axioms cert_HE_DFL

theorem cert_HE_DFQ (n : B) : H n (Q (F (D n))) ∧ E (Q (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFQ : H n (Q (F (D n))) := r04 hGDF
  have hMDF : M n (F (D n)) := r10 hGD
  have hMDFQ : M n (Q (F (D n))) := r13 hMDF
  have hEDFQ : E (Q (F (D n))) := r18 hMDFQ
  exact ⟨hHDFQ, hEDFQ⟩
#print axioms cert_HE_DFQ

theorem cert_HE_DL (n : B) : H n (L (D n)) ∧ E (L (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hGD : G n (D n) := r09 hHD
  have hMDL : M n (L (D n)) := r11 hGD
  have hEDL : E (L (D n)) := r18 hMDL
  exact ⟨hHDL, hEDL⟩
#print axioms cert_HE_DL

theorem cert_HE_DLD (n : B) : H n (D (L (D n))) ∧ E (D (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLD : H n (D (L (D n))) := r03 hGDL
  have hEDLD : E (D (L (D n))) := r17 (L (D n))
  exact ⟨hHDLD, hEDLD⟩
#print axioms cert_HE_DLD

theorem cert_HE_DLF (n : B) : H n (F (L (D n))) ∧ E (F (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLF : H n (F (L (D n))) := r07 hHDL
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hMDLF : M n (F (L (D n))) := r10 hGDL
  have hEDLF : E (F (L (D n))) := r18 hMDLF
  exact ⟨hHDLF, hEDLF⟩
#print axioms cert_HE_DLF

theorem cert_HE_DLL (n : B) : H n (L (L (D n))) ∧ E (L (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLL : H n (L (L (D n))) := r08 hHDL
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hMDLL : M n (L (L (D n))) := r11 hGDL
  have hEDLL : E (L (L (D n))) := r18 hMDLL
  exact ⟨hHDLL, hEDLL⟩
#print axioms cert_HE_DLL

theorem cert_HE_DLQ (n : B) : H n (Q (L (D n))) ∧ E (Q (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLQ : H n (Q (L (D n))) := r04 hGDL
  have hMDL : M n (L (D n)) := r11 hGD
  have hMDLQ : M n (Q (L (D n))) := r13 hMDL
  have hEDLQ : E (Q (L (D n))) := r18 hMDLQ
  exact ⟨hHDLQ, hEDLQ⟩
#print axioms cert_HE_DLQ

theorem cert_HE_DQ (n : B) : H n (Q (D n)) ∧ E (Q (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  exact ⟨hHDQ, hEDQ⟩
#print axioms cert_HE_DQ

theorem cert_HE_DQD (n : B) : H n (D (Q (D n))) ∧ E (D (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQD : H n (D (Q (D n))) := r03 hGDQ
  have hEDQD : E (D (Q (D n))) := r17 (Q (D n))
  exact ⟨hHDQD, hEDQD⟩
#print axioms cert_HE_DQD

theorem cert_HE_DQF (n : B) : H n (F (Q (D n))) ∧ E (F (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQF : H n (F (Q (D n))) := r07 hHDQ
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hMDQF : M n (F (Q (D n))) := r10 hGDQ
  have hEDQF : E (F (Q (D n))) := r18 hMDQF
  exact ⟨hHDQF, hEDQF⟩
#print axioms cert_HE_DQF

theorem cert_HE_DQL (n : B) : H n (L (Q (D n))) ∧ E (L (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQL : H n (L (Q (D n))) := r08 hHDQ
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hMDQL : M n (L (Q (D n))) := r11 hGDQ
  have hEDQL : E (L (Q (D n))) := r18 hMDQL
  exact ⟨hHDQL, hEDQL⟩
#print axioms cert_HE_DQL

theorem cert_HE_DQQ (n : B) : H n (Q (Q (D n))) ∧ E (Q (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQQ : H n (Q (Q (D n))) := r04 hGDQ
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  have hEDQQ : E (Q (Q (D n))) := r21 hEDQ
  exact ⟨hHDQQ, hEDQQ⟩
#print axioms cert_HE_DQQ

theorem cert_HE_DSD (n : B) : H n (D (S (D n))) ∧ E (D (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSD : H n (D (S (D n))) := r03 hGDS
  have hEDSD : E (D (S (D n))) := r17 (S (D n))
  exact ⟨hHDSD, hEDSD⟩
#print axioms cert_HE_DSD

theorem cert_HE_DSF (n : B) : H n (F (S (D n))) ∧ E (F (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSF : H n (F (S (D n))) := r07 hHDS
  have hGDS : G n (S (D n)) := r09 hHDS
  have hMDSF : M n (F (S (D n))) := r10 hGDS
  have hEDSF : E (F (S (D n))) := r18 hMDSF
  exact ⟨hHDSF, hEDSF⟩
#print axioms cert_HE_DSF

theorem cert_HE_DSL (n : B) : H n (L (S (D n))) ∧ E (L (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSL : H n (L (S (D n))) := r08 hHDS
  have hGDS : G n (S (D n)) := r09 hHDS
  have hMDSL : M n (L (S (D n))) := r11 hGDS
  have hEDSL : E (L (S (D n))) := r18 hMDSL
  exact ⟨hHDSL, hEDSL⟩
#print axioms cert_HE_DSL

theorem cert_HE_DSS (n : B) : H n (S (S (D n))) ∧ E (S (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSS : H n (S (S (D n))) := r02 hGDS
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  have hEDSS : E (S (S (D n))) := r20 hODS
  exact ⟨hHDSS, hEDSS⟩
#print axioms cert_HE_DSS

theorem cert_HE_FD (n : B) : H n (D (F n)) ∧ E (D (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hEFD : E (D (F n)) := r17 (F n)
  exact ⟨hHFD, hEFD⟩
#print axioms cert_HE_FD

theorem cert_HE_FDD (n : B) : H n (D (D (F n))) ∧ E (D (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDD : H n (D (D (F n))) := r03 hGFD
  have hEFDD : E (D (D (F n))) := r17 (D (F n))
  exact ⟨hHFDD, hEFDD⟩
#print axioms cert_HE_FDD

theorem cert_HE_FDF (n : B) : H n (F (D (F n))) ∧ E (F (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDF : H n (F (D (F n))) := r07 hHFD
  have hGFD : G n (D (F n)) := r09 hHFD
  have hMFDF : M n (F (D (F n))) := r10 hGFD
  have hEFDF : E (F (D (F n))) := r18 hMFDF
  exact ⟨hHFDF, hEFDF⟩
#print axioms cert_HE_FDF

theorem cert_HE_FDL (n : B) : H n (L (D (F n))) ∧ E (L (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDL : H n (L (D (F n))) := r08 hHFD
  have hGFD : G n (D (F n)) := r09 hHFD
  have hMFDL : M n (L (D (F n))) := r11 hGFD
  have hEFDL : E (L (D (F n))) := r18 hMFDL
  exact ⟨hHFDL, hEFDL⟩
#print axioms cert_HE_FDL

theorem cert_HE_FDQ (n : B) : H n (Q (D (F n))) ∧ E (Q (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDQ : H n (Q (D (F n))) := r04 hGFD
  have hMF : M n (F n) := r10 hG
  have hMFD : M n (D (F n)) := r12 hMF
  have hMFDQ : M n (Q (D (F n))) := r13 hMFD
  have hEFDQ : E (Q (D (F n))) := r18 hMFDQ
  exact ⟨hHFDQ, hEFDQ⟩
#print axioms cert_HE_FDQ

theorem cert_HE_FFD (n : B) : H n (D (F (F n))) ∧ E (D (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFD : H n (D (F (F n))) := r03 hGFF
  have hEFFD : E (D (F (F n))) := r17 (F (F n))
  exact ⟨hHFFD, hEFFD⟩
#print axioms cert_HE_FFD

theorem cert_HE_FFQ (n : B) : H n (Q (F (F n))) ∧ E (Q (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFQ : H n (Q (F (F n))) := r04 hGFF
  have hMFF : M n (F (F n)) := r10 hGF
  have hMFFQ : M n (Q (F (F n))) := r13 hMFF
  have hEFFQ : E (Q (F (F n))) := r18 hMFFQ
  exact ⟨hHFFQ, hEFFQ⟩
#print axioms cert_HE_FFQ

theorem cert_HE_FLD (n : B) : H n (D (L (F n))) ∧ E (D (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLD : H n (D (L (F n))) := r03 hGFL
  have hEFLD : E (D (L (F n))) := r17 (L (F n))
  exact ⟨hHFLD, hEFLD⟩
#print axioms cert_HE_FLD

theorem cert_HE_FLQ (n : B) : H n (Q (L (F n))) ∧ E (Q (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLQ : H n (Q (L (F n))) := r04 hGFL
  have hMFL : M n (L (F n)) := r11 hGF
  have hMFLQ : M n (Q (L (F n))) := r13 hMFL
  have hEFLQ : E (Q (L (F n))) := r18 hMFLQ
  exact ⟨hHFLQ, hEFLQ⟩
#print axioms cert_HE_FLQ

theorem cert_HE_FQ (n : B) : H n (Q (F n)) ∧ E (Q (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hEFQ : E (Q (F n)) := r18 hMFQ
  exact ⟨hHFQ, hEFQ⟩
#print axioms cert_HE_FQ

theorem cert_HE_FQD (n : B) : H n (D (Q (F n))) ∧ E (D (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQD : H n (D (Q (F n))) := r03 hGFQ
  have hEFQD : E (D (Q (F n))) := r17 (Q (F n))
  exact ⟨hHFQD, hEFQD⟩
#print axioms cert_HE_FQD

theorem cert_HE_FQF (n : B) : H n (F (Q (F n))) ∧ E (F (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQF : H n (F (Q (F n))) := r07 hHFQ
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hMFQF : M n (F (Q (F n))) := r10 hGFQ
  have hEFQF : E (F (Q (F n))) := r18 hMFQF
  exact ⟨hHFQF, hEFQF⟩
#print axioms cert_HE_FQF

theorem cert_HE_FQL (n : B) : H n (L (Q (F n))) ∧ E (L (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQL : H n (L (Q (F n))) := r08 hHFQ
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hMFQL : M n (L (Q (F n))) := r11 hGFQ
  have hEFQL : E (L (Q (F n))) := r18 hMFQL
  exact ⟨hHFQL, hEFQL⟩
#print axioms cert_HE_FQL

theorem cert_HE_FQQ (n : B) : H n (Q (Q (F n))) ∧ E (Q (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQQ : H n (Q (Q (F n))) := r04 hGFQ
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hMFQQ : M n (Q (Q (F n))) := r13 hMFQ
  have hEFQQ : E (Q (Q (F n))) := r18 hMFQQ
  exact ⟨hHFQQ, hEFQQ⟩
#print axioms cert_HE_FQQ

theorem cert_HE_FSD (n : B) : H n (D (S (F n))) ∧ E (D (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSD : H n (D (S (F n))) := r03 hGFS
  have hEFSD : E (D (S (F n))) := r17 (S (F n))
  exact ⟨hHFSD, hEFSD⟩
#print axioms cert_HE_FSD

theorem cert_HE_FSF (n : B) : H n (F (S (F n))) ∧ E (F (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSF : H n (F (S (F n))) := r07 hHFS
  have hGFS : G n (S (F n)) := r09 hHFS
  have hMFSF : M n (F (S (F n))) := r10 hGFS
  have hEFSF : E (F (S (F n))) := r18 hMFSF
  exact ⟨hHFSF, hEFSF⟩
#print axioms cert_HE_FSF

theorem cert_HE_FSL (n : B) : H n (L (S (F n))) ∧ E (L (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSL : H n (L (S (F n))) := r08 hHFS
  have hGFS : G n (S (F n)) := r09 hHFS
  have hMFSL : M n (L (S (F n))) := r11 hGFS
  have hEFSL : E (L (S (F n))) := r18 hMFSL
  exact ⟨hHFSL, hEFSL⟩
#print axioms cert_HE_FSL

theorem cert_HE_FSS (n : B) : H n (S (S (F n))) ∧ E (S (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSS : H n (S (S (F n))) := r02 hGFS
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  have hEFSS : E (S (S (F n))) := r20 hOFS
  exact ⟨hHFSS, hEFSS⟩
#print axioms cert_HE_FSS

theorem cert_HE_LD (n : B) : H n (D (L n)) ∧ E (D (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hELD : E (D (L n)) := r17 (L n)
  exact ⟨hHLD, hELD⟩
#print axioms cert_HE_LD

theorem cert_HE_LDD (n : B) : H n (D (D (L n))) ∧ E (D (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDD : H n (D (D (L n))) := r03 hGLD
  have hELDD : E (D (D (L n))) := r17 (D (L n))
  exact ⟨hHLDD, hELDD⟩
#print axioms cert_HE_LDD

theorem cert_HE_LDF (n : B) : H n (F (D (L n))) ∧ E (F (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDF : H n (F (D (L n))) := r07 hHLD
  have hGLD : G n (D (L n)) := r09 hHLD
  have hMLDF : M n (F (D (L n))) := r10 hGLD
  have hELDF : E (F (D (L n))) := r18 hMLDF
  exact ⟨hHLDF, hELDF⟩
#print axioms cert_HE_LDF

theorem cert_HE_LDL (n : B) : H n (L (D (L n))) ∧ E (L (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDL : H n (L (D (L n))) := r08 hHLD
  have hGLD : G n (D (L n)) := r09 hHLD
  have hMLDL : M n (L (D (L n))) := r11 hGLD
  have hELDL : E (L (D (L n))) := r18 hMLDL
  exact ⟨hHLDL, hELDL⟩
#print axioms cert_HE_LDL

theorem cert_HE_LDQ (n : B) : H n (Q (D (L n))) ∧ E (Q (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDQ : H n (Q (D (L n))) := r04 hGLD
  have hML : M n (L n) := r11 hG
  have hMLD : M n (D (L n)) := r12 hML
  have hMLDQ : M n (Q (D (L n))) := r13 hMLD
  have hELDQ : E (Q (D (L n))) := r18 hMLDQ
  exact ⟨hHLDQ, hELDQ⟩
#print axioms cert_HE_LDQ

theorem cert_HE_LFD (n : B) : H n (D (F (L n))) ∧ E (D (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFD : H n (D (F (L n))) := r03 hGLF
  have hELFD : E (D (F (L n))) := r17 (F (L n))
  exact ⟨hHLFD, hELFD⟩
#print axioms cert_HE_LFD

theorem cert_HE_LFQ (n : B) : H n (Q (F (L n))) ∧ E (Q (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFQ : H n (Q (F (L n))) := r04 hGLF
  have hMLF : M n (F (L n)) := r10 hGL
  have hMLFQ : M n (Q (F (L n))) := r13 hMLF
  have hELFQ : E (Q (F (L n))) := r18 hMLFQ
  exact ⟨hHLFQ, hELFQ⟩
#print axioms cert_HE_LFQ

theorem cert_HE_LLD (n : B) : H n (D (L (L n))) ∧ E (D (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLD : H n (D (L (L n))) := r03 hGLL
  have hELLD : E (D (L (L n))) := r17 (L (L n))
  exact ⟨hHLLD, hELLD⟩
#print axioms cert_HE_LLD

theorem cert_HE_LLQ (n : B) : H n (Q (L (L n))) ∧ E (Q (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLQ : H n (Q (L (L n))) := r04 hGLL
  have hMLL : M n (L (L n)) := r11 hGL
  have hMLLQ : M n (Q (L (L n))) := r13 hMLL
  have hELLQ : E (Q (L (L n))) := r18 hMLLQ
  exact ⟨hHLLQ, hELLQ⟩
#print axioms cert_HE_LLQ

theorem cert_HE_LQ (n : B) : H n (Q (L n)) ∧ E (Q (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hELQ : E (Q (L n)) := r18 hMLQ
  exact ⟨hHLQ, hELQ⟩
#print axioms cert_HE_LQ

theorem cert_HE_LQD (n : B) : H n (D (Q (L n))) ∧ E (D (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQD : H n (D (Q (L n))) := r03 hGLQ
  have hELQD : E (D (Q (L n))) := r17 (Q (L n))
  exact ⟨hHLQD, hELQD⟩
#print axioms cert_HE_LQD

theorem cert_HE_LQF (n : B) : H n (F (Q (L n))) ∧ E (F (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQF : H n (F (Q (L n))) := r07 hHLQ
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hMLQF : M n (F (Q (L n))) := r10 hGLQ
  have hELQF : E (F (Q (L n))) := r18 hMLQF
  exact ⟨hHLQF, hELQF⟩
#print axioms cert_HE_LQF

theorem cert_HE_LQL (n : B) : H n (L (Q (L n))) ∧ E (L (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQL : H n (L (Q (L n))) := r08 hHLQ
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hMLQL : M n (L (Q (L n))) := r11 hGLQ
  have hELQL : E (L (Q (L n))) := r18 hMLQL
  exact ⟨hHLQL, hELQL⟩
#print axioms cert_HE_LQL

theorem cert_HE_LQQ (n : B) : H n (Q (Q (L n))) ∧ E (Q (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQQ : H n (Q (Q (L n))) := r04 hGLQ
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hMLQQ : M n (Q (Q (L n))) := r13 hMLQ
  have hELQQ : E (Q (Q (L n))) := r18 hMLQQ
  exact ⟨hHLQQ, hELQQ⟩
#print axioms cert_HE_LQQ

theorem cert_HE_LSD (n : B) : H n (D (S (L n))) ∧ E (D (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSD : H n (D (S (L n))) := r03 hGLS
  have hELSD : E (D (S (L n))) := r17 (S (L n))
  exact ⟨hHLSD, hELSD⟩
#print axioms cert_HE_LSD

theorem cert_HE_LSF (n : B) : H n (F (S (L n))) ∧ E (F (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSF : H n (F (S (L n))) := r07 hHLS
  have hGLS : G n (S (L n)) := r09 hHLS
  have hMLSF : M n (F (S (L n))) := r10 hGLS
  have hELSF : E (F (S (L n))) := r18 hMLSF
  exact ⟨hHLSF, hELSF⟩
#print axioms cert_HE_LSF

theorem cert_HE_LSL (n : B) : H n (L (S (L n))) ∧ E (L (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSL : H n (L (S (L n))) := r08 hHLS
  have hGLS : G n (S (L n)) := r09 hHLS
  have hMLSL : M n (L (S (L n))) := r11 hGLS
  have hELSL : E (L (S (L n))) := r18 hMLSL
  exact ⟨hHLSL, hELSL⟩
#print axioms cert_HE_LSL

theorem cert_HE_LSS (n : B) : H n (S (S (L n))) ∧ E (S (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSS : H n (S (S (L n))) := r02 hGLS
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  have hELSS : E (S (S (L n))) := r20 hOLS
  exact ⟨hHLSS, hELSS⟩
#print axioms cert_HE_LSS

theorem cert_HE_QD (n : B) : H n (D (Q n)) ∧ E (D (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hEQD : E (D (Q n)) := r17 (Q n)
  exact ⟨hHQD, hEQD⟩
#print axioms cert_HE_QD

theorem cert_HE_QDD (n : B) : H n (D (D (Q n))) ∧ E (D (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDD : H n (D (D (Q n))) := r03 hGQD
  have hEQDD : E (D (D (Q n))) := r17 (D (Q n))
  exact ⟨hHQDD, hEQDD⟩
#print axioms cert_HE_QDD

theorem cert_HE_QDF (n : B) : H n (F (D (Q n))) ∧ E (F (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDF : H n (F (D (Q n))) := r07 hHQD
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hMQDF : M n (F (D (Q n))) := r10 hGQD
  have hEQDF : E (F (D (Q n))) := r18 hMQDF
  exact ⟨hHQDF, hEQDF⟩
#print axioms cert_HE_QDF

theorem cert_HE_QDL (n : B) : H n (L (D (Q n))) ∧ E (L (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDL : H n (L (D (Q n))) := r08 hHQD
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hMQDL : M n (L (D (Q n))) := r11 hGQD
  have hEQDL : E (L (D (Q n))) := r18 hMQDL
  exact ⟨hHQDL, hEQDL⟩
#print axioms cert_HE_QDL

theorem cert_HE_QDQ (n : B) : H n (Q (D (Q n))) ∧ E (Q (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDQ : H n (Q (D (Q n))) := r04 hGQD
  have hEQD : E (D (Q n)) := r17 (Q n)
  have hEQDQ : E (Q (D (Q n))) := r21 hEQD
  exact ⟨hHQDQ, hEQDQ⟩
#print axioms cert_HE_QDQ

theorem cert_HE_QF (n : B) : H n (F (Q n)) ∧ E (F (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hGQ : G n (Q n) := r09 hHQ
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hEQF : E (F (Q n)) := r18 hMQF
  exact ⟨hHQF, hEQF⟩
#print axioms cert_HE_QF

theorem cert_HE_QFD (n : B) : H n (D (F (Q n))) ∧ E (D (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFD : H n (D (F (Q n))) := r03 hGQF
  have hEQFD : E (D (F (Q n))) := r17 (F (Q n))
  exact ⟨hHQFD, hEQFD⟩
#print axioms cert_HE_QFD

theorem cert_HE_QFF (n : B) : H n (F (F (Q n))) ∧ E (F (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFF : H n (F (F (Q n))) := r07 hHQF
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hMQFF : M n (F (F (Q n))) := r10 hGQF
  have hEQFF : E (F (F (Q n))) := r18 hMQFF
  exact ⟨hHQFF, hEQFF⟩
#print axioms cert_HE_QFF

theorem cert_HE_QFL (n : B) : H n (L (F (Q n))) ∧ E (L (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFL : H n (L (F (Q n))) := r08 hHQF
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hMQFL : M n (L (F (Q n))) := r11 hGQF
  have hEQFL : E (L (F (Q n))) := r18 hMQFL
  exact ⟨hHQFL, hEQFL⟩
#print axioms cert_HE_QFL

theorem cert_HE_QFQ (n : B) : H n (Q (F (Q n))) ∧ E (Q (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFQ : H n (Q (F (Q n))) := r04 hGQF
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hMQFQ : M n (Q (F (Q n))) := r13 hMQF
  have hEQFQ : E (Q (F (Q n))) := r18 hMQFQ
  exact ⟨hHQFQ, hEQFQ⟩
#print axioms cert_HE_QFQ

theorem cert_HE_QL (n : B) : H n (L (Q n)) ∧ E (L (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hGQ : G n (Q n) := r09 hHQ
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hEQL : E (L (Q n)) := r18 hMQL
  exact ⟨hHQL, hEQL⟩
#print axioms cert_HE_QL

theorem cert_HE_QLD (n : B) : H n (D (L (Q n))) ∧ E (D (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLD : H n (D (L (Q n))) := r03 hGQL
  have hEQLD : E (D (L (Q n))) := r17 (L (Q n))
  exact ⟨hHQLD, hEQLD⟩
#print axioms cert_HE_QLD

theorem cert_HE_QLF (n : B) : H n (F (L (Q n))) ∧ E (F (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLF : H n (F (L (Q n))) := r07 hHQL
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hMQLF : M n (F (L (Q n))) := r10 hGQL
  have hEQLF : E (F (L (Q n))) := r18 hMQLF
  exact ⟨hHQLF, hEQLF⟩
#print axioms cert_HE_QLF

theorem cert_HE_QLL (n : B) : H n (L (L (Q n))) ∧ E (L (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLL : H n (L (L (Q n))) := r08 hHQL
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hMQLL : M n (L (L (Q n))) := r11 hGQL
  have hEQLL : E (L (L (Q n))) := r18 hMQLL
  exact ⟨hHQLL, hEQLL⟩
#print axioms cert_HE_QLL

theorem cert_HE_QLQ (n : B) : H n (Q (L (Q n))) ∧ E (Q (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLQ : H n (Q (L (Q n))) := r04 hGQL
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hMQLQ : M n (Q (L (Q n))) := r13 hMQL
  have hEQLQ : E (Q (L (Q n))) := r18 hMQLQ
  exact ⟨hHQLQ, hEQLQ⟩
#print axioms cert_HE_QLQ

theorem cert_HE_QQD (n : B) : H n (D (Q (Q n))) ∧ E (D (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQD : H n (D (Q (Q n))) := r03 hGQQ
  have hEQQD : E (D (Q (Q n))) := r17 (Q (Q n))
  exact ⟨hHQQD, hEQQD⟩
#print axioms cert_HE_QQD

theorem cert_HE_QQF (n : B) : H n (F (Q (Q n))) ∧ E (F (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQF : H n (F (Q (Q n))) := r07 hHQQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hMQQF : M n (F (Q (Q n))) := r10 hGQQ
  have hEQQF : E (F (Q (Q n))) := r18 hMQQF
  exact ⟨hHQQF, hEQQF⟩
#print axioms cert_HE_QQF

theorem cert_HE_QQL (n : B) : H n (L (Q (Q n))) ∧ E (L (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQL : H n (L (Q (Q n))) := r08 hHQQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hMQQL : M n (L (Q (Q n))) := r11 hGQQ
  have hEQQL : E (L (Q (Q n))) := r18 hMQQL
  exact ⟨hHQQL, hEQQL⟩
#print axioms cert_HE_QQL

theorem cert_HE_QSD (n : B) : H n (D (S (Q n))) ∧ E (D (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSD : H n (D (S (Q n))) := r03 hGQS
  have hEQSD : E (D (S (Q n))) := r17 (S (Q n))
  exact ⟨hHQSD, hEQSD⟩
#print axioms cert_HE_QSD

theorem cert_HE_QSF (n : B) : H n (F (S (Q n))) ∧ E (F (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSF : H n (F (S (Q n))) := r07 hHQS
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hMQSF : M n (F (S (Q n))) := r10 hGQS
  have hEQSF : E (F (S (Q n))) := r18 hMQSF
  exact ⟨hHQSF, hEQSF⟩
#print axioms cert_HE_QSF

theorem cert_HE_QSL (n : B) : H n (L (S (Q n))) ∧ E (L (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSL : H n (L (S (Q n))) := r08 hHQS
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hMQSL : M n (L (S (Q n))) := r11 hGQS
  have hEQSL : E (L (S (Q n))) := r18 hMQSL
  exact ⟨hHQSL, hEQSL⟩
#print axioms cert_HE_QSL

theorem cert_HE_SD (n : B) : H n (D (S n)) ∧ E (D (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hESD : E (D (S n)) := r17 (S n)
  exact ⟨hHSD, hESD⟩
#print axioms cert_HE_SD

theorem cert_HE_SDD (n : B) : H n (D (D (S n))) ∧ E (D (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDD : H n (D (D (S n))) := r03 hGSD
  have hESDD : E (D (D (S n))) := r17 (D (S n))
  exact ⟨hHSDD, hESDD⟩
#print axioms cert_HE_SDD

theorem cert_HE_SDF (n : B) : H n (F (D (S n))) ∧ E (F (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDF : H n (F (D (S n))) := r07 hHSD
  have hGSD : G n (D (S n)) := r09 hHSD
  have hMSDF : M n (F (D (S n))) := r10 hGSD
  have hESDF : E (F (D (S n))) := r18 hMSDF
  exact ⟨hHSDF, hESDF⟩
#print axioms cert_HE_SDF

theorem cert_HE_SDL (n : B) : H n (L (D (S n))) ∧ E (L (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDL : H n (L (D (S n))) := r08 hHSD
  have hGSD : G n (D (S n)) := r09 hHSD
  have hMSDL : M n (L (D (S n))) := r11 hGSD
  have hESDL : E (L (D (S n))) := r18 hMSDL
  exact ⟨hHSDL, hESDL⟩
#print axioms cert_HE_SDL

theorem cert_HE_SDQ (n : B) : H n (Q (D (S n))) ∧ E (Q (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDQ : H n (Q (D (S n))) := r04 hGSD
  have hESD : E (D (S n)) := r17 (S n)
  have hESDQ : E (Q (D (S n))) := r21 hESD
  exact ⟨hHSDQ, hESDQ⟩
#print axioms cert_HE_SDQ

theorem cert_HE_SF (n : B) : H n (F (S n)) ∧ E (F (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hGS : G n (S n) := r09 hHS
  have hMSF : M n (F (S n)) := r10 hGS
  have hESF : E (F (S n)) := r18 hMSF
  exact ⟨hHSF, hESF⟩
#print axioms cert_HE_SF

theorem cert_HE_SFD (n : B) : H n (D (F (S n))) ∧ E (D (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFD : H n (D (F (S n))) := r03 hGSF
  have hESFD : E (D (F (S n))) := r17 (F (S n))
  exact ⟨hHSFD, hESFD⟩
#print axioms cert_HE_SFD

theorem cert_HE_SFF (n : B) : H n (F (F (S n))) ∧ E (F (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFF : H n (F (F (S n))) := r07 hHSF
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hMSFF : M n (F (F (S n))) := r10 hGSF
  have hESFF : E (F (F (S n))) := r18 hMSFF
  exact ⟨hHSFF, hESFF⟩
#print axioms cert_HE_SFF

theorem cert_HE_SFL (n : B) : H n (L (F (S n))) ∧ E (L (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFL : H n (L (F (S n))) := r08 hHSF
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hMSFL : M n (L (F (S n))) := r11 hGSF
  have hESFL : E (L (F (S n))) := r18 hMSFL
  exact ⟨hHSFL, hESFL⟩
#print axioms cert_HE_SFL

theorem cert_HE_SFQ (n : B) : H n (Q (F (S n))) ∧ E (Q (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFQ : H n (Q (F (S n))) := r04 hGSF
  have hMSF : M n (F (S n)) := r10 hGS
  have hMSFQ : M n (Q (F (S n))) := r13 hMSF
  have hESFQ : E (Q (F (S n))) := r18 hMSFQ
  exact ⟨hHSFQ, hESFQ⟩
#print axioms cert_HE_SFQ

theorem cert_HE_SL (n : B) : H n (L (S n)) ∧ E (L (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hGS : G n (S n) := r09 hHS
  have hMSL : M n (L (S n)) := r11 hGS
  have hESL : E (L (S n)) := r18 hMSL
  exact ⟨hHSL, hESL⟩
#print axioms cert_HE_SL

theorem cert_HE_SLD (n : B) : H n (D (L (S n))) ∧ E (D (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLD : H n (D (L (S n))) := r03 hGSL
  have hESLD : E (D (L (S n))) := r17 (L (S n))
  exact ⟨hHSLD, hESLD⟩
#print axioms cert_HE_SLD

theorem cert_HE_SLF (n : B) : H n (F (L (S n))) ∧ E (F (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLF : H n (F (L (S n))) := r07 hHSL
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hMSLF : M n (F (L (S n))) := r10 hGSL
  have hESLF : E (F (L (S n))) := r18 hMSLF
  exact ⟨hHSLF, hESLF⟩
#print axioms cert_HE_SLF

theorem cert_HE_SLL (n : B) : H n (L (L (S n))) ∧ E (L (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLL : H n (L (L (S n))) := r08 hHSL
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hMSLL : M n (L (L (S n))) := r11 hGSL
  have hESLL : E (L (L (S n))) := r18 hMSLL
  exact ⟨hHSLL, hESLL⟩
#print axioms cert_HE_SLL

theorem cert_HE_SLQ (n : B) : H n (Q (L (S n))) ∧ E (Q (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLQ : H n (Q (L (S n))) := r04 hGSL
  have hMSL : M n (L (S n)) := r11 hGS
  have hMSLQ : M n (Q (L (S n))) := r13 hMSL
  have hESLQ : E (Q (L (S n))) := r18 hMSLQ
  exact ⟨hHSLQ, hESLQ⟩
#print axioms cert_HE_SLQ

theorem cert_HE_SQD (n : B) : H n (D (Q (S n))) ∧ E (D (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQD : H n (D (Q (S n))) := r03 hGSQ
  have hESQD : E (D (Q (S n))) := r17 (Q (S n))
  exact ⟨hHSQD, hESQD⟩
#print axioms cert_HE_SQD

theorem cert_HE_SQF (n : B) : H n (F (Q (S n))) ∧ E (F (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQF : H n (F (Q (S n))) := r07 hHSQ
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hMSQF : M n (F (Q (S n))) := r10 hGSQ
  have hESQF : E (F (Q (S n))) := r18 hMSQF
  exact ⟨hHSQF, hESQF⟩
#print axioms cert_HE_SQF

theorem cert_HE_SQL (n : B) : H n (L (Q (S n))) ∧ E (L (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQL : H n (L (Q (S n))) := r08 hHSQ
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hMSQL : M n (L (Q (S n))) := r11 hGSQ
  have hESQL : E (L (Q (S n))) := r18 hMSQL
  exact ⟨hHSQL, hESQL⟩
#print axioms cert_HE_SQL

theorem cert_HE_SSD (n : B) : H n (D (S (S n))) ∧ E (D (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSD : H n (D (S (S n))) := r03 hGSS
  have hESSD : E (D (S (S n))) := r17 (S (S n))
  exact ⟨hHSSD, hESSD⟩
#print axioms cert_HE_SSD

theorem cert_HE_SSF (n : B) : H n (F (S (S n))) ∧ E (F (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSF : H n (F (S (S n))) := r07 hHSS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hMSSF : M n (F (S (S n))) := r10 hGSS
  have hESSF : E (F (S (S n))) := r18 hMSSF
  exact ⟨hHSSF, hESSF⟩
#print axioms cert_HE_SSF

theorem cert_HE_SSL (n : B) : H n (L (S (S n))) ∧ E (L (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSL : H n (L (S (S n))) := r08 hHSS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hMSSL : M n (L (S (S n))) := r11 hGSS
  have hESSL : E (L (S (S n))) := r18 hMSSL
  exact ⟨hHSSL, hESSL⟩
#print axioms cert_HE_SSL

theorem cert_HO_DDS (n : B) : H n (S (D (D n))) ∧ O (S (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDS : H n (S (D (D n))) := r02 hGDD
  have hEDD : E (D (D n)) := r17 (D n)
  have hODDS : O (S (D (D n))) := r19 hEDD
  exact ⟨hHDDS, hODDS⟩
#print axioms cert_HO_DDS

theorem cert_HO_DFS (n : B) : H n (S (F (D n))) ∧ O (S (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFS : H n (S (F (D n))) := r02 hGDF
  have hMDF : M n (F (D n)) := r10 hGD
  have hEDF : E (F (D n)) := r18 hMDF
  have hODFS : O (S (F (D n))) := r19 hEDF
  exact ⟨hHDFS, hODFS⟩
#print axioms cert_HO_DFS

theorem cert_HO_DLS (n : B) : H n (S (L (D n))) ∧ O (S (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLS : H n (S (L (D n))) := r02 hGDL
  have hMDL : M n (L (D n)) := r11 hGD
  have hEDL : E (L (D n)) := r18 hMDL
  have hODLS : O (S (L (D n))) := r19 hEDL
  exact ⟨hHDLS, hODLS⟩
#print axioms cert_HO_DLS

theorem cert_HO_DQS (n : B) : H n (S (Q (D n))) ∧ O (S (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQS : H n (S (Q (D n))) := r02 hGDQ
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  have hODQS : O (S (Q (D n))) := r19 hEDQ
  exact ⟨hHDQS, hODQS⟩
#print axioms cert_HO_DQS

theorem cert_HO_DS (n : B) : H n (S (D n)) ∧ O (S (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  exact ⟨hHDS, hODS⟩
#print axioms cert_HO_DS

theorem cert_HO_DSQ (n : B) : H n (Q (S (D n))) ∧ O (Q (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSQ : H n (Q (S (D n))) := r04 hGDS
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  have hODSQ : O (Q (S (D n))) := r22 hODS
  exact ⟨hHDSQ, hODSQ⟩
#print axioms cert_HO_DSQ

theorem cert_HO_FDS (n : B) : H n (S (D (F n))) ∧ O (S (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDS : H n (S (D (F n))) := r02 hGFD
  have hEFD : E (D (F n)) := r17 (F n)
  have hOFDS : O (S (D (F n))) := r19 hEFD
  exact ⟨hHFDS, hOFDS⟩
#print axioms cert_HO_FDS

theorem cert_HO_FFS (n : B) : H n (S (F (F n))) ∧ O (S (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFS : H n (S (F (F n))) := r02 hGFF
  have hMFF : M n (F (F n)) := r10 hGF
  have hEFF : E (F (F n)) := r18 hMFF
  have hOFFS : O (S (F (F n))) := r19 hEFF
  exact ⟨hHFFS, hOFFS⟩
#print axioms cert_HO_FFS

theorem cert_HO_FLS (n : B) : H n (S (L (F n))) ∧ O (S (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLS : H n (S (L (F n))) := r02 hGFL
  have hMFL : M n (L (F n)) := r11 hGF
  have hEFL : E (L (F n)) := r18 hMFL
  have hOFLS : O (S (L (F n))) := r19 hEFL
  exact ⟨hHFLS, hOFLS⟩
#print axioms cert_HO_FLS

theorem cert_HO_FQS (n : B) : H n (S (Q (F n))) ∧ O (S (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQS : H n (S (Q (F n))) := r02 hGFQ
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hEFQ : E (Q (F n)) := r18 hMFQ
  have hOFQS : O (S (Q (F n))) := r19 hEFQ
  exact ⟨hHFQS, hOFQS⟩
#print axioms cert_HO_FQS

theorem cert_HO_FS (n : B) : H n (S (F n)) ∧ O (S (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  exact ⟨hHFS, hOFS⟩
#print axioms cert_HO_FS

theorem cert_HO_FSP (n : B) : H n (P (S (F n))) ∧ O (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := r10 hG
  have hXFS : X n (S (F n)) := r14 hMF
  have hHFSP : H n (P (S (F n))) := r15 hXFS
  have hRFSP : R (P (S (F n))) := r16 (S (F n))
  have hOFSP : O (P (S (F n))) := r24 hRFSP hHFSP
  exact ⟨hHFSP, hOFSP⟩
#print axioms cert_HO_FSP

theorem cert_HO_FSQ (n : B) : H n (Q (S (F n))) ∧ O (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSQ : H n (Q (S (F n))) := r04 hGFS
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  have hOFSQ : O (Q (S (F n))) := r22 hOFS
  exact ⟨hHFSQ, hOFSQ⟩
#print axioms cert_HO_FSQ

theorem cert_HO_LDS (n : B) : H n (S (D (L n))) ∧ O (S (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDS : H n (S (D (L n))) := r02 hGLD
  have hELD : E (D (L n)) := r17 (L n)
  have hOLDS : O (S (D (L n))) := r19 hELD
  exact ⟨hHLDS, hOLDS⟩
#print axioms cert_HO_LDS

theorem cert_HO_LFS (n : B) : H n (S (F (L n))) ∧ O (S (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFS : H n (S (F (L n))) := r02 hGLF
  have hMLF : M n (F (L n)) := r10 hGL
  have hELF : E (F (L n)) := r18 hMLF
  have hOLFS : O (S (F (L n))) := r19 hELF
  exact ⟨hHLFS, hOLFS⟩
#print axioms cert_HO_LFS

theorem cert_HO_LLS (n : B) : H n (S (L (L n))) ∧ O (S (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLS : H n (S (L (L n))) := r02 hGLL
  have hMLL : M n (L (L n)) := r11 hGL
  have hELL : E (L (L n)) := r18 hMLL
  have hOLLS : O (S (L (L n))) := r19 hELL
  exact ⟨hHLLS, hOLLS⟩
#print axioms cert_HO_LLS

theorem cert_HO_LQS (n : B) : H n (S (Q (L n))) ∧ O (S (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQS : H n (S (Q (L n))) := r02 hGLQ
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hELQ : E (Q (L n)) := r18 hMLQ
  have hOLQS : O (S (Q (L n))) := r19 hELQ
  exact ⟨hHLQS, hOLQS⟩
#print axioms cert_HO_LQS

theorem cert_HO_LS (n : B) : H n (S (L n)) ∧ O (S (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  exact ⟨hHLS, hOLS⟩
#print axioms cert_HO_LS

theorem cert_HO_LSP (n : B) : H n (P (S (L n))) ∧ O (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := r11 hG
  have hXLS : X n (S (L n)) := r14 hML
  have hHLSP : H n (P (S (L n))) := r15 hXLS
  have hRLSP : R (P (S (L n))) := r16 (S (L n))
  have hOLSP : O (P (S (L n))) := r24 hRLSP hHLSP
  exact ⟨hHLSP, hOLSP⟩
#print axioms cert_HO_LSP

theorem cert_HO_LSQ (n : B) : H n (Q (S (L n))) ∧ O (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSQ : H n (Q (S (L n))) := r04 hGLS
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  have hOLSQ : O (Q (S (L n))) := r22 hOLS
  exact ⟨hHLSQ, hOLSQ⟩
#print axioms cert_HO_LSQ

theorem cert_HO_QDS (n : B) : H n (S (D (Q n))) ∧ O (S (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDS : H n (S (D (Q n))) := r02 hGQD
  have hEQD : E (D (Q n)) := r17 (Q n)
  have hOQDS : O (S (D (Q n))) := r19 hEQD
  exact ⟨hHQDS, hOQDS⟩
#print axioms cert_HO_QDS

theorem cert_HO_QFS (n : B) : H n (S (F (Q n))) ∧ O (S (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFS : H n (S (F (Q n))) := r02 hGQF
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hEQF : E (F (Q n)) := r18 hMQF
  have hOQFS : O (S (F (Q n))) := r19 hEQF
  exact ⟨hHQFS, hOQFS⟩
#print axioms cert_HO_QFS

theorem cert_HO_QLS (n : B) : H n (S (L (Q n))) ∧ O (S (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLS : H n (S (L (Q n))) := r02 hGQL
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hEQL : E (L (Q n)) := r18 hMQL
  have hOQLS : O (S (L (Q n))) := r19 hEQL
  exact ⟨hHQLS, hOQLS⟩
#print axioms cert_HO_QLS

theorem cert_HO_SDS (n : B) : H n (S (D (S n))) ∧ O (S (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDS : H n (S (D (S n))) := r02 hGSD
  have hESD : E (D (S n)) := r17 (S n)
  have hOSDS : O (S (D (S n))) := r19 hESD
  exact ⟨hHSDS, hOSDS⟩
#print axioms cert_HO_SDS

theorem cert_HO_SFS (n : B) : H n (S (F (S n))) ∧ O (S (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFS : H n (S (F (S n))) := r02 hGSF
  have hMSF : M n (F (S n)) := r10 hGS
  have hESF : E (F (S n)) := r18 hMSF
  have hOSFS : O (S (F (S n))) := r19 hESF
  exact ⟨hHSFS, hOSFS⟩
#print axioms cert_HO_SFS

theorem cert_HO_SLS (n : B) : H n (S (L (S n))) ∧ O (S (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLS : H n (S (L (S n))) := r02 hGSL
  have hMSL : M n (L (S n)) := r11 hGS
  have hESL : E (L (S n)) := r18 hMSL
  have hOSLS : O (S (L (S n))) := r19 hESL
  exact ⟨hHSLS, hOSLS⟩
#print axioms cert_HO_SLS

theorem cert_HRO_FSP (n : B) : H n (P (S (F n))) ∧ R (P (S (F n))) ∧ O (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := r10 hG
  have hXFS : X n (S (F n)) := r14 hMF
  have hHFSP : H n (P (S (F n))) := r15 hXFS
  have hRFSP : R (P (S (F n))) := r16 (S (F n))
  have hOFSP : O (P (S (F n))) := r24 hRFSP hHFSP
  exact ⟨hHFSP, hRFSP, hOFSP⟩
#print axioms cert_HRO_FSP

theorem cert_HRO_LSP (n : B) : H n (P (S (L n))) ∧ R (P (S (L n))) ∧ O (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := r11 hG
  have hXLS : X n (S (L n)) := r14 hML
  have hHLSP : H n (P (S (L n))) := r15 hXLS
  have hRLSP : R (P (S (L n))) := r16 (S (L n))
  have hOLSP : O (P (S (L n))) := r24 hRLSP hHLSP
  exact ⟨hHLSP, hRLSP, hOLSP⟩
#print axioms cert_HRO_LSP

theorem cert_HR_FSP (n : B) : H n (P (S (F n))) ∧ R (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := r10 hG
  have hXFS : X n (S (F n)) := r14 hMF
  have hHFSP : H n (P (S (F n))) := r15 hXFS
  have hRFSP : R (P (S (F n))) := r16 (S (F n))
  exact ⟨hHFSP, hRFSP⟩
#print axioms cert_HR_FSP

theorem cert_HR_LSP (n : B) : H n (P (S (L n))) ∧ R (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := r11 hG
  have hXLS : X n (S (L n)) := r14 hML
  have hHLSP : H n (P (S (L n))) := r15 hXLS
  have hRLSP : R (P (S (L n))) := r16 (S (L n))
  exact ⟨hHLSP, hRLSP⟩
#print axioms cert_HR_LSP

theorem cert_HWE_DDQ (n : B) : H n (Q (D (D n))) ∧ W (Q (D (D n))) ∧ E (Q (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDQ : H n (Q (D (D n))) := r04 hGDD
  have hWDDQ : W (Q (D (D n))) := r25 (D (D n))
  have hEDD : E (D (D n)) := r17 (D n)
  have hEDDQ : E (Q (D (D n))) := r21 hEDD
  exact ⟨hHDDQ, hWDDQ, hEDDQ⟩
#print axioms cert_HWE_DDQ

theorem cert_HWE_DFQ (n : B) : H n (Q (F (D n))) ∧ W (Q (F (D n))) ∧ E (Q (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFQ : H n (Q (F (D n))) := r04 hGDF
  have hWDFQ : W (Q (F (D n))) := r25 (F (D n))
  have hMDF : M n (F (D n)) := r10 hGD
  have hMDFQ : M n (Q (F (D n))) := r13 hMDF
  have hEDFQ : E (Q (F (D n))) := r18 hMDFQ
  exact ⟨hHDFQ, hWDFQ, hEDFQ⟩
#print axioms cert_HWE_DFQ

theorem cert_HWE_DLQ (n : B) : H n (Q (L (D n))) ∧ W (Q (L (D n))) ∧ E (Q (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLQ : H n (Q (L (D n))) := r04 hGDL
  have hWDLQ : W (Q (L (D n))) := r25 (L (D n))
  have hMDL : M n (L (D n)) := r11 hGD
  have hMDLQ : M n (Q (L (D n))) := r13 hMDL
  have hEDLQ : E (Q (L (D n))) := r18 hMDLQ
  exact ⟨hHDLQ, hWDLQ, hEDLQ⟩
#print axioms cert_HWE_DLQ

theorem cert_HWE_DQ (n : B) : H n (Q (D n)) ∧ W (Q (D n)) ∧ E (Q (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hWDQ : W (Q (D n)) := r25 (D n)
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  exact ⟨hHDQ, hWDQ, hEDQ⟩
#print axioms cert_HWE_DQ

theorem cert_HWE_DQQ (n : B) : H n (Q (Q (D n))) ∧ W (Q (Q (D n))) ∧ E (Q (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQQ : H n (Q (Q (D n))) := r04 hGDQ
  have hWDQQ : W (Q (Q (D n))) := r25 (Q (D n))
  have hED : E (D n) := r17 n
  have hEDQ : E (Q (D n)) := r21 hED
  have hEDQQ : E (Q (Q (D n))) := r21 hEDQ
  exact ⟨hHDQQ, hWDQQ, hEDQQ⟩
#print axioms cert_HWE_DQQ

theorem cert_HWE_FDQ (n : B) : H n (Q (D (F n))) ∧ W (Q (D (F n))) ∧ E (Q (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDQ : H n (Q (D (F n))) := r04 hGFD
  have hWFDQ : W (Q (D (F n))) := r25 (D (F n))
  have hMF : M n (F n) := r10 hG
  have hMFD : M n (D (F n)) := r12 hMF
  have hMFDQ : M n (Q (D (F n))) := r13 hMFD
  have hEFDQ : E (Q (D (F n))) := r18 hMFDQ
  exact ⟨hHFDQ, hWFDQ, hEFDQ⟩
#print axioms cert_HWE_FDQ

theorem cert_HWE_FFQ (n : B) : H n (Q (F (F n))) ∧ W (Q (F (F n))) ∧ E (Q (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFQ : H n (Q (F (F n))) := r04 hGFF
  have hWFFQ : W (Q (F (F n))) := r25 (F (F n))
  have hMFF : M n (F (F n)) := r10 hGF
  have hMFFQ : M n (Q (F (F n))) := r13 hMFF
  have hEFFQ : E (Q (F (F n))) := r18 hMFFQ
  exact ⟨hHFFQ, hWFFQ, hEFFQ⟩
#print axioms cert_HWE_FFQ

theorem cert_HWE_FLQ (n : B) : H n (Q (L (F n))) ∧ W (Q (L (F n))) ∧ E (Q (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLQ : H n (Q (L (F n))) := r04 hGFL
  have hWFLQ : W (Q (L (F n))) := r25 (L (F n))
  have hMFL : M n (L (F n)) := r11 hGF
  have hMFLQ : M n (Q (L (F n))) := r13 hMFL
  have hEFLQ : E (Q (L (F n))) := r18 hMFLQ
  exact ⟨hHFLQ, hWFLQ, hEFLQ⟩
#print axioms cert_HWE_FLQ

theorem cert_HWE_FQ (n : B) : H n (Q (F n)) ∧ W (Q (F n)) ∧ E (Q (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hWFQ : W (Q (F n)) := r25 (F n)
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hEFQ : E (Q (F n)) := r18 hMFQ
  exact ⟨hHFQ, hWFQ, hEFQ⟩
#print axioms cert_HWE_FQ

theorem cert_HWE_FQQ (n : B) : H n (Q (Q (F n))) ∧ W (Q (Q (F n))) ∧ E (Q (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQQ : H n (Q (Q (F n))) := r04 hGFQ
  have hWFQQ : W (Q (Q (F n))) := r25 (Q (F n))
  have hMF : M n (F n) := r10 hG
  have hMFQ : M n (Q (F n)) := r13 hMF
  have hMFQQ : M n (Q (Q (F n))) := r13 hMFQ
  have hEFQQ : E (Q (Q (F n))) := r18 hMFQQ
  exact ⟨hHFQQ, hWFQQ, hEFQQ⟩
#print axioms cert_HWE_FQQ

theorem cert_HWE_LDQ (n : B) : H n (Q (D (L n))) ∧ W (Q (D (L n))) ∧ E (Q (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDQ : H n (Q (D (L n))) := r04 hGLD
  have hWLDQ : W (Q (D (L n))) := r25 (D (L n))
  have hML : M n (L n) := r11 hG
  have hMLD : M n (D (L n)) := r12 hML
  have hMLDQ : M n (Q (D (L n))) := r13 hMLD
  have hELDQ : E (Q (D (L n))) := r18 hMLDQ
  exact ⟨hHLDQ, hWLDQ, hELDQ⟩
#print axioms cert_HWE_LDQ

theorem cert_HWE_LFQ (n : B) : H n (Q (F (L n))) ∧ W (Q (F (L n))) ∧ E (Q (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFQ : H n (Q (F (L n))) := r04 hGLF
  have hWLFQ : W (Q (F (L n))) := r25 (F (L n))
  have hMLF : M n (F (L n)) := r10 hGL
  have hMLFQ : M n (Q (F (L n))) := r13 hMLF
  have hELFQ : E (Q (F (L n))) := r18 hMLFQ
  exact ⟨hHLFQ, hWLFQ, hELFQ⟩
#print axioms cert_HWE_LFQ

theorem cert_HWE_LLQ (n : B) : H n (Q (L (L n))) ∧ W (Q (L (L n))) ∧ E (Q (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLQ : H n (Q (L (L n))) := r04 hGLL
  have hWLLQ : W (Q (L (L n))) := r25 (L (L n))
  have hMLL : M n (L (L n)) := r11 hGL
  have hMLLQ : M n (Q (L (L n))) := r13 hMLL
  have hELLQ : E (Q (L (L n))) := r18 hMLLQ
  exact ⟨hHLLQ, hWLLQ, hELLQ⟩
#print axioms cert_HWE_LLQ

theorem cert_HWE_LQ (n : B) : H n (Q (L n)) ∧ W (Q (L n)) ∧ E (Q (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hWLQ : W (Q (L n)) := r25 (L n)
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hELQ : E (Q (L n)) := r18 hMLQ
  exact ⟨hHLQ, hWLQ, hELQ⟩
#print axioms cert_HWE_LQ

theorem cert_HWE_LQQ (n : B) : H n (Q (Q (L n))) ∧ W (Q (Q (L n))) ∧ E (Q (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQQ : H n (Q (Q (L n))) := r04 hGLQ
  have hWLQQ : W (Q (Q (L n))) := r25 (Q (L n))
  have hML : M n (L n) := r11 hG
  have hMLQ : M n (Q (L n)) := r13 hML
  have hMLQQ : M n (Q (Q (L n))) := r13 hMLQ
  have hELQQ : E (Q (Q (L n))) := r18 hMLQQ
  exact ⟨hHLQQ, hWLQQ, hELQQ⟩
#print axioms cert_HWE_LQQ

theorem cert_HWE_QDQ (n : B) : H n (Q (D (Q n))) ∧ W (Q (D (Q n))) ∧ E (Q (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDQ : H n (Q (D (Q n))) := r04 hGQD
  have hWQDQ : W (Q (D (Q n))) := r25 (D (Q n))
  have hEQD : E (D (Q n)) := r17 (Q n)
  have hEQDQ : E (Q (D (Q n))) := r21 hEQD
  exact ⟨hHQDQ, hWQDQ, hEQDQ⟩
#print axioms cert_HWE_QDQ

theorem cert_HWE_QFQ (n : B) : H n (Q (F (Q n))) ∧ W (Q (F (Q n))) ∧ E (Q (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFQ : H n (Q (F (Q n))) := r04 hGQF
  have hWQFQ : W (Q (F (Q n))) := r25 (F (Q n))
  have hMQF : M n (F (Q n)) := r10 hGQ
  have hMQFQ : M n (Q (F (Q n))) := r13 hMQF
  have hEQFQ : E (Q (F (Q n))) := r18 hMQFQ
  exact ⟨hHQFQ, hWQFQ, hEQFQ⟩
#print axioms cert_HWE_QFQ

theorem cert_HWE_QLQ (n : B) : H n (Q (L (Q n))) ∧ W (Q (L (Q n))) ∧ E (Q (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLQ : H n (Q (L (Q n))) := r04 hGQL
  have hWQLQ : W (Q (L (Q n))) := r25 (L (Q n))
  have hMQL : M n (L (Q n)) := r11 hGQ
  have hMQLQ : M n (Q (L (Q n))) := r13 hMQL
  have hEQLQ : E (Q (L (Q n))) := r18 hMQLQ
  exact ⟨hHQLQ, hWQLQ, hEQLQ⟩
#print axioms cert_HWE_QLQ

theorem cert_HWE_SDQ (n : B) : H n (Q (D (S n))) ∧ W (Q (D (S n))) ∧ E (Q (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDQ : H n (Q (D (S n))) := r04 hGSD
  have hWSDQ : W (Q (D (S n))) := r25 (D (S n))
  have hESD : E (D (S n)) := r17 (S n)
  have hESDQ : E (Q (D (S n))) := r21 hESD
  exact ⟨hHSDQ, hWSDQ, hESDQ⟩
#print axioms cert_HWE_SDQ

theorem cert_HWE_SFQ (n : B) : H n (Q (F (S n))) ∧ W (Q (F (S n))) ∧ E (Q (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFQ : H n (Q (F (S n))) := r04 hGSF
  have hWSFQ : W (Q (F (S n))) := r25 (F (S n))
  have hMSF : M n (F (S n)) := r10 hGS
  have hMSFQ : M n (Q (F (S n))) := r13 hMSF
  have hESFQ : E (Q (F (S n))) := r18 hMSFQ
  exact ⟨hHSFQ, hWSFQ, hESFQ⟩
#print axioms cert_HWE_SFQ

theorem cert_HWE_SLQ (n : B) : H n (Q (L (S n))) ∧ W (Q (L (S n))) ∧ E (Q (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLQ : H n (Q (L (S n))) := r04 hGSL
  have hWSLQ : W (Q (L (S n))) := r25 (L (S n))
  have hMSL : M n (L (S n)) := r11 hGS
  have hMSLQ : M n (Q (L (S n))) := r13 hMSL
  have hESLQ : E (Q (L (S n))) := r18 hMSLQ
  exact ⟨hHSLQ, hWSLQ, hESLQ⟩
#print axioms cert_HWE_SLQ

theorem cert_HWO_DSQ (n : B) : H n (Q (S (D n))) ∧ W (Q (S (D n))) ∧ O (Q (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSQ : H n (Q (S (D n))) := r04 hGDS
  have hWDSQ : W (Q (S (D n))) := r25 (S (D n))
  have hED : E (D n) := r17 n
  have hODS : O (S (D n)) := r19 hED
  have hODSQ : O (Q (S (D n))) := r22 hODS
  exact ⟨hHDSQ, hWDSQ, hODSQ⟩
#print axioms cert_HWO_DSQ

theorem cert_HWO_FSQ (n : B) : H n (Q (S (F n))) ∧ W (Q (S (F n))) ∧ O (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSQ : H n (Q (S (F n))) := r04 hGFS
  have hWFSQ : W (Q (S (F n))) := r25 (S (F n))
  have hMF : M n (F n) := r10 hG
  have hEF : E (F n) := r18 hMF
  have hOFS : O (S (F n)) := r19 hEF
  have hOFSQ : O (Q (S (F n))) := r22 hOFS
  exact ⟨hHFSQ, hWFSQ, hOFSQ⟩
#print axioms cert_HWO_FSQ

theorem cert_HWO_LSQ (n : B) : H n (Q (S (L n))) ∧ W (Q (S (L n))) ∧ O (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSQ : H n (Q (S (L n))) := r04 hGLS
  have hWLSQ : W (Q (S (L n))) := r25 (S (L n))
  have hML : M n (L n) := r11 hG
  have hEL : E (L n) := r18 hML
  have hOLS : O (S (L n)) := r19 hEL
  have hOLSQ : O (Q (S (L n))) := r22 hOLS
  exact ⟨hHLSQ, hWLSQ, hOLSQ⟩
#print axioms cert_HWO_LSQ

theorem cert_HW_DDQ (n : B) : H n (Q (D (D n))) ∧ W (Q (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDQ : H n (Q (D (D n))) := r04 hGDD
  have hWDDQ : W (Q (D (D n))) := r25 (D (D n))
  exact ⟨hHDDQ, hWDDQ⟩
#print axioms cert_HW_DDQ

theorem cert_HW_DFQ (n : B) : H n (Q (F (D n))) ∧ W (Q (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFQ : H n (Q (F (D n))) := r04 hGDF
  have hWDFQ : W (Q (F (D n))) := r25 (F (D n))
  exact ⟨hHDFQ, hWDFQ⟩
#print axioms cert_HW_DFQ

theorem cert_HW_DLQ (n : B) : H n (Q (L (D n))) ∧ W (Q (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLQ : H n (Q (L (D n))) := r04 hGDL
  have hWDLQ : W (Q (L (D n))) := r25 (L (D n))
  exact ⟨hHDLQ, hWDLQ⟩
#print axioms cert_HW_DLQ

theorem cert_HW_DQ (n : B) : H n (Q (D n)) ∧ W (Q (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hWDQ : W (Q (D n)) := r25 (D n)
  exact ⟨hHDQ, hWDQ⟩
#print axioms cert_HW_DQ

theorem cert_HW_DQQ (n : B) : H n (Q (Q (D n))) ∧ W (Q (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQQ : H n (Q (Q (D n))) := r04 hGDQ
  have hWDQQ : W (Q (Q (D n))) := r25 (Q (D n))
  exact ⟨hHDQQ, hWDQQ⟩
#print axioms cert_HW_DQQ

theorem cert_HW_DSQ (n : B) : H n (Q (S (D n))) ∧ W (Q (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSQ : H n (Q (S (D n))) := r04 hGDS
  have hWDSQ : W (Q (S (D n))) := r25 (S (D n))
  exact ⟨hHDSQ, hWDSQ⟩
#print axioms cert_HW_DSQ

theorem cert_HW_FDQ (n : B) : H n (Q (D (F n))) ∧ W (Q (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDQ : H n (Q (D (F n))) := r04 hGFD
  have hWFDQ : W (Q (D (F n))) := r25 (D (F n))
  exact ⟨hHFDQ, hWFDQ⟩
#print axioms cert_HW_FDQ

theorem cert_HW_FFQ (n : B) : H n (Q (F (F n))) ∧ W (Q (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFQ : H n (Q (F (F n))) := r04 hGFF
  have hWFFQ : W (Q (F (F n))) := r25 (F (F n))
  exact ⟨hHFFQ, hWFFQ⟩
#print axioms cert_HW_FFQ

theorem cert_HW_FLQ (n : B) : H n (Q (L (F n))) ∧ W (Q (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLQ : H n (Q (L (F n))) := r04 hGFL
  have hWFLQ : W (Q (L (F n))) := r25 (L (F n))
  exact ⟨hHFLQ, hWFLQ⟩
#print axioms cert_HW_FLQ

theorem cert_HW_FQ (n : B) : H n (Q (F n)) ∧ W (Q (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hWFQ : W (Q (F n)) := r25 (F n)
  exact ⟨hHFQ, hWFQ⟩
#print axioms cert_HW_FQ

theorem cert_HW_FQQ (n : B) : H n (Q (Q (F n))) ∧ W (Q (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQQ : H n (Q (Q (F n))) := r04 hGFQ
  have hWFQQ : W (Q (Q (F n))) := r25 (Q (F n))
  exact ⟨hHFQQ, hWFQQ⟩
#print axioms cert_HW_FQQ

theorem cert_HW_FSQ (n : B) : H n (Q (S (F n))) ∧ W (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSQ : H n (Q (S (F n))) := r04 hGFS
  have hWFSQ : W (Q (S (F n))) := r25 (S (F n))
  exact ⟨hHFSQ, hWFSQ⟩
#print axioms cert_HW_FSQ

theorem cert_HW_LDQ (n : B) : H n (Q (D (L n))) ∧ W (Q (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDQ : H n (Q (D (L n))) := r04 hGLD
  have hWLDQ : W (Q (D (L n))) := r25 (D (L n))
  exact ⟨hHLDQ, hWLDQ⟩
#print axioms cert_HW_LDQ

theorem cert_HW_LFQ (n : B) : H n (Q (F (L n))) ∧ W (Q (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFQ : H n (Q (F (L n))) := r04 hGLF
  have hWLFQ : W (Q (F (L n))) := r25 (F (L n))
  exact ⟨hHLFQ, hWLFQ⟩
#print axioms cert_HW_LFQ

theorem cert_HW_LLQ (n : B) : H n (Q (L (L n))) ∧ W (Q (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLQ : H n (Q (L (L n))) := r04 hGLL
  have hWLLQ : W (Q (L (L n))) := r25 (L (L n))
  exact ⟨hHLLQ, hWLLQ⟩
#print axioms cert_HW_LLQ

theorem cert_HW_LQ (n : B) : H n (Q (L n)) ∧ W (Q (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hWLQ : W (Q (L n)) := r25 (L n)
  exact ⟨hHLQ, hWLQ⟩
#print axioms cert_HW_LQ

theorem cert_HW_LQQ (n : B) : H n (Q (Q (L n))) ∧ W (Q (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQQ : H n (Q (Q (L n))) := r04 hGLQ
  have hWLQQ : W (Q (Q (L n))) := r25 (Q (L n))
  exact ⟨hHLQQ, hWLQQ⟩
#print axioms cert_HW_LQQ

theorem cert_HW_LSQ (n : B) : H n (Q (S (L n))) ∧ W (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSQ : H n (Q (S (L n))) := r04 hGLS
  have hWLSQ : W (Q (S (L n))) := r25 (S (L n))
  exact ⟨hHLSQ, hWLSQ⟩
#print axioms cert_HW_LSQ

theorem cert_HW_Q (n : B) : H n (Q n) ∧ W (Q n) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hWQ : W (Q n) := r25 n
  exact ⟨hHQ, hWQ⟩
#print axioms cert_HW_Q

theorem cert_HW_QDQ (n : B) : H n (Q (D (Q n))) ∧ W (Q (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDQ : H n (Q (D (Q n))) := r04 hGQD
  have hWQDQ : W (Q (D (Q n))) := r25 (D (Q n))
  exact ⟨hHQDQ, hWQDQ⟩
#print axioms cert_HW_QDQ

theorem cert_HW_QFQ (n : B) : H n (Q (F (Q n))) ∧ W (Q (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFQ : H n (Q (F (Q n))) := r04 hGQF
  have hWQFQ : W (Q (F (Q n))) := r25 (F (Q n))
  exact ⟨hHQFQ, hWQFQ⟩
#print axioms cert_HW_QFQ

theorem cert_HW_QLQ (n : B) : H n (Q (L (Q n))) ∧ W (Q (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLQ : H n (Q (L (Q n))) := r04 hGQL
  have hWQLQ : W (Q (L (Q n))) := r25 (L (Q n))
  exact ⟨hHQLQ, hWQLQ⟩
#print axioms cert_HW_QLQ

theorem cert_HW_QQ (n : B) : H n (Q (Q n)) ∧ W (Q (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hWQQ : W (Q (Q n)) := r25 (Q n)
  exact ⟨hHQQ, hWQQ⟩
#print axioms cert_HW_QQ

theorem cert_HW_QQQ (n : B) : H n (Q (Q (Q n))) ∧ W (Q (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQQ : H n (Q (Q (Q n))) := r04 hGQQ
  have hWQQQ : W (Q (Q (Q n))) := r25 (Q (Q n))
  exact ⟨hHQQQ, hWQQQ⟩
#print axioms cert_HW_QQQ

theorem cert_HW_QSQ (n : B) : H n (Q (S (Q n))) ∧ W (Q (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSQ : H n (Q (S (Q n))) := r04 hGQS
  have hWQSQ : W (Q (S (Q n))) := r25 (S (Q n))
  exact ⟨hHQSQ, hWQSQ⟩
#print axioms cert_HW_QSQ

theorem cert_HW_SDQ (n : B) : H n (Q (D (S n))) ∧ W (Q (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDQ : H n (Q (D (S n))) := r04 hGSD
  have hWSDQ : W (Q (D (S n))) := r25 (D (S n))
  exact ⟨hHSDQ, hWSDQ⟩
#print axioms cert_HW_SDQ

theorem cert_HW_SFQ (n : B) : H n (Q (F (S n))) ∧ W (Q (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFQ : H n (Q (F (S n))) := r04 hGSF
  have hWSFQ : W (Q (F (S n))) := r25 (F (S n))
  exact ⟨hHSFQ, hWSFQ⟩
#print axioms cert_HW_SFQ

theorem cert_HW_SLQ (n : B) : H n (Q (L (S n))) ∧ W (Q (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLQ : H n (Q (L (S n))) := r04 hGSL
  have hWSLQ : W (Q (L (S n))) := r25 (L (S n))
  exact ⟨hHSLQ, hWSLQ⟩
#print axioms cert_HW_SLQ

theorem cert_HW_SQ (n : B) : H n (Q (S n)) ∧ W (Q (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hWSQ : W (Q (S n)) := r25 (S n)
  exact ⟨hHSQ, hWSQ⟩
#print axioms cert_HW_SQ

theorem cert_HW_SQQ (n : B) : H n (Q (Q (S n))) ∧ W (Q (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQQ : H n (Q (Q (S n))) := r04 hGSQ
  have hWSQQ : W (Q (Q (S n))) := r25 (Q (S n))
  exact ⟨hHSQQ, hWSQQ⟩
#print axioms cert_HW_SQQ

theorem cert_HW_SSQ (n : B) : H n (Q (S (S n))) ∧ W (Q (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSQ : H n (Q (S (S n))) := r04 hGSS
  have hWSSQ : W (Q (S (S n))) := r25 (S (S n))
  exact ⟨hHSSQ, hWSSQ⟩
#print axioms cert_HW_SSQ

theorem cert_H_D (n : B) : H n (D n) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  exact hHD
#print axioms cert_H_D

theorem cert_H_DD (n : B) : H n (D (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  exact hHDD
#print axioms cert_H_DD

theorem cert_H_DDD (n : B) : H n (D (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDD : H n (D (D (D n))) := r03 hGDD
  exact hHDDD
#print axioms cert_H_DDD

theorem cert_H_DDF (n : B) : H n (F (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDF : H n (F (D (D n))) := r07 hHDD
  exact hHDDF
#print axioms cert_H_DDF

theorem cert_H_DDL (n : B) : H n (L (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hHDDL : H n (L (D (D n))) := r08 hHDD
  exact hHDDL
#print axioms cert_H_DDL

theorem cert_H_DDQ (n : B) : H n (Q (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDQ : H n (Q (D (D n))) := r04 hGDD
  exact hHDDQ
#print axioms cert_H_DDQ

theorem cert_H_DDS (n : B) : H n (S (D (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDD : H n (D (D n)) := r03 hGD
  have hGDD : G n (D (D n)) := r09 hHDD
  have hHDDS : H n (S (D (D n))) := r02 hGDD
  exact hHDDS
#print axioms cert_H_DDS

theorem cert_H_DF (n : B) : H n (F (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  exact hHDF
#print axioms cert_H_DF

theorem cert_H_DFD (n : B) : H n (D (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFD : H n (D (F (D n))) := r03 hGDF
  exact hHDFD
#print axioms cert_H_DFD

theorem cert_H_DFF (n : B) : H n (F (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFF : H n (F (F (D n))) := r07 hHDF
  exact hHDFF
#print axioms cert_H_DFF

theorem cert_H_DFL (n : B) : H n (L (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDF : H n (F (D n)) := r07 hHD
  have hHDFL : H n (L (F (D n))) := r08 hHDF
  exact hHDFL
#print axioms cert_H_DFL

theorem cert_H_DFQ (n : B) : H n (Q (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFQ : H n (Q (F (D n))) := r04 hGDF
  exact hHDFQ
#print axioms cert_H_DFQ

theorem cert_H_DFS (n : B) : H n (S (F (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDF : G n (F (D n)) := r05 hGD
  have hHDFS : H n (S (F (D n))) := r02 hGDF
  exact hHDFS
#print axioms cert_H_DFS

theorem cert_H_DL (n : B) : H n (L (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  exact hHDL
#print axioms cert_H_DL

theorem cert_H_DLD (n : B) : H n (D (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLD : H n (D (L (D n))) := r03 hGDL
  exact hHDLD
#print axioms cert_H_DLD

theorem cert_H_DLF (n : B) : H n (F (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLF : H n (F (L (D n))) := r07 hHDL
  exact hHDLF
#print axioms cert_H_DLF

theorem cert_H_DLL (n : B) : H n (L (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hHDL : H n (L (D n)) := r08 hHD
  have hHDLL : H n (L (L (D n))) := r08 hHDL
  exact hHDLL
#print axioms cert_H_DLL

theorem cert_H_DLQ (n : B) : H n (Q (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLQ : H n (Q (L (D n))) := r04 hGDL
  exact hHDLQ
#print axioms cert_H_DLQ

theorem cert_H_DLS (n : B) : H n (S (L (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hGDL : G n (L (D n)) := r06 hGD
  have hHDLS : H n (S (L (D n))) := r02 hGDL
  exact hHDLS
#print axioms cert_H_DLS

theorem cert_H_DQ (n : B) : H n (Q (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  exact hHDQ
#print axioms cert_H_DQ

theorem cert_H_DQD (n : B) : H n (D (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQD : H n (D (Q (D n))) := r03 hGDQ
  exact hHDQD
#print axioms cert_H_DQD

theorem cert_H_DQF (n : B) : H n (F (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQF : H n (F (Q (D n))) := r07 hHDQ
  exact hHDQF
#print axioms cert_H_DQF

theorem cert_H_DQL (n : B) : H n (L (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hHDQL : H n (L (Q (D n))) := r08 hHDQ
  exact hHDQL
#print axioms cert_H_DQL

theorem cert_H_DQQ (n : B) : H n (Q (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQQ : H n (Q (Q (D n))) := r04 hGDQ
  exact hHDQQ
#print axioms cert_H_DQQ

theorem cert_H_DQS (n : B) : H n (S (Q (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDQ : H n (Q (D n)) := r04 hGD
  have hGDQ : G n (Q (D n)) := r09 hHDQ
  have hHDQS : H n (S (Q (D n))) := r02 hGDQ
  exact hHDQS
#print axioms cert_H_DQS

theorem cert_H_DS (n : B) : H n (S (D n)) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  exact hHDS
#print axioms cert_H_DS

theorem cert_H_DSD (n : B) : H n (D (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSD : H n (D (S (D n))) := r03 hGDS
  exact hHDSD
#print axioms cert_H_DSD

theorem cert_H_DSF (n : B) : H n (F (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSF : H n (F (S (D n))) := r07 hHDS
  exact hHDSF
#print axioms cert_H_DSF

theorem cert_H_DSL (n : B) : H n (L (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hHDSL : H n (L (S (D n))) := r08 hHDS
  exact hHDSL
#print axioms cert_H_DSL

theorem cert_H_DSQ (n : B) : H n (Q (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSQ : H n (Q (S (D n))) := r04 hGDS
  exact hHDSQ
#print axioms cert_H_DSQ

theorem cert_H_DSS (n : B) : H n (S (S (D n))) := by
  have hG : G n n := r01 n
  have hHD : H n (D n) := r03 hG
  have hGD : G n (D n) := r09 hHD
  have hHDS : H n (S (D n)) := r02 hGD
  have hGDS : G n (S (D n)) := r09 hHDS
  have hHDSS : H n (S (S (D n))) := r02 hGDS
  exact hHDSS
#print axioms cert_H_DSS

theorem cert_H_FD (n : B) : H n (D (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  exact hHFD
#print axioms cert_H_FD

theorem cert_H_FDD (n : B) : H n (D (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDD : H n (D (D (F n))) := r03 hGFD
  exact hHFDD
#print axioms cert_H_FDD

theorem cert_H_FDF (n : B) : H n (F (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDF : H n (F (D (F n))) := r07 hHFD
  exact hHFDF
#print axioms cert_H_FDF

theorem cert_H_FDL (n : B) : H n (L (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hHFDL : H n (L (D (F n))) := r08 hHFD
  exact hHFDL
#print axioms cert_H_FDL

theorem cert_H_FDQ (n : B) : H n (Q (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDQ : H n (Q (D (F n))) := r04 hGFD
  exact hHFDQ
#print axioms cert_H_FDQ

theorem cert_H_FDS (n : B) : H n (S (D (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFD : H n (D (F n)) := r03 hGF
  have hGFD : G n (D (F n)) := r09 hHFD
  have hHFDS : H n (S (D (F n))) := r02 hGFD
  exact hHFDS
#print axioms cert_H_FDS

theorem cert_H_FFD (n : B) : H n (D (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFD : H n (D (F (F n))) := r03 hGFF
  exact hHFFD
#print axioms cert_H_FFD

theorem cert_H_FFQ (n : B) : H n (Q (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFQ : H n (Q (F (F n))) := r04 hGFF
  exact hHFFQ
#print axioms cert_H_FFQ

theorem cert_H_FFS (n : B) : H n (S (F (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFF : G n (F (F n)) := r05 hGF
  have hHFFS : H n (S (F (F n))) := r02 hGFF
  exact hHFFS
#print axioms cert_H_FFS

theorem cert_H_FLD (n : B) : H n (D (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLD : H n (D (L (F n))) := r03 hGFL
  exact hHFLD
#print axioms cert_H_FLD

theorem cert_H_FLQ (n : B) : H n (Q (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLQ : H n (Q (L (F n))) := r04 hGFL
  exact hHFLQ
#print axioms cert_H_FLQ

theorem cert_H_FLS (n : B) : H n (S (L (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hGFL : G n (L (F n)) := r06 hGF
  have hHFLS : H n (S (L (F n))) := r02 hGFL
  exact hHFLS
#print axioms cert_H_FLS

theorem cert_H_FQ (n : B) : H n (Q (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  exact hHFQ
#print axioms cert_H_FQ

theorem cert_H_FQD (n : B) : H n (D (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQD : H n (D (Q (F n))) := r03 hGFQ
  exact hHFQD
#print axioms cert_H_FQD

theorem cert_H_FQF (n : B) : H n (F (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQF : H n (F (Q (F n))) := r07 hHFQ
  exact hHFQF
#print axioms cert_H_FQF

theorem cert_H_FQL (n : B) : H n (L (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hHFQL : H n (L (Q (F n))) := r08 hHFQ
  exact hHFQL
#print axioms cert_H_FQL

theorem cert_H_FQQ (n : B) : H n (Q (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQQ : H n (Q (Q (F n))) := r04 hGFQ
  exact hHFQQ
#print axioms cert_H_FQQ

theorem cert_H_FQS (n : B) : H n (S (Q (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFQ : H n (Q (F n)) := r04 hGF
  have hGFQ : G n (Q (F n)) := r09 hHFQ
  have hHFQS : H n (S (Q (F n))) := r02 hGFQ
  exact hHFQS
#print axioms cert_H_FQS

theorem cert_H_FS (n : B) : H n (S (F n)) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  exact hHFS
#print axioms cert_H_FS

theorem cert_H_FSD (n : B) : H n (D (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSD : H n (D (S (F n))) := r03 hGFS
  exact hHFSD
#print axioms cert_H_FSD

theorem cert_H_FSF (n : B) : H n (F (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSF : H n (F (S (F n))) := r07 hHFS
  exact hHFSF
#print axioms cert_H_FSF

theorem cert_H_FSL (n : B) : H n (L (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hHFSL : H n (L (S (F n))) := r08 hHFS
  exact hHFSL
#print axioms cert_H_FSL

theorem cert_H_FSP (n : B) : H n (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := r10 hG
  have hXFS : X n (S (F n)) := r14 hMF
  have hHFSP : H n (P (S (F n))) := r15 hXFS
  exact hHFSP
#print axioms cert_H_FSP

theorem cert_H_FSQ (n : B) : H n (Q (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSQ : H n (Q (S (F n))) := r04 hGFS
  exact hHFSQ
#print axioms cert_H_FSQ

theorem cert_H_FSS (n : B) : H n (S (S (F n))) := by
  have hG : G n n := r01 n
  have hGF : G n (F n) := r05 hG
  have hHFS : H n (S (F n)) := r02 hGF
  have hGFS : G n (S (F n)) := r09 hHFS
  have hHFSS : H n (S (S (F n))) := r02 hGFS
  exact hHFSS
#print axioms cert_H_FSS

theorem cert_H_LD (n : B) : H n (D (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  exact hHLD
#print axioms cert_H_LD

theorem cert_H_LDD (n : B) : H n (D (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDD : H n (D (D (L n))) := r03 hGLD
  exact hHLDD
#print axioms cert_H_LDD

theorem cert_H_LDF (n : B) : H n (F (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDF : H n (F (D (L n))) := r07 hHLD
  exact hHLDF
#print axioms cert_H_LDF

theorem cert_H_LDL (n : B) : H n (L (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hHLDL : H n (L (D (L n))) := r08 hHLD
  exact hHLDL
#print axioms cert_H_LDL

theorem cert_H_LDQ (n : B) : H n (Q (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDQ : H n (Q (D (L n))) := r04 hGLD
  exact hHLDQ
#print axioms cert_H_LDQ

theorem cert_H_LDS (n : B) : H n (S (D (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLD : H n (D (L n)) := r03 hGL
  have hGLD : G n (D (L n)) := r09 hHLD
  have hHLDS : H n (S (D (L n))) := r02 hGLD
  exact hHLDS
#print axioms cert_H_LDS

theorem cert_H_LFD (n : B) : H n (D (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFD : H n (D (F (L n))) := r03 hGLF
  exact hHLFD
#print axioms cert_H_LFD

theorem cert_H_LFQ (n : B) : H n (Q (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFQ : H n (Q (F (L n))) := r04 hGLF
  exact hHLFQ
#print axioms cert_H_LFQ

theorem cert_H_LFS (n : B) : H n (S (F (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLF : G n (F (L n)) := r05 hGL
  have hHLFS : H n (S (F (L n))) := r02 hGLF
  exact hHLFS
#print axioms cert_H_LFS

theorem cert_H_LLD (n : B) : H n (D (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLD : H n (D (L (L n))) := r03 hGLL
  exact hHLLD
#print axioms cert_H_LLD

theorem cert_H_LLQ (n : B) : H n (Q (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLQ : H n (Q (L (L n))) := r04 hGLL
  exact hHLLQ
#print axioms cert_H_LLQ

theorem cert_H_LLS (n : B) : H n (S (L (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hGLL : G n (L (L n)) := r06 hGL
  have hHLLS : H n (S (L (L n))) := r02 hGLL
  exact hHLLS
#print axioms cert_H_LLS

theorem cert_H_LQ (n : B) : H n (Q (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  exact hHLQ
#print axioms cert_H_LQ

theorem cert_H_LQD (n : B) : H n (D (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQD : H n (D (Q (L n))) := r03 hGLQ
  exact hHLQD
#print axioms cert_H_LQD

theorem cert_H_LQF (n : B) : H n (F (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQF : H n (F (Q (L n))) := r07 hHLQ
  exact hHLQF
#print axioms cert_H_LQF

theorem cert_H_LQL (n : B) : H n (L (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hHLQL : H n (L (Q (L n))) := r08 hHLQ
  exact hHLQL
#print axioms cert_H_LQL

theorem cert_H_LQQ (n : B) : H n (Q (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQQ : H n (Q (Q (L n))) := r04 hGLQ
  exact hHLQQ
#print axioms cert_H_LQQ

theorem cert_H_LQS (n : B) : H n (S (Q (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLQ : H n (Q (L n)) := r04 hGL
  have hGLQ : G n (Q (L n)) := r09 hHLQ
  have hHLQS : H n (S (Q (L n))) := r02 hGLQ
  exact hHLQS
#print axioms cert_H_LQS

theorem cert_H_LS (n : B) : H n (S (L n)) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  exact hHLS
#print axioms cert_H_LS

theorem cert_H_LSD (n : B) : H n (D (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSD : H n (D (S (L n))) := r03 hGLS
  exact hHLSD
#print axioms cert_H_LSD

theorem cert_H_LSF (n : B) : H n (F (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSF : H n (F (S (L n))) := r07 hHLS
  exact hHLSF
#print axioms cert_H_LSF

theorem cert_H_LSL (n : B) : H n (L (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hHLSL : H n (L (S (L n))) := r08 hHLS
  exact hHLSL
#print axioms cert_H_LSL

theorem cert_H_LSP (n : B) : H n (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := r11 hG
  have hXLS : X n (S (L n)) := r14 hML
  have hHLSP : H n (P (S (L n))) := r15 hXLS
  exact hHLSP
#print axioms cert_H_LSP

theorem cert_H_LSQ (n : B) : H n (Q (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSQ : H n (Q (S (L n))) := r04 hGLS
  exact hHLSQ
#print axioms cert_H_LSQ

theorem cert_H_LSS (n : B) : H n (S (S (L n))) := by
  have hG : G n n := r01 n
  have hGL : G n (L n) := r06 hG
  have hHLS : H n (S (L n)) := r02 hGL
  have hGLS : G n (S (L n)) := r09 hHLS
  have hHLSS : H n (S (S (L n))) := r02 hGLS
  exact hHLSS
#print axioms cert_H_LSS

theorem cert_H_Q (n : B) : H n (Q n) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  exact hHQ
#print axioms cert_H_Q

theorem cert_H_QD (n : B) : H n (D (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  exact hHQD
#print axioms cert_H_QD

theorem cert_H_QDD (n : B) : H n (D (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDD : H n (D (D (Q n))) := r03 hGQD
  exact hHQDD
#print axioms cert_H_QDD

theorem cert_H_QDF (n : B) : H n (F (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDF : H n (F (D (Q n))) := r07 hHQD
  exact hHQDF
#print axioms cert_H_QDF

theorem cert_H_QDL (n : B) : H n (L (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hHQDL : H n (L (D (Q n))) := r08 hHQD
  exact hHQDL
#print axioms cert_H_QDL

theorem cert_H_QDQ (n : B) : H n (Q (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDQ : H n (Q (D (Q n))) := r04 hGQD
  exact hHQDQ
#print axioms cert_H_QDQ

theorem cert_H_QDS (n : B) : H n (S (D (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQD : H n (D (Q n)) := r03 hGQ
  have hGQD : G n (D (Q n)) := r09 hHQD
  have hHQDS : H n (S (D (Q n))) := r02 hGQD
  exact hHQDS
#print axioms cert_H_QDS

theorem cert_H_QF (n : B) : H n (F (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  exact hHQF
#print axioms cert_H_QF

theorem cert_H_QFD (n : B) : H n (D (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFD : H n (D (F (Q n))) := r03 hGQF
  exact hHQFD
#print axioms cert_H_QFD

theorem cert_H_QFF (n : B) : H n (F (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFF : H n (F (F (Q n))) := r07 hHQF
  exact hHQFF
#print axioms cert_H_QFF

theorem cert_H_QFL (n : B) : H n (L (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQF : H n (F (Q n)) := r07 hHQ
  have hHQFL : H n (L (F (Q n))) := r08 hHQF
  exact hHQFL
#print axioms cert_H_QFL

theorem cert_H_QFQ (n : B) : H n (Q (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFQ : H n (Q (F (Q n))) := r04 hGQF
  exact hHQFQ
#print axioms cert_H_QFQ

theorem cert_H_QFS (n : B) : H n (S (F (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQF : G n (F (Q n)) := r05 hGQ
  have hHQFS : H n (S (F (Q n))) := r02 hGQF
  exact hHQFS
#print axioms cert_H_QFS

theorem cert_H_QL (n : B) : H n (L (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  exact hHQL
#print axioms cert_H_QL

theorem cert_H_QLD (n : B) : H n (D (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLD : H n (D (L (Q n))) := r03 hGQL
  exact hHQLD
#print axioms cert_H_QLD

theorem cert_H_QLF (n : B) : H n (F (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLF : H n (F (L (Q n))) := r07 hHQL
  exact hHQLF
#print axioms cert_H_QLF

theorem cert_H_QLL (n : B) : H n (L (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hHQL : H n (L (Q n)) := r08 hHQ
  have hHQLL : H n (L (L (Q n))) := r08 hHQL
  exact hHQLL
#print axioms cert_H_QLL

theorem cert_H_QLQ (n : B) : H n (Q (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLQ : H n (Q (L (Q n))) := r04 hGQL
  exact hHQLQ
#print axioms cert_H_QLQ

theorem cert_H_QLS (n : B) : H n (S (L (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hGQL : G n (L (Q n)) := r06 hGQ
  have hHQLS : H n (S (L (Q n))) := r02 hGQL
  exact hHQLS
#print axioms cert_H_QLS

theorem cert_H_QQ (n : B) : H n (Q (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  exact hHQQ
#print axioms cert_H_QQ

theorem cert_H_QQD (n : B) : H n (D (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQD : H n (D (Q (Q n))) := r03 hGQQ
  exact hHQQD
#print axioms cert_H_QQD

theorem cert_H_QQF (n : B) : H n (F (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQF : H n (F (Q (Q n))) := r07 hHQQ
  exact hHQQF
#print axioms cert_H_QQF

theorem cert_H_QQL (n : B) : H n (L (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hHQQL : H n (L (Q (Q n))) := r08 hHQQ
  exact hHQQL
#print axioms cert_H_QQL

theorem cert_H_QQQ (n : B) : H n (Q (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQQ : H n (Q (Q (Q n))) := r04 hGQQ
  exact hHQQQ
#print axioms cert_H_QQQ

theorem cert_H_QQS (n : B) : H n (S (Q (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQQ : H n (Q (Q n)) := r04 hGQ
  have hGQQ : G n (Q (Q n)) := r09 hHQQ
  have hHQQS : H n (S (Q (Q n))) := r02 hGQQ
  exact hHQQS
#print axioms cert_H_QQS

theorem cert_H_QS (n : B) : H n (S (Q n)) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  exact hHQS
#print axioms cert_H_QS

theorem cert_H_QSD (n : B) : H n (D (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSD : H n (D (S (Q n))) := r03 hGQS
  exact hHQSD
#print axioms cert_H_QSD

theorem cert_H_QSF (n : B) : H n (F (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSF : H n (F (S (Q n))) := r07 hHQS
  exact hHQSF
#print axioms cert_H_QSF

theorem cert_H_QSL (n : B) : H n (L (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hHQSL : H n (L (S (Q n))) := r08 hHQS
  exact hHQSL
#print axioms cert_H_QSL

theorem cert_H_QSQ (n : B) : H n (Q (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSQ : H n (Q (S (Q n))) := r04 hGQS
  exact hHQSQ
#print axioms cert_H_QSQ

theorem cert_H_QSS (n : B) : H n (S (S (Q n))) := by
  have hG : G n n := r01 n
  have hHQ : H n (Q n) := r04 hG
  have hGQ : G n (Q n) := r09 hHQ
  have hHQS : H n (S (Q n)) := r02 hGQ
  have hGQS : G n (S (Q n)) := r09 hHQS
  have hHQSS : H n (S (S (Q n))) := r02 hGQS
  exact hHQSS
#print axioms cert_H_QSS

theorem cert_H_S (n : B) : H n (S n) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  exact hHS
#print axioms cert_H_S

theorem cert_H_SD (n : B) : H n (D (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  exact hHSD
#print axioms cert_H_SD

theorem cert_H_SDD (n : B) : H n (D (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDD : H n (D (D (S n))) := r03 hGSD
  exact hHSDD
#print axioms cert_H_SDD

theorem cert_H_SDF (n : B) : H n (F (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDF : H n (F (D (S n))) := r07 hHSD
  exact hHSDF
#print axioms cert_H_SDF

theorem cert_H_SDL (n : B) : H n (L (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hHSDL : H n (L (D (S n))) := r08 hHSD
  exact hHSDL
#print axioms cert_H_SDL

theorem cert_H_SDQ (n : B) : H n (Q (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDQ : H n (Q (D (S n))) := r04 hGSD
  exact hHSDQ
#print axioms cert_H_SDQ

theorem cert_H_SDS (n : B) : H n (S (D (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSD : H n (D (S n)) := r03 hGS
  have hGSD : G n (D (S n)) := r09 hHSD
  have hHSDS : H n (S (D (S n))) := r02 hGSD
  exact hHSDS
#print axioms cert_H_SDS

theorem cert_H_SF (n : B) : H n (F (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  exact hHSF
#print axioms cert_H_SF

theorem cert_H_SFD (n : B) : H n (D (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFD : H n (D (F (S n))) := r03 hGSF
  exact hHSFD
#print axioms cert_H_SFD

theorem cert_H_SFF (n : B) : H n (F (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFF : H n (F (F (S n))) := r07 hHSF
  exact hHSFF
#print axioms cert_H_SFF

theorem cert_H_SFL (n : B) : H n (L (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSF : H n (F (S n)) := r07 hHS
  have hHSFL : H n (L (F (S n))) := r08 hHSF
  exact hHSFL
#print axioms cert_H_SFL

theorem cert_H_SFQ (n : B) : H n (Q (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFQ : H n (Q (F (S n))) := r04 hGSF
  exact hHSFQ
#print axioms cert_H_SFQ

theorem cert_H_SFS (n : B) : H n (S (F (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSF : G n (F (S n)) := r05 hGS
  have hHSFS : H n (S (F (S n))) := r02 hGSF
  exact hHSFS
#print axioms cert_H_SFS

theorem cert_H_SL (n : B) : H n (L (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  exact hHSL
#print axioms cert_H_SL

theorem cert_H_SLD (n : B) : H n (D (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLD : H n (D (L (S n))) := r03 hGSL
  exact hHSLD
#print axioms cert_H_SLD

theorem cert_H_SLF (n : B) : H n (F (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLF : H n (F (L (S n))) := r07 hHSL
  exact hHSLF
#print axioms cert_H_SLF

theorem cert_H_SLL (n : B) : H n (L (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hHSL : H n (L (S n)) := r08 hHS
  have hHSLL : H n (L (L (S n))) := r08 hHSL
  exact hHSLL
#print axioms cert_H_SLL

theorem cert_H_SLQ (n : B) : H n (Q (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLQ : H n (Q (L (S n))) := r04 hGSL
  exact hHSLQ
#print axioms cert_H_SLQ

theorem cert_H_SLS (n : B) : H n (S (L (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hGSL : G n (L (S n)) := r06 hGS
  have hHSLS : H n (S (L (S n))) := r02 hGSL
  exact hHSLS
#print axioms cert_H_SLS

theorem cert_H_SQ (n : B) : H n (Q (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  exact hHSQ
#print axioms cert_H_SQ

theorem cert_H_SQD (n : B) : H n (D (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQD : H n (D (Q (S n))) := r03 hGSQ
  exact hHSQD
#print axioms cert_H_SQD

theorem cert_H_SQF (n : B) : H n (F (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQF : H n (F (Q (S n))) := r07 hHSQ
  exact hHSQF
#print axioms cert_H_SQF

theorem cert_H_SQL (n : B) : H n (L (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hHSQL : H n (L (Q (S n))) := r08 hHSQ
  exact hHSQL
#print axioms cert_H_SQL

theorem cert_H_SQQ (n : B) : H n (Q (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQQ : H n (Q (Q (S n))) := r04 hGSQ
  exact hHSQQ
#print axioms cert_H_SQQ

theorem cert_H_SQS (n : B) : H n (S (Q (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSQ : H n (Q (S n)) := r04 hGS
  have hGSQ : G n (Q (S n)) := r09 hHSQ
  have hHSQS : H n (S (Q (S n))) := r02 hGSQ
  exact hHSQS
#print axioms cert_H_SQS

theorem cert_H_SS (n : B) : H n (S (S n)) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  exact hHSS
#print axioms cert_H_SS

theorem cert_H_SSD (n : B) : H n (D (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSD : H n (D (S (S n))) := r03 hGSS
  exact hHSSD
#print axioms cert_H_SSD

theorem cert_H_SSF (n : B) : H n (F (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSF : H n (F (S (S n))) := r07 hHSS
  exact hHSSF
#print axioms cert_H_SSF

theorem cert_H_SSL (n : B) : H n (L (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hHSSL : H n (L (S (S n))) := r08 hHSS
  exact hHSSL
#print axioms cert_H_SSL

theorem cert_H_SSQ (n : B) : H n (Q (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSQ : H n (Q (S (S n))) := r04 hGSS
  exact hHSSQ
#print axioms cert_H_SSQ

theorem cert_H_SSS (n : B) : H n (S (S (S n))) := by
  have hG : G n n := r01 n
  have hHS : H n (S n) := r02 hG
  have hGS : G n (S n) := r09 hHS
  have hHSS : H n (S (S n)) := r02 hGS
  have hGSS : G n (S (S n)) := r09 hHSS
  have hHSSS : H n (S (S (S n))) := r02 hGSS
  exact hHSSS
#print axioms cert_H_SSS

end ProofNodes
