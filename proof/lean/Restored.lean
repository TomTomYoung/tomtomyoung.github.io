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

theorem candidate_empty : ¬ (∀ n t : B, X n (S t)) := by
  intro h
  exact h ⟨2, by decide⟩ ⟨3, by decide⟩  2 (by decide) (by decide) (by decide)
#print axioms candidate_empty

theorem candidate_G : ¬ (∀ n t : B, G n t → X n (S t)) := by
  intro h
  exact h ⟨2, by decide⟩ ⟨3, by decide⟩ (by unfold G; decide) 2 (by decide) (by decide) (by decide)
#print axioms candidate_G

theorem candidate_E : ¬ (∀ n t : B, E t → X n (S t)) := by
  intro h
  exact h ⟨3, by decide⟩ ⟨2, by decide⟩ (by unfold E; decide) 3 (by decide) (by decide) (by decide)
#print axioms candidate_E

theorem candidate_GE : ¬ (∀ n t : B, G n t → E t → X n (S t)) := by
  intro h
  exact h ⟨3, by decide⟩ ⟨8, by decide⟩ (by unfold G; decide) (by unfold E; decide) 3 (by decide) (by decide) (by decide)
#print axioms candidate_GE

theorem candidate_M : ∀ n t : B, M n t → X n (S t) := by
  intro n t hM
  unfold M at hM
  intro d hd le divides
  change d ∣ t.val + 1 at divides
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms candidate_M

theorem candidate_GM : ∀ n t : B, G n t → M n t → X n (S t) := by
  intro n t hG hM
  unfold G at hG
  unfold M at hM
  intro d hd le divides
  change d ∣ t.val + 1 at divides
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms candidate_GM

theorem candidate_EM : ∀ n t : B, E t → M n t → X n (S t) := by
  intro n t hE hM
  unfold E at hE
  unfold M at hM
  intro d hd le divides
  change d ∣ t.val + 1 at divides
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms candidate_EM

theorem candidate_GEM : ∀ n t : B, G n t → E t → M n t → X n (S t) := by
  intro n t hG hE hM
  unfold G at hG
  unfold E at hE
  unfold M at hM
  intro d hd le divides
  change d ∣ t.val + 1 at divides
  grind [Nat.dvd_add_right, Nat.dvd_one]
#print axioms candidate_GEM

theorem r14 {n t : B} (h : M n t) : X n (S t) := candidate_M n t h

end ProofNodes

namespace ProofNodes

theorem cert_HR_FSP (n : B) : H n (P (S (F n))) ∧ R (P (S (F n))) := by
  have hG : G n n := r01 n
  have hMF : M n (F n) := r10 hG
  have hXFS : X n (S (F n)) := r14 hMF
  have hHFSP : H n (P (S (F n))) := r15 hXFS
  have hRFSP : R (P (S (F n))) := r16 (S (F n))
  exact ⟨hHFSP, hRFSP⟩

theorem above_FSP (a : Nat) : ∃ p : Nat, a < p ∧ Prime p := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, prime⟩ := cert_HR_FSP n
  exact ⟨(P (S (F n))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, prime⟩

theorem infinite_FSP (xs : List Nat) : ∃ p : Nat, Prime p ∧ p ∉ xs := by
  obtain ⟨p, gt, prime⟩ := above_FSP (bound xs)
  exact ⟨p, prime, fun hp => Nat.not_le_of_lt gt (memBound hp)⟩

#check infinite_FSP
#print axioms infinite_FSP

theorem cert_HR_LSP (n : B) : H n (P (S (L n))) ∧ R (P (S (L n))) := by
  have hG : G n n := r01 n
  have hML : M n (L n) := r11 hG
  have hXLS : X n (S (L n)) := r14 hML
  have hHLSP : H n (P (S (L n))) := r15 hXLS
  have hRLSP : R (P (S (L n))) := r16 (S (L n))
  exact ⟨hHLSP, hRLSP⟩

theorem above_LSP (a : Nat) : ∃ p : Nat, a < p ∧ Prime p := by
  let n : B := ⟨max a 2, Nat.le_max_right _ _⟩
  obtain ⟨gt, prime⟩ := cert_HR_LSP n
  exact ⟨(P (S (L n))).val, Nat.lt_of_le_of_lt (Nat.le_max_left a 2) gt, prime⟩

theorem infinite_LSP (xs : List Nat) : ∃ p : Nat, Prime p ∧ p ∉ xs := by
  obtain ⟨p, gt, prime⟩ := above_LSP (bound xs)
  exact ⟨p, prime, fun hp => Nat.not_le_of_lt gt (memBound hp)⟩

#check infinite_LSP
#print axioms infinite_LSP

end ProofNodes
