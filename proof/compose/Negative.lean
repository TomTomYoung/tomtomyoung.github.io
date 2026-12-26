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

namespace ProofNodes
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem bigPrime181457 : Prime 181457 := primeCert 181457 424 (by decide) (by decide) (by decide)

theorem bigPrime1277 : Prime 1277 := primeCert 1277 34 (by decide) (by decide) (by decide)

theorem src_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)

theorem src_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide

theorem src_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)

theorem src_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide

theorem src_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide

theorem src_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩

theorem src_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩

theorem src_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide

theorem src_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩

theorem src_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩

theorem src_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide

theorem src_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide

theorem src_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide

theorem src_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide

theorem src_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩

theorem src_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩

theorem src_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide

theorem src_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide

theorem src_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_3_7 : G (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide

theorem src_H_3_7 : H (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide

theorem src_X_3_7 : X (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide

theorem src_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)

theorem src_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide

theorem src_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide

theorem src_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide

theorem src_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide

theorem src_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide

theorem src_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩

theorem src_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩

theorem src_G_2_7 : G (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_7 : H (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_7 : X (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_5_64 : G (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide

theorem src_H_5_64 : H (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide

theorem src_E_0_64 : E (⟨64, by decide⟩ : B) := by unfold E; decide

theorem src_W_0_64 : W (⟨64, by decide⟩ : B) := ⟨8, by decide⟩

theorem src_C_0_64 : C (⟨64, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩

theorem src_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide

theorem src_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide

theorem src_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide

theorem src_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)

theorem src_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide

theorem src_G_6_64 : G (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide

theorem src_H_6_64 : H (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide

theorem src_G_3_4 : G (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide

theorem src_H_3_4 : H (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide

theorem src_G_2_16 : G (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_16 : H (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide

theorem src_M_2_16 : M (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide

theorem src_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩

theorem src_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩

theorem src_G_2_36 : G (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_36 : H (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide

theorem src_M_2_36 : M (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_2_6 : G (⟨2, by decide⟩ : B) (⟨6, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_6 : H (⟨2, by decide⟩ : B) (⟨6, by decide⟩ : B) := by unfold H; decide

theorem src_M_2_6 : M (⟨2, by decide⟩ : B) (⟨6, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_E_0_6 : E (⟨6, by decide⟩ : B) := by unfold E; decide

theorem src_C_0_6 : C (⟨6, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩

theorem src_G_2_15 : G (⟨2, by decide⟩ : B) (⟨15, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_15 : H (⟨2, by decide⟩ : B) (⟨15, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_15 : X (⟨2, by decide⟩ : B) (⟨15, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_O_0_15 : O (⟨15, by decide⟩ : B) := by unfold O; decide

theorem src_C_0_15 : C (⟨15, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩

theorem src_G_17_64 : G (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide

theorem src_H_17_64 : H (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide

theorem src_G_2_64 : G (⟨2, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_64 : H (⟨2, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide

theorem src_M_2_64 : M (⟨2, by decide⟩ : B) (⟨64, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_3_3 : G (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide

theorem src_G_3_9 : G (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide

theorem src_H_3_9 : H (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide

theorem src_G_4_9 : G (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide

theorem src_H_4_9 : H (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide

theorem src_G_2_5 : G (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_5 : H (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_5 : X (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_G_2_11 : G (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_11 : H (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_11 : X (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_R_0_11 : R (⟨11, by decide⟩ : B) := primeCert 11 2 (by decide) (by decide) (by decide)

theorem src_O_0_11 : O (⟨11, by decide⟩ : B) := by unfold O; decide

theorem src_G_2_49 : G (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide

theorem src_H_2_49 : H (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide

theorem src_X_2_49 : X (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide

theorem src_O_0_49 : O (⟨49, by decide⟩ : B) := by unfold O; decide

theorem src_W_0_49 : W (⟨49, by decide⟩ : B) := ⟨7, by decide⟩

theorem src_C_0_49 : C (⟨49, by decide⟩ : B) := ⟨7, by decide, by decide, by decide⟩

theorem src_G_5_9 : G (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide

theorem src_H_5_9 : H (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide

theorem src_G_4_36 : G (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide

theorem src_H_4_36 : H (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide

theorem src_M_4_36 : M (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide

theorem src_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide

theorem src_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide

theorem src_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide

theorem src_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide

theorem src_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide

theorem src_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide

theorem src_G_7_9 : G (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide

theorem src_H_7_9 : H (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide

theorem src_G_5_3600 : G (⟨5, by decide⟩ : B) (⟨3600, by decide⟩ : B) := by unfold G; decide

theorem src_H_5_3600 : H (⟨5, by decide⟩ : B) (⟨3600, by decide⟩ : B) := by unfold H; decide

theorem src_M_5_3600 : M (⟨5, by decide⟩ : B) (⟨3600, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide

theorem src_E_0_3600 : E (⟨3600, by decide⟩ : B) := by unfold E; decide

theorem src_W_0_3600 : W (⟨3600, by decide⟩ : B) := ⟨60, by decide⟩

theorem src_C_0_3600 : C (⟨3600, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩

theorem src_G_6_9 : G (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide

theorem src_H_6_9 : H (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide

theorem src_G_10_81 : G (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide

theorem src_H_10_81 : H (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide

theorem src_O_0_81 : O (⟨81, by decide⟩ : B) := by unfold O; decide

theorem src_W_0_81 : W (⟨81, by decide⟩ : B) := ⟨9, by decide⟩

theorem src_C_0_81 : C (⟨81, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩

theorem src_G_9_81 : G (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide

theorem src_H_9_81 : H (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide

theorem value_SS_3 : (S (S (⟨3, by decide⟩ : B))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SS_9 : (S (S (⟨9, by decide⟩ : B))) = (⟨11, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SS_36 : (S (S (⟨36, by decide⟩ : B))) = (⟨38, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SS_2 : (S (S (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SS_4 : (S (S (⟨4, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SS_7 : (S (S (⟨7, by decide⟩ : B))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SS_25 : (S (S (⟨25, by decide⟩ : B))) = (⟨27, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_7 : (D (S (⟨7, by decide⟩ : B))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_25 : (D (S (⟨25, by decide⟩ : B))) = (⟨52, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_36 : (D (S (⟨36, by decide⟩ : B))) = (⟨74, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_2 : (D (S (⟨2, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_3 : (D (S (⟨3, by decide⟩ : B))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_4 : (D (S (⟨4, by decide⟩ : B))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SD_9 : (D (S (⟨9, by decide⟩ : B))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_2 : (Q (S (⟨2, by decide⟩ : B))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_4 : (Q (S (⟨4, by decide⟩ : B))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_7 : (Q (S (⟨7, by decide⟩ : B))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_25 : (Q (S (⟨25, by decide⟩ : B))) = (⟨676, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_3 : (Q (S (⟨3, by decide⟩ : B))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_9 : (Q (S (⟨9, by decide⟩ : B))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SQ_64 : (Q (S (⟨64, by decide⟩ : B))) = (⟨4225, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SF_2 : (F (S (⟨2, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SF_3 : (F (S (⟨3, by decide⟩ : B))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SF_4 : (F (S (⟨4, by decide⟩ : B))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SF_9 : (F (S (⟨9, by decide⟩ : B))) = (⟨3628800, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SL_2 : (L (S (⟨2, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SL_3 : (L (S (⟨3, by decide⟩ : B))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SL_4 : (L (S (⟨4, by decide⟩ : B))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SL_9 : (L (S (⟨9, by decide⟩ : B))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_5 : (P (S (⟨5, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_25 : (P (S (⟨25, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_64 : (P (S (⟨64, by decide⟩ : B))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_3 : (P (S (⟨3, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_9 : (P (S (⟨9, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_2 : (P (S (⟨2, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_SP_4 : (P (S (⟨4, by decide⟩ : B))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_2 : (S (D (⟨2, by decide⟩ : B))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_3 : (S (D (⟨3, by decide⟩ : B))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_4 : (S (D (⟨4, by decide⟩ : B))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_9 : (S (D (⟨9, by decide⟩ : B))) = (⟨19, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_7 : (S (D (⟨7, by decide⟩ : B))) = (⟨15, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_25 : (S (D (⟨25, by decide⟩ : B))) = (⟨51, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_16 : (S (D (⟨16, by decide⟩ : B))) = (⟨33, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DS_36 : (S (D (⟨36, by decide⟩ : B))) = (⟨73, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_4 : (D (D (⟨4, by decide⟩ : B))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_5 : (D (D (⟨5, by decide⟩ : B))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_25 : (D (D (⟨25, by decide⟩ : B))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_2 : (D (D (⟨2, by decide⟩ : B))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_3 : (D (D (⟨3, by decide⟩ : B))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_9 : (D (D (⟨9, by decide⟩ : B))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_6 : (D (D (⟨6, by decide⟩ : B))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DD_15 : (D (D (⟨15, by decide⟩ : B))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DQ_4 : (Q (D (⟨4, by decide⟩ : B))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DQ_5 : (Q (D (⟨5, by decide⟩ : B))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DQ_25 : (Q (D (⟨25, by decide⟩ : B))) = (⟨2500, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DQ_2 : (Q (D (⟨2, by decide⟩ : B))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DQ_3 : (Q (D (⟨3, by decide⟩ : B))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DQ_9 : (Q (D (⟨9, by decide⟩ : B))) = (⟨324, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DF_2 : (F (D (⟨2, by decide⟩ : B))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DF_3 : (F (D (⟨3, by decide⟩ : B))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DF_4 : (F (D (⟨4, by decide⟩ : B))) = (⟨40320, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DF_9 : (F (D (⟨9, by decide⟩ : B))) = (⟨6402373705728000, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DL_2 : (L (D (⟨2, by decide⟩ : B))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DL_3 : (L (D (⟨3, by decide⟩ : B))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DL_4 : (L (D (⟨4, by decide⟩ : B))) = (⟨840, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DL_9 : (L (D (⟨9, by decide⟩ : B))) = (⟨12252240, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_5 : (P (D (⟨5, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_25 : (P (D (⟨25, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_36 : (P (D (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_2 : (P (D (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_3 : (P (D (⟨3, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_4 : (P (D (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_DP_9 : (P (D (⟨9, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_2 : (S (Q (⟨2, by decide⟩ : B))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_4 : (S (Q (⟨4, by decide⟩ : B))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_5 : (S (Q (⟨5, by decide⟩ : B))) = (⟨26, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_25 : (S (Q (⟨25, by decide⟩ : B))) = (⟨626, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_3 : (S (Q (⟨3, by decide⟩ : B))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_9 : (S (Q (⟨9, by decide⟩ : B))) = (⟨82, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QS_64 : (S (Q (⟨64, by decide⟩ : B))) = (⟨4097, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QD_4 : (D (Q (⟨4, by decide⟩ : B))) = (⟨32, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QD_5 : (D (Q (⟨5, by decide⟩ : B))) = (⟨50, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QD_25 : (D (Q (⟨25, by decide⟩ : B))) = (⟨1250, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QD_2 : (D (Q (⟨2, by decide⟩ : B))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QD_3 : (D (Q (⟨3, by decide⟩ : B))) = (⟨18, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QD_9 : (D (Q (⟨9, by decide⟩ : B))) = (⟨162, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QQ_3 : (Q (Q (⟨3, by decide⟩ : B))) = (⟨81, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QQ_4 : (Q (Q (⟨4, by decide⟩ : B))) = (⟨256, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QQ_9 : (Q (Q (⟨9, by decide⟩ : B))) = (⟨6561, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QQ_2 : (Q (Q (⟨2, by decide⟩ : B))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QF_2 : (F (Q (⟨2, by decide⟩ : B))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QF_3 : (F (Q (⟨3, by decide⟩ : B))) = (⟨362880, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QF_4 : (F (Q (⟨4, by decide⟩ : B))) = (⟨20922789888000, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QF_9 : (F (Q (⟨9, by decide⟩ : B))) = (⟨5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QL_2 : (L (Q (⟨2, by decide⟩ : B))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QL_3 : (L (Q (⟨3, by decide⟩ : B))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QL_4 : (L (Q (⟨4, by decide⟩ : B))) = (⟨720720, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QL_9 : (L (Q (⟨9, by decide⟩ : B))) = (⟨97301577764381948734868316916891200, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QP_9 : (P (Q (⟨9, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QP_36 : (P (Q (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QP_2 : (P (Q (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QP_3 : (P (Q (⟨3, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_QP_4 : (P (Q (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FS_2 : (S (F (⟨2, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FS_3 : (S (F (⟨3, by decide⟩ : B))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FS_4 : (S (F (⟨4, by decide⟩ : B))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FS_9 : (S (F (⟨9, by decide⟩ : B))) = (⟨362881, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FS_5 : (S (F (⟨5, by decide⟩ : B))) = (⟨121, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FS_16 : (S (F (⟨16, by decide⟩ : B))) = (⟨20922789888001, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FD_2 : (D (F (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FD_3 : (D (F (⟨3, by decide⟩ : B))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FD_4 : (D (F (⟨4, by decide⟩ : B))) = (⟨48, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FD_9 : (D (F (⟨9, by decide⟩ : B))) = (⟨725760, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FQ_2 : (Q (F (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FQ_3 : (Q (F (⟨3, by decide⟩ : B))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FQ_4 : (Q (F (⟨4, by decide⟩ : B))) = (⟨576, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FQ_9 : (Q (F (⟨9, by decide⟩ : B))) = (⟨131681894400, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FF_2 : (F (F (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FF_3 : (F (F (⟨3, by decide⟩ : B))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FF_4 : (F (F (⟨4, by decide⟩ : B))) = (⟨620448401733239439360000, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FL_2 : (L (F (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FL_3 : (L (F (⟨3, by decide⟩ : B))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FL_4 : (L (F (⟨4, by decide⟩ : B))) = (⟨5354228880, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_5 : (P (F (⟨5, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_25 : (P (F (⟨25, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_36 : (P (F (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_2 : (P (F (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_3 : (P (F (⟨3, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_4 : (P (F (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_FP_9 : (P (F (⟨9, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_2 : (S (L (⟨2, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_3 : (S (L (⟨3, by decide⟩ : B))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_4 : (S (L (⟨4, by decide⟩ : B))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_9 : (S (L (⟨9, by decide⟩ : B))) = (⟨2521, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_11 : (S (L (⟨11, by decide⟩ : B))) = (⟨27721, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_16 : (S (L (⟨16, by decide⟩ : B))) = (⟨720721, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LS_49 : (S (L (⟨49, by decide⟩ : B))) = (⟨3099044504245996706401, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LD_2 : (D (L (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LD_3 : (D (L (⟨3, by decide⟩ : B))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LD_4 : (D (L (⟨4, by decide⟩ : B))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LD_9 : (D (L (⟨9, by decide⟩ : B))) = (⟨5040, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LQ_2 : (Q (L (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LQ_3 : (Q (L (⟨3, by decide⟩ : B))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LQ_4 : (Q (L (⟨4, by decide⟩ : B))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LQ_9 : (Q (L (⟨9, by decide⟩ : B))) = (⟨6350400, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LF_2 : (F (L (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LF_3 : (F (L (⟨3, by decide⟩ : B))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LF_4 : (F (L (⟨4, by decide⟩ : B))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LL_2 : (L (L (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LL_3 : (L (L (⟨3, by decide⟩ : B))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LL_4 : (L (L (⟨4, by decide⟩ : B))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_5 : (P (L (⟨5, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_25 : (P (L (⟨25, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_36 : (P (L (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_2 : (P (L (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_3 : (P (L (⟨3, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_4 : (P (L (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_LP_9 : (P (L (⟨9, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_9 : (S (P (⟨9, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_36 : (S (P (⟨36, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_2 : (S (P (⟨2, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_4 : (S (P (⟨4, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_5 : (S (P (⟨5, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_25 : (S (P (⟨25, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PS_3 : (S (P (⟨3, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_9 : (D (P (⟨9, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_3600 : (D (P (⟨3600, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_36 : (D (P (⟨36, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_5 : (D (P (⟨5, by decide⟩ : B))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_25 : (D (P (⟨25, by decide⟩ : B))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_2 : (D (P (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_3 : (D (P (⟨3, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PD_4 : (D (P (⟨4, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_81 : (Q (P (⟨81, by decide⟩ : B))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_3600 : (Q (P (⟨3600, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_36 : (Q (P (⟨36, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_3 : (Q (P (⟨3, by decide⟩ : B))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_9 : (Q (P (⟨9, by decide⟩ : B))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_2 : (Q (P (⟨2, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PQ_4 : (Q (P (⟨4, by decide⟩ : B))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PF_9 : (F (P (⟨9, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PF_36 : (F (P (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PF_2 : (F (P (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PF_4 : (F (P (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PF_3 : (F (P (⟨3, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PL_9 : (L (P (⟨9, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PL_36 : (L (P (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PL_2 : (L (P (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PL_4 : (L (P (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PL_3 : (L (P (⟨3, by decide⟩ : B))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PP_9 : (P (P (⟨9, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PP_36 : (P (P (⟨36, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PP_2 : (P (P (⟨2, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PP_3 : (P (P (⟨3, by decide⟩ : B))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)

theorem value_PP_4 : (P (P (⟨4, by decide⟩ : B))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)

theorem fail_SSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S t))) := by
  intro h
  have stop : ¬ G (S (S (S (⟨2, by decide⟩ : B)))) (S (S (⟨2, by decide⟩ : B))) := beyondG (S (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SSG_RE

theorem fail_SSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S t))) := by
  intro h
  have stop : ¬ G (S (S (S (⟨3, by decide⟩ : B)))) (S (S (⟨3, by decide⟩ : B))) := beyondG (S (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SSG_RO

theorem fail_SSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (S t))) := by
  intro h
  have stop : ¬ G (S (S (S (⟨4, by decide⟩ : B)))) (S (S (⟨4, by decide⟩ : B))) := beyondG (S (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SSG_EWC

theorem fail_SSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (S t))) := by
  intro h
  have stop : ¬ G (S (S (S (⟨9, by decide⟩ : B)))) (S (S (⟨9, by decide⟩ : B))) := beyondG (S (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SSG_OWC

theorem fail_SSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S t))) := by
  intro h
  have stop : ¬ H (S (S (S (⟨2, by decide⟩ : B)))) (S (S (⟨2, by decide⟩ : B))) := beyondH (S (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SSH_RE

theorem fail_SSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S t))) := by
  intro h
  have stop : ¬ H (S (S (S (⟨3, by decide⟩ : B)))) (S (S (⟨3, by decide⟩ : B))) := beyondH (S (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SSH_RO

theorem fail_SSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (S t))) := by
  intro h
  have stop : ¬ H (S (S (S (⟨4, by decide⟩ : B)))) (S (S (⟨4, by decide⟩ : B))) := beyondH (S (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SSH_EWC

theorem fail_SSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (S t))) := by
  intro h
  have stop : ¬ H (S (S (S (⟨9, by decide⟩ : B)))) (S (S (⟨9, by decide⟩ : B))) := beyondH (S (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SSH_OWC

theorem fail_SSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (S t))) := by
  intro h
  have stop : ¬ M (S (S (S (⟨2, by decide⟩ : B)))) (S (S (⟨2, by decide⟩ : B))) := beyondM (S (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SSM_RE

theorem fail_SSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (⟨3, by decide⟩ : B))) := by
    rw [value_SS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SSM_GHXRO

theorem fail_SSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (⟨9, by decide⟩ : B))) := by
    rw [value_SS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 11) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SSM_GHXOWC

theorem fail_SSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (⟨36, by decide⟩ : B))) := by
    rw [value_SS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 38) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_SSM_GHMEWC

theorem fail_SSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (⟨2, by decide⟩ : B))) := by
    rw [value_SS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SSX_GMRE

theorem fail_SSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (⟨4, by decide⟩ : B))) := by
    rw [value_SS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SSX_GHMEWC

theorem fail_SSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (⟨7, by decide⟩ : B))) := by
    rw [value_SS_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) src_G_3_7 src_H_3_7 src_X_3_7 src_R_0_7 src_O_0_7)
#print axioms fail_SSX_GHXRO

theorem fail_SSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (⟨25, by decide⟩ : B))) := by
    rw [value_SS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_SSX_GHXOWC

theorem fail_SSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (S t))) := by
  intro h
  have stop : ¬ R (S (S (⟨2, by decide⟩ : B))) := by
    rw [value_SS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SSR_GMRE

theorem fail_SSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S t))) := by
  intro h
  have stop : ¬ R (S (S (⟨4, by decide⟩ : B))) := by
    rw [value_SS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SSR_GHMEWC

theorem fail_SSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S t))) := by
  intro h
  have stop : ¬ R (S (S (⟨7, by decide⟩ : B))) := by
    rw [value_SS_7]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) src_G_2_7 src_H_2_7 src_X_2_7 src_R_0_7 src_O_0_7)
#print axioms fail_SSR_GHXRO

theorem fail_SSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S t))) := by
  intro h
  have stop : ¬ R (S (S (⟨25, by decide⟩ : B))) := by
    rw [value_SS_25]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_2_25 src_H_2_25 src_X_2_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_SSR_GHXOWC

theorem fail_SSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (S t))) := by
  intro h
  have stop : ¬ E (S (S (⟨3, by decide⟩ : B))) := by
    rw [value_SS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SSE_GHXRO

theorem fail_SSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (S t))) := by
  intro h
  have stop : ¬ E (S (S (⟨9, by decide⟩ : B))) := by
    rw [value_SS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SSE_GHXOWC

theorem fail_SSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (S t))) := by
  intro h
  have stop : ¬ O (S (S (⟨2, by decide⟩ : B))) := by
    rw [value_SS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SSO_GMRE

theorem fail_SSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (S t))) := by
  intro h
  have stop : ¬ O (S (S (⟨4, by decide⟩ : B))) := by
    rw [value_SS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SSO_GHMEWC

theorem fail_SSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S t))) := by
  intro h
  have stop : ¬ W (S (S (⟨3, by decide⟩ : B))) := by
    rw [value_SS_3]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SSW_GHXRO

theorem fail_SSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (S t))) := by
  intro h
  have stop : ¬ W (S (S (⟨4, by decide⟩ : B))) := by
    rw [value_SS_4]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SSW_GHMEWC

theorem fail_SSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S t))) := by
  intro h
  have stop : ¬ W (S (S (⟨9, by decide⟩ : B))) := by
    rw [value_SS_9]
    exact nonsquare (⟨11, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SSW_GHXOWC

theorem fail_SSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (S t))) := by
  intro h
  have stop : ¬ C (S (S (⟨3, by decide⟩ : B))) := by
    rw [value_SS_3]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SSC_GHXRO

theorem fail_SSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (S t))) := by
  intro h
  have stop : ¬ C (S (S (⟨9, by decide⟩ : B))) := by
    rw [value_SS_9]
    exact fun h => incompatible (show R (⟨11, by decide⟩ : B) from primeCert 11 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SSC_GHXOWC

theorem fail_SDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S t))) := by
  intro h
  have stop : ¬ G (S (D (S (⟨2, by decide⟩ : B)))) (D (S (⟨2, by decide⟩ : B))) := beyondG (D (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SDG_RE

theorem fail_SDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S t))) := by
  intro h
  have stop : ¬ G (S (D (S (⟨3, by decide⟩ : B)))) (D (S (⟨3, by decide⟩ : B))) := beyondG (D (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SDG_RO

theorem fail_SDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (S t))) := by
  intro h
  have stop : ¬ G (S (D (S (⟨4, by decide⟩ : B)))) (D (S (⟨4, by decide⟩ : B))) := beyondG (D (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SDG_EWC

theorem fail_SDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (S t))) := by
  intro h
  have stop : ¬ G (S (D (S (⟨9, by decide⟩ : B)))) (D (S (⟨9, by decide⟩ : B))) := beyondG (D (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SDG_OWC

theorem fail_SDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S t))) := by
  intro h
  have stop : ¬ H (S (D (S (⟨2, by decide⟩ : B)))) (D (S (⟨2, by decide⟩ : B))) := beyondH (D (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SDH_RE

theorem fail_SDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S t))) := by
  intro h
  have stop : ¬ H (S (D (S (⟨3, by decide⟩ : B)))) (D (S (⟨3, by decide⟩ : B))) := beyondH (D (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SDH_RO

theorem fail_SDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (S t))) := by
  intro h
  have stop : ¬ H (S (D (S (⟨4, by decide⟩ : B)))) (D (S (⟨4, by decide⟩ : B))) := beyondH (D (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SDH_EWC

theorem fail_SDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (S t))) := by
  intro h
  have stop : ¬ H (S (D (S (⟨9, by decide⟩ : B)))) (D (S (⟨9, by decide⟩ : B))) := beyondH (D (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SDH_OWC

theorem fail_SDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S t))) := by
  intro h
  have stop : ¬ M (S (D (S (⟨2, by decide⟩ : B)))) (D (S (⟨2, by decide⟩ : B))) := beyondM (D (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SDM_RE

theorem fail_SDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (⟨7, by decide⟩ : B))) := by
    rw [value_SD_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) src_G_3_7 src_H_3_7 src_X_3_7 src_R_0_7 src_O_0_7)
#print axioms fail_SDM_GHXRO

theorem fail_SDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (⟨25, by decide⟩ : B))) := by
    rw [value_SD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 52) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_SDM_GHXOWC

theorem fail_SDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (⟨36, by decide⟩ : B))) := by
    rw [value_SD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 74) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_SDM_GHMEWC

theorem fail_SDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (⟨2, by decide⟩ : B))) := by
    rw [value_SD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SDX_GMRE

theorem fail_SDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (⟨3, by decide⟩ : B))) := by
    rw [value_SD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SDX_GHXRO

theorem fail_SDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (⟨4, by decide⟩ : B))) := by
    rw [value_SD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SDX_GHMEWC

theorem fail_SDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (⟨9, by decide⟩ : B))) := by
    rw [value_SD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SDX_GHXOWC

theorem fail_SDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S t))) := by
  intro h
  have stop : ¬ R (D (S (⟨2, by decide⟩ : B))) := by
    rw [value_SD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SDR_GMRE

theorem fail_SDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S t))) := by
  intro h
  have stop : ¬ R (D (S (⟨3, by decide⟩ : B))) := by
    rw [value_SD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SDR_GHXRO

theorem fail_SDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S t))) := by
  intro h
  have stop : ¬ R (D (S (⟨4, by decide⟩ : B))) := by
    rw [value_SD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SDR_GHMEWC

theorem fail_SDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S t))) := by
  intro h
  have stop : ¬ R (D (S (⟨9, by decide⟩ : B))) := by
    rw [value_SD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SDR_GHXOWC

theorem fail_SDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S t))) := by
  intro h
  have stop : ¬ O (D (S (⟨2, by decide⟩ : B))) := by
    rw [value_SD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SDO_GMRE

theorem fail_SDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S t))) := by
  intro h
  have stop : ¬ O (D (S (⟨3, by decide⟩ : B))) := by
    rw [value_SD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SDO_GHXRO

theorem fail_SDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S t))) := by
  intro h
  have stop : ¬ O (D (S (⟨4, by decide⟩ : B))) := by
    rw [value_SD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SDO_GHMEWC

theorem fail_SDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S t))) := by
  intro h
  have stop : ¬ O (D (S (⟨9, by decide⟩ : B))) := by
    rw [value_SD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SDO_GHXOWC

theorem fail_SDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S t))) := by
  intro h
  have stop : ¬ W (D (S (⟨2, by decide⟩ : B))) := by
    rw [value_SD_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SDW_GMRE

theorem fail_SDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S t))) := by
  intro h
  have stop : ¬ W (D (S (⟨3, by decide⟩ : B))) := by
    rw [value_SD_3]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SDW_GHXRO

theorem fail_SDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S t))) := by
  intro h
  have stop : ¬ W (D (S (⟨4, by decide⟩ : B))) := by
    rw [value_SD_4]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SDW_GHMEWC

theorem fail_SDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S t))) := by
  intro h
  have stop : ¬ W (D (S (⟨9, by decide⟩ : B))) := by
    rw [value_SD_9]
    exact nonsquare (⟨20, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SDW_GHXOWC

theorem fail_SQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S t))) := by
  intro h
  have stop : ¬ G (S (Q (S (⟨2, by decide⟩ : B)))) (Q (S (⟨2, by decide⟩ : B))) := beyondG (Q (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SQG_RE

theorem fail_SQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S t))) := by
  intro h
  have stop : ¬ G (S (Q (S (⟨3, by decide⟩ : B)))) (Q (S (⟨3, by decide⟩ : B))) := beyondG (Q (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SQG_RO

theorem fail_SQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (S t))) := by
  intro h
  have stop : ¬ G (S (Q (S (⟨4, by decide⟩ : B)))) (Q (S (⟨4, by decide⟩ : B))) := beyondG (Q (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SQG_EWC

theorem fail_SQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S t))) := by
  intro h
  have stop : ¬ G (S (Q (S (⟨9, by decide⟩ : B)))) (Q (S (⟨9, by decide⟩ : B))) := beyondG (Q (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SQG_OWC

theorem fail_SQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S t))) := by
  intro h
  have stop : ¬ H (S (Q (S (⟨2, by decide⟩ : B)))) (Q (S (⟨2, by decide⟩ : B))) := beyondH (Q (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SQH_RE

theorem fail_SQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S t))) := by
  intro h
  have stop : ¬ H (S (Q (S (⟨3, by decide⟩ : B)))) (Q (S (⟨3, by decide⟩ : B))) := beyondH (Q (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SQH_RO

theorem fail_SQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (S t))) := by
  intro h
  have stop : ¬ H (S (Q (S (⟨4, by decide⟩ : B)))) (Q (S (⟨4, by decide⟩ : B))) := beyondH (Q (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SQH_EWC

theorem fail_SQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S t))) := by
  intro h
  have stop : ¬ H (S (Q (S (⟨9, by decide⟩ : B)))) (Q (S (⟨9, by decide⟩ : B))) := beyondH (Q (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SQH_OWC

theorem fail_SQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (S t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (⟨2, by decide⟩ : B))) := by
    rw [value_SQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SQM_GMRE

theorem fail_SQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (⟨4, by decide⟩ : B))) := by
    rw [value_SQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SQM_GHMEWC

theorem fail_SQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (⟨7, by decide⟩ : B))) := by
    rw [value_SQ_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 64) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) src_G_3_7 src_H_3_7 src_X_3_7 src_R_0_7 src_O_0_7)
#print axioms fail_SQM_GHXRO

theorem fail_SQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (⟨25, by decide⟩ : B))) := by
    rw [value_SQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 676) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_SQM_GHXOWC

theorem fail_SQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (S t))) := by
  intro h
  have stop : ¬ X (S (Q (S (⟨2, by decide⟩ : B)))) (Q (S (⟨2, by decide⟩ : B))) := beyondX (Q (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SQX_RE

theorem fail_SQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (⟨3, by decide⟩ : B))) := by
    rw [value_SQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SQX_GHXRO

theorem fail_SQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (⟨9, by decide⟩ : B))) := by
    rw [value_SQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SQX_GHXOWC

theorem fail_SQX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (Q (S t))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (Q (S (⟨64, by decide⟩ : B))) := by
    rw [value_SQ_64]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) src_G_5_64 src_H_5_64 src_E_0_64 src_W_0_64 src_C_0_64)
#print axioms fail_SQX_GHEWC

theorem fail_SQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S t))) := by
  intro h
  have stop : ¬ R (Q (S (⟨2, by decide⟩ : B))) := by
    rw [value_SQ_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SQR_GMRE

theorem fail_SQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S t))) := by
  intro h
  have stop : ¬ R (Q (S (⟨3, by decide⟩ : B))) := by
    rw [value_SQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SQR_GHXRO

theorem fail_SQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S t))) := by
  intro h
  have stop : ¬ R (Q (S (⟨4, by decide⟩ : B))) := by
    rw [value_SQ_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SQR_GHMEWC

theorem fail_SQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S t))) := by
  intro h
  have stop : ¬ R (Q (S (⟨9, by decide⟩ : B))) := by
    rw [value_SQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SQR_GHXOWC

theorem fail_SQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (S t))) := by
  intro h
  have stop : ¬ E (Q (S (⟨2, by decide⟩ : B))) := by
    rw [value_SQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SQE_GMRE

theorem fail_SQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (S t))) := by
  intro h
  have stop : ¬ E (Q (S (⟨4, by decide⟩ : B))) := by
    rw [value_SQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SQE_GHMEWC

theorem fail_SQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (S t))) := by
  intro h
  have stop : ¬ O (Q (S (⟨3, by decide⟩ : B))) := by
    rw [value_SQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SQO_GHXRO

theorem fail_SQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (S t))) := by
  intro h
  have stop : ¬ O (Q (S (⟨9, by decide⟩ : B))) := by
    rw [value_SQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SQO_GHXOWC

theorem fail_SFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S t))) := by
  intro h
  have stop : ¬ G (S (F (S (⟨2, by decide⟩ : B)))) (F (S (⟨2, by decide⟩ : B))) := beyondG (F (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SFG_RE

theorem fail_SFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S t))) := by
  intro h
  have stop : ¬ G (S (F (S (⟨3, by decide⟩ : B)))) (F (S (⟨3, by decide⟩ : B))) := beyondG (F (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SFG_RO

theorem fail_SFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (S t))) := by
  intro h
  have stop : ¬ G (S (F (S (⟨4, by decide⟩ : B)))) (F (S (⟨4, by decide⟩ : B))) := beyondG (F (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFG_EWC

theorem fail_SFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S t))) := by
  intro h
  have stop : ¬ G (S (F (S (⟨9, by decide⟩ : B)))) (F (S (⟨9, by decide⟩ : B))) := beyondG (F (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFG_OWC

theorem fail_SFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S t))) := by
  intro h
  have stop : ¬ H (S (F (S (⟨2, by decide⟩ : B)))) (F (S (⟨2, by decide⟩ : B))) := beyondH (F (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SFH_RE

theorem fail_SFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S t))) := by
  intro h
  have stop : ¬ H (S (F (S (⟨3, by decide⟩ : B)))) (F (S (⟨3, by decide⟩ : B))) := beyondH (F (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SFH_RO

theorem fail_SFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (S t))) := by
  intro h
  have stop : ¬ H (S (F (S (⟨4, by decide⟩ : B)))) (F (S (⟨4, by decide⟩ : B))) := beyondH (F (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFH_EWC

theorem fail_SFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S t))) := by
  intro h
  have stop : ¬ H (S (F (S (⟨9, by decide⟩ : B)))) (F (S (⟨9, by decide⟩ : B))) := beyondH (F (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFH_OWC

theorem fail_SFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S t))) := by
  intro h
  have stop : ¬ M (S (F (S (⟨2, by decide⟩ : B)))) (F (S (⟨2, by decide⟩ : B))) := beyondM (F (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SFM_RE

theorem fail_SFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S t))) := by
  intro h
  have stop : ¬ M (S (F (S (⟨3, by decide⟩ : B)))) (F (S (⟨3, by decide⟩ : B))) := beyondM (F (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SFM_RO

theorem fail_SFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (S t))) := by
  intro h
  have stop : ¬ M (S (F (S (⟨4, by decide⟩ : B)))) (F (S (⟨4, by decide⟩ : B))) := beyondM (F (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFM_EWC

theorem fail_SFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (S t))) := by
  intro h
  have stop : ¬ M (S (F (S (⟨9, by decide⟩ : B)))) (F (S (⟨9, by decide⟩ : B))) := beyondM (F (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFM_OWC

theorem fail_SFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (⟨2, by decide⟩ : B))) := by
    rw [value_SF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SFX_GMRE

theorem fail_SFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (⟨3, by decide⟩ : B))) := by
    rw [value_SF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SFX_GHXRO

theorem fail_SFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (⟨4, by decide⟩ : B))) := by
    rw [value_SF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFX_GHMEWC

theorem fail_SFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (⟨9, by decide⟩ : B))) := by
    rw [value_SF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFX_GHXOWC

theorem fail_SFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S t))) := by
  intro h
  have stop : ¬ R (F (S (⟨2, by decide⟩ : B))) := by
    rw [value_SF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SFR_GMRE

theorem fail_SFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S t))) := by
  intro h
  have stop : ¬ R (F (S (⟨3, by decide⟩ : B))) := by
    rw [value_SF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SFR_GHXRO

theorem fail_SFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S t))) := by
  intro h
  have stop : ¬ R (F (S (⟨4, by decide⟩ : B))) := by
    rw [value_SF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFR_GHMEWC

theorem fail_SFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S t))) := by
  intro h
  have stop : ¬ R (F (S (⟨9, by decide⟩ : B))) := by
    rw [value_SF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFR_GHXOWC

theorem fail_SFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S t))) := by
  intro h
  have stop : ¬ O (F (S (⟨2, by decide⟩ : B))) := by
    rw [value_SF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SFO_GMRE

theorem fail_SFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S t))) := by
  intro h
  have stop : ¬ O (F (S (⟨3, by decide⟩ : B))) := by
    rw [value_SF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SFO_GHXRO

theorem fail_SFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S t))) := by
  intro h
  have stop : ¬ O (F (S (⟨4, by decide⟩ : B))) := by
    rw [value_SF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFO_GHMEWC

theorem fail_SFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S t))) := by
  intro h
  have stop : ¬ O (F (S (⟨9, by decide⟩ : B))) := by
    rw [value_SF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFO_GHXOWC

theorem fail_SFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S t))) := by
  intro h
  have stop : ¬ W (F (S (⟨2, by decide⟩ : B))) := by
    rw [value_SF_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SFW_GMRE

theorem fail_SFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S t))) := by
  intro h
  have stop : ¬ W (F (S (⟨3, by decide⟩ : B))) := by
    rw [value_SF_3]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SFW_GHXRO

theorem fail_SFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S t))) := by
  intro h
  have stop : ¬ W (F (S (⟨4, by decide⟩ : B))) := by
    rw [value_SF_4]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SFW_GHMEWC

theorem fail_SFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S t))) := by
  intro h
  have stop : ¬ W (F (S (⟨9, by decide⟩ : B))) := by
    rw [value_SF_9]
    exact nonsquare (⟨3628800, by decide⟩ : B) 1904 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SFW_GHXOWC

theorem fail_SLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S t))) := by
  intro h
  have stop : ¬ G (S (L (S (⟨2, by decide⟩ : B)))) (L (S (⟨2, by decide⟩ : B))) := beyondG (L (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SLG_RE

theorem fail_SLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S t))) := by
  intro h
  have stop : ¬ G (S (L (S (⟨3, by decide⟩ : B)))) (L (S (⟨3, by decide⟩ : B))) := beyondG (L (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SLG_RO

theorem fail_SLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (S t))) := by
  intro h
  have stop : ¬ G (S (L (S (⟨4, by decide⟩ : B)))) (L (S (⟨4, by decide⟩ : B))) := beyondG (L (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLG_EWC

theorem fail_SLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S t))) := by
  intro h
  have stop : ¬ G (S (L (S (⟨9, by decide⟩ : B)))) (L (S (⟨9, by decide⟩ : B))) := beyondG (L (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLG_OWC

theorem fail_SLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S t))) := by
  intro h
  have stop : ¬ H (S (L (S (⟨2, by decide⟩ : B)))) (L (S (⟨2, by decide⟩ : B))) := beyondH (L (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SLH_RE

theorem fail_SLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S t))) := by
  intro h
  have stop : ¬ H (S (L (S (⟨3, by decide⟩ : B)))) (L (S (⟨3, by decide⟩ : B))) := beyondH (L (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SLH_RO

theorem fail_SLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (S t))) := by
  intro h
  have stop : ¬ H (S (L (S (⟨4, by decide⟩ : B)))) (L (S (⟨4, by decide⟩ : B))) := beyondH (L (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLH_EWC

theorem fail_SLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S t))) := by
  intro h
  have stop : ¬ H (S (L (S (⟨9, by decide⟩ : B)))) (L (S (⟨9, by decide⟩ : B))) := beyondH (L (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLH_OWC

theorem fail_SLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S t))) := by
  intro h
  have stop : ¬ M (S (L (S (⟨2, by decide⟩ : B)))) (L (S (⟨2, by decide⟩ : B))) := beyondM (L (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SLM_RE

theorem fail_SLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S t))) := by
  intro h
  have stop : ¬ M (S (L (S (⟨3, by decide⟩ : B)))) (L (S (⟨3, by decide⟩ : B))) := beyondM (L (S (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_SLM_RO

theorem fail_SLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (S t))) := by
  intro h
  have stop : ¬ M (S (L (S (⟨4, by decide⟩ : B)))) (L (S (⟨4, by decide⟩ : B))) := beyondM (L (S (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLM_EWC

theorem fail_SLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (S t))) := by
  intro h
  have stop : ¬ M (S (L (S (⟨9, by decide⟩ : B)))) (L (S (⟨9, by decide⟩ : B))) := beyondM (L (S (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (S (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLM_OWC

theorem fail_SLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (⟨2, by decide⟩ : B))) := by
    rw [value_SL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SLX_GMRE

theorem fail_SLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (⟨3, by decide⟩ : B))) := by
    rw [value_SL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SLX_GHXRO

theorem fail_SLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (⟨4, by decide⟩ : B))) := by
    rw [value_SL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLX_GHMEWC

theorem fail_SLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (⟨9, by decide⟩ : B))) := by
    rw [value_SL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLX_GHXOWC

theorem fail_SLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S t))) := by
  intro h
  have stop : ¬ R (L (S (⟨2, by decide⟩ : B))) := by
    rw [value_SL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SLR_GMRE

theorem fail_SLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S t))) := by
  intro h
  have stop : ¬ R (L (S (⟨3, by decide⟩ : B))) := by
    rw [value_SL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SLR_GHXRO

theorem fail_SLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S t))) := by
  intro h
  have stop : ¬ R (L (S (⟨4, by decide⟩ : B))) := by
    rw [value_SL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLR_GHMEWC

theorem fail_SLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S t))) := by
  intro h
  have stop : ¬ R (L (S (⟨9, by decide⟩ : B))) := by
    rw [value_SL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLR_GHXOWC

theorem fail_SLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S t))) := by
  intro h
  have stop : ¬ O (L (S (⟨2, by decide⟩ : B))) := by
    rw [value_SL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SLO_GMRE

theorem fail_SLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S t))) := by
  intro h
  have stop : ¬ O (L (S (⟨3, by decide⟩ : B))) := by
    rw [value_SL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SLO_GHXRO

theorem fail_SLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S t))) := by
  intro h
  have stop : ¬ O (L (S (⟨4, by decide⟩ : B))) := by
    rw [value_SL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLO_GHMEWC

theorem fail_SLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S t))) := by
  intro h
  have stop : ¬ O (L (S (⟨9, by decide⟩ : B))) := by
    rw [value_SL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLO_GHXOWC

theorem fail_SLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S t))) := by
  intro h
  have stop : ¬ W (L (S (⟨2, by decide⟩ : B))) := by
    rw [value_SL_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SLW_GMRE

theorem fail_SLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S t))) := by
  intro h
  have stop : ¬ W (L (S (⟨3, by decide⟩ : B))) := by
    rw [value_SL_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SLW_GHXRO

theorem fail_SLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S t))) := by
  intro h
  have stop : ¬ W (L (S (⟨4, by decide⟩ : B))) := by
    rw [value_SL_4]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SLW_GHMEWC

theorem fail_SLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S t))) := by
  intro h
  have stop : ¬ W (L (S (⟨9, by decide⟩ : B))) := by
    rw [value_SL_9]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SLW_GHXOWC

theorem fail_SPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S t))) := by
  intro h
  have stop : ¬ G (S (P (S (⟨2, by decide⟩ : B)))) (P (S (⟨2, by decide⟩ : B))) := beyondG (P (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SPG_RE

theorem fail_SPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (S t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (⟨5, by decide⟩ : B))) := by
    rw [value_SP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_SPG_GHXRO

theorem fail_SPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (S t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (⟨25, by decide⟩ : B))) := by
    rw [value_SP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_SPG_GHXOWC

theorem fail_SPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (S t))) := by
  intro h
  have stop : ¬ G (⟨6, by decide⟩ : B) (P (S (⟨64, by decide⟩ : B))) := by
    rw [value_SP_64]
    exact by unfold G; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) src_G_6_64 src_H_6_64 src_E_0_64 src_W_0_64 src_C_0_64)
#print axioms fail_SPG_GHEWC

theorem fail_SPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (S t))) := by
  intro h
  have stop : ¬ H (S (P (S (⟨2, by decide⟩ : B)))) (P (S (⟨2, by decide⟩ : B))) := beyondH (P (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SPH_RE

theorem fail_SPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (S t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (⟨3, by decide⟩ : B))) := by
    rw [value_SP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SPH_GHXRO

theorem fail_SPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (S t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (⟨9, by decide⟩ : B))) := by
    rw [value_SP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SPH_GHXOWC

theorem fail_SPH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (P (S t))) := by
  intro h
  have stop : ¬ H (⟨5, by decide⟩ : B) (P (S (⟨64, by decide⟩ : B))) := by
    rw [value_SP_64]
    exact by unfold H; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) src_G_5_64 src_H_5_64 src_E_0_64 src_W_0_64 src_C_0_64)
#print axioms fail_SPH_GHEWC

theorem fail_SPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (S t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (⟨2, by decide⟩ : B))) := by
    rw [value_SP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SPM_GMRE

theorem fail_SPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (⟨4, by decide⟩ : B))) := by
    rw [value_SP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SPM_GHMEWC

theorem fail_SPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (⟨5, by decide⟩ : B))) := by
    rw [value_SP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_SPM_GHXRO

theorem fail_SPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (⟨25, by decide⟩ : B))) := by
    rw [value_SP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_SPM_GHXOWC

theorem fail_SPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (S t))) := by
  intro h
  have stop : ¬ X (S (P (S (⟨2, by decide⟩ : B)))) (P (S (⟨2, by decide⟩ : B))) := beyondX (P (S (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (S (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_SPX_RE

theorem fail_SPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (⟨3, by decide⟩ : B))) := by
    rw [value_SP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SPX_GHXRO

theorem fail_SPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (S t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (⟨9, by decide⟩ : B))) := by
    rw [value_SP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SPX_GHXOWC

theorem fail_SPX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (P (S t))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (P (S (⟨64, by decide⟩ : B))) := by
    rw [value_SP_64]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) src_G_5_64 src_H_5_64 src_E_0_64 src_W_0_64 src_C_0_64)
#print axioms fail_SPX_GHEWC

theorem fail_SPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (S t))) := by
  intro h
  have stop : ¬ E (P (S (⟨2, by decide⟩ : B))) := by
    rw [value_SP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SPE_GMRE

theorem fail_SPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (S t))) := by
  intro h
  have stop : ¬ E (P (S (⟨4, by decide⟩ : B))) := by
    rw [value_SP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SPE_GHMEWC

theorem fail_SPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (S t))) := by
  intro h
  have stop : ¬ O (P (S (⟨3, by decide⟩ : B))) := by
    rw [value_SP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SPO_GHXRO

theorem fail_SPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (S t))) := by
  intro h
  have stop : ¬ O (P (S (⟨9, by decide⟩ : B))) := by
    rw [value_SP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SPO_GHXOWC

theorem fail_SPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S t))) := by
  intro h
  have stop : ¬ W (P (S (⟨2, by decide⟩ : B))) := by
    rw [value_SP_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SPW_GMRE

theorem fail_SPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S t))) := by
  intro h
  have stop : ¬ W (P (S (⟨3, by decide⟩ : B))) := by
    rw [value_SP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SPW_GHXRO

theorem fail_SPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S t))) := by
  intro h
  have stop : ¬ W (P (S (⟨4, by decide⟩ : B))) := by
    rw [value_SP_4]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SPW_GHMEWC

theorem fail_SPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S t))) := by
  intro h
  have stop : ¬ W (P (S (⟨9, by decide⟩ : B))) := by
    rw [value_SP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SPW_GHXOWC

theorem fail_SPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S t))) := by
  intro h
  have stop : ¬ C (P (S (⟨2, by decide⟩ : B))) := by
    rw [value_SP_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_SPC_GMRE

theorem fail_SPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S t))) := by
  intro h
  have stop : ¬ C (P (S (⟨3, by decide⟩ : B))) := by
    rw [value_SP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_SPC_GHXRO

theorem fail_SPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S t))) := by
  intro h
  have stop : ¬ C (P (S (⟨4, by decide⟩ : B))) := by
    rw [value_SP_4]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_SPC_GHMEWC

theorem fail_SPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S t))) := by
  intro h
  have stop : ¬ C (P (S (⟨9, by decide⟩ : B))) := by
    rw [value_SP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_SPC_GHXOWC

theorem fail_DSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D t))) := by
  intro h
  have stop : ¬ G (S (S (D (⟨2, by decide⟩ : B)))) (S (D (⟨2, by decide⟩ : B))) := beyondG (S (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DSG_RE

theorem fail_DSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D t))) := by
  intro h
  have stop : ¬ G (S (S (D (⟨3, by decide⟩ : B)))) (S (D (⟨3, by decide⟩ : B))) := beyondG (S (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DSG_RO

theorem fail_DSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (D t))) := by
  intro h
  have stop : ¬ G (S (S (D (⟨4, by decide⟩ : B)))) (S (D (⟨4, by decide⟩ : B))) := beyondG (S (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DSG_EWC

theorem fail_DSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (D t))) := by
  intro h
  have stop : ¬ G (S (S (D (⟨9, by decide⟩ : B)))) (S (D (⟨9, by decide⟩ : B))) := beyondG (S (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DSG_OWC

theorem fail_DSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D t))) := by
  intro h
  have stop : ¬ H (S (S (D (⟨2, by decide⟩ : B)))) (S (D (⟨2, by decide⟩ : B))) := beyondH (S (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DSH_RE

theorem fail_DSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D t))) := by
  intro h
  have stop : ¬ H (S (S (D (⟨3, by decide⟩ : B)))) (S (D (⟨3, by decide⟩ : B))) := beyondH (S (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DSH_RO

theorem fail_DSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (D t))) := by
  intro h
  have stop : ¬ H (S (S (D (⟨4, by decide⟩ : B)))) (S (D (⟨4, by decide⟩ : B))) := beyondH (S (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DSH_EWC

theorem fail_DSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (D t))) := by
  intro h
  have stop : ¬ H (S (S (D (⟨9, by decide⟩ : B)))) (S (D (⟨9, by decide⟩ : B))) := beyondH (S (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DSH_OWC

theorem fail_DSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (⟨2, by decide⟩ : B))) := by
    rw [value_DS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DSM_GMRE

theorem fail_DSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (⟨3, by decide⟩ : B))) := by
    rw [value_DS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DSM_GHXRO

theorem fail_DSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (⟨4, by decide⟩ : B))) := by
    rw [value_DS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DSM_GHMEWC

theorem fail_DSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (⟨9, by decide⟩ : B))) := by
    rw [value_DS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 19) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DSM_GHXOWC

theorem fail_DSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D t))) := by
  intro h
  have stop : ¬ X (S (S (D (⟨2, by decide⟩ : B)))) (S (D (⟨2, by decide⟩ : B))) := beyondX (S (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DSX_RE

theorem fail_DSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (D t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (⟨4, by decide⟩ : B))) := by
    rw [value_DS_4]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_3_4 src_H_3_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DSX_GHEWC

theorem fail_DSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (D t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (⟨7, by decide⟩ : B))) := by
    rw [value_DS_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) src_G_3_7 src_H_3_7 src_X_3_7 src_R_0_7 src_O_0_7)
#print axioms fail_DSX_GHXRO

theorem fail_DSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (D t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (⟨25, by decide⟩ : B))) := by
    rw [value_DS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_DSX_GHXOWC

theorem fail_DSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (D t))) := by
  intro h
  have stop : ¬ R (S (D (⟨4, by decide⟩ : B))) := by
    rw [value_DS_4]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DSR_GHMEWC

theorem fail_DSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D t))) := by
  intro h
  have stop : ¬ R (S (D (⟨7, by decide⟩ : B))) := by
    rw [value_DS_7]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) src_G_2_7 src_H_2_7 src_X_2_7 src_R_0_7 src_O_0_7)
#print axioms fail_DSR_GHXRO

theorem fail_DSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D t))) := by
  intro h
  have stop : ¬ R (S (D (⟨25, by decide⟩ : B))) := by
    rw [value_DS_25]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_2_25 src_H_2_25 src_X_2_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_DSR_GHXOWC

theorem fail_DSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D t))) := by
  intro h
  have stop : ¬ E (S (D (⟨2, by decide⟩ : B))) := by
    rw [value_DS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DSE_GMRE

theorem fail_DSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D t))) := by
  intro h
  have stop : ¬ E (S (D (⟨3, by decide⟩ : B))) := by
    rw [value_DS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DSE_GHXRO

theorem fail_DSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D t))) := by
  intro h
  have stop : ¬ E (S (D (⟨4, by decide⟩ : B))) := by
    rw [value_DS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DSE_GHMEWC

theorem fail_DSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D t))) := by
  intro h
  have stop : ¬ E (S (D (⟨9, by decide⟩ : B))) := by
    rw [value_DS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DSE_GHXOWC

theorem fail_DSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (D t))) := by
  intro h
  have stop : ¬ W (S (D (⟨2, by decide⟩ : B))) := by
    rw [value_DS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DSW_GMRE

theorem fail_DSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D t))) := by
  intro h
  have stop : ¬ W (S (D (⟨3, by decide⟩ : B))) := by
    rw [value_DS_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DSW_GHXRO

theorem fail_DSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D t))) := by
  intro h
  have stop : ¬ W (S (D (⟨9, by decide⟩ : B))) := by
    rw [value_DS_9]
    exact nonsquare (⟨19, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DSW_GHXOWC

theorem fail_DSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D t))) := by
  intro h
  have stop : ¬ W (S (D (⟨16, by decide⟩ : B))) := by
    rw [value_DS_16]
    exact nonsquare (⟨33, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) src_G_2_16 src_H_2_16 src_M_2_16 src_E_0_16 src_W_0_16 src_C_0_16)
#print axioms fail_DSW_GHMEWC

theorem fail_DSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (D t))) := by
  intro h
  have stop : ¬ C (S (D (⟨2, by decide⟩ : B))) := by
    rw [value_DS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DSC_GMRE

theorem fail_DSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D t))) := by
  intro h
  have stop : ¬ C (S (D (⟨3, by decide⟩ : B))) := by
    rw [value_DS_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DSC_GHXRO

theorem fail_DSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (D t))) := by
  intro h
  have stop : ¬ C (S (D (⟨9, by decide⟩ : B))) := by
    rw [value_DS_9]
    exact fun h => incompatible (show R (⟨19, by decide⟩ : B) from primeCert 19 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DSC_GHXOWC

theorem fail_DSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (D t))) := by
  intro h
  have stop : ¬ C (S (D (⟨36, by decide⟩ : B))) := by
    rw [value_DS_36]
    exact fun h => incompatible (show R (⟨73, by decide⟩ : B) from primeCert 73 7 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_2_36 src_H_2_36 src_M_2_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_DSC_GHMEWC

theorem fail_DDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D t))) := by
  intro h
  have stop : ¬ G (S (D (D (⟨2, by decide⟩ : B)))) (D (D (⟨2, by decide⟩ : B))) := beyondG (D (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DDG_RE

theorem fail_DDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D t))) := by
  intro h
  have stop : ¬ G (S (D (D (⟨3, by decide⟩ : B)))) (D (D (⟨3, by decide⟩ : B))) := beyondG (D (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DDG_RO

theorem fail_DDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (D t))) := by
  intro h
  have stop : ¬ G (S (D (D (⟨4, by decide⟩ : B)))) (D (D (⟨4, by decide⟩ : B))) := beyondG (D (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DDG_EWC

theorem fail_DDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D t))) := by
  intro h
  have stop : ¬ G (S (D (D (⟨9, by decide⟩ : B)))) (D (D (⟨9, by decide⟩ : B))) := beyondG (D (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DDG_OWC

theorem fail_DDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D t))) := by
  intro h
  have stop : ¬ H (S (D (D (⟨2, by decide⟩ : B)))) (D (D (⟨2, by decide⟩ : B))) := beyondH (D (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DDH_RE

theorem fail_DDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D t))) := by
  intro h
  have stop : ¬ H (S (D (D (⟨3, by decide⟩ : B)))) (D (D (⟨3, by decide⟩ : B))) := beyondH (D (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DDH_RO

theorem fail_DDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (D t))) := by
  intro h
  have stop : ¬ H (S (D (D (⟨4, by decide⟩ : B)))) (D (D (⟨4, by decide⟩ : B))) := beyondH (D (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DDH_EWC

theorem fail_DDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D t))) := by
  intro h
  have stop : ¬ H (S (D (D (⟨9, by decide⟩ : B)))) (D (D (⟨9, by decide⟩ : B))) := beyondH (D (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DDH_OWC

theorem fail_DDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D t))) := by
  intro h
  have stop : ¬ M (S (D (D (⟨2, by decide⟩ : B)))) (D (D (⟨2, by decide⟩ : B))) := beyondM (D (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DDM_RE

theorem fail_DDM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (⟨4, by decide⟩ : B))) := by
    rw [value_DD_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_3_4 src_H_3_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DDM_GHEWC

theorem fail_DDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (⟨5, by decide⟩ : B))) := by
    rw [value_DD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 20) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_DDM_GHXRO

theorem fail_DDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (⟨25, by decide⟩ : B))) := by
    rw [value_DD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 100) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_DDM_GHXOWC

theorem fail_DDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (⟨2, by decide⟩ : B))) := by
    rw [value_DD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DDX_GMRE

theorem fail_DDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (⟨3, by decide⟩ : B))) := by
    rw [value_DD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DDX_GHXRO

theorem fail_DDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (⟨4, by decide⟩ : B))) := by
    rw [value_DD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DDX_GHMEWC

theorem fail_DDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (⟨9, by decide⟩ : B))) := by
    rw [value_DD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DDX_GHXOWC

theorem fail_DDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D t))) := by
  intro h
  have stop : ¬ R (D (D (⟨2, by decide⟩ : B))) := by
    rw [value_DD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DDR_GMRE

theorem fail_DDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D t))) := by
  intro h
  have stop : ¬ R (D (D (⟨3, by decide⟩ : B))) := by
    rw [value_DD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DDR_GHXRO

theorem fail_DDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D t))) := by
  intro h
  have stop : ¬ R (D (D (⟨4, by decide⟩ : B))) := by
    rw [value_DD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DDR_GHMEWC

theorem fail_DDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D t))) := by
  intro h
  have stop : ¬ R (D (D (⟨9, by decide⟩ : B))) := by
    rw [value_DD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DDR_GHXOWC

theorem fail_DDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D t))) := by
  intro h
  have stop : ¬ O (D (D (⟨2, by decide⟩ : B))) := by
    rw [value_DD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DDO_GMRE

theorem fail_DDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D t))) := by
  intro h
  have stop : ¬ O (D (D (⟨3, by decide⟩ : B))) := by
    rw [value_DD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DDO_GHXRO

theorem fail_DDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D t))) := by
  intro h
  have stop : ¬ O (D (D (⟨4, by decide⟩ : B))) := by
    rw [value_DD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DDO_GHMEWC

theorem fail_DDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D t))) := by
  intro h
  have stop : ¬ O (D (D (⟨9, by decide⟩ : B))) := by
    rw [value_DD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DDO_GHXOWC

theorem fail_DDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (D t))) := by
  intro h
  have stop : ¬ W (D (D (⟨2, by decide⟩ : B))) := by
    rw [value_DD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DDW_GMRE

theorem fail_DDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (D t))) := by
  intro h
  have stop : ¬ W (D (D (⟨3, by decide⟩ : B))) := by
    rw [value_DD_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DDW_GHXRO

theorem fail_DDW_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → W (D (D t))) := by
  intro h
  have stop : ¬ W (D (D (⟨6, by decide⟩ : B))) := by
    rw [value_DD_6]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨6, by decide⟩ : B) src_G_2_6 src_H_2_6 src_M_2_6 src_E_0_6 src_C_0_6)
#print axioms fail_DDW_GHMEC

theorem fail_DDW_GHXOC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → C t → W (D (D t))) := by
  intro h
  have stop : ¬ W (D (D (⟨15, by decide⟩ : B))) := by
    rw [value_DD_15]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨15, by decide⟩ : B) src_G_2_15 src_H_2_15 src_X_2_15 src_O_0_15 src_C_0_15)
#print axioms fail_DDW_GHXOC

theorem fail_DQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D t))) := by
  intro h
  have stop : ¬ G (S (Q (D (⟨2, by decide⟩ : B)))) (Q (D (⟨2, by decide⟩ : B))) := beyondG (Q (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DQG_RE

theorem fail_DQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D t))) := by
  intro h
  have stop : ¬ G (S (Q (D (⟨3, by decide⟩ : B)))) (Q (D (⟨3, by decide⟩ : B))) := beyondG (Q (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DQG_RO

theorem fail_DQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D t))) := by
  intro h
  have stop : ¬ G (S (Q (D (⟨4, by decide⟩ : B)))) (Q (D (⟨4, by decide⟩ : B))) := beyondG (Q (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DQG_EWC

theorem fail_DQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D t))) := by
  intro h
  have stop : ¬ G (S (Q (D (⟨9, by decide⟩ : B)))) (Q (D (⟨9, by decide⟩ : B))) := beyondG (Q (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DQG_OWC

theorem fail_DQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D t))) := by
  intro h
  have stop : ¬ H (S (Q (D (⟨2, by decide⟩ : B)))) (Q (D (⟨2, by decide⟩ : B))) := beyondH (Q (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DQH_RE

theorem fail_DQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D t))) := by
  intro h
  have stop : ¬ H (S (Q (D (⟨3, by decide⟩ : B)))) (Q (D (⟨3, by decide⟩ : B))) := beyondH (Q (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DQH_RO

theorem fail_DQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D t))) := by
  intro h
  have stop : ¬ H (S (Q (D (⟨4, by decide⟩ : B)))) (Q (D (⟨4, by decide⟩ : B))) := beyondH (Q (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DQH_EWC

theorem fail_DQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D t))) := by
  intro h
  have stop : ¬ H (S (Q (D (⟨9, by decide⟩ : B)))) (Q (D (⟨9, by decide⟩ : B))) := beyondH (Q (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DQH_OWC

theorem fail_DQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D t))) := by
  intro h
  have stop : ¬ M (S (Q (D (⟨2, by decide⟩ : B)))) (Q (D (⟨2, by decide⟩ : B))) := beyondM (Q (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DQM_RE

theorem fail_DQM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (⟨4, by decide⟩ : B))) := by
    rw [value_DQ_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 64) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_3_4 src_H_3_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DQM_GHEWC

theorem fail_DQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (⟨5, by decide⟩ : B))) := by
    rw [value_DQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 100) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_DQM_GHXRO

theorem fail_DQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (⟨25, by decide⟩ : B))) := by
    rw [value_DQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2500) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_DQM_GHXOWC

theorem fail_DQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (⟨2, by decide⟩ : B))) := by
    rw [value_DQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DQX_GMRE

theorem fail_DQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (⟨3, by decide⟩ : B))) := by
    rw [value_DQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DQX_GHXRO

theorem fail_DQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (⟨4, by decide⟩ : B))) := by
    rw [value_DQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DQX_GHMEWC

theorem fail_DQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (⟨9, by decide⟩ : B))) := by
    rw [value_DQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DQX_GHXOWC

theorem fail_DQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D t))) := by
  intro h
  have stop : ¬ R (Q (D (⟨2, by decide⟩ : B))) := by
    rw [value_DQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DQR_GMRE

theorem fail_DQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D t))) := by
  intro h
  have stop : ¬ R (Q (D (⟨3, by decide⟩ : B))) := by
    rw [value_DQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DQR_GHXRO

theorem fail_DQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D t))) := by
  intro h
  have stop : ¬ R (Q (D (⟨4, by decide⟩ : B))) := by
    rw [value_DQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DQR_GHMEWC

theorem fail_DQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D t))) := by
  intro h
  have stop : ¬ R (Q (D (⟨9, by decide⟩ : B))) := by
    rw [value_DQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DQR_GHXOWC

theorem fail_DQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D t))) := by
  intro h
  have stop : ¬ O (Q (D (⟨2, by decide⟩ : B))) := by
    rw [value_DQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DQO_GMRE

theorem fail_DQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D t))) := by
  intro h
  have stop : ¬ O (Q (D (⟨3, by decide⟩ : B))) := by
    rw [value_DQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DQO_GHXRO

theorem fail_DQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D t))) := by
  intro h
  have stop : ¬ O (Q (D (⟨4, by decide⟩ : B))) := by
    rw [value_DQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DQO_GHMEWC

theorem fail_DQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D t))) := by
  intro h
  have stop : ¬ O (Q (D (⟨9, by decide⟩ : B))) := by
    rw [value_DQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DQO_GHXOWC

theorem fail_DFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D t))) := by
  intro h
  have stop : ¬ G (S (F (D (⟨2, by decide⟩ : B)))) (F (D (⟨2, by decide⟩ : B))) := beyondG (F (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DFG_RE

theorem fail_DFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D t))) := by
  intro h
  have stop : ¬ G (S (F (D (⟨3, by decide⟩ : B)))) (F (D (⟨3, by decide⟩ : B))) := beyondG (F (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DFG_RO

theorem fail_DFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D t))) := by
  intro h
  have stop : ¬ G (S (F (D (⟨4, by decide⟩ : B)))) (F (D (⟨4, by decide⟩ : B))) := beyondG (F (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFG_EWC

theorem fail_DFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D t))) := by
  intro h
  have stop : ¬ G (S (F (D (⟨9, by decide⟩ : B)))) (F (D (⟨9, by decide⟩ : B))) := beyondG (F (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFG_OWC

theorem fail_DFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D t))) := by
  intro h
  have stop : ¬ H (S (F (D (⟨2, by decide⟩ : B)))) (F (D (⟨2, by decide⟩ : B))) := beyondH (F (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DFH_RE

theorem fail_DFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D t))) := by
  intro h
  have stop : ¬ H (S (F (D (⟨3, by decide⟩ : B)))) (F (D (⟨3, by decide⟩ : B))) := beyondH (F (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DFH_RO

theorem fail_DFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D t))) := by
  intro h
  have stop : ¬ H (S (F (D (⟨4, by decide⟩ : B)))) (F (D (⟨4, by decide⟩ : B))) := beyondH (F (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFH_EWC

theorem fail_DFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D t))) := by
  intro h
  have stop : ¬ H (S (F (D (⟨9, by decide⟩ : B)))) (F (D (⟨9, by decide⟩ : B))) := beyondH (F (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFH_OWC

theorem fail_DFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D t))) := by
  intro h
  have stop : ¬ M (S (F (D (⟨2, by decide⟩ : B)))) (F (D (⟨2, by decide⟩ : B))) := beyondM (F (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DFM_RE

theorem fail_DFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D t))) := by
  intro h
  have stop : ¬ M (S (F (D (⟨3, by decide⟩ : B)))) (F (D (⟨3, by decide⟩ : B))) := beyondM (F (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DFM_RO

theorem fail_DFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (D t))) := by
  intro h
  have stop : ¬ M (S (F (D (⟨4, by decide⟩ : B)))) (F (D (⟨4, by decide⟩ : B))) := beyondM (F (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFM_EWC

theorem fail_DFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (D t))) := by
  intro h
  have stop : ¬ M (S (F (D (⟨9, by decide⟩ : B)))) (F (D (⟨9, by decide⟩ : B))) := beyondM (F (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFM_OWC

theorem fail_DFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (⟨2, by decide⟩ : B))) := by
    rw [value_DF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DFX_GMRE

theorem fail_DFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (⟨3, by decide⟩ : B))) := by
    rw [value_DF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DFX_GHXRO

theorem fail_DFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (⟨4, by decide⟩ : B))) := by
    rw [value_DF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFX_GHMEWC

theorem fail_DFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (⟨9, by decide⟩ : B))) := by
    rw [value_DF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFX_GHXOWC

theorem fail_DFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D t))) := by
  intro h
  have stop : ¬ R (F (D (⟨2, by decide⟩ : B))) := by
    rw [value_DF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DFR_GMRE

theorem fail_DFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D t))) := by
  intro h
  have stop : ¬ R (F (D (⟨3, by decide⟩ : B))) := by
    rw [value_DF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DFR_GHXRO

theorem fail_DFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D t))) := by
  intro h
  have stop : ¬ R (F (D (⟨4, by decide⟩ : B))) := by
    rw [value_DF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFR_GHMEWC

theorem fail_DFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D t))) := by
  intro h
  have stop : ¬ R (F (D (⟨9, by decide⟩ : B))) := by
    rw [value_DF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFR_GHXOWC

theorem fail_DFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D t))) := by
  intro h
  have stop : ¬ O (F (D (⟨2, by decide⟩ : B))) := by
    rw [value_DF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DFO_GMRE

theorem fail_DFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D t))) := by
  intro h
  have stop : ¬ O (F (D (⟨3, by decide⟩ : B))) := by
    rw [value_DF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DFO_GHXRO

theorem fail_DFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D t))) := by
  intro h
  have stop : ¬ O (F (D (⟨4, by decide⟩ : B))) := by
    rw [value_DF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFO_GHMEWC

theorem fail_DFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D t))) := by
  intro h
  have stop : ¬ O (F (D (⟨9, by decide⟩ : B))) := by
    rw [value_DF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFO_GHXOWC

theorem fail_DFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D t))) := by
  intro h
  have stop : ¬ W (F (D (⟨2, by decide⟩ : B))) := by
    rw [value_DF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DFW_GMRE

theorem fail_DFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D t))) := by
  intro h
  have stop : ¬ W (F (D (⟨3, by decide⟩ : B))) := by
    rw [value_DF_3]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DFW_GHXRO

theorem fail_DFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D t))) := by
  intro h
  have stop : ¬ W (F (D (⟨4, by decide⟩ : B))) := by
    rw [value_DF_4]
    exact nonsquare (⟨40320, by decide⟩ : B) 200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DFW_GHMEWC

theorem fail_DFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (D t))) := by
  intro h
  have stop : ¬ W (F (D (⟨9, by decide⟩ : B))) := by
    rw [value_DF_9]
    exact nonsquare (⟨6402373705728000, by decide⟩ : B) 80014834 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DFW_GHXOWC

theorem fail_DLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D t))) := by
  intro h
  have stop : ¬ G (S (L (D (⟨2, by decide⟩ : B)))) (L (D (⟨2, by decide⟩ : B))) := beyondG (L (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DLG_RE

theorem fail_DLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D t))) := by
  intro h
  have stop : ¬ G (S (L (D (⟨3, by decide⟩ : B)))) (L (D (⟨3, by decide⟩ : B))) := beyondG (L (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DLG_RO

theorem fail_DLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D t))) := by
  intro h
  have stop : ¬ G (S (L (D (⟨4, by decide⟩ : B)))) (L (D (⟨4, by decide⟩ : B))) := beyondG (L (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLG_EWC

theorem fail_DLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D t))) := by
  intro h
  have stop : ¬ G (S (L (D (⟨9, by decide⟩ : B)))) (L (D (⟨9, by decide⟩ : B))) := beyondG (L (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLG_OWC

theorem fail_DLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D t))) := by
  intro h
  have stop : ¬ H (S (L (D (⟨2, by decide⟩ : B)))) (L (D (⟨2, by decide⟩ : B))) := beyondH (L (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DLH_RE

theorem fail_DLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D t))) := by
  intro h
  have stop : ¬ H (S (L (D (⟨3, by decide⟩ : B)))) (L (D (⟨3, by decide⟩ : B))) := beyondH (L (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DLH_RO

theorem fail_DLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D t))) := by
  intro h
  have stop : ¬ H (S (L (D (⟨4, by decide⟩ : B)))) (L (D (⟨4, by decide⟩ : B))) := beyondH (L (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLH_EWC

theorem fail_DLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D t))) := by
  intro h
  have stop : ¬ H (S (L (D (⟨9, by decide⟩ : B)))) (L (D (⟨9, by decide⟩ : B))) := beyondH (L (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLH_OWC

theorem fail_DLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D t))) := by
  intro h
  have stop : ¬ M (S (L (D (⟨2, by decide⟩ : B)))) (L (D (⟨2, by decide⟩ : B))) := beyondM (L (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DLM_RE

theorem fail_DLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D t))) := by
  intro h
  have stop : ¬ M (S (L (D (⟨3, by decide⟩ : B)))) (L (D (⟨3, by decide⟩ : B))) := beyondM (L (D (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_DLM_RO

theorem fail_DLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (D t))) := by
  intro h
  have stop : ¬ M (S (L (D (⟨4, by decide⟩ : B)))) (L (D (⟨4, by decide⟩ : B))) := beyondM (L (D (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLM_EWC

theorem fail_DLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (D t))) := by
  intro h
  have stop : ¬ M (S (L (D (⟨9, by decide⟩ : B)))) (L (D (⟨9, by decide⟩ : B))) := beyondM (L (D (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (D (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLM_OWC

theorem fail_DLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (⟨2, by decide⟩ : B))) := by
    rw [value_DL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DLX_GMRE

theorem fail_DLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (⟨3, by decide⟩ : B))) := by
    rw [value_DL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DLX_GHXRO

theorem fail_DLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (⟨4, by decide⟩ : B))) := by
    rw [value_DL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLX_GHMEWC

theorem fail_DLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (⟨9, by decide⟩ : B))) := by
    rw [value_DL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLX_GHXOWC

theorem fail_DLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D t))) := by
  intro h
  have stop : ¬ R (L (D (⟨2, by decide⟩ : B))) := by
    rw [value_DL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DLR_GMRE

theorem fail_DLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D t))) := by
  intro h
  have stop : ¬ R (L (D (⟨3, by decide⟩ : B))) := by
    rw [value_DL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DLR_GHXRO

theorem fail_DLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D t))) := by
  intro h
  have stop : ¬ R (L (D (⟨4, by decide⟩ : B))) := by
    rw [value_DL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLR_GHMEWC

theorem fail_DLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D t))) := by
  intro h
  have stop : ¬ R (L (D (⟨9, by decide⟩ : B))) := by
    rw [value_DL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLR_GHXOWC

theorem fail_DLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D t))) := by
  intro h
  have stop : ¬ O (L (D (⟨2, by decide⟩ : B))) := by
    rw [value_DL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DLO_GMRE

theorem fail_DLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D t))) := by
  intro h
  have stop : ¬ O (L (D (⟨3, by decide⟩ : B))) := by
    rw [value_DL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DLO_GHXRO

theorem fail_DLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D t))) := by
  intro h
  have stop : ¬ O (L (D (⟨4, by decide⟩ : B))) := by
    rw [value_DL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLO_GHMEWC

theorem fail_DLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D t))) := by
  intro h
  have stop : ¬ O (L (D (⟨9, by decide⟩ : B))) := by
    rw [value_DL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLO_GHXOWC

theorem fail_DLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D t))) := by
  intro h
  have stop : ¬ W (L (D (⟨2, by decide⟩ : B))) := by
    rw [value_DL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DLW_GMRE

theorem fail_DLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D t))) := by
  intro h
  have stop : ¬ W (L (D (⟨3, by decide⟩ : B))) := by
    rw [value_DL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DLW_GHXRO

theorem fail_DLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D t))) := by
  intro h
  have stop : ¬ W (L (D (⟨4, by decide⟩ : B))) := by
    rw [value_DL_4]
    exact nonsquare (⟨840, by decide⟩ : B) 28 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DLW_GHMEWC

theorem fail_DLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (D t))) := by
  intro h
  have stop : ¬ W (L (D (⟨9, by decide⟩ : B))) := by
    rw [value_DL_9]
    exact nonsquare (⟨12252240, by decide⟩ : B) 3500 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DLW_GHXOWC

theorem fail_DPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D t))) := by
  intro h
  have stop : ¬ G (S (P (D (⟨2, by decide⟩ : B)))) (P (D (⟨2, by decide⟩ : B))) := beyondG (P (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DPG_RE

theorem fail_DPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (⟨5, by decide⟩ : B))) := by
    rw [value_DP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_DPG_GHXRO

theorem fail_DPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (⟨25, by decide⟩ : B))) := by
    rw [value_DP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_DPG_GHXOWC

theorem fail_DPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (⟨36, by decide⟩ : B))) := by
    rw [value_DP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_DPG_GHMEWC

theorem fail_DPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (⟨2, by decide⟩ : B))) := by
    rw [value_DP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DPH_GMRE

theorem fail_DPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (⟨3, by decide⟩ : B))) := by
    rw [value_DP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DPH_GHXRO

theorem fail_DPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (⟨4, by decide⟩ : B))) := by
    rw [value_DP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DPH_GHMEWC

theorem fail_DPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (⟨9, by decide⟩ : B))) := by
    rw [value_DP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DPH_GHXOWC

theorem fail_DPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D t))) := by
  intro h
  have stop : ¬ M (S (P (D (⟨2, by decide⟩ : B)))) (P (D (⟨2, by decide⟩ : B))) := beyondM (P (D (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (D (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_DPM_RE

theorem fail_DPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (⟨5, by decide⟩ : B))) := by
    rw [value_DP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_DPM_GHXRO

theorem fail_DPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (⟨25, by decide⟩ : B))) := by
    rw [value_DP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_DPM_GHXOWC

theorem fail_DPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (⟨36, by decide⟩ : B))) := by
    rw [value_DP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_DPM_GHMEWC

theorem fail_DPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (⟨2, by decide⟩ : B))) := by
    rw [value_DP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DPX_GMRE

theorem fail_DPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (⟨3, by decide⟩ : B))) := by
    rw [value_DP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DPX_GHXRO

theorem fail_DPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (⟨4, by decide⟩ : B))) := by
    rw [value_DP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DPX_GHMEWC

theorem fail_DPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (⟨9, by decide⟩ : B))) := by
    rw [value_DP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DPX_GHXOWC

theorem fail_DPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D t))) := by
  intro h
  have stop : ¬ O (P (D (⟨2, by decide⟩ : B))) := by
    rw [value_DP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DPO_GMRE

theorem fail_DPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D t))) := by
  intro h
  have stop : ¬ O (P (D (⟨3, by decide⟩ : B))) := by
    rw [value_DP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DPO_GHXRO

theorem fail_DPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D t))) := by
  intro h
  have stop : ¬ O (P (D (⟨4, by decide⟩ : B))) := by
    rw [value_DP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DPO_GHMEWC

theorem fail_DPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D t))) := by
  intro h
  have stop : ¬ O (P (D (⟨9, by decide⟩ : B))) := by
    rw [value_DP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DPO_GHXOWC

theorem fail_DPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D t))) := by
  intro h
  have stop : ¬ W (P (D (⟨2, by decide⟩ : B))) := by
    rw [value_DP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DPW_GMRE

theorem fail_DPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D t))) := by
  intro h
  have stop : ¬ W (P (D (⟨3, by decide⟩ : B))) := by
    rw [value_DP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DPW_GHXRO

theorem fail_DPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D t))) := by
  intro h
  have stop : ¬ W (P (D (⟨4, by decide⟩ : B))) := by
    rw [value_DP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DPW_GHMEWC

theorem fail_DPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D t))) := by
  intro h
  have stop : ¬ W (P (D (⟨9, by decide⟩ : B))) := by
    rw [value_DP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DPW_GHXOWC

theorem fail_DPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D t))) := by
  intro h
  have stop : ¬ C (P (D (⟨2, by decide⟩ : B))) := by
    rw [value_DP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_DPC_GMRE

theorem fail_DPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D t))) := by
  intro h
  have stop : ¬ C (P (D (⟨3, by decide⟩ : B))) := by
    rw [value_DP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_DPC_GHXRO

theorem fail_DPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D t))) := by
  intro h
  have stop : ¬ C (P (D (⟨4, by decide⟩ : B))) := by
    rw [value_DP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_DPC_GHMEWC

theorem fail_DPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D t))) := by
  intro h
  have stop : ¬ C (P (D (⟨9, by decide⟩ : B))) := by
    rw [value_DP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_DPC_GHXOWC

theorem fail_QSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q t))) := by
  intro h
  have stop : ¬ G (S (S (Q (⟨2, by decide⟩ : B)))) (S (Q (⟨2, by decide⟩ : B))) := beyondG (S (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QSG_RE

theorem fail_QSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q t))) := by
  intro h
  have stop : ¬ G (S (S (Q (⟨3, by decide⟩ : B)))) (S (Q (⟨3, by decide⟩ : B))) := beyondG (S (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QSG_RO

theorem fail_QSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (Q t))) := by
  intro h
  have stop : ¬ G (S (S (Q (⟨4, by decide⟩ : B)))) (S (Q (⟨4, by decide⟩ : B))) := beyondG (S (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QSG_EWC

theorem fail_QSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q t))) := by
  intro h
  have stop : ¬ G (S (S (Q (⟨9, by decide⟩ : B)))) (S (Q (⟨9, by decide⟩ : B))) := beyondG (S (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QSG_OWC

theorem fail_QSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q t))) := by
  intro h
  have stop : ¬ H (S (S (Q (⟨2, by decide⟩ : B)))) (S (Q (⟨2, by decide⟩ : B))) := beyondH (S (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QSH_RE

theorem fail_QSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q t))) := by
  intro h
  have stop : ¬ H (S (S (Q (⟨3, by decide⟩ : B)))) (S (Q (⟨3, by decide⟩ : B))) := beyondH (S (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QSH_RO

theorem fail_QSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (Q t))) := by
  intro h
  have stop : ¬ H (S (S (Q (⟨4, by decide⟩ : B)))) (S (Q (⟨4, by decide⟩ : B))) := beyondH (S (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QSH_EWC

theorem fail_QSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (Q t))) := by
  intro h
  have stop : ¬ H (S (S (Q (⟨9, by decide⟩ : B)))) (S (Q (⟨9, by decide⟩ : B))) := beyondH (S (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QSH_OWC

theorem fail_QSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (Q t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QSM_GMRE

theorem fail_QSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 17) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QSM_GHMEWC

theorem fail_QSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (⟨5, by decide⟩ : B))) := by
    rw [value_QS_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 26) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_QSM_GHXRO

theorem fail_QSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (⟨25, by decide⟩ : B))) := by
    rw [value_QS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 626) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_QSM_GHXOWC

theorem fail_QSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (Q t))) := by
  intro h
  have stop : ¬ X (S (S (Q (⟨2, by decide⟩ : B)))) (S (Q (⟨2, by decide⟩ : B))) := beyondX (S (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QSX_RE

theorem fail_QSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QSX_GHXRO

theorem fail_QSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QSX_GHXOWC

theorem fail_QSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (Q t))) := by
  intro h
  have stop : ¬ X (⟨17, by decide⟩ : B) (S (Q (⟨64, by decide⟩ : B))) := by
    rw [value_QS_64]
    exact fun h => h 17 (by decide) (by decide) (by decide)
  exact stop (h (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) src_G_17_64 src_H_17_64 src_E_0_64 src_W_0_64 src_C_0_64)
#print axioms fail_QSX_GHEWC

theorem fail_QSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q t))) := by
  intro h
  have stop : ¬ R (S (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QSR_GHXRO

theorem fail_QSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q t))) := by
  intro h
  have stop : ¬ R (S (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QSR_GHXOWC

theorem fail_QSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (Q t))) := by
  intro h
  have stop : ¬ R (S (Q (⟨64, by decide⟩ : B))) := by
    rw [value_QS_64]
    exact fun h => incompatible h ⟨17, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨64, by decide⟩ : B) src_G_2_64 src_H_2_64 src_M_2_64 src_E_0_64 src_W_0_64 src_C_0_64)
#print axioms fail_QSR_GHMEWC

theorem fail_QSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (Q t))) := by
  intro h
  have stop : ¬ E (S (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QSE_GMRE

theorem fail_QSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (Q t))) := by
  intro h
  have stop : ¬ E (S (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QSE_GHMEWC

theorem fail_QSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (Q t))) := by
  intro h
  have stop : ¬ O (S (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QSO_GHXRO

theorem fail_QSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (Q t))) := by
  intro h
  have stop : ¬ O (S (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QSO_GHXOWC

theorem fail_QSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q t))) := by
  intro h
  have stop : ¬ W (S (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QSW_GMRE

theorem fail_QSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q t))) := by
  intro h
  have stop : ¬ W (S (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QS_3]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QSW_GHXRO

theorem fail_QSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q t))) := by
  intro h
  have stop : ¬ W (S (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QS_4]
    exact nonsquare (⟨17, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QSW_GHMEWC

theorem fail_QSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q t))) := by
  intro h
  have stop : ¬ W (S (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QS_9]
    exact nonsquare (⟨82, by decide⟩ : B) 9 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QSW_GHXOWC

theorem fail_QSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (Q t))) := by
  intro h
  have stop : ¬ C (S (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QSC_GMRE

theorem fail_QSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (Q t))) := by
  intro h
  have stop : ¬ C (S (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QS_4]
    exact fun h => incompatible (show R (⟨17, by decide⟩ : B) from primeCert 17 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QSC_GHMEWC

theorem fail_QDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q t))) := by
  intro h
  have stop : ¬ G (S (D (Q (⟨2, by decide⟩ : B)))) (D (Q (⟨2, by decide⟩ : B))) := beyondG (D (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QDG_RE

theorem fail_QDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q t))) := by
  intro h
  have stop : ¬ G (S (D (Q (⟨3, by decide⟩ : B)))) (D (Q (⟨3, by decide⟩ : B))) := beyondG (D (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QDG_RO

theorem fail_QDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (Q t))) := by
  intro h
  have stop : ¬ G (S (D (Q (⟨4, by decide⟩ : B)))) (D (Q (⟨4, by decide⟩ : B))) := beyondG (D (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDG_EWC

theorem fail_QDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q t))) := by
  intro h
  have stop : ¬ G (S (D (Q (⟨9, by decide⟩ : B)))) (D (Q (⟨9, by decide⟩ : B))) := beyondG (D (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QDG_OWC

theorem fail_QDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q t))) := by
  intro h
  have stop : ¬ H (S (D (Q (⟨2, by decide⟩ : B)))) (D (Q (⟨2, by decide⟩ : B))) := beyondH (D (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QDH_RE

theorem fail_QDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q t))) := by
  intro h
  have stop : ¬ H (S (D (Q (⟨3, by decide⟩ : B)))) (D (Q (⟨3, by decide⟩ : B))) := beyondH (D (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QDH_RO

theorem fail_QDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (Q t))) := by
  intro h
  have stop : ¬ H (S (D (Q (⟨4, by decide⟩ : B)))) (D (Q (⟨4, by decide⟩ : B))) := beyondH (D (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDH_EWC

theorem fail_QDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q t))) := by
  intro h
  have stop : ¬ H (S (D (Q (⟨9, by decide⟩ : B)))) (D (Q (⟨9, by decide⟩ : B))) := beyondH (D (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QDH_OWC

theorem fail_QDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q t))) := by
  intro h
  have stop : ¬ M (S (D (Q (⟨2, by decide⟩ : B)))) (D (Q (⟨2, by decide⟩ : B))) := beyondM (D (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QDM_RE

theorem fail_QDM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QD_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 32) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_3_4 src_H_3_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDM_GHEWC

theorem fail_QDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (⟨5, by decide⟩ : B))) := by
    rw [value_QD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 50) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_QDM_GHXRO

theorem fail_QDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (⟨25, by decide⟩ : B))) := by
    rw [value_QD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1250) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_QDM_GHXOWC

theorem fail_QDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QDX_GMRE

theorem fail_QDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QDX_GHXRO

theorem fail_QDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDX_GHMEWC

theorem fail_QDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QDX_GHXOWC

theorem fail_QDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q t))) := by
  intro h
  have stop : ¬ R (D (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QDR_GMRE

theorem fail_QDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q t))) := by
  intro h
  have stop : ¬ R (D (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QDR_GHXRO

theorem fail_QDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q t))) := by
  intro h
  have stop : ¬ R (D (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDR_GHMEWC

theorem fail_QDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q t))) := by
  intro h
  have stop : ¬ R (D (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QDR_GHXOWC

theorem fail_QDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q t))) := by
  intro h
  have stop : ¬ O (D (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QDO_GMRE

theorem fail_QDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q t))) := by
  intro h
  have stop : ¬ O (D (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QDO_GHXRO

theorem fail_QDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q t))) := by
  intro h
  have stop : ¬ O (D (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDO_GHMEWC

theorem fail_QDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q t))) := by
  intro h
  have stop : ¬ O (D (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QDO_GHXOWC

theorem fail_QDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q t))) := by
  intro h
  have stop : ¬ W (D (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QDW_GMRE

theorem fail_QDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q t))) := by
  intro h
  have stop : ¬ W (D (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QD_3]
    exact nonsquare (⟨18, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QDW_GHXRO

theorem fail_QDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q t))) := by
  intro h
  have stop : ¬ W (D (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QD_4]
    exact nonsquare (⟨32, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QDW_GHMEWC

theorem fail_QDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q t))) := by
  intro h
  have stop : ¬ W (D (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QD_9]
    exact nonsquare (⟨162, by decide⟩ : B) 12 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QDW_GHXOWC

theorem fail_QQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q t))) := by
  intro h
  have stop : ¬ G (S (Q (Q (⟨2, by decide⟩ : B)))) (Q (Q (⟨2, by decide⟩ : B))) := beyondG (Q (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QQG_RE

theorem fail_QQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q t))) := by
  intro h
  have stop : ¬ G (S (Q (Q (⟨3, by decide⟩ : B)))) (Q (Q (⟨3, by decide⟩ : B))) := beyondG (Q (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QQG_RO

theorem fail_QQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q t))) := by
  intro h
  have stop : ¬ G (S (Q (Q (⟨4, by decide⟩ : B)))) (Q (Q (⟨4, by decide⟩ : B))) := beyondG (Q (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QQG_EWC

theorem fail_QQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q t))) := by
  intro h
  have stop : ¬ G (S (Q (Q (⟨9, by decide⟩ : B)))) (Q (Q (⟨9, by decide⟩ : B))) := beyondG (Q (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QQG_OWC

theorem fail_QQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q t))) := by
  intro h
  have stop : ¬ H (S (Q (Q (⟨2, by decide⟩ : B)))) (Q (Q (⟨2, by decide⟩ : B))) := beyondH (Q (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QQH_RE

theorem fail_QQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q t))) := by
  intro h
  have stop : ¬ H (S (Q (Q (⟨3, by decide⟩ : B)))) (Q (Q (⟨3, by decide⟩ : B))) := beyondH (Q (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QQH_RO

theorem fail_QQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q t))) := by
  intro h
  have stop : ¬ H (S (Q (Q (⟨4, by decide⟩ : B)))) (Q (Q (⟨4, by decide⟩ : B))) := beyondH (Q (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QQH_EWC

theorem fail_QQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q t))) := by
  intro h
  have stop : ¬ H (S (Q (Q (⟨9, by decide⟩ : B)))) (Q (Q (⟨9, by decide⟩ : B))) := beyondH (Q (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QQH_OWC

theorem fail_QQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (Q t))) := by
  intro h
  have stop : ¬ M (S (Q (Q (⟨2, by decide⟩ : B)))) (Q (Q (⟨2, by decide⟩ : B))) := beyondM (Q (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QQM_RE

theorem fail_QQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (Q t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 81) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QQM_GHXRO

theorem fail_QQM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QQ_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 256) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_3_4 src_H_3_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QQM_GHEWC

theorem fail_QQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (Q t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 6561) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QQM_GHXOWC

theorem fail_QQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QQX_GMRE

theorem fail_QQX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q (Q t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QQ_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_3_3 src_R_0_3 src_O_0_3)
#print axioms fail_QQX_GRO

theorem fail_QQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QQX_GHMEWC

theorem fail_QQX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q (Q t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QQ_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_3_9 src_H_3_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QQX_GHOWC

theorem fail_QQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q t))) := by
  intro h
  have stop : ¬ R (Q (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QQR_GMRE

theorem fail_QQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q t))) := by
  intro h
  have stop : ¬ R (Q (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QQ_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QQR_GHXRO

theorem fail_QQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q t))) := by
  intro h
  have stop : ¬ R (Q (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QQR_GHMEWC

theorem fail_QQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q t))) := by
  intro h
  have stop : ¬ R (Q (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QQ_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QQR_GHXOWC

theorem fail_QQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (Q t))) := by
  intro h
  have stop : ¬ E (Q (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QQE_GHXRO

theorem fail_QQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (Q t))) := by
  intro h
  have stop : ¬ E (Q (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QQE_GHXOWC

theorem fail_QQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (Q t))) := by
  intro h
  have stop : ¬ O (Q (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QQO_GMRE

theorem fail_QQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (Q t))) := by
  intro h
  have stop : ¬ O (Q (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QQO_GHMEWC

theorem fail_QFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q t))) := by
  intro h
  have stop : ¬ G (S (F (Q (⟨2, by decide⟩ : B)))) (F (Q (⟨2, by decide⟩ : B))) := beyondG (F (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QFG_RE

theorem fail_QFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q t))) := by
  intro h
  have stop : ¬ G (S (F (Q (⟨3, by decide⟩ : B)))) (F (Q (⟨3, by decide⟩ : B))) := beyondG (F (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QFG_RO

theorem fail_QFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q t))) := by
  intro h
  have stop : ¬ G (S (F (Q (⟨4, by decide⟩ : B)))) (F (Q (⟨4, by decide⟩ : B))) := beyondG (F (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFG_EWC

theorem fail_QFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q t))) := by
  intro h
  have stop : ¬ G (S (F (Q (⟨9, by decide⟩ : B)))) (F (Q (⟨9, by decide⟩ : B))) := beyondG (F (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFG_OWC

theorem fail_QFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q t))) := by
  intro h
  have stop : ¬ H (S (F (Q (⟨2, by decide⟩ : B)))) (F (Q (⟨2, by decide⟩ : B))) := beyondH (F (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QFH_RE

theorem fail_QFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q t))) := by
  intro h
  have stop : ¬ H (S (F (Q (⟨3, by decide⟩ : B)))) (F (Q (⟨3, by decide⟩ : B))) := beyondH (F (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QFH_RO

theorem fail_QFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q t))) := by
  intro h
  have stop : ¬ H (S (F (Q (⟨4, by decide⟩ : B)))) (F (Q (⟨4, by decide⟩ : B))) := beyondH (F (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFH_EWC

theorem fail_QFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q t))) := by
  intro h
  have stop : ¬ H (S (F (Q (⟨9, by decide⟩ : B)))) (F (Q (⟨9, by decide⟩ : B))) := beyondH (F (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFH_OWC

theorem fail_QFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q t))) := by
  intro h
  have stop : ¬ M (S (F (Q (⟨2, by decide⟩ : B)))) (F (Q (⟨2, by decide⟩ : B))) := beyondM (F (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QFM_RE

theorem fail_QFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q t))) := by
  intro h
  have stop : ¬ M (S (F (Q (⟨3, by decide⟩ : B)))) (F (Q (⟨3, by decide⟩ : B))) := beyondM (F (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QFM_RO

theorem fail_QFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (Q t))) := by
  intro h
  have stop : ¬ M (S (F (Q (⟨4, by decide⟩ : B)))) (F (Q (⟨4, by decide⟩ : B))) := beyondM (F (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFM_EWC

theorem fail_QFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q t))) := by
  intro h
  have stop : ¬ M (S (F (Q (⟨9, by decide⟩ : B)))) (F (Q (⟨9, by decide⟩ : B))) := beyondM (F (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFM_OWC

theorem fail_QFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QFX_GMRE

theorem fail_QFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QFX_GHXRO

theorem fail_QFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFX_GHMEWC

theorem fail_QFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFX_GHXOWC

theorem fail_QFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q t))) := by
  intro h
  have stop : ¬ R (F (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QFR_GMRE

theorem fail_QFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q t))) := by
  intro h
  have stop : ¬ R (F (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QFR_GHXRO

theorem fail_QFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q t))) := by
  intro h
  have stop : ¬ R (F (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFR_GHMEWC

theorem fail_QFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q t))) := by
  intro h
  have stop : ¬ R (F (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFR_GHXOWC

theorem fail_QFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q t))) := by
  intro h
  have stop : ¬ O (F (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QFO_GMRE

theorem fail_QFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q t))) := by
  intro h
  have stop : ¬ O (F (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QFO_GHXRO

theorem fail_QFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q t))) := by
  intro h
  have stop : ¬ O (F (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFO_GHMEWC

theorem fail_QFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q t))) := by
  intro h
  have stop : ¬ O (F (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFO_GHXOWC

theorem fail_QFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q t))) := by
  intro h
  have stop : ¬ W (F (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QFW_GMRE

theorem fail_QFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q t))) := by
  intro h
  have stop : ¬ W (F (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QF_3]
    exact nonsquare (⟨362880, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QFW_GHXRO

theorem fail_QFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q t))) := by
  intro h
  have stop : ¬ W (F (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QF_4]
    exact nonsquare (⟨20922789888000, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QFW_GHMEWC

theorem fail_QFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (Q t))) := by
  intro h
  have stop : ¬ W (F (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QF_9]
    exact nonsquare (⟨5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000, by decide⟩ : B) 2407722164359369763593410108383445033576784355738468399250368 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QFW_GHXOWC

theorem fail_QLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q t))) := by
  intro h
  have stop : ¬ G (S (L (Q (⟨2, by decide⟩ : B)))) (L (Q (⟨2, by decide⟩ : B))) := beyondG (L (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QLG_RE

theorem fail_QLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q t))) := by
  intro h
  have stop : ¬ G (S (L (Q (⟨3, by decide⟩ : B)))) (L (Q (⟨3, by decide⟩ : B))) := beyondG (L (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QLG_RO

theorem fail_QLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q t))) := by
  intro h
  have stop : ¬ G (S (L (Q (⟨4, by decide⟩ : B)))) (L (Q (⟨4, by decide⟩ : B))) := beyondG (L (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLG_EWC

theorem fail_QLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q t))) := by
  intro h
  have stop : ¬ G (S (L (Q (⟨9, by decide⟩ : B)))) (L (Q (⟨9, by decide⟩ : B))) := beyondG (L (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLG_OWC

theorem fail_QLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q t))) := by
  intro h
  have stop : ¬ H (S (L (Q (⟨2, by decide⟩ : B)))) (L (Q (⟨2, by decide⟩ : B))) := beyondH (L (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QLH_RE

theorem fail_QLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q t))) := by
  intro h
  have stop : ¬ H (S (L (Q (⟨3, by decide⟩ : B)))) (L (Q (⟨3, by decide⟩ : B))) := beyondH (L (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QLH_RO

theorem fail_QLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q t))) := by
  intro h
  have stop : ¬ H (S (L (Q (⟨4, by decide⟩ : B)))) (L (Q (⟨4, by decide⟩ : B))) := beyondH (L (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLH_EWC

theorem fail_QLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q t))) := by
  intro h
  have stop : ¬ H (S (L (Q (⟨9, by decide⟩ : B)))) (L (Q (⟨9, by decide⟩ : B))) := beyondH (L (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLH_OWC

theorem fail_QLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q t))) := by
  intro h
  have stop : ¬ M (S (L (Q (⟨2, by decide⟩ : B)))) (L (Q (⟨2, by decide⟩ : B))) := beyondM (L (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QLM_RE

theorem fail_QLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q t))) := by
  intro h
  have stop : ¬ M (S (L (Q (⟨3, by decide⟩ : B)))) (L (Q (⟨3, by decide⟩ : B))) := beyondM (L (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QLM_RO

theorem fail_QLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (Q t))) := by
  intro h
  have stop : ¬ M (S (L (Q (⟨4, by decide⟩ : B)))) (L (Q (⟨4, by decide⟩ : B))) := beyondM (L (Q (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLM_EWC

theorem fail_QLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q t))) := by
  intro h
  have stop : ¬ M (S (L (Q (⟨9, by decide⟩ : B)))) (L (Q (⟨9, by decide⟩ : B))) := beyondM (L (Q (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (Q (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLM_OWC

theorem fail_QLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QLX_GMRE

theorem fail_QLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QLX_GHXRO

theorem fail_QLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLX_GHMEWC

theorem fail_QLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLX_GHXOWC

theorem fail_QLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q t))) := by
  intro h
  have stop : ¬ R (L (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QLR_GMRE

theorem fail_QLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q t))) := by
  intro h
  have stop : ¬ R (L (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QLR_GHXRO

theorem fail_QLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q t))) := by
  intro h
  have stop : ¬ R (L (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLR_GHMEWC

theorem fail_QLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q t))) := by
  intro h
  have stop : ¬ R (L (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLR_GHXOWC

theorem fail_QLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q t))) := by
  intro h
  have stop : ¬ O (L (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QLO_GMRE

theorem fail_QLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q t))) := by
  intro h
  have stop : ¬ O (L (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QLO_GHXRO

theorem fail_QLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q t))) := by
  intro h
  have stop : ¬ O (L (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLO_GHMEWC

theorem fail_QLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q t))) := by
  intro h
  have stop : ¬ O (L (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLO_GHXOWC

theorem fail_QLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q t))) := by
  intro h
  have stop : ¬ W (L (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QLW_GMRE

theorem fail_QLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q t))) := by
  intro h
  have stop : ¬ W (L (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QL_3]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QLW_GHXRO

theorem fail_QLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q t))) := by
  intro h
  have stop : ¬ W (L (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QL_4]
    exact nonsquare (⟨720720, by decide⟩ : B) 848 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QLW_GHMEWC

theorem fail_QLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (Q t))) := by
  intro h
  have stop : ¬ W (L (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QL_9]
    exact nonsquare (⟨97301577764381948734868316916891200, by decide⟩ : B) 311932008239587283 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QLW_GHXOWC

theorem fail_QPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q t))) := by
  intro h
  have stop : ¬ G (S (P (Q (⟨2, by decide⟩ : B)))) (P (Q (⟨2, by decide⟩ : B))) := beyondG (P (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QPG_RE

theorem fail_QPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (Q t))) := by
  intro h
  have stop : ¬ G (S (P (Q (⟨3, by decide⟩ : B)))) (P (Q (⟨3, by decide⟩ : B))) := beyondG (P (Q (⟨3, by decide⟩ : B)))
  exact stop (h (S (P (Q (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_QPG_RO

theorem fail_QPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (Q t))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_4_9 src_H_4_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPG_GHOWC

theorem fail_QPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (Q t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (⟨36, by decide⟩ : B))) := by
    rw [value_QP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_QPG_GHMEWC

theorem fail_QPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (Q t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QPH_GMRE

theorem fail_QPH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P (Q t))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QP_3]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_3_3 src_R_0_3 src_O_0_3)
#print axioms fail_QPH_GRO

theorem fail_QPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (Q t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QPH_GHMEWC

theorem fail_QPH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P (Q t))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_3_9 src_H_3_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPH_GHOWC

theorem fail_QPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (Q t))) := by
  intro h
  have stop : ¬ M (S (P (Q (⟨2, by decide⟩ : B)))) (P (Q (⟨2, by decide⟩ : B))) := beyondM (P (Q (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (Q (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_QPM_RE

theorem fail_QPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QPM_GHXRO

theorem fail_QPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPM_GHXOWC

theorem fail_QPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (⟨36, by decide⟩ : B))) := by
    rw [value_QP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_QPM_GHMEWC

theorem fail_QPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QPX_GMRE

theorem fail_QPX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P (Q t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QP_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_3_3 src_R_0_3 src_O_0_3)
#print axioms fail_QPX_GRO

theorem fail_QPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (Q t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QPX_GHMEWC

theorem fail_QPX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P (Q t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_3_9 src_H_3_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPX_GHOWC

theorem fail_QPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (Q t))) := by
  intro h
  have stop : ¬ E (P (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QPE_GHXRO

theorem fail_QPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (Q t))) := by
  intro h
  have stop : ¬ E (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPE_GHXOWC

theorem fail_QPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (Q t))) := by
  intro h
  have stop : ¬ O (P (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QPO_GMRE

theorem fail_QPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (Q t))) := by
  intro h
  have stop : ¬ O (P (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QPO_GHMEWC

theorem fail_QPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q t))) := by
  intro h
  have stop : ¬ W (P (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QPW_GMRE

theorem fail_QPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q t))) := by
  intro h
  have stop : ¬ W (P (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QP_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QPW_GHXRO

theorem fail_QPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q t))) := by
  intro h
  have stop : ¬ W (P (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QPW_GHMEWC

theorem fail_QPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q t))) := by
  intro h
  have stop : ¬ W (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPW_GHXOWC

theorem fail_QPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q t))) := by
  intro h
  have stop : ¬ C (P (Q (⟨2, by decide⟩ : B))) := by
    rw [value_QP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_QPC_GMRE

theorem fail_QPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q t))) := by
  intro h
  have stop : ¬ C (P (Q (⟨3, by decide⟩ : B))) := by
    rw [value_QP_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_QPC_GHXRO

theorem fail_QPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q t))) := by
  intro h
  have stop : ¬ C (P (Q (⟨4, by decide⟩ : B))) := by
    rw [value_QP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_QPC_GHMEWC

theorem fail_QPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q t))) := by
  intro h
  have stop : ¬ C (P (Q (⟨9, by decide⟩ : B))) := by
    rw [value_QP_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_QPC_GHXOWC

theorem fail_FSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F t))) := by
  intro h
  have stop : ¬ G (S (S (F (⟨2, by decide⟩ : B)))) (S (F (⟨2, by decide⟩ : B))) := beyondG (S (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FSG_RE

theorem fail_FSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F t))) := by
  intro h
  have stop : ¬ G (S (S (F (⟨3, by decide⟩ : B)))) (S (F (⟨3, by decide⟩ : B))) := beyondG (S (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FSG_RO

theorem fail_FSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (F t))) := by
  intro h
  have stop : ¬ G (S (S (F (⟨4, by decide⟩ : B)))) (S (F (⟨4, by decide⟩ : B))) := beyondG (S (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FSG_EWC

theorem fail_FSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (F t))) := by
  intro h
  have stop : ¬ G (S (S (F (⟨9, by decide⟩ : B)))) (S (F (⟨9, by decide⟩ : B))) := beyondG (S (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSG_OWC

theorem fail_FSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F t))) := by
  intro h
  have stop : ¬ H (S (S (F (⟨2, by decide⟩ : B)))) (S (F (⟨2, by decide⟩ : B))) := beyondH (S (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FSH_RE

theorem fail_FSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F t))) := by
  intro h
  have stop : ¬ H (S (S (F (⟨3, by decide⟩ : B)))) (S (F (⟨3, by decide⟩ : B))) := beyondH (S (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FSH_RO

theorem fail_FSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (F t))) := by
  intro h
  have stop : ¬ H (S (S (F (⟨4, by decide⟩ : B)))) (S (F (⟨4, by decide⟩ : B))) := beyondH (S (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FSH_EWC

theorem fail_FSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (F t))) := by
  intro h
  have stop : ¬ H (S (S (F (⟨9, by decide⟩ : B)))) (S (F (⟨9, by decide⟩ : B))) := beyondH (S (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSH_OWC

theorem fail_FSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (⟨2, by decide⟩ : B))) := by
    rw [value_FS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FSM_GMRE

theorem fail_FSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (⟨3, by decide⟩ : B))) := by
    rw [value_FS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FSM_GHXRO

theorem fail_FSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (⟨4, by decide⟩ : B))) := by
    rw [value_FS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FSM_GHMEWC

theorem fail_FSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (⟨9, by decide⟩ : B))) := by
    rw [value_FS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 362881) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSM_GHXOWC

theorem fail_FSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F t))) := by
  intro h
  have stop : ¬ X (S (S (F (⟨2, by decide⟩ : B)))) (S (F (⟨2, by decide⟩ : B))) := beyondX (S (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FSX_RE

theorem fail_FSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F t))) := by
  intro h
  have stop : ¬ X (S (S (F (⟨3, by decide⟩ : B)))) (S (F (⟨3, by decide⟩ : B))) := beyondX (S (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FSX_RO

theorem fail_FSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (F t))) := by
  intro h
  have stop : ¬ X (S (S (F (⟨4, by decide⟩ : B)))) (S (F (⟨4, by decide⟩ : B))) := beyondX (S (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FSX_EWC

theorem fail_FSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (F t))) := by
  intro h
  have stop : ¬ X (S (S (F (⟨9, by decide⟩ : B)))) (S (F (⟨9, by decide⟩ : B))) := beyondX (S (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSX_OWC

theorem fail_FSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (F t))) := by
  intro h
  have stop : ¬ R (S (F (⟨4, by decide⟩ : B))) := by
    rw [value_FS_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FSR_GHMEWC

theorem fail_FSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F t))) := by
  intro h
  have stop : ¬ R (S (F (⟨5, by decide⟩ : B))) := by
    rw [value_FS_5]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_2_5 src_H_2_5 src_X_2_5 src_R_0_5 src_O_0_5)
#print axioms fail_FSR_GHXRO

theorem fail_FSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (F t))) := by
  intro h
  have stop : ¬ R (S (F (⟨9, by decide⟩ : B))) := by
    rw [value_FS_9]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSR_GHXOWC

theorem fail_FSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F t))) := by
  intro h
  have stop : ¬ E (S (F (⟨2, by decide⟩ : B))) := by
    rw [value_FS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FSE_GMRE

theorem fail_FSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F t))) := by
  intro h
  have stop : ¬ E (S (F (⟨3, by decide⟩ : B))) := by
    rw [value_FS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FSE_GHXRO

theorem fail_FSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F t))) := by
  intro h
  have stop : ¬ E (S (F (⟨4, by decide⟩ : B))) := by
    rw [value_FS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FSE_GHMEWC

theorem fail_FSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F t))) := by
  intro h
  have stop : ¬ E (S (F (⟨9, by decide⟩ : B))) := by
    rw [value_FS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSE_GHXOWC

theorem fail_FSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (F t))) := by
  intro h
  have stop : ¬ W (S (F (⟨2, by decide⟩ : B))) := by
    rw [value_FS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FSW_GMRE

theorem fail_FSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F t))) := by
  intro h
  have stop : ¬ W (S (F (⟨3, by decide⟩ : B))) := by
    rw [value_FS_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FSW_GHXRO

theorem fail_FSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (F t))) := by
  intro h
  have stop : ¬ W (S (F (⟨9, by decide⟩ : B))) := by
    rw [value_FS_9]
    exact nonsquare (⟨362881, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FSW_GHXOWC

theorem fail_FSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F t))) := by
  intro h
  have stop : ¬ W (S (F (⟨16, by decide⟩ : B))) := by
    rw [value_FS_16]
    exact nonsquare (⟨20922789888001, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) src_G_2_16 src_H_2_16 src_M_2_16 src_E_0_16 src_W_0_16 src_C_0_16)
#print axioms fail_FSW_GHMEWC

theorem fail_FSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (F t))) := by
  intro h
  have stop : ¬ C (S (F (⟨2, by decide⟩ : B))) := by
    rw [value_FS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FSC_GMRE

theorem fail_FSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (F t))) := by
  intro h
  have stop : ¬ C (S (F (⟨3, by decide⟩ : B))) := by
    rw [value_FS_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FSC_GHXRO

theorem fail_FDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F t))) := by
  intro h
  have stop : ¬ G (S (D (F (⟨2, by decide⟩ : B)))) (D (F (⟨2, by decide⟩ : B))) := beyondG (D (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FDG_RE

theorem fail_FDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F t))) := by
  intro h
  have stop : ¬ G (S (D (F (⟨3, by decide⟩ : B)))) (D (F (⟨3, by decide⟩ : B))) := beyondG (D (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FDG_RO

theorem fail_FDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (F t))) := by
  intro h
  have stop : ¬ G (S (D (F (⟨4, by decide⟩ : B)))) (D (F (⟨4, by decide⟩ : B))) := beyondG (D (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDG_EWC

theorem fail_FDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F t))) := by
  intro h
  have stop : ¬ G (S (D (F (⟨9, by decide⟩ : B)))) (D (F (⟨9, by decide⟩ : B))) := beyondG (D (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDG_OWC

theorem fail_FDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F t))) := by
  intro h
  have stop : ¬ H (S (D (F (⟨2, by decide⟩ : B)))) (D (F (⟨2, by decide⟩ : B))) := beyondH (D (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FDH_RE

theorem fail_FDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F t))) := by
  intro h
  have stop : ¬ H (S (D (F (⟨3, by decide⟩ : B)))) (D (F (⟨3, by decide⟩ : B))) := beyondH (D (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FDH_RO

theorem fail_FDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (F t))) := by
  intro h
  have stop : ¬ H (S (D (F (⟨4, by decide⟩ : B)))) (D (F (⟨4, by decide⟩ : B))) := beyondH (D (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDH_EWC

theorem fail_FDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F t))) := by
  intro h
  have stop : ¬ H (S (D (F (⟨9, by decide⟩ : B)))) (D (F (⟨9, by decide⟩ : B))) := beyondH (D (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDH_OWC

theorem fail_FDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F t))) := by
  intro h
  have stop : ¬ M (S (D (F (⟨2, by decide⟩ : B)))) (D (F (⟨2, by decide⟩ : B))) := beyondM (D (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FDM_RE

theorem fail_FDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F t))) := by
  intro h
  have stop : ¬ M (S (D (F (⟨3, by decide⟩ : B)))) (D (F (⟨3, by decide⟩ : B))) := beyondM (D (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FDM_RO

theorem fail_FDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (F t))) := by
  intro h
  have stop : ¬ M (S (D (F (⟨4, by decide⟩ : B)))) (D (F (⟨4, by decide⟩ : B))) := beyondM (D (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDM_EWC

theorem fail_FDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (F t))) := by
  intro h
  have stop : ¬ M (S (D (F (⟨9, by decide⟩ : B)))) (D (F (⟨9, by decide⟩ : B))) := beyondM (D (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDM_OWC

theorem fail_FDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (⟨2, by decide⟩ : B))) := by
    rw [value_FD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FDX_GMRE

theorem fail_FDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (⟨3, by decide⟩ : B))) := by
    rw [value_FD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FDX_GHXRO

theorem fail_FDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (⟨4, by decide⟩ : B))) := by
    rw [value_FD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDX_GHMEWC

theorem fail_FDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (⟨9, by decide⟩ : B))) := by
    rw [value_FD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDX_GHXOWC

theorem fail_FDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F t))) := by
  intro h
  have stop : ¬ R (D (F (⟨2, by decide⟩ : B))) := by
    rw [value_FD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FDR_GMRE

theorem fail_FDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F t))) := by
  intro h
  have stop : ¬ R (D (F (⟨3, by decide⟩ : B))) := by
    rw [value_FD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FDR_GHXRO

theorem fail_FDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F t))) := by
  intro h
  have stop : ¬ R (D (F (⟨4, by decide⟩ : B))) := by
    rw [value_FD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDR_GHMEWC

theorem fail_FDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F t))) := by
  intro h
  have stop : ¬ R (D (F (⟨9, by decide⟩ : B))) := by
    rw [value_FD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDR_GHXOWC

theorem fail_FDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F t))) := by
  intro h
  have stop : ¬ O (D (F (⟨2, by decide⟩ : B))) := by
    rw [value_FD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FDO_GMRE

theorem fail_FDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F t))) := by
  intro h
  have stop : ¬ O (D (F (⟨3, by decide⟩ : B))) := by
    rw [value_FD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FDO_GHXRO

theorem fail_FDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F t))) := by
  intro h
  have stop : ¬ O (D (F (⟨4, by decide⟩ : B))) := by
    rw [value_FD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDO_GHMEWC

theorem fail_FDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F t))) := by
  intro h
  have stop : ¬ O (D (F (⟨9, by decide⟩ : B))) := by
    rw [value_FD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDO_GHXOWC

theorem fail_FDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F t))) := by
  intro h
  have stop : ¬ W (D (F (⟨3, by decide⟩ : B))) := by
    rw [value_FD_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FDW_GHXRO

theorem fail_FDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (F t))) := by
  intro h
  have stop : ¬ W (D (F (⟨4, by decide⟩ : B))) := by
    rw [value_FD_4]
    exact nonsquare (⟨48, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FDW_GHMEWC

theorem fail_FDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (F t))) := by
  intro h
  have stop : ¬ W (D (F (⟨9, by decide⟩ : B))) := by
    rw [value_FD_9]
    exact nonsquare (⟨725760, by decide⟩ : B) 851 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FDW_GHXOWC

theorem fail_FQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F t))) := by
  intro h
  have stop : ¬ G (S (Q (F (⟨2, by decide⟩ : B)))) (Q (F (⟨2, by decide⟩ : B))) := beyondG (Q (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FQG_RE

theorem fail_FQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F t))) := by
  intro h
  have stop : ¬ G (S (Q (F (⟨3, by decide⟩ : B)))) (Q (F (⟨3, by decide⟩ : B))) := beyondG (Q (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FQG_RO

theorem fail_FQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (F t))) := by
  intro h
  have stop : ¬ G (S (Q (F (⟨4, by decide⟩ : B)))) (Q (F (⟨4, by decide⟩ : B))) := beyondG (Q (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FQG_EWC

theorem fail_FQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F t))) := by
  intro h
  have stop : ¬ G (S (Q (F (⟨9, by decide⟩ : B)))) (Q (F (⟨9, by decide⟩ : B))) := beyondG (Q (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FQG_OWC

theorem fail_FQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F t))) := by
  intro h
  have stop : ¬ H (S (Q (F (⟨2, by decide⟩ : B)))) (Q (F (⟨2, by decide⟩ : B))) := beyondH (Q (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FQH_RE

theorem fail_FQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F t))) := by
  intro h
  have stop : ¬ H (S (Q (F (⟨3, by decide⟩ : B)))) (Q (F (⟨3, by decide⟩ : B))) := beyondH (Q (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FQH_RO

theorem fail_FQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (F t))) := by
  intro h
  have stop : ¬ H (S (Q (F (⟨4, by decide⟩ : B)))) (Q (F (⟨4, by decide⟩ : B))) := beyondH (Q (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FQH_EWC

theorem fail_FQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F t))) := by
  intro h
  have stop : ¬ H (S (Q (F (⟨9, by decide⟩ : B)))) (Q (F (⟨9, by decide⟩ : B))) := beyondH (Q (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FQH_OWC

theorem fail_FQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F t))) := by
  intro h
  have stop : ¬ M (S (Q (F (⟨2, by decide⟩ : B)))) (Q (F (⟨2, by decide⟩ : B))) := beyondM (Q (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FQM_RE

theorem fail_FQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F t))) := by
  intro h
  have stop : ¬ M (S (Q (F (⟨3, by decide⟩ : B)))) (Q (F (⟨3, by decide⟩ : B))) := beyondM (Q (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FQM_RO

theorem fail_FQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (F t))) := by
  intro h
  have stop : ¬ M (S (Q (F (⟨4, by decide⟩ : B)))) (Q (F (⟨4, by decide⟩ : B))) := beyondM (Q (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FQM_EWC

theorem fail_FQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (F t))) := by
  intro h
  have stop : ¬ M (S (Q (F (⟨9, by decide⟩ : B)))) (Q (F (⟨9, by decide⟩ : B))) := beyondM (Q (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FQM_OWC

theorem fail_FQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (⟨2, by decide⟩ : B))) := by
    rw [value_FQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FQX_GMRE

theorem fail_FQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (⟨3, by decide⟩ : B))) := by
    rw [value_FQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FQX_GHXRO

theorem fail_FQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (⟨4, by decide⟩ : B))) := by
    rw [value_FQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FQX_GHMEWC

theorem fail_FQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (⟨9, by decide⟩ : B))) := by
    rw [value_FQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FQX_GHXOWC

theorem fail_FQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F t))) := by
  intro h
  have stop : ¬ R (Q (F (⟨2, by decide⟩ : B))) := by
    rw [value_FQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FQR_GMRE

theorem fail_FQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F t))) := by
  intro h
  have stop : ¬ R (Q (F (⟨3, by decide⟩ : B))) := by
    rw [value_FQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FQR_GHXRO

theorem fail_FQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F t))) := by
  intro h
  have stop : ¬ R (Q (F (⟨4, by decide⟩ : B))) := by
    rw [value_FQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FQR_GHMEWC

theorem fail_FQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F t))) := by
  intro h
  have stop : ¬ R (Q (F (⟨9, by decide⟩ : B))) := by
    rw [value_FQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FQR_GHXOWC

theorem fail_FQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F t))) := by
  intro h
  have stop : ¬ O (Q (F (⟨2, by decide⟩ : B))) := by
    rw [value_FQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FQO_GMRE

theorem fail_FQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F t))) := by
  intro h
  have stop : ¬ O (Q (F (⟨3, by decide⟩ : B))) := by
    rw [value_FQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FQO_GHXRO

theorem fail_FQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F t))) := by
  intro h
  have stop : ¬ O (Q (F (⟨4, by decide⟩ : B))) := by
    rw [value_FQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FQO_GHMEWC

theorem fail_FQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F t))) := by
  intro h
  have stop : ¬ O (Q (F (⟨9, by decide⟩ : B))) := by
    rw [value_FQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FQO_GHXOWC

theorem fail_FFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F t))) := by
  intro h
  have stop : ¬ G (S (F (F (⟨2, by decide⟩ : B)))) (F (F (⟨2, by decide⟩ : B))) := beyondG (F (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FFG_RE

theorem fail_FFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F t))) := by
  intro h
  have stop : ¬ G (S (F (F (⟨3, by decide⟩ : B)))) (F (F (⟨3, by decide⟩ : B))) := beyondG (F (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FFG_RO

theorem fail_FFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (F t))) := by
  intro h
  have stop : ¬ G (S (F (F (⟨4, by decide⟩ : B)))) (F (F (⟨4, by decide⟩ : B))) := beyondG (F (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFG_EWC

theorem fail_FFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F t))) := by
  intro h
  have stop : ¬ G (S (F (F (⟨9, by decide⟩ : B)))) (F (F (⟨9, by decide⟩ : B))) := beyondG (F (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFG_OWC

theorem fail_FFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (F t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (F (⟨2, by decide⟩ : B))) := by
    rw [value_FF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FFH_GMRE

theorem fail_FFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F t))) := by
  intro h
  have stop : ¬ H (S (F (F (⟨3, by decide⟩ : B)))) (F (F (⟨3, by decide⟩ : B))) := beyondH (F (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FFH_RO

theorem fail_FFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (F t))) := by
  intro h
  have stop : ¬ H (S (F (F (⟨4, by decide⟩ : B)))) (F (F (⟨4, by decide⟩ : B))) := beyondH (F (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFH_EWC

theorem fail_FFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F t))) := by
  intro h
  have stop : ¬ H (S (F (F (⟨9, by decide⟩ : B)))) (F (F (⟨9, by decide⟩ : B))) := beyondH (F (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFH_OWC

theorem fail_FFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F t))) := by
  intro h
  have stop : ¬ M (S (F (F (⟨2, by decide⟩ : B)))) (F (F (⟨2, by decide⟩ : B))) := beyondM (F (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FFM_RE

theorem fail_FFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F t))) := by
  intro h
  have stop : ¬ M (S (F (F (⟨3, by decide⟩ : B)))) (F (F (⟨3, by decide⟩ : B))) := beyondM (F (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FFM_RO

theorem fail_FFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (F t))) := by
  intro h
  have stop : ¬ M (S (F (F (⟨4, by decide⟩ : B)))) (F (F (⟨4, by decide⟩ : B))) := beyondM (F (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFM_EWC

theorem fail_FFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (F t))) := by
  intro h
  have stop : ¬ M (S (F (F (⟨9, by decide⟩ : B)))) (F (F (⟨9, by decide⟩ : B))) := beyondM (F (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFM_OWC

theorem fail_FFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (⟨2, by decide⟩ : B))) := by
    rw [value_FF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FFX_GMRE

theorem fail_FFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (⟨3, by decide⟩ : B))) := by
    rw [value_FF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FFX_GHXRO

theorem fail_FFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (⟨4, by decide⟩ : B))) := by
    rw [value_FF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFX_GHMEWC

theorem fail_FFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (⟨9, by decide⟩ : B))) := by
    have h := factAll (F (⟨9, by decide⟩ : B))
    have e := r18 h
    exact fun hx => hx 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero e)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFX_GHXOWC

theorem fail_FFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F t))) := by
  intro h
  have stop : ¬ R (F (F (⟨3, by decide⟩ : B))) := by
    rw [value_FF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FFR_GHXRO

theorem fail_FFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (F t))) := by
  intro h
  have stop : ¬ R (F (F (⟨4, by decide⟩ : B))) := by
    rw [value_FF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFR_GHMEWC

theorem fail_FFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F t))) := by
  intro h
  have stop : ¬ R (F (F (⟨9, by decide⟩ : B))) := by
    have h := factAll (F (⟨9, by decide⟩ : B))
    have e := r18 h
    have low : 2 < (F (⟨9, by decide⟩ : B)).val := by decide
    have large : (F (⟨9, by decide⟩ : B)).val ≤ (F (F (⟨9, by decide⟩ : B))).val := allLarge h
    exact fun r => incompatible r (evenBig e (Nat.lt_of_lt_of_le low large))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFR_GHXOWC

theorem fail_FFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F t))) := by
  intro h
  have stop : ¬ O (F (F (⟨2, by decide⟩ : B))) := by
    rw [value_FF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FFO_GMRE

theorem fail_FFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F t))) := by
  intro h
  have stop : ¬ O (F (F (⟨3, by decide⟩ : B))) := by
    rw [value_FF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FFO_GHXRO

theorem fail_FFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F t))) := by
  intro h
  have stop : ¬ O (F (F (⟨4, by decide⟩ : B))) := by
    rw [value_FF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFO_GHMEWC

theorem fail_FFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F t))) := by
  intro h
  have stop : ¬ O (F (F (⟨9, by decide⟩ : B))) := by
    have h := factAll (F (⟨9, by decide⟩ : B))
    have e := r18 h
    intro h₁
    change (F (F (⟨9, by decide⟩ : B))).val % 2 = 1 at h₁
    change (F (F (⟨9, by decide⟩ : B))).val % 2 = 0 at e
    omega
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFO_GHXOWC

theorem fail_FFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F t))) := by
  intro h
  have stop : ¬ W (F (F (⟨2, by decide⟩ : B))) := by
    rw [value_FF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FFW_GMRE

theorem fail_FFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F t))) := by
  intro h
  have stop : ¬ W (F (F (⟨3, by decide⟩ : B))) := by
    rw [value_FF_3]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FFW_GHXRO

theorem fail_FFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (F t))) := by
  intro h
  have stop : ¬ W (F (F (⟨4, by decide⟩ : B))) := by
    rw [value_FF_4]
    exact nonsquare (⟨620448401733239439360000, by decide⟩ : B) 787685471322 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FFW_GHMEWC

theorem fail_FFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (F t))) := by
  intro h
  have stop : ¬ W (F (F (⟨9, by decide⟩ : B))) := blockedF (F (⟨9, by decide⟩ : B)) bigPrime181457 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FFW_GHXOWC

theorem fail_FFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (F t))) := by
  intro h
  have stop : ¬ C (F (F (⟨2, by decide⟩ : B))) := by
    rw [value_FF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FFC_GMRE

theorem fail_FLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F t))) := by
  intro h
  have stop : ¬ G (S (L (F (⟨2, by decide⟩ : B)))) (L (F (⟨2, by decide⟩ : B))) := beyondG (L (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FLG_RE

theorem fail_FLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F t))) := by
  intro h
  have stop : ¬ G (S (L (F (⟨3, by decide⟩ : B)))) (L (F (⟨3, by decide⟩ : B))) := beyondG (L (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FLG_RO

theorem fail_FLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (F t))) := by
  intro h
  have stop : ¬ G (S (L (F (⟨4, by decide⟩ : B)))) (L (F (⟨4, by decide⟩ : B))) := beyondG (L (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLG_EWC

theorem fail_FLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F t))) := by
  intro h
  have stop : ¬ G (S (L (F (⟨9, by decide⟩ : B)))) (L (F (⟨9, by decide⟩ : B))) := beyondG (L (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLG_OWC

theorem fail_FLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (F t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (F (⟨2, by decide⟩ : B))) := by
    rw [value_FL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FLH_GMRE

theorem fail_FLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F t))) := by
  intro h
  have stop : ¬ H (S (L (F (⟨3, by decide⟩ : B)))) (L (F (⟨3, by decide⟩ : B))) := beyondH (L (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FLH_RO

theorem fail_FLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (F t))) := by
  intro h
  have stop : ¬ H (S (L (F (⟨4, by decide⟩ : B)))) (L (F (⟨4, by decide⟩ : B))) := beyondH (L (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLH_EWC

theorem fail_FLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F t))) := by
  intro h
  have stop : ¬ H (S (L (F (⟨9, by decide⟩ : B)))) (L (F (⟨9, by decide⟩ : B))) := beyondH (L (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLH_OWC

theorem fail_FLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F t))) := by
  intro h
  have stop : ¬ M (S (L (F (⟨2, by decide⟩ : B)))) (L (F (⟨2, by decide⟩ : B))) := beyondM (L (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FLM_RE

theorem fail_FLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F t))) := by
  intro h
  have stop : ¬ M (S (L (F (⟨3, by decide⟩ : B)))) (L (F (⟨3, by decide⟩ : B))) := beyondM (L (F (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_FLM_RO

theorem fail_FLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (F t))) := by
  intro h
  have stop : ¬ M (S (L (F (⟨4, by decide⟩ : B)))) (L (F (⟨4, by decide⟩ : B))) := beyondM (L (F (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLM_EWC

theorem fail_FLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (F t))) := by
  intro h
  have stop : ¬ M (S (L (F (⟨9, by decide⟩ : B)))) (L (F (⟨9, by decide⟩ : B))) := beyondM (L (F (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (F (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLM_OWC

theorem fail_FLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (⟨2, by decide⟩ : B))) := by
    rw [value_FL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FLX_GMRE

theorem fail_FLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (⟨3, by decide⟩ : B))) := by
    rw [value_FL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FLX_GHXRO

theorem fail_FLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (⟨4, by decide⟩ : B))) := by
    rw [value_FL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLX_GHMEWC

theorem fail_FLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (⟨9, by decide⟩ : B))) := by
    have h := lcmAll (F (⟨9, by decide⟩ : B))
    have e := r18 h
    exact fun hx => hx 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero e)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLX_GHXOWC

theorem fail_FLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F t))) := by
  intro h
  have stop : ¬ R (L (F (⟨3, by decide⟩ : B))) := by
    rw [value_FL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FLR_GHXRO

theorem fail_FLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (F t))) := by
  intro h
  have stop : ¬ R (L (F (⟨4, by decide⟩ : B))) := by
    rw [value_FL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLR_GHMEWC

theorem fail_FLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F t))) := by
  intro h
  have stop : ¬ R (L (F (⟨9, by decide⟩ : B))) := by
    have h := lcmAll (F (⟨9, by decide⟩ : B))
    have e := r18 h
    have low : 2 < (F (⟨9, by decide⟩ : B)).val := by decide
    have large : (F (⟨9, by decide⟩ : B)).val ≤ (L (F (⟨9, by decide⟩ : B))).val := allLarge h
    exact fun r => incompatible r (evenBig e (Nat.lt_of_lt_of_le low large))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLR_GHXOWC

theorem fail_FLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F t))) := by
  intro h
  have stop : ¬ O (L (F (⟨2, by decide⟩ : B))) := by
    rw [value_FL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FLO_GMRE

theorem fail_FLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F t))) := by
  intro h
  have stop : ¬ O (L (F (⟨3, by decide⟩ : B))) := by
    rw [value_FL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FLO_GHXRO

theorem fail_FLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F t))) := by
  intro h
  have stop : ¬ O (L (F (⟨4, by decide⟩ : B))) := by
    rw [value_FL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLO_GHMEWC

theorem fail_FLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F t))) := by
  intro h
  have stop : ¬ O (L (F (⟨9, by decide⟩ : B))) := by
    have h := lcmAll (F (⟨9, by decide⟩ : B))
    have e := r18 h
    intro h₁
    change (L (F (⟨9, by decide⟩ : B))).val % 2 = 1 at h₁
    change (L (F (⟨9, by decide⟩ : B))).val % 2 = 0 at e
    omega
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLO_GHXOWC

theorem fail_FLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F t))) := by
  intro h
  have stop : ¬ W (L (F (⟨2, by decide⟩ : B))) := by
    rw [value_FL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FLW_GMRE

theorem fail_FLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F t))) := by
  intro h
  have stop : ¬ W (L (F (⟨3, by decide⟩ : B))) := by
    rw [value_FL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FLW_GHXRO

theorem fail_FLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (F t))) := by
  intro h
  have stop : ¬ W (L (F (⟨4, by decide⟩ : B))) := by
    rw [value_FL_4]
    exact nonsquare (⟨5354228880, by decide⟩ : B) 73172 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FLW_GHMEWC

theorem fail_FLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (F t))) := by
  intro h
  have stop : ¬ W (L (F (⟨9, by decide⟩ : B))) := blockedL (F (⟨9, by decide⟩ : B)) bigPrime181457 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FLW_GHXOWC

theorem fail_FLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (F t))) := by
  intro h
  have stop : ¬ C (L (F (⟨2, by decide⟩ : B))) := by
    rw [value_FL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FLC_GMRE

theorem fail_FPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F t))) := by
  intro h
  have stop : ¬ G (S (P (F (⟨2, by decide⟩ : B)))) (P (F (⟨2, by decide⟩ : B))) := beyondG (P (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FPG_RE

theorem fail_FPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (⟨5, by decide⟩ : B))) := by
    rw [value_FP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_FPG_GHXRO

theorem fail_FPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (⟨25, by decide⟩ : B))) := by
    rw [value_FP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_FPG_GHXOWC

theorem fail_FPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (⟨36, by decide⟩ : B))) := by
    rw [value_FP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_FPG_GHMEWC

theorem fail_FPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (⟨2, by decide⟩ : B))) := by
    rw [value_FP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FPH_GMRE

theorem fail_FPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (⟨3, by decide⟩ : B))) := by
    rw [value_FP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FPH_GHXRO

theorem fail_FPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (⟨4, by decide⟩ : B))) := by
    rw [value_FP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FPH_GHMEWC

theorem fail_FPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (⟨9, by decide⟩ : B))) := by
    rw [value_FP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FPH_GHXOWC

theorem fail_FPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F t))) := by
  intro h
  have stop : ¬ M (S (P (F (⟨2, by decide⟩ : B)))) (P (F (⟨2, by decide⟩ : B))) := beyondM (P (F (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (F (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_FPM_RE

theorem fail_FPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (⟨5, by decide⟩ : B))) := by
    rw [value_FP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_FPM_GHXRO

theorem fail_FPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (⟨25, by decide⟩ : B))) := by
    rw [value_FP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_FPM_GHXOWC

theorem fail_FPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (⟨36, by decide⟩ : B))) := by
    rw [value_FP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_FPM_GHMEWC

theorem fail_FPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (⟨2, by decide⟩ : B))) := by
    rw [value_FP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FPX_GMRE

theorem fail_FPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (⟨3, by decide⟩ : B))) := by
    rw [value_FP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FPX_GHXRO

theorem fail_FPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (⟨4, by decide⟩ : B))) := by
    rw [value_FP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FPX_GHMEWC

theorem fail_FPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (⟨9, by decide⟩ : B))) := by
    rw [value_FP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FPX_GHXOWC

theorem fail_FPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F t))) := by
  intro h
  have stop : ¬ O (P (F (⟨2, by decide⟩ : B))) := by
    rw [value_FP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FPO_GMRE

theorem fail_FPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F t))) := by
  intro h
  have stop : ¬ O (P (F (⟨3, by decide⟩ : B))) := by
    rw [value_FP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FPO_GHXRO

theorem fail_FPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F t))) := by
  intro h
  have stop : ¬ O (P (F (⟨4, by decide⟩ : B))) := by
    rw [value_FP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FPO_GHMEWC

theorem fail_FPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F t))) := by
  intro h
  have stop : ¬ O (P (F (⟨9, by decide⟩ : B))) := by
    rw [value_FP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FPO_GHXOWC

theorem fail_FPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F t))) := by
  intro h
  have stop : ¬ W (P (F (⟨2, by decide⟩ : B))) := by
    rw [value_FP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FPW_GMRE

theorem fail_FPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F t))) := by
  intro h
  have stop : ¬ W (P (F (⟨3, by decide⟩ : B))) := by
    rw [value_FP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FPW_GHXRO

theorem fail_FPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F t))) := by
  intro h
  have stop : ¬ W (P (F (⟨4, by decide⟩ : B))) := by
    rw [value_FP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FPW_GHMEWC

theorem fail_FPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F t))) := by
  intro h
  have stop : ¬ W (P (F (⟨9, by decide⟩ : B))) := by
    rw [value_FP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FPW_GHXOWC

theorem fail_FPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F t))) := by
  intro h
  have stop : ¬ C (P (F (⟨2, by decide⟩ : B))) := by
    rw [value_FP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_FPC_GMRE

theorem fail_FPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F t))) := by
  intro h
  have stop : ¬ C (P (F (⟨3, by decide⟩ : B))) := by
    rw [value_FP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_FPC_GHXRO

theorem fail_FPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F t))) := by
  intro h
  have stop : ¬ C (P (F (⟨4, by decide⟩ : B))) := by
    rw [value_FP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_FPC_GHMEWC

theorem fail_FPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F t))) := by
  intro h
  have stop : ¬ C (P (F (⟨9, by decide⟩ : B))) := by
    rw [value_FP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_FPC_GHXOWC

theorem fail_LSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L t))) := by
  intro h
  have stop : ¬ G (S (S (L (⟨2, by decide⟩ : B)))) (S (L (⟨2, by decide⟩ : B))) := beyondG (S (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LSG_RE

theorem fail_LSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L t))) := by
  intro h
  have stop : ¬ G (S (S (L (⟨3, by decide⟩ : B)))) (S (L (⟨3, by decide⟩ : B))) := beyondG (S (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LSG_RO

theorem fail_LSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (L t))) := by
  intro h
  have stop : ¬ G (S (S (L (⟨4, by decide⟩ : B)))) (S (L (⟨4, by decide⟩ : B))) := beyondG (S (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSG_EWC

theorem fail_LSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (L t))) := by
  intro h
  have stop : ¬ G (S (S (L (⟨9, by decide⟩ : B)))) (S (L (⟨9, by decide⟩ : B))) := beyondG (S (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSG_OWC

theorem fail_LSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L t))) := by
  intro h
  have stop : ¬ H (S (S (L (⟨2, by decide⟩ : B)))) (S (L (⟨2, by decide⟩ : B))) := beyondH (S (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LSH_RE

theorem fail_LSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L t))) := by
  intro h
  have stop : ¬ H (S (S (L (⟨3, by decide⟩ : B)))) (S (L (⟨3, by decide⟩ : B))) := beyondH (S (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LSH_RO

theorem fail_LSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (L t))) := by
  intro h
  have stop : ¬ H (S (S (L (⟨4, by decide⟩ : B)))) (S (L (⟨4, by decide⟩ : B))) := beyondH (S (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSH_EWC

theorem fail_LSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (L t))) := by
  intro h
  have stop : ¬ H (S (S (L (⟨9, by decide⟩ : B)))) (S (L (⟨9, by decide⟩ : B))) := beyondH (S (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSH_OWC

theorem fail_LSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (⟨2, by decide⟩ : B))) := by
    rw [value_LS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LSM_GMRE

theorem fail_LSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (⟨3, by decide⟩ : B))) := by
    rw [value_LS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LSM_GHXRO

theorem fail_LSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (⟨4, by decide⟩ : B))) := by
    rw [value_LS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSM_GHMEWC

theorem fail_LSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (⟨9, by decide⟩ : B))) := by
    rw [value_LS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 2521) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSM_GHXOWC

theorem fail_LSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L t))) := by
  intro h
  have stop : ¬ X (S (S (L (⟨2, by decide⟩ : B)))) (S (L (⟨2, by decide⟩ : B))) := beyondX (S (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LSX_RE

theorem fail_LSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L t))) := by
  intro h
  have stop : ¬ X (S (S (L (⟨3, by decide⟩ : B)))) (S (L (⟨3, by decide⟩ : B))) := beyondX (S (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LSX_RO

theorem fail_LSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (L t))) := by
  intro h
  have stop : ¬ X (S (S (L (⟨4, by decide⟩ : B)))) (S (L (⟨4, by decide⟩ : B))) := beyondX (S (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSX_EWC

theorem fail_LSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (L t))) := by
  intro h
  have stop : ¬ X (S (S (L (⟨9, by decide⟩ : B)))) (S (L (⟨9, by decide⟩ : B))) := beyondX (S (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (S (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSX_OWC

theorem fail_LSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L t))) := by
  intro h
  have stop : ¬ R (S (L (⟨11, by decide⟩ : B))) := by
    rw [value_LS_11]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) src_G_2_11 src_H_2_11 src_X_2_11 src_R_0_11 src_O_0_11)
#print axioms fail_LSR_GHXRO

theorem fail_LSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (L t))) := by
  intro h
  have stop : ¬ R (S (L (⟨16, by decide⟩ : B))) := by
    rw [value_LS_16]
    exact fun h => incompatible h ⟨71, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) src_G_2_16 src_H_2_16 src_M_2_16 src_E_0_16 src_W_0_16 src_C_0_16)
#print axioms fail_LSR_GHMEWC

theorem fail_LSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (L t))) := by
  intro h
  have stop : ¬ R (S (L (⟨49, by decide⟩ : B))) := by
    rw [value_LS_49]
    exact fun h => incompatible h ⟨593, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) src_G_2_49 src_H_2_49 src_X_2_49 src_O_0_49 src_W_0_49 src_C_0_49)
#print axioms fail_LSR_GHXOWC

theorem fail_LSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L t))) := by
  intro h
  have stop : ¬ E (S (L (⟨2, by decide⟩ : B))) := by
    rw [value_LS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LSE_GMRE

theorem fail_LSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L t))) := by
  intro h
  have stop : ¬ E (S (L (⟨3, by decide⟩ : B))) := by
    rw [value_LS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LSE_GHXRO

theorem fail_LSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L t))) := by
  intro h
  have stop : ¬ E (S (L (⟨4, by decide⟩ : B))) := by
    rw [value_LS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSE_GHMEWC

theorem fail_LSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L t))) := by
  intro h
  have stop : ¬ E (S (L (⟨9, by decide⟩ : B))) := by
    rw [value_LS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSE_GHXOWC

theorem fail_LSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L t))) := by
  intro h
  have stop : ¬ W (S (L (⟨2, by decide⟩ : B))) := by
    rw [value_LS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LSW_GMRE

theorem fail_LSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L t))) := by
  intro h
  have stop : ¬ W (S (L (⟨3, by decide⟩ : B))) := by
    rw [value_LS_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LSW_GHXRO

theorem fail_LSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L t))) := by
  intro h
  have stop : ¬ W (S (L (⟨4, by decide⟩ : B))) := by
    rw [value_LS_4]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSW_GHMEWC

theorem fail_LSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (L t))) := by
  intro h
  have stop : ¬ W (S (L (⟨9, by decide⟩ : B))) := by
    rw [value_LS_9]
    exact nonsquare (⟨2521, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSW_GHXOWC

theorem fail_LSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L t))) := by
  intro h
  have stop : ¬ C (S (L (⟨2, by decide⟩ : B))) := by
    rw [value_LS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LSC_GMRE

theorem fail_LSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L t))) := by
  intro h
  have stop : ¬ C (S (L (⟨3, by decide⟩ : B))) := by
    rw [value_LS_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LSC_GHXRO

theorem fail_LSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (L t))) := by
  intro h
  have stop : ¬ C (S (L (⟨4, by decide⟩ : B))) := by
    rw [value_LS_4]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LSC_GHMEWC

theorem fail_LSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (L t))) := by
  intro h
  have stop : ¬ C (S (L (⟨9, by decide⟩ : B))) := by
    rw [value_LS_9]
    exact fun h => incompatible (show R (⟨2521, by decide⟩ : B) from primeCert 2521 49 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LSC_GHXOWC

theorem fail_LDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L t))) := by
  intro h
  have stop : ¬ G (S (D (L (⟨2, by decide⟩ : B)))) (D (L (⟨2, by decide⟩ : B))) := beyondG (D (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LDG_RE

theorem fail_LDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L t))) := by
  intro h
  have stop : ¬ G (S (D (L (⟨3, by decide⟩ : B)))) (D (L (⟨3, by decide⟩ : B))) := beyondG (D (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LDG_RO

theorem fail_LDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (L t))) := by
  intro h
  have stop : ¬ G (S (D (L (⟨4, by decide⟩ : B)))) (D (L (⟨4, by decide⟩ : B))) := beyondG (D (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDG_EWC

theorem fail_LDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L t))) := by
  intro h
  have stop : ¬ G (S (D (L (⟨9, by decide⟩ : B)))) (D (L (⟨9, by decide⟩ : B))) := beyondG (D (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDG_OWC

theorem fail_LDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L t))) := by
  intro h
  have stop : ¬ H (S (D (L (⟨2, by decide⟩ : B)))) (D (L (⟨2, by decide⟩ : B))) := beyondH (D (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LDH_RE

theorem fail_LDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L t))) := by
  intro h
  have stop : ¬ H (S (D (L (⟨3, by decide⟩ : B)))) (D (L (⟨3, by decide⟩ : B))) := beyondH (D (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LDH_RO

theorem fail_LDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (L t))) := by
  intro h
  have stop : ¬ H (S (D (L (⟨4, by decide⟩ : B)))) (D (L (⟨4, by decide⟩ : B))) := beyondH (D (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDH_EWC

theorem fail_LDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L t))) := by
  intro h
  have stop : ¬ H (S (D (L (⟨9, by decide⟩ : B)))) (D (L (⟨9, by decide⟩ : B))) := beyondH (D (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDH_OWC

theorem fail_LDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L t))) := by
  intro h
  have stop : ¬ M (S (D (L (⟨2, by decide⟩ : B)))) (D (L (⟨2, by decide⟩ : B))) := beyondM (D (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LDM_RE

theorem fail_LDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L t))) := by
  intro h
  have stop : ¬ M (S (D (L (⟨3, by decide⟩ : B)))) (D (L (⟨3, by decide⟩ : B))) := beyondM (D (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LDM_RO

theorem fail_LDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (L t))) := by
  intro h
  have stop : ¬ M (S (D (L (⟨4, by decide⟩ : B)))) (D (L (⟨4, by decide⟩ : B))) := beyondM (D (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDM_EWC

theorem fail_LDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (L t))) := by
  intro h
  have stop : ¬ M (S (D (L (⟨9, by decide⟩ : B)))) (D (L (⟨9, by decide⟩ : B))) := beyondM (D (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (D (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDM_OWC

theorem fail_LDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (⟨2, by decide⟩ : B))) := by
    rw [value_LD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LDX_GMRE

theorem fail_LDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (⟨3, by decide⟩ : B))) := by
    rw [value_LD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LDX_GHXRO

theorem fail_LDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (⟨4, by decide⟩ : B))) := by
    rw [value_LD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDX_GHMEWC

theorem fail_LDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (⟨9, by decide⟩ : B))) := by
    rw [value_LD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDX_GHXOWC

theorem fail_LDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L t))) := by
  intro h
  have stop : ¬ R (D (L (⟨2, by decide⟩ : B))) := by
    rw [value_LD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LDR_GMRE

theorem fail_LDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L t))) := by
  intro h
  have stop : ¬ R (D (L (⟨3, by decide⟩ : B))) := by
    rw [value_LD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LDR_GHXRO

theorem fail_LDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L t))) := by
  intro h
  have stop : ¬ R (D (L (⟨4, by decide⟩ : B))) := by
    rw [value_LD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDR_GHMEWC

theorem fail_LDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L t))) := by
  intro h
  have stop : ¬ R (D (L (⟨9, by decide⟩ : B))) := by
    rw [value_LD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDR_GHXOWC

theorem fail_LDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L t))) := by
  intro h
  have stop : ¬ O (D (L (⟨2, by decide⟩ : B))) := by
    rw [value_LD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LDO_GMRE

theorem fail_LDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L t))) := by
  intro h
  have stop : ¬ O (D (L (⟨3, by decide⟩ : B))) := by
    rw [value_LD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LDO_GHXRO

theorem fail_LDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L t))) := by
  intro h
  have stop : ¬ O (D (L (⟨4, by decide⟩ : B))) := by
    rw [value_LD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDO_GHMEWC

theorem fail_LDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L t))) := by
  intro h
  have stop : ¬ O (D (L (⟨9, by decide⟩ : B))) := by
    rw [value_LD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDO_GHXOWC

theorem fail_LDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L t))) := by
  intro h
  have stop : ¬ W (D (L (⟨3, by decide⟩ : B))) := by
    rw [value_LD_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LDW_GHXRO

theorem fail_LDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (L t))) := by
  intro h
  have stop : ¬ W (D (L (⟨4, by decide⟩ : B))) := by
    rw [value_LD_4]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LDW_GHMEWC

theorem fail_LDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (L t))) := by
  intro h
  have stop : ¬ W (D (L (⟨9, by decide⟩ : B))) := by
    rw [value_LD_9]
    exact nonsquare (⟨5040, by decide⟩ : B) 70 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LDW_GHXOWC

theorem fail_LQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L t))) := by
  intro h
  have stop : ¬ G (S (Q (L (⟨2, by decide⟩ : B)))) (Q (L (⟨2, by decide⟩ : B))) := beyondG (Q (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LQG_RE

theorem fail_LQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L t))) := by
  intro h
  have stop : ¬ G (S (Q (L (⟨3, by decide⟩ : B)))) (Q (L (⟨3, by decide⟩ : B))) := beyondG (Q (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LQG_RO

theorem fail_LQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (L t))) := by
  intro h
  have stop : ¬ G (S (Q (L (⟨4, by decide⟩ : B)))) (Q (L (⟨4, by decide⟩ : B))) := beyondG (Q (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LQG_EWC

theorem fail_LQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L t))) := by
  intro h
  have stop : ¬ G (S (Q (L (⟨9, by decide⟩ : B)))) (Q (L (⟨9, by decide⟩ : B))) := beyondG (Q (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LQG_OWC

theorem fail_LQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L t))) := by
  intro h
  have stop : ¬ H (S (Q (L (⟨2, by decide⟩ : B)))) (Q (L (⟨2, by decide⟩ : B))) := beyondH (Q (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LQH_RE

theorem fail_LQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L t))) := by
  intro h
  have stop : ¬ H (S (Q (L (⟨3, by decide⟩ : B)))) (Q (L (⟨3, by decide⟩ : B))) := beyondH (Q (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LQH_RO

theorem fail_LQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (L t))) := by
  intro h
  have stop : ¬ H (S (Q (L (⟨4, by decide⟩ : B)))) (Q (L (⟨4, by decide⟩ : B))) := beyondH (Q (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LQH_EWC

theorem fail_LQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L t))) := by
  intro h
  have stop : ¬ H (S (Q (L (⟨9, by decide⟩ : B)))) (Q (L (⟨9, by decide⟩ : B))) := beyondH (Q (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LQH_OWC

theorem fail_LQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L t))) := by
  intro h
  have stop : ¬ M (S (Q (L (⟨2, by decide⟩ : B)))) (Q (L (⟨2, by decide⟩ : B))) := beyondM (Q (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LQM_RE

theorem fail_LQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L t))) := by
  intro h
  have stop : ¬ M (S (Q (L (⟨3, by decide⟩ : B)))) (Q (L (⟨3, by decide⟩ : B))) := beyondM (Q (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LQM_RO

theorem fail_LQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (L t))) := by
  intro h
  have stop : ¬ M (S (Q (L (⟨4, by decide⟩ : B)))) (Q (L (⟨4, by decide⟩ : B))) := beyondM (Q (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LQM_EWC

theorem fail_LQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (L t))) := by
  intro h
  have stop : ¬ M (S (Q (L (⟨9, by decide⟩ : B)))) (Q (L (⟨9, by decide⟩ : B))) := beyondM (Q (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (Q (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LQM_OWC

theorem fail_LQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (⟨2, by decide⟩ : B))) := by
    rw [value_LQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LQX_GMRE

theorem fail_LQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (⟨3, by decide⟩ : B))) := by
    rw [value_LQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LQX_GHXRO

theorem fail_LQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (⟨4, by decide⟩ : B))) := by
    rw [value_LQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LQX_GHMEWC

theorem fail_LQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (⟨9, by decide⟩ : B))) := by
    rw [value_LQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LQX_GHXOWC

theorem fail_LQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L t))) := by
  intro h
  have stop : ¬ R (Q (L (⟨2, by decide⟩ : B))) := by
    rw [value_LQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LQR_GMRE

theorem fail_LQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L t))) := by
  intro h
  have stop : ¬ R (Q (L (⟨3, by decide⟩ : B))) := by
    rw [value_LQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LQR_GHXRO

theorem fail_LQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L t))) := by
  intro h
  have stop : ¬ R (Q (L (⟨4, by decide⟩ : B))) := by
    rw [value_LQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LQR_GHMEWC

theorem fail_LQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L t))) := by
  intro h
  have stop : ¬ R (Q (L (⟨9, by decide⟩ : B))) := by
    rw [value_LQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LQR_GHXOWC

theorem fail_LQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L t))) := by
  intro h
  have stop : ¬ O (Q (L (⟨2, by decide⟩ : B))) := by
    rw [value_LQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LQO_GMRE

theorem fail_LQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L t))) := by
  intro h
  have stop : ¬ O (Q (L (⟨3, by decide⟩ : B))) := by
    rw [value_LQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LQO_GHXRO

theorem fail_LQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L t))) := by
  intro h
  have stop : ¬ O (Q (L (⟨4, by decide⟩ : B))) := by
    rw [value_LQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LQO_GHMEWC

theorem fail_LQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L t))) := by
  intro h
  have stop : ¬ O (Q (L (⟨9, by decide⟩ : B))) := by
    rw [value_LQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LQO_GHXOWC

theorem fail_LFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L t))) := by
  intro h
  have stop : ¬ G (S (F (L (⟨2, by decide⟩ : B)))) (F (L (⟨2, by decide⟩ : B))) := beyondG (F (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LFG_RE

theorem fail_LFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L t))) := by
  intro h
  have stop : ¬ G (S (F (L (⟨3, by decide⟩ : B)))) (F (L (⟨3, by decide⟩ : B))) := beyondG (F (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LFG_RO

theorem fail_LFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (L t))) := by
  intro h
  have stop : ¬ G (S (F (L (⟨4, by decide⟩ : B)))) (F (L (⟨4, by decide⟩ : B))) := beyondG (F (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFG_EWC

theorem fail_LFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L t))) := by
  intro h
  have stop : ¬ G (S (F (L (⟨9, by decide⟩ : B)))) (F (L (⟨9, by decide⟩ : B))) := beyondG (F (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFG_OWC

theorem fail_LFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (L t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (L (⟨2, by decide⟩ : B))) := by
    rw [value_LF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LFH_GMRE

theorem fail_LFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L t))) := by
  intro h
  have stop : ¬ H (S (F (L (⟨3, by decide⟩ : B)))) (F (L (⟨3, by decide⟩ : B))) := beyondH (F (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LFH_RO

theorem fail_LFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (L t))) := by
  intro h
  have stop : ¬ H (S (F (L (⟨4, by decide⟩ : B)))) (F (L (⟨4, by decide⟩ : B))) := beyondH (F (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFH_EWC

theorem fail_LFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L t))) := by
  intro h
  have stop : ¬ H (S (F (L (⟨9, by decide⟩ : B)))) (F (L (⟨9, by decide⟩ : B))) := beyondH (F (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFH_OWC

theorem fail_LFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L t))) := by
  intro h
  have stop : ¬ M (S (F (L (⟨2, by decide⟩ : B)))) (F (L (⟨2, by decide⟩ : B))) := beyondM (F (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LFM_RE

theorem fail_LFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L t))) := by
  intro h
  have stop : ¬ M (S (F (L (⟨3, by decide⟩ : B)))) (F (L (⟨3, by decide⟩ : B))) := beyondM (F (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LFM_RO

theorem fail_LFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (L t))) := by
  intro h
  have stop : ¬ M (S (F (L (⟨4, by decide⟩ : B)))) (F (L (⟨4, by decide⟩ : B))) := beyondM (F (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFM_EWC

theorem fail_LFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (L t))) := by
  intro h
  have stop : ¬ M (S (F (L (⟨9, by decide⟩ : B)))) (F (L (⟨9, by decide⟩ : B))) := beyondM (F (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (F (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFM_OWC

theorem fail_LFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (⟨2, by decide⟩ : B))) := by
    rw [value_LF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LFX_GMRE

theorem fail_LFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (⟨3, by decide⟩ : B))) := by
    rw [value_LF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LFX_GHXRO

theorem fail_LFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (⟨4, by decide⟩ : B))) := by
    rw [value_LF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFX_GHMEWC

theorem fail_LFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (⟨9, by decide⟩ : B))) := by
    have h := factAll (L (⟨9, by decide⟩ : B))
    have e := r18 h
    exact fun hx => hx 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero e)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFX_GHXOWC

theorem fail_LFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L t))) := by
  intro h
  have stop : ¬ R (F (L (⟨3, by decide⟩ : B))) := by
    rw [value_LF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LFR_GHXRO

theorem fail_LFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (L t))) := by
  intro h
  have stop : ¬ R (F (L (⟨4, by decide⟩ : B))) := by
    rw [value_LF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFR_GHMEWC

theorem fail_LFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L t))) := by
  intro h
  have stop : ¬ R (F (L (⟨9, by decide⟩ : B))) := by
    have h := factAll (L (⟨9, by decide⟩ : B))
    have e := r18 h
    have low : 2 < (L (⟨9, by decide⟩ : B)).val := by decide
    have large : (L (⟨9, by decide⟩ : B)).val ≤ (F (L (⟨9, by decide⟩ : B))).val := allLarge h
    exact fun r => incompatible r (evenBig e (Nat.lt_of_lt_of_le low large))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFR_GHXOWC

theorem fail_LFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L t))) := by
  intro h
  have stop : ¬ O (F (L (⟨2, by decide⟩ : B))) := by
    rw [value_LF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LFO_GMRE

theorem fail_LFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L t))) := by
  intro h
  have stop : ¬ O (F (L (⟨3, by decide⟩ : B))) := by
    rw [value_LF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LFO_GHXRO

theorem fail_LFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L t))) := by
  intro h
  have stop : ¬ O (F (L (⟨4, by decide⟩ : B))) := by
    rw [value_LF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFO_GHMEWC

theorem fail_LFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L t))) := by
  intro h
  have stop : ¬ O (F (L (⟨9, by decide⟩ : B))) := by
    have h := factAll (L (⟨9, by decide⟩ : B))
    have e := r18 h
    intro h₁
    change (F (L (⟨9, by decide⟩ : B))).val % 2 = 1 at h₁
    change (F (L (⟨9, by decide⟩ : B))).val % 2 = 0 at e
    omega
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFO_GHXOWC

theorem fail_LFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L t))) := by
  intro h
  have stop : ¬ W (F (L (⟨2, by decide⟩ : B))) := by
    rw [value_LF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LFW_GMRE

theorem fail_LFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L t))) := by
  intro h
  have stop : ¬ W (F (L (⟨3, by decide⟩ : B))) := by
    rw [value_LF_3]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LFW_GHXRO

theorem fail_LFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (L t))) := by
  intro h
  have stop : ¬ W (F (L (⟨4, by decide⟩ : B))) := by
    rw [value_LF_4]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LFW_GHMEWC

theorem fail_LFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (L t))) := by
  intro h
  have stop : ¬ W (F (L (⟨9, by decide⟩ : B))) := blockedF (L (⟨9, by decide⟩ : B)) bigPrime1277 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LFW_GHXOWC

theorem fail_LFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (L t))) := by
  intro h
  have stop : ¬ C (F (L (⟨2, by decide⟩ : B))) := by
    rw [value_LF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LFC_GMRE

theorem fail_LLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L t))) := by
  intro h
  have stop : ¬ G (S (L (L (⟨2, by decide⟩ : B)))) (L (L (⟨2, by decide⟩ : B))) := beyondG (L (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LLG_RE

theorem fail_LLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L t))) := by
  intro h
  have stop : ¬ G (S (L (L (⟨3, by decide⟩ : B)))) (L (L (⟨3, by decide⟩ : B))) := beyondG (L (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LLG_RO

theorem fail_LLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (L t))) := by
  intro h
  have stop : ¬ G (S (L (L (⟨4, by decide⟩ : B)))) (L (L (⟨4, by decide⟩ : B))) := beyondG (L (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLG_EWC

theorem fail_LLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L t))) := by
  intro h
  have stop : ¬ G (S (L (L (⟨9, by decide⟩ : B)))) (L (L (⟨9, by decide⟩ : B))) := beyondG (L (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLG_OWC

theorem fail_LLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (L t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (L (⟨2, by decide⟩ : B))) := by
    rw [value_LL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LLH_GMRE

theorem fail_LLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L t))) := by
  intro h
  have stop : ¬ H (S (L (L (⟨3, by decide⟩ : B)))) (L (L (⟨3, by decide⟩ : B))) := beyondH (L (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LLH_RO

theorem fail_LLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (L t))) := by
  intro h
  have stop : ¬ H (S (L (L (⟨4, by decide⟩ : B)))) (L (L (⟨4, by decide⟩ : B))) := beyondH (L (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLH_EWC

theorem fail_LLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L t))) := by
  intro h
  have stop : ¬ H (S (L (L (⟨9, by decide⟩ : B)))) (L (L (⟨9, by decide⟩ : B))) := beyondH (L (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLH_OWC

theorem fail_LLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L t))) := by
  intro h
  have stop : ¬ M (S (L (L (⟨2, by decide⟩ : B)))) (L (L (⟨2, by decide⟩ : B))) := beyondM (L (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LLM_RE

theorem fail_LLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L t))) := by
  intro h
  have stop : ¬ M (S (L (L (⟨3, by decide⟩ : B)))) (L (L (⟨3, by decide⟩ : B))) := beyondM (L (L (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_LLM_RO

theorem fail_LLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (L t))) := by
  intro h
  have stop : ¬ M (S (L (L (⟨4, by decide⟩ : B)))) (L (L (⟨4, by decide⟩ : B))) := beyondM (L (L (⟨4, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨4, by decide⟩ : B)))) (⟨4, by decide⟩ : B) src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLM_EWC

theorem fail_LLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (L t))) := by
  intro h
  have stop : ¬ M (S (L (L (⟨9, by decide⟩ : B)))) (L (L (⟨9, by decide⟩ : B))) := beyondM (L (L (⟨9, by decide⟩ : B)))
  exact stop (h (S (L (L (⟨9, by decide⟩ : B)))) (⟨9, by decide⟩ : B) src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLM_OWC

theorem fail_LLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (⟨2, by decide⟩ : B))) := by
    rw [value_LL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LLX_GMRE

theorem fail_LLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (⟨3, by decide⟩ : B))) := by
    rw [value_LL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LLX_GHXRO

theorem fail_LLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (⟨4, by decide⟩ : B))) := by
    rw [value_LL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLX_GHMEWC

theorem fail_LLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (⟨9, by decide⟩ : B))) := by
    have h := lcmAll (L (⟨9, by decide⟩ : B))
    have e := r18 h
    exact fun hx => hx 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero e)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLX_GHXOWC

theorem fail_LLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L t))) := by
  intro h
  have stop : ¬ R (L (L (⟨3, by decide⟩ : B))) := by
    rw [value_LL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LLR_GHXRO

theorem fail_LLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (L t))) := by
  intro h
  have stop : ¬ R (L (L (⟨4, by decide⟩ : B))) := by
    rw [value_LL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLR_GHMEWC

theorem fail_LLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L t))) := by
  intro h
  have stop : ¬ R (L (L (⟨9, by decide⟩ : B))) := by
    have h := lcmAll (L (⟨9, by decide⟩ : B))
    have e := r18 h
    have low : 2 < (L (⟨9, by decide⟩ : B)).val := by decide
    have large : (L (⟨9, by decide⟩ : B)).val ≤ (L (L (⟨9, by decide⟩ : B))).val := allLarge h
    exact fun r => incompatible r (evenBig e (Nat.lt_of_lt_of_le low large))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLR_GHXOWC

theorem fail_LLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L t))) := by
  intro h
  have stop : ¬ O (L (L (⟨2, by decide⟩ : B))) := by
    rw [value_LL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LLO_GMRE

theorem fail_LLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L t))) := by
  intro h
  have stop : ¬ O (L (L (⟨3, by decide⟩ : B))) := by
    rw [value_LL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LLO_GHXRO

theorem fail_LLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L t))) := by
  intro h
  have stop : ¬ O (L (L (⟨4, by decide⟩ : B))) := by
    rw [value_LL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLO_GHMEWC

theorem fail_LLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L t))) := by
  intro h
  have stop : ¬ O (L (L (⟨9, by decide⟩ : B))) := by
    have h := lcmAll (L (⟨9, by decide⟩ : B))
    have e := r18 h
    intro h₁
    change (L (L (⟨9, by decide⟩ : B))).val % 2 = 1 at h₁
    change (L (L (⟨9, by decide⟩ : B))).val % 2 = 0 at e
    omega
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLO_GHXOWC

theorem fail_LLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L t))) := by
  intro h
  have stop : ¬ W (L (L (⟨2, by decide⟩ : B))) := by
    rw [value_LL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LLW_GMRE

theorem fail_LLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L t))) := by
  intro h
  have stop : ¬ W (L (L (⟨3, by decide⟩ : B))) := by
    rw [value_LL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LLW_GHXRO

theorem fail_LLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (L t))) := by
  intro h
  have stop : ¬ W (L (L (⟨4, by decide⟩ : B))) := by
    rw [value_LL_4]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LLW_GHMEWC

theorem fail_LLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (L t))) := by
  intro h
  have stop : ¬ W (L (L (⟨9, by decide⟩ : B))) := blockedL (L (⟨9, by decide⟩ : B)) bigPrime1277 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LLW_GHXOWC

theorem fail_LLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (L t))) := by
  intro h
  have stop : ¬ C (L (L (⟨2, by decide⟩ : B))) := by
    rw [value_LL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LLC_GMRE

theorem fail_LPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L t))) := by
  intro h
  have stop : ¬ G (S (P (L (⟨2, by decide⟩ : B)))) (P (L (⟨2, by decide⟩ : B))) := beyondG (P (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LPG_RE

theorem fail_LPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (⟨5, by decide⟩ : B))) := by
    rw [value_LP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_LPG_GHXRO

theorem fail_LPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (⟨25, by decide⟩ : B))) := by
    rw [value_LP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_LPG_GHXOWC

theorem fail_LPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (⟨36, by decide⟩ : B))) := by
    rw [value_LP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_LPG_GHMEWC

theorem fail_LPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (⟨2, by decide⟩ : B))) := by
    rw [value_LP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LPH_GMRE

theorem fail_LPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (⟨3, by decide⟩ : B))) := by
    rw [value_LP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LPH_GHXRO

theorem fail_LPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (⟨4, by decide⟩ : B))) := by
    rw [value_LP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LPH_GHMEWC

theorem fail_LPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (⟨9, by decide⟩ : B))) := by
    rw [value_LP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LPH_GHXOWC

theorem fail_LPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L t))) := by
  intro h
  have stop : ¬ M (S (P (L (⟨2, by decide⟩ : B)))) (P (L (⟨2, by decide⟩ : B))) := beyondM (P (L (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (L (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_LPM_RE

theorem fail_LPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (⟨5, by decide⟩ : B))) := by
    rw [value_LP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_LPM_GHXRO

theorem fail_LPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (⟨25, by decide⟩ : B))) := by
    rw [value_LP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_LPM_GHXOWC

theorem fail_LPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (⟨36, by decide⟩ : B))) := by
    rw [value_LP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_LPM_GHMEWC

theorem fail_LPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (⟨2, by decide⟩ : B))) := by
    rw [value_LP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LPX_GMRE

theorem fail_LPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (⟨3, by decide⟩ : B))) := by
    rw [value_LP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LPX_GHXRO

theorem fail_LPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (⟨4, by decide⟩ : B))) := by
    rw [value_LP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LPX_GHMEWC

theorem fail_LPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (⟨9, by decide⟩ : B))) := by
    rw [value_LP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LPX_GHXOWC

theorem fail_LPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L t))) := by
  intro h
  have stop : ¬ O (P (L (⟨2, by decide⟩ : B))) := by
    rw [value_LP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LPO_GMRE

theorem fail_LPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L t))) := by
  intro h
  have stop : ¬ O (P (L (⟨3, by decide⟩ : B))) := by
    rw [value_LP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LPO_GHXRO

theorem fail_LPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L t))) := by
  intro h
  have stop : ¬ O (P (L (⟨4, by decide⟩ : B))) := by
    rw [value_LP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LPO_GHMEWC

theorem fail_LPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L t))) := by
  intro h
  have stop : ¬ O (P (L (⟨9, by decide⟩ : B))) := by
    rw [value_LP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LPO_GHXOWC

theorem fail_LPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L t))) := by
  intro h
  have stop : ¬ W (P (L (⟨2, by decide⟩ : B))) := by
    rw [value_LP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LPW_GMRE

theorem fail_LPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L t))) := by
  intro h
  have stop : ¬ W (P (L (⟨3, by decide⟩ : B))) := by
    rw [value_LP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LPW_GHXRO

theorem fail_LPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L t))) := by
  intro h
  have stop : ¬ W (P (L (⟨4, by decide⟩ : B))) := by
    rw [value_LP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LPW_GHMEWC

theorem fail_LPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L t))) := by
  intro h
  have stop : ¬ W (P (L (⟨9, by decide⟩ : B))) := by
    rw [value_LP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LPW_GHXOWC

theorem fail_LPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L t))) := by
  intro h
  have stop : ¬ C (P (L (⟨2, by decide⟩ : B))) := by
    rw [value_LP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_LPC_GMRE

theorem fail_LPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L t))) := by
  intro h
  have stop : ¬ C (P (L (⟨3, by decide⟩ : B))) := by
    rw [value_LP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_LPC_GHXRO

theorem fail_LPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L t))) := by
  intro h
  have stop : ¬ C (P (L (⟨4, by decide⟩ : B))) := by
    rw [value_LP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_LPC_GHMEWC

theorem fail_LPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L t))) := by
  intro h
  have stop : ¬ C (P (L (⟨9, by decide⟩ : B))) := by
    rw [value_LP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_LPC_GHXOWC

theorem fail_PSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P t))) := by
  intro h
  have stop : ¬ G (S (S (P (⟨2, by decide⟩ : B)))) (S (P (⟨2, by decide⟩ : B))) := beyondG (S (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PSG_RE

theorem fail_PSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (P t))) := by
  intro h
  have stop : ¬ G (S (S (P (⟨3, by decide⟩ : B)))) (S (P (⟨3, by decide⟩ : B))) := beyondG (S (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PSG_RO

theorem fail_PSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (P t))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (S (P (⟨9, by decide⟩ : B))) := by
    rw [value_PS_9]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_5_9 src_H_5_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PSG_GHOWC

theorem fail_PSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (P t))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (⟨36, by decide⟩ : B))) := by
    rw [value_PS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_4_36 src_H_4_36 src_M_4_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PSG_GHMEWC

theorem fail_PSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P t))) := by
  intro h
  have stop : ¬ H (S (S (P (⟨2, by decide⟩ : B)))) (S (P (⟨2, by decide⟩ : B))) := beyondH (S (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PSH_RE

theorem fail_PSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (P t))) := by
  intro h
  have stop : ¬ H (S (S (P (⟨3, by decide⟩ : B)))) (S (P (⟨3, by decide⟩ : B))) := beyondH (S (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (S (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PSH_RO

theorem fail_PSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (P t))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (S (P (⟨9, by decide⟩ : B))) := by
    rw [value_PS_9]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_4_9 src_H_4_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PSH_GHOWC

theorem fail_PSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (P t))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (⟨36, by decide⟩ : B))) := by
    rw [value_PS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PSH_GHMEWC

theorem fail_PSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (P t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (⟨2, by decide⟩ : B))) := by
    rw [value_PS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PSM_GMRE

theorem fail_PSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (⟨4, by decide⟩ : B))) := by
    rw [value_PS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PSM_GHMEWC

theorem fail_PSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P t))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (S (P (⟨5, by decide⟩ : B))) := by
    rw [value_PS_5]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_4_5 src_H_4_5 src_X_4_5 src_R_0_5 src_O_0_5)
#print axioms fail_PSM_GHXRO

theorem fail_PSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P t))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (S (P (⟨25, by decide⟩ : B))) := by
    rw [value_PS_25]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_4_25 src_H_4_25 src_X_4_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_PSM_GHXOWC

theorem fail_PSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (P t))) := by
  intro h
  have stop : ¬ X (S (S (P (⟨2, by decide⟩ : B)))) (S (P (⟨2, by decide⟩ : B))) := beyondX (S (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (S (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PSX_RE

theorem fail_PSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (⟨3, by decide⟩ : B))) := by
    rw [value_PS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PSX_GHXRO

theorem fail_PSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (⟨9, by decide⟩ : B))) := by
    rw [value_PS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PSX_GHXOWC

theorem fail_PSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (⟨36, by decide⟩ : B))) := by
    rw [value_PS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PSX_GHMEWC

theorem fail_PSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (P t))) := by
  intro h
  have stop : ¬ R (S (P (⟨3, by decide⟩ : B))) := by
    rw [value_PS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PSR_GHXRO

theorem fail_PSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (P t))) := by
  intro h
  have stop : ¬ R (S (P (⟨9, by decide⟩ : B))) := by
    rw [value_PS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PSR_GHXOWC

theorem fail_PSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (P t))) := by
  intro h
  have stop : ¬ E (S (P (⟨2, by decide⟩ : B))) := by
    rw [value_PS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PSE_GMRE

theorem fail_PSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (P t))) := by
  intro h
  have stop : ¬ E (S (P (⟨4, by decide⟩ : B))) := by
    rw [value_PS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PSE_GHMEWC

theorem fail_PSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (P t))) := by
  intro h
  have stop : ¬ O (S (P (⟨3, by decide⟩ : B))) := by
    rw [value_PS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PSO_GHXRO

theorem fail_PSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (P t))) := by
  intro h
  have stop : ¬ O (S (P (⟨9, by decide⟩ : B))) := by
    rw [value_PS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PSO_GHXOWC

theorem fail_PSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (P t))) := by
  intro h
  have stop : ¬ W (S (P (⟨2, by decide⟩ : B))) := by
    rw [value_PS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PSW_GMRE

theorem fail_PSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P t))) := by
  intro h
  have stop : ¬ W (S (P (⟨4, by decide⟩ : B))) := by
    rw [value_PS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PSW_GHMEWC

theorem fail_PSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P t))) := by
  intro h
  have stop : ¬ W (S (P (⟨5, by decide⟩ : B))) := by
    rw [value_PS_5]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_2_5 src_H_2_5 src_X_2_5 src_R_0_5 src_O_0_5)
#print axioms fail_PSW_GHXRO

theorem fail_PSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P t))) := by
  intro h
  have stop : ¬ W (S (P (⟨25, by decide⟩ : B))) := by
    rw [value_PS_25]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_2_25 src_H_2_25 src_X_2_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_PSW_GHXOWC

theorem fail_PSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (P t))) := by
  intro h
  have stop : ¬ C (S (P (⟨2, by decide⟩ : B))) := by
    rw [value_PS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PSC_GMRE

theorem fail_PSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (P t))) := by
  intro h
  have stop : ¬ C (S (P (⟨4, by decide⟩ : B))) := by
    rw [value_PS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PSC_GHMEWC

theorem fail_PDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P t))) := by
  intro h
  have stop : ¬ G (S (D (P (⟨2, by decide⟩ : B)))) (D (P (⟨2, by decide⟩ : B))) := beyondG (D (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PDG_RE

theorem fail_PDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (P t))) := by
  intro h
  have stop : ¬ G (S (D (P (⟨3, by decide⟩ : B)))) (D (P (⟨3, by decide⟩ : B))) := beyondG (D (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PDG_RO

theorem fail_PDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (P t))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (D (P (⟨9, by decide⟩ : B))) := by
    rw [value_PD_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_7_9 src_H_7_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PDG_GHOWC

theorem fail_PDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (P t))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (⟨3600, by decide⟩ : B))) := by
    rw [value_PD_3600]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨3600, by decide⟩ : B) src_G_5_3600 src_H_5_3600 src_M_5_3600 src_E_0_3600 src_W_0_3600 src_C_0_3600)
#print axioms fail_PDG_GHMEWC

theorem fail_PDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P t))) := by
  intro h
  have stop : ¬ H (S (D (P (⟨2, by decide⟩ : B)))) (D (P (⟨2, by decide⟩ : B))) := beyondH (D (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PDH_RE

theorem fail_PDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (P t))) := by
  intro h
  have stop : ¬ H (S (D (P (⟨3, by decide⟩ : B)))) (D (P (⟨3, by decide⟩ : B))) := beyondH (D (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (D (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PDH_RO

theorem fail_PDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (P t))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (D (P (⟨9, by decide⟩ : B))) := by
    rw [value_PD_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_6_9 src_H_6_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PDH_GHOWC

theorem fail_PDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (P t))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (⟨36, by decide⟩ : B))) := by
    rw [value_PD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_4_36 src_H_4_36 src_M_4_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PDH_GHMEWC

theorem fail_PDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P t))) := by
  intro h
  have stop : ¬ M (S (D (P (⟨2, by decide⟩ : B)))) (D (P (⟨2, by decide⟩ : B))) := beyondM (D (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (D (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PDM_RE

theorem fail_PDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (⟨5, by decide⟩ : B))) := by
    rw [value_PD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) src_G_3_5 src_H_3_5 src_X_3_5 src_R_0_5 src_O_0_5)
#print axioms fail_PDM_GHXRO

theorem fail_PDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (⟨25, by decide⟩ : B))) := by
    rw [value_PD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) src_G_3_25 src_H_3_25 src_X_3_25 src_O_0_25 src_W_0_25 src_C_0_25)
#print axioms fail_PDM_GHXOWC

theorem fail_PDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (⟨36, by decide⟩ : B))) := by
    rw [value_PD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PDM_GHMEWC

theorem fail_PDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (⟨2, by decide⟩ : B))) := by
    rw [value_PD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PDX_GMRE

theorem fail_PDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (⟨3, by decide⟩ : B))) := by
    rw [value_PD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PDX_GHXRO

theorem fail_PDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (⟨4, by decide⟩ : B))) := by
    rw [value_PD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PDX_GHMEWC

theorem fail_PDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (⟨9, by decide⟩ : B))) := by
    rw [value_PD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PDX_GHXOWC

theorem fail_PDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P t))) := by
  intro h
  have stop : ¬ R (D (P (⟨2, by decide⟩ : B))) := by
    rw [value_PD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PDR_GMRE

theorem fail_PDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P t))) := by
  intro h
  have stop : ¬ R (D (P (⟨3, by decide⟩ : B))) := by
    rw [value_PD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PDR_GHXRO

theorem fail_PDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P t))) := by
  intro h
  have stop : ¬ R (D (P (⟨4, by decide⟩ : B))) := by
    rw [value_PD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PDR_GHMEWC

theorem fail_PDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P t))) := by
  intro h
  have stop : ¬ R (D (P (⟨9, by decide⟩ : B))) := by
    rw [value_PD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PDR_GHXOWC

theorem fail_PDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P t))) := by
  intro h
  have stop : ¬ O (D (P (⟨2, by decide⟩ : B))) := by
    rw [value_PD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PDO_GMRE

theorem fail_PDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P t))) := by
  intro h
  have stop : ¬ O (D (P (⟨3, by decide⟩ : B))) := by
    rw [value_PD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PDO_GHXRO

theorem fail_PDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P t))) := by
  intro h
  have stop : ¬ O (D (P (⟨4, by decide⟩ : B))) := by
    rw [value_PD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PDO_GHMEWC

theorem fail_PDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P t))) := by
  intro h
  have stop : ¬ O (D (P (⟨9, by decide⟩ : B))) := by
    rw [value_PD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PDO_GHXOWC

theorem fail_PDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (P t))) := by
  intro h
  have stop : ¬ W (D (P (⟨3, by decide⟩ : B))) := by
    rw [value_PD_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PDW_GHXRO

theorem fail_PDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (P t))) := by
  intro h
  have stop : ¬ W (D (P (⟨9, by decide⟩ : B))) := by
    rw [value_PD_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PDW_GHXOWC

theorem fail_PQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P t))) := by
  intro h
  have stop : ¬ G (S (Q (P (⟨2, by decide⟩ : B)))) (Q (P (⟨2, by decide⟩ : B))) := beyondG (Q (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PQG_RE

theorem fail_PQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (P t))) := by
  intro h
  have stop : ¬ G (S (Q (P (⟨3, by decide⟩ : B)))) (Q (P (⟨3, by decide⟩ : B))) := beyondG (Q (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PQG_RO

theorem fail_PQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (P t))) := by
  intro h
  have stop : ¬ G (⟨10, by decide⟩ : B) (Q (P (⟨81, by decide⟩ : B))) := by
    rw [value_PQ_81]
    exact by unfold G; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) src_G_10_81 src_H_10_81 src_O_0_81 src_W_0_81 src_C_0_81)
#print axioms fail_PQG_GHOWC

theorem fail_PQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (P t))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (⟨3600, by decide⟩ : B))) := by
    rw [value_PQ_3600]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨3600, by decide⟩ : B) src_G_5_3600 src_H_5_3600 src_M_5_3600 src_E_0_3600 src_W_0_3600 src_C_0_3600)
#print axioms fail_PQG_GHMEWC

theorem fail_PQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P t))) := by
  intro h
  have stop : ¬ H (S (Q (P (⟨2, by decide⟩ : B)))) (Q (P (⟨2, by decide⟩ : B))) := beyondH (Q (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PQH_RE

theorem fail_PQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (P t))) := by
  intro h
  have stop : ¬ H (S (Q (P (⟨3, by decide⟩ : B)))) (Q (P (⟨3, by decide⟩ : B))) := beyondH (Q (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (Q (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PQH_RO

theorem fail_PQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (P t))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (⟨36, by decide⟩ : B))) := by
    rw [value_PQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_4_36 src_H_4_36 src_M_4_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PQH_GHMEWC

theorem fail_PQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (P t))) := by
  intro h
  have stop : ¬ H (⟨9, by decide⟩ : B) (Q (P (⟨81, by decide⟩ : B))) := by
    rw [value_PQ_81]
    exact by unfold H; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) src_G_9_81 src_H_9_81 src_O_0_81 src_W_0_81 src_C_0_81)
#print axioms fail_PQH_GHOWC

theorem fail_PQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (P t))) := by
  intro h
  have stop : ¬ M (S (Q (P (⟨2, by decide⟩ : B)))) (Q (P (⟨2, by decide⟩ : B))) := beyondM (Q (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (Q (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PQM_RE

theorem fail_PQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (⟨3, by decide⟩ : B))) := by
    rw [value_PQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PQM_GHXRO

theorem fail_PQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (⟨9, by decide⟩ : B))) := by
    rw [value_PQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PQM_GHXOWC

theorem fail_PQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (⟨36, by decide⟩ : B))) := by
    rw [value_PQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PQM_GHMEWC

theorem fail_PQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (⟨2, by decide⟩ : B))) := by
    rw [value_PQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PQX_GMRE

theorem fail_PQX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q (P t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (P (⟨3, by decide⟩ : B))) := by
    rw [value_PQ_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_3_3 src_R_0_3 src_O_0_3)
#print axioms fail_PQX_GRO

theorem fail_PQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (⟨4, by decide⟩ : B))) := by
    rw [value_PQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PQX_GHMEWC

theorem fail_PQX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q (P t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (P (⟨9, by decide⟩ : B))) := by
    rw [value_PQ_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_3_9 src_H_3_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PQX_GHOWC

theorem fail_PQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P t))) := by
  intro h
  have stop : ¬ R (Q (P (⟨2, by decide⟩ : B))) := by
    rw [value_PQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PQR_GMRE

theorem fail_PQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P t))) := by
  intro h
  have stop : ¬ R (Q (P (⟨3, by decide⟩ : B))) := by
    rw [value_PQ_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PQR_GHXRO

theorem fail_PQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P t))) := by
  intro h
  have stop : ¬ R (Q (P (⟨4, by decide⟩ : B))) := by
    rw [value_PQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PQR_GHMEWC

theorem fail_PQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P t))) := by
  intro h
  have stop : ¬ R (Q (P (⟨9, by decide⟩ : B))) := by
    rw [value_PQ_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PQR_GHXOWC

theorem fail_PQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (P t))) := by
  intro h
  have stop : ¬ E (Q (P (⟨3, by decide⟩ : B))) := by
    rw [value_PQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PQE_GHXRO

theorem fail_PQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (P t))) := by
  intro h
  have stop : ¬ E (Q (P (⟨9, by decide⟩ : B))) := by
    rw [value_PQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PQE_GHXOWC

theorem fail_PQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (P t))) := by
  intro h
  have stop : ¬ O (Q (P (⟨2, by decide⟩ : B))) := by
    rw [value_PQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PQO_GMRE

theorem fail_PQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (P t))) := by
  intro h
  have stop : ¬ O (Q (P (⟨4, by decide⟩ : B))) := by
    rw [value_PQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PQO_GHMEWC

theorem fail_PFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P t))) := by
  intro h
  have stop : ¬ G (S (F (P (⟨2, by decide⟩ : B)))) (F (P (⟨2, by decide⟩ : B))) := beyondG (F (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PFG_RE

theorem fail_PFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (P t))) := by
  intro h
  have stop : ¬ G (S (F (P (⟨3, by decide⟩ : B)))) (F (P (⟨3, by decide⟩ : B))) := beyondG (F (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PFG_RO

theorem fail_PFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (P t))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_7_9 src_H_7_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFG_GHOWC

theorem fail_PFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (P t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (⟨36, by decide⟩ : B))) := by
    rw [value_PF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PFG_GHMEWC

theorem fail_PFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (P t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (⟨2, by decide⟩ : B))) := by
    rw [value_PF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PFH_GMRE

theorem fail_PFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (P t))) := by
  intro h
  have stop : ¬ H (S (F (P (⟨3, by decide⟩ : B)))) (F (P (⟨3, by decide⟩ : B))) := beyondH (F (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PFH_RO

theorem fail_PFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (P t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (⟨4, by decide⟩ : B))) := by
    rw [value_PF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PFH_GHMEWC

theorem fail_PFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (P t))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_6_9 src_H_6_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFH_GHOWC

theorem fail_PFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P t))) := by
  intro h
  have stop : ¬ M (S (F (P (⟨2, by decide⟩ : B)))) (F (P (⟨2, by decide⟩ : B))) := beyondM (F (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (F (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PFM_RE

theorem fail_PFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (P t))) := by
  intro h
  have stop : ¬ M (S (F (P (⟨3, by decide⟩ : B)))) (F (P (⟨3, by decide⟩ : B))) := beyondM (F (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (F (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PFM_RO

theorem fail_PFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (P t))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_4_9 src_H_4_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFM_GHOWC

theorem fail_PFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (⟨36, by decide⟩ : B))) := by
    rw [value_PF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PFM_GHMEWC

theorem fail_PFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (⟨2, by decide⟩ : B))) := by
    rw [value_PF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PFX_GMRE

theorem fail_PFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (⟨3, by decide⟩ : B))) := by
    rw [value_PF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PFX_GHXRO

theorem fail_PFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (⟨4, by decide⟩ : B))) := by
    rw [value_PF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PFX_GHMEWC

theorem fail_PFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFX_GHXOWC

theorem fail_PFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (P t))) := by
  intro h
  have stop : ¬ R (F (P (⟨3, by decide⟩ : B))) := by
    rw [value_PF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PFR_GHXRO

theorem fail_PFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (P t))) := by
  intro h
  have stop : ¬ R (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFR_GHXOWC

theorem fail_PFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P t))) := by
  intro h
  have stop : ¬ O (F (P (⟨2, by decide⟩ : B))) := by
    rw [value_PF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PFO_GMRE

theorem fail_PFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P t))) := by
  intro h
  have stop : ¬ O (F (P (⟨3, by decide⟩ : B))) := by
    rw [value_PF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PFO_GHXRO

theorem fail_PFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P t))) := by
  intro h
  have stop : ¬ O (F (P (⟨4, by decide⟩ : B))) := by
    rw [value_PF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PFO_GHMEWC

theorem fail_PFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P t))) := by
  intro h
  have stop : ¬ O (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFO_GHXOWC

theorem fail_PFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P t))) := by
  intro h
  have stop : ¬ W (F (P (⟨2, by decide⟩ : B))) := by
    rw [value_PF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PFW_GMRE

theorem fail_PFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P t))) := by
  intro h
  have stop : ¬ W (F (P (⟨3, by decide⟩ : B))) := by
    rw [value_PF_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PFW_GHXRO

theorem fail_PFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P t))) := by
  intro h
  have stop : ¬ W (F (P (⟨4, by decide⟩ : B))) := by
    rw [value_PF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PFW_GHMEWC

theorem fail_PFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P t))) := by
  intro h
  have stop : ¬ W (F (P (⟨9, by decide⟩ : B))) := by
    rw [value_PF_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PFW_GHXOWC

theorem fail_PFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (P t))) := by
  intro h
  have stop : ¬ C (F (P (⟨2, by decide⟩ : B))) := by
    rw [value_PF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PFC_GMRE

theorem fail_PFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (P t))) := by
  intro h
  have stop : ¬ C (F (P (⟨4, by decide⟩ : B))) := by
    rw [value_PF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PFC_GHMEWC

theorem fail_PLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P t))) := by
  intro h
  have stop : ¬ G (S (L (P (⟨2, by decide⟩ : B)))) (L (P (⟨2, by decide⟩ : B))) := beyondG (L (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PLG_RE

theorem fail_PLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (P t))) := by
  intro h
  have stop : ¬ G (S (L (P (⟨3, by decide⟩ : B)))) (L (P (⟨3, by decide⟩ : B))) := beyondG (L (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PLG_RO

theorem fail_PLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (P t))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_7_9 src_H_7_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLG_GHOWC

theorem fail_PLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (P t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (⟨36, by decide⟩ : B))) := by
    rw [value_PL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PLG_GHMEWC

theorem fail_PLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (P t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (⟨2, by decide⟩ : B))) := by
    rw [value_PL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PLH_GMRE

theorem fail_PLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (P t))) := by
  intro h
  have stop : ¬ H (S (L (P (⟨3, by decide⟩ : B)))) (L (P (⟨3, by decide⟩ : B))) := beyondH (L (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PLH_RO

theorem fail_PLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (P t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (⟨4, by decide⟩ : B))) := by
    rw [value_PL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PLH_GHMEWC

theorem fail_PLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (P t))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_6_9 src_H_6_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLH_GHOWC

theorem fail_PLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P t))) := by
  intro h
  have stop : ¬ M (S (L (P (⟨2, by decide⟩ : B)))) (L (P (⟨2, by decide⟩ : B))) := beyondM (L (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (L (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PLM_RE

theorem fail_PLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (P t))) := by
  intro h
  have stop : ¬ M (S (L (P (⟨3, by decide⟩ : B)))) (L (P (⟨3, by decide⟩ : B))) := beyondM (L (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (L (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PLM_RO

theorem fail_PLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (P t))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_4_9 src_H_4_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLM_GHOWC

theorem fail_PLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (⟨36, by decide⟩ : B))) := by
    rw [value_PL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PLM_GHMEWC

theorem fail_PLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (⟨2, by decide⟩ : B))) := by
    rw [value_PL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PLX_GMRE

theorem fail_PLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (⟨3, by decide⟩ : B))) := by
    rw [value_PL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PLX_GHXRO

theorem fail_PLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (⟨4, by decide⟩ : B))) := by
    rw [value_PL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PLX_GHMEWC

theorem fail_PLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLX_GHXOWC

theorem fail_PLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (P t))) := by
  intro h
  have stop : ¬ R (L (P (⟨3, by decide⟩ : B))) := by
    rw [value_PL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PLR_GHXRO

theorem fail_PLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (P t))) := by
  intro h
  have stop : ¬ R (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLR_GHXOWC

theorem fail_PLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P t))) := by
  intro h
  have stop : ¬ O (L (P (⟨2, by decide⟩ : B))) := by
    rw [value_PL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PLO_GMRE

theorem fail_PLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P t))) := by
  intro h
  have stop : ¬ O (L (P (⟨3, by decide⟩ : B))) := by
    rw [value_PL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PLO_GHXRO

theorem fail_PLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P t))) := by
  intro h
  have stop : ¬ O (L (P (⟨4, by decide⟩ : B))) := by
    rw [value_PL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PLO_GHMEWC

theorem fail_PLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P t))) := by
  intro h
  have stop : ¬ O (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLO_GHXOWC

theorem fail_PLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P t))) := by
  intro h
  have stop : ¬ W (L (P (⟨2, by decide⟩ : B))) := by
    rw [value_PL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PLW_GMRE

theorem fail_PLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P t))) := by
  intro h
  have stop : ¬ W (L (P (⟨3, by decide⟩ : B))) := by
    rw [value_PL_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PLW_GHXRO

theorem fail_PLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P t))) := by
  intro h
  have stop : ¬ W (L (P (⟨4, by decide⟩ : B))) := by
    rw [value_PL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PLW_GHMEWC

theorem fail_PLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P t))) := by
  intro h
  have stop : ¬ W (L (P (⟨9, by decide⟩ : B))) := by
    rw [value_PL_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PLW_GHXOWC

theorem fail_PLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (P t))) := by
  intro h
  have stop : ¬ C (L (P (⟨2, by decide⟩ : B))) := by
    rw [value_PL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PLC_GMRE

theorem fail_PLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (P t))) := by
  intro h
  have stop : ¬ C (L (P (⟨4, by decide⟩ : B))) := by
    rw [value_PL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PLC_GHMEWC

theorem fail_PPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P t))) := by
  intro h
  have stop : ¬ G (S (P (P (⟨2, by decide⟩ : B)))) (P (P (⟨2, by decide⟩ : B))) := beyondG (P (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PPG_RE

theorem fail_PPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (P t))) := by
  intro h
  have stop : ¬ G (S (P (P (⟨3, by decide⟩ : B)))) (P (P (⟨3, by decide⟩ : B))) := beyondG (P (P (⟨3, by decide⟩ : B)))
  exact stop (h (S (P (P (⟨3, by decide⟩ : B)))) (⟨3, by decide⟩ : B) src_R_0_3 src_O_0_3)
#print axioms fail_PPG_RO

theorem fail_PPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (P t))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_4_9 src_H_4_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPG_GHOWC

theorem fail_PPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (P t))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (⟨36, by decide⟩ : B))) := by
    rw [value_PP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PPG_GHMEWC

theorem fail_PPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (P t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (⟨2, by decide⟩ : B))) := by
    rw [value_PP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PPH_GMRE

theorem fail_PPH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P (P t))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (P (⟨3, by decide⟩ : B))) := by
    rw [value_PP_3]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_3_3 src_R_0_3 src_O_0_3)
#print axioms fail_PPH_GRO

theorem fail_PPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (P t))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (⟨4, by decide⟩ : B))) := by
    rw [value_PP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PPH_GHMEWC

theorem fail_PPH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P (P t))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_3_9 src_H_3_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPH_GHOWC

theorem fail_PPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (P t))) := by
  intro h
  have stop : ¬ M (S (P (P (⟨2, by decide⟩ : B)))) (P (P (⟨2, by decide⟩ : B))) := beyondM (P (P (⟨2, by decide⟩ : B)))
  exact stop (h (S (P (P (⟨2, by decide⟩ : B)))) (⟨2, by decide⟩ : B) src_R_0_2 src_E_0_2)
#print axioms fail_PPM_RE

theorem fail_PPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (⟨3, by decide⟩ : B))) := by
    rw [value_PP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PPM_GHXRO

theorem fail_PPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P t))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPM_GHXOWC

theorem fail_PPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P t))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (⟨36, by decide⟩ : B))) := by
    rw [value_PP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) src_G_3_36 src_H_3_36 src_M_3_36 src_E_0_36 src_W_0_36 src_C_0_36)
#print axioms fail_PPM_GHMEWC

theorem fail_PPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (⟨2, by decide⟩ : B))) := by
    rw [value_PP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PPX_GMRE

theorem fail_PPX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P (P t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (P (⟨3, by decide⟩ : B))) := by
    rw [value_PP_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_3_3 src_R_0_3 src_O_0_3)
#print axioms fail_PPX_GRO

theorem fail_PPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (P t))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (⟨4, by decide⟩ : B))) := by
    rw [value_PP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PPX_GHMEWC

theorem fail_PPX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P (P t))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_3_9 src_H_3_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPX_GHOWC

theorem fail_PPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (P t))) := by
  intro h
  have stop : ¬ E (P (P (⟨3, by decide⟩ : B))) := by
    rw [value_PP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PPE_GHXRO

theorem fail_PPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (P t))) := by
  intro h
  have stop : ¬ E (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPE_GHXOWC

theorem fail_PPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (P t))) := by
  intro h
  have stop : ¬ O (P (P (⟨2, by decide⟩ : B))) := by
    rw [value_PP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PPO_GMRE

theorem fail_PPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (P t))) := by
  intro h
  have stop : ¬ O (P (P (⟨4, by decide⟩ : B))) := by
    rw [value_PP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PPO_GHMEWC

theorem fail_PPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P t))) := by
  intro h
  have stop : ¬ W (P (P (⟨2, by decide⟩ : B))) := by
    rw [value_PP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PPW_GMRE

theorem fail_PPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P t))) := by
  intro h
  have stop : ¬ W (P (P (⟨3, by decide⟩ : B))) := by
    rw [value_PP_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PPW_GHXRO

theorem fail_PPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P t))) := by
  intro h
  have stop : ¬ W (P (P (⟨4, by decide⟩ : B))) := by
    rw [value_PP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PPW_GHMEWC

theorem fail_PPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P t))) := by
  intro h
  have stop : ¬ W (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPW_GHXOWC

theorem fail_PPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P t))) := by
  intro h
  have stop : ¬ C (P (P (⟨2, by decide⟩ : B))) := by
    rw [value_PP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) src_G_2_2 src_M_2_2 src_R_0_2 src_E_0_2)
#print axioms fail_PPC_GMRE

theorem fail_PPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P t))) := by
  intro h
  have stop : ¬ C (P (P (⟨3, by decide⟩ : B))) := by
    rw [value_PP_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) src_G_2_3 src_H_2_3 src_X_2_3 src_R_0_3 src_O_0_3)
#print axioms fail_PPC_GHXRO

theorem fail_PPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P t))) := by
  intro h
  have stop : ¬ C (P (P (⟨4, by decide⟩ : B))) := by
    rw [value_PP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) src_G_2_4 src_H_2_4 src_M_2_4 src_E_0_4 src_W_0_4 src_C_0_4)
#print axioms fail_PPC_GHMEWC

theorem fail_PPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P t))) := by
  intro h
  have stop : ¬ C (P (P (⟨9, by decide⟩ : B))) := by
    rw [value_PP_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) src_G_2_9 src_H_2_9 src_X_2_9 src_O_0_9 src_W_0_9 src_C_0_9)
#print axioms fail_PPC_GHXOWC
end ProofNodes
