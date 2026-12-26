import Std
namespace ProofNodes
abbrev B := { x : Nat // 2 ≤ x }
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
theorem posB (t : B) : 0 < t.val := Nat.lt_of_lt_of_le (by decide : 0 < 2) t.property
theorem squareGt (t : B) : t.val < t.val * t.val := by
  have h := Nat.mul_lt_mul_of_pos_right (show 1 < t.val from t.property) (posB t)
  rw [Nat.one_mul] at h
  exact h
def S (t : B) : B := ⟨t.val+1, Nat.le.step t.property⟩
def D (t : B) : B := ⟨2*t.val, by have := t.property; omega⟩
def Q (t : B) : B := ⟨t.val*t.val, Nat.le_trans t.property (Nat.le_of_lt (squareGt t))⟩
def W (t : B) : Prop := ∃ a : Nat, t.val = a * a
def C (t : B) : Prop := ∃ d : Nat, 2 ≤ d ∧ d < t.val ∧ d ∣ t.val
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

theorem coordinates (t : B) : ∃ x : Nat, t.val = x+2 :=
  ⟨t.val-2, by have := t.property; omega⟩

theorem squareCoordinates (t : B) (h : W t) : ∃ x : Nat, t.val = (x+2)*(x+2) := by
  obtain ⟨a,e⟩ := h
  have big : 2 ≤ a := by
    have lo := t.property
    by_cases z : a = 0
    · simp [z] at e; omega
    by_cases o : a = 1
    · simp [o] at e; omega
    omega
  exact ⟨a-2, by rw [Nat.sub_add_cancel big]; exact e⟩

theorem fromProduct (t : B) (d k : Nat) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (e : t.val = d*k) : C t := by
  refine ⟨d,hd,?_,⟨k,e⟩⟩
  rw [e]
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) (show 0 < d by omega)

theorem notComposite (t : B) (r : Prime t.val) : ¬ C t := by
  rintro ⟨d,hd,lt,dv⟩
  have := r.2 d dv
  omega
end ProofNodes
