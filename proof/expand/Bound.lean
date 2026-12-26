import Aligned
namespace ProofNodes.Forest.Extension

def floorRun (m : Nat) : Nat → List Action → Nat
  | a, [] => a
  | a, o :: w => floorRun m (min (m+1) (stepN o a)) w

theorem floorSafe (m : Nat) (a : Nat) (w : List Action) (t : B) (h : a ≤ t.val) :
    floorRun m a w ≤ (run w t).val := by
  induction w generalizing a t with
  | nil => exact h
  | cons o w ih =>
    apply ih (t := act o t)
    apply Nat.le_trans (Nat.min_le_right _ _)
    cases o with
    | inc => exact Nat.succ_le_succ h
    | twice => exact Nat.mul_le_mul_left 2 h
    | sq => exact Nat.mul_le_mul h h

theorem stronger (m : Nat) (w : List Action) (hm : 2 ≤ m)
    (gap : m < floorRun m 2 w) (all : fits m (List.range m) w [0] = true)
    (t : B) : C (run w t) :=
  finish _ _ m hm (Nat.lt_of_lt_of_le gap (floorSafe m 2 w ⟨2,by decide⟩ (Nat.le_refl 2)))
    (land all (firstOK m (by omega) t))

#print axioms floorSafe
#print axioms stronger
end ProofNodes.Forest.Extension
