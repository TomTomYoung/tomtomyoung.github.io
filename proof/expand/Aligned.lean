import Cells
namespace ProofNodes.Forest.Extension
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000


theorem incBlock (k : Nat) (t : B) :
    (run (copies [.inc] k) t).val = t.val+k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [copies,joinRun,ih]
    change t.val+1+k = _
    omega
theorem sqValue (t : B) : (Q t).val = t.val*t.val := rfl
theorem doubleValue (t : B) : (D t).val = 2*t.val := rfl
theorem incValue (t : B) : (S t).val = t.val+1 := rfl


theorem aligned0 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq] ++ copies [.inc] k ++ [.sq] ++ copies [.inc] k ++ [.twice,.twice,.inc])) t) := by
  apply anyPrefix pre
  intro a
  obtain ⟨z,hz⟩ := coordinates a
  let left := 5 + 6*z + 2*z*z + 2*k
  let right := 13 + 10*z + 2*z*z + 2*k
  apply fromProduct _ left right (by unfold left; omega) (by unfold right; omega)
  simp only [joinRun,run,act,incValue,doubleValue,sqValue,incBlock,hz]
  dsimp [left,right]
  grind only
#print axioms aligned0
end ProofNodes.Forest.Extension
