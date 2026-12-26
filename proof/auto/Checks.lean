import Lengths
namespace AutoSum
-- Statement from Lv.100, proved here using only the new generated result.
theorem squareGoal (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x*x) n)) ↔ 3 ≤ n := by
  simpa only [Nat.pow_two] using lengths_2 n

-- This alternative fits the first two rows exactly, then fails at row 3.
theorem swappedFails :
    (seq 7 4 (-17) 0 * seq 3 4 19 0 = (geo 4 3 : Int)) ∧
    (seq 7 4 (-17) 1 * seq 3 4 19 1 = (geo 4 5 : Int)) ∧
    (seq 7 4 (-17) 2 * seq 3 4 19 2 = 3861) ∧
    (geo 4 7 = 5461) ∧
    (seq 7 4 (-17) 2 * seq 3 4 19 2 ≠ (geo 4 7 : Int)) := by decide +kernel
end AutoSum
