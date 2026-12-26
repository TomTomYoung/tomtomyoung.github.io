import Evidence
namespace AutoSum
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

-- 0 = g12_3_4
-- 1 = g18_3_3
-- 2 = g24_2_3
-- 3 = g36_3_4
-- 4 = g4_5_4
-- 5 = g5_7_3
-- 6 = g6_3_3
-- 7 = g8_8_4
-- 8 = g36_2_4
def covers (s : List Nat) : Prop :=
  (5 ∈ s) ∧
  (6 ∈ s) ∧
  (6 ∈ s) ∧
  (6 ∈ s) ∧
  (6 ∈ s) ∧
  (4 ∈ s) ∧
  (7 ∈ s) ∧
  (0 ∈ s) ∧
  (1 ∈ s) ∧
  (1 ∈ s) ∧
  (2 ∈ s) ∧
  (8 ∈ s ∨ 3 ∈ s) ∧
  (3 ∈ s)
theorem minimum : covers [0,1,2,3,4,5,6,7] ∧
    ∀ s : List Nat, covers s → 8 ≤ s.length := by
  constructor
  · unfold covers
    decide
  · intro s ok
    obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12⟩ := ok
    apply Evidence.fewer (fun i => i) 8 s
    · intro i hi
      have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c7
      · exact c8
      · exact c10
      · exact c12
      · exact c5
      · exact c0
      · exact c1
      · exact c6
    · intro i j h _
      exact Nat.ne_of_lt h
end AutoSum
