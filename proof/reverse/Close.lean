import Reverse
import Example_g6_3_3
import Example_g18_3_3
import Example_g12_3_4
import Example_g36_3_4
import Example_g8_8_4
import Example_g24_2_3
import Example_g36_2_4
import Example_g5_7_3
import Example_g4_5_4
namespace AutoSum
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

theorem s5_3_4_3_via_g5_7_3 : ¬ Goal 5 3 4 3 := by
  intro H
  exact g5_7_3 (H 14 1 (by decide))

theorem s6_1_3_3_via_g6_3_3 : ¬ Goal 6 1 3 3 := by
  intro H
  exact g6_3_3 (H 240 0 (by decide))

theorem s6_2_3_3_via_g6_3_3 : ¬ Goal 6 2 3 3 := by
  intro H
  exact g6_3_3 (H 240 0 (by decide))

theorem s6_3_3_3_via_g6_3_3 : ¬ Goal 6 3 3 3 := by
  intro H
  exact g6_3_3 (H 240 0 (by decide))

theorem s6_4_3_3_via_g6_3_3 : ¬ Goal 6 4 3 3 := by
  intro H
  exact g6_3_3 (H 240 0 (by decide))

theorem s4_4_5_4_via_g4_5_4 : ¬ Goal 4 4 5 4 := by
  intro H
  exact g4_5_4 (H 1475 0 (by decide))

theorem s8_1_6_4_via_g8_8_4 : ¬ Goal 8 1 6 4 := by
  intro H
  exact g8_8_4 (H 4632 2 (by decide))

theorem s12_2_3_4_via_g12_3_4 : ¬ Goal 12 2 3 4 := by
  intro H
  exact g12_3_4 (H 3933 0 (by decide))

theorem s18_1_2_3_via_g18_3_3 : ¬ Goal 18 1 2 3 := by
  intro H
  exact g18_3_3 (H 63 1 (by decide))

theorem s18_2_3_3_via_g18_3_3 : ¬ Goal 18 2 3 3 := by
  intro H
  exact g18_3_3 (H 63 0 (by decide))

theorem s24_1_2_3_via_g24_2_3 : ¬ Goal 24 1 2 3 := by
  intro H
  exact g24_2_3 (H 132 0 (by decide))

theorem s36_1_2_4_via_g36_2_4 : ¬ Goal 36 1 2 4 := by
  intro H
  exact g36_2_4 (H 1952 0 (by decide))

theorem s36_1_2_4_via_g36_3_4 : ¬ Goal 36 1 2 4 := by
  intro H
  exact g36_3_4 (H 88551 1 (by decide))

theorem s36_2_3_4_via_g36_3_4 : ¬ Goal 36 2 3 4 := by
  intro H
  exact g36_3_4 (H 88551 0 (by decide))

theorem s5_3_4_3 : ¬ Goal 5 3 4 3 := s5_3_4_3_via_g5_7_3

theorem s6_1_3_3 : ¬ Goal 6 1 3 3 := s6_1_3_3_via_g6_3_3

theorem s6_2_3_3 : ¬ Goal 6 2 3 3 := s6_2_3_3_via_g6_3_3

theorem s6_3_3_3 : ¬ Goal 6 3 3 3 := s6_3_3_3_via_g6_3_3

theorem s6_4_3_3 : ¬ Goal 6 4 3 3 := s6_4_3_3_via_g6_3_3

theorem s4_4_5_4 : ¬ Goal 4 4 5 4 := s4_4_5_4_via_g4_5_4

theorem s8_1_6_4 : ¬ Goal 8 1 6 4 := s8_1_6_4_via_g8_8_4

theorem s12_2_3_4 : ¬ Goal 12 2 3 4 := s12_2_3_4_via_g12_3_4

theorem s18_1_2_3 : ¬ Goal 18 1 2 3 := s18_1_2_3_via_g18_3_3

theorem s18_2_3_3 : ¬ Goal 18 2 3 3 := s18_2_3_3_via_g18_3_3

theorem s24_1_2_3 : ¬ Goal 24 1 2 3 := s24_1_2_3_via_g24_2_3

theorem s36_1_2_4 : ¬ Goal 36 1 2 4 := s36_1_2_4_via_g36_3_4

theorem s36_2_3_4 : ¬ Goal 36 2 3 4 := s36_2_3_4_via_g36_3_4
end AutoSum
