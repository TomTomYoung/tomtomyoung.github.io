import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem srcS_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)
theorem srcS_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide
theorem srcS_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)
theorem srcS_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide
theorem srcS_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide
theorem srcS_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩
theorem srcS_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcS_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide
theorem srcS_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩
theorem srcS_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcS_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide
theorem srcS_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcS_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcS_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)
theorem srcS_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide
theorem srcS_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcS_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide
theorem srcS_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩
theorem srcS_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩
theorem srcS_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcS_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcS_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide
theorem srcS_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩
theorem srcS_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcS_G_2_36 : G (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_36 : H (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcS_M_2_36 : M (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcS_G_3_7 : G (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_3_7 : H (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_3_7 : X (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcS_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)
theorem srcS_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide
theorem srcS_G_4_7 : G (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_4_7 : H (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_4_7 : X (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcS_G_5_11 : G (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_5_11 : H (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_5_11 : X (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcS_R_0_11 : R (⟨11, by decide⟩ : B) := primeCert 11 2 (by decide) (by decide) (by decide)
theorem srcS_O_0_11 : O (⟨11, by decide⟩ : B) := by unfold O; decide
theorem srcS_G_5_121 : G (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_5_121 : H (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_5_121 : X (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcS_O_0_121 : O (⟨121, by decide⟩ : B) := by unfold O; decide
theorem srcS_W_0_121 : W (⟨121, by decide⟩ : B) := ⟨11, by decide⟩
theorem srcS_C_0_121 : C (⟨121, by decide⟩ : B) := ⟨11, by decide, by decide, by decide⟩
theorem srcS_G_2_16 : G (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_16 : H (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcS_M_2_16 : M (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide
theorem srcS_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩
theorem srcS_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcS_G_2_5 : G (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_5 : H (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_2_5 : X (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_5_7 : G (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_5_7 : H (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_5_7 : X (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcS_G_2_7 : G (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_7 : H (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_2_7 : X (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_G_2_49 : G (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_2_49 : H (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_2_49 : X (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcS_O_0_49 : O (⟨49, by decide⟩ : B) := by unfold O; decide
theorem srcS_W_0_49 : W (⟨49, by decide⟩ : B) := ⟨7, by decide⟩
theorem srcS_C_0_49 : C (⟨49, by decide⟩ : B) := ⟨7, by decide, by decide, by decide⟩
theorem srcS_G_5_64 : G (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_5_64 : H (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide
theorem srcS_E_0_64 : E (⟨64, by decide⟩ : B) := by unfold E; decide
theorem srcS_W_0_64 : W (⟨64, by decide⟩ : B) := ⟨8, by decide⟩
theorem srcS_C_0_64 : C (⟨64, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcS_G_6_64 : G (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_6_64 : H (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide
theorem srcS_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcS_G_7_64 : G (⟨7, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_7_64 : H (⟨7, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide
theorem srcS_G_7_8 : G (⟨7, by decide⟩ : B) (⟨8, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_7_8 : H (⟨7, by decide⟩ : B) (⟨8, by decide⟩ : B) := by unfold H; decide
theorem srcS_E_0_8 : E (⟨8, by decide⟩ : B) := by unfold E; decide
theorem srcS_C_0_8 : C (⟨8, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcS_G_5_49 : G (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_5_49 : H (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcS_X_5_49 : X (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcS_G_10_64 : G (⟨10, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_10_64 : H (⟨10, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide
theorem srcS_G_10_14 : G (⟨10, by decide⟩ : B) (⟨14, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_10_14 : H (⟨10, by decide⟩ : B) (⟨14, by decide⟩ : B) := by unfold H; decide
theorem srcS_E_0_14 : E (⟨14, by decide⟩ : B) := by unfold E; decide
theorem srcS_C_0_14 : C (⟨14, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcS_G_9_14 : G (⟨9, by decide⟩ : B) (⟨14, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_9_14 : H (⟨9, by decide⟩ : B) (⟨14, by decide⟩ : B) := by unfold H; decide
theorem srcS_G_6_8 : G (⟨6, by decide⟩ : B) (⟨8, by decide⟩ : B) := by unfold G; decide
theorem srcS_H_6_8 : H (⟨6, by decide⟩ : B) (⟨8, by decide⟩ : B) := by unfold H; decide
theorem value_SSS_2 : (S (S (S (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSS_4 : (S (S (S (⟨4, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSS_5 : (S (S (S (⟨5, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSS_25 : (S (S (S (⟨25, by decide⟩ : B)))) = (⟨28, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSS_3 : (S (S (S (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSS_9 : (S (S (S (⟨9, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSS_36 : (S (S (S (⟨36, by decide⟩ : B)))) = (⟨39, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_5 : (D (S (S (⟨5, by decide⟩ : B)))) = (⟨14, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_25 : (D (S (S (⟨25, by decide⟩ : B)))) = (⟨54, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_36 : (D (S (S (⟨36, by decide⟩ : B)))) = (⟨76, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_2 : (D (S (S (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_3 : (D (S (S (⟨3, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_4 : (D (S (S (⟨4, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSD_9 : (D (S (S (⟨9, by decide⟩ : B)))) = (⟨22, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_3 : (Q (S (S (⟨3, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_9 : (Q (S (S (⟨9, by decide⟩ : B)))) = (⟨121, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_36 : (Q (S (S (⟨36, by decide⟩ : B)))) = (⟨1444, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_2 : (Q (S (S (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_4 : (Q (S (S (⟨4, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_7 : (Q (S (S (⟨7, by decide⟩ : B)))) = (⟨81, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSQ_25 : (Q (S (S (⟨25, by decide⟩ : B)))) = (⟨729, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSF_2 : (F (S (S (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSF_3 : (F (S (S (⟨3, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSF_4 : (F (S (S (⟨4, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSF_9 : (F (S (S (⟨9, by decide⟩ : B)))) = (⟨39916800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSL_2 : (L (S (S (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSL_3 : (L (S (S (⟨3, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSL_4 : (L (S (S (⟨4, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSL_9 : (L (S (S (⟨9, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_7 : (P (S (S (⟨7, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_25 : (P (S (S (⟨25, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_36 : (P (S (S (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_2 : (P (S (S (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_4 : (P (S (S (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_3 : (P (S (S (⟨3, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SSP_9 : (P (S (S (⟨9, by decide⟩ : B)))) = (⟨11, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_2 : (S (D (S (⟨2, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_3 : (S (D (S (⟨3, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_4 : (S (D (S (⟨4, by decide⟩ : B)))) = (⟨11, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_9 : (S (D (S (⟨9, by decide⟩ : B)))) = (⟨21, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_11 : (S (D (S (⟨11, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_36 : (S (D (S (⟨36, by decide⟩ : B)))) = (⟨75, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_121 : (S (D (S (⟨121, by decide⟩ : B)))) = (⟨245, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_16 : (S (D (S (⟨16, by decide⟩ : B)))) = (⟨35, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_5 : (S (D (S (⟨5, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDS_25 : (S (D (S (⟨25, by decide⟩ : B)))) = (⟨53, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_7 : (D (D (S (⟨7, by decide⟩ : B)))) = (⟨32, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_25 : (D (D (S (⟨25, by decide⟩ : B)))) = (⟨104, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_36 : (D (D (S (⟨36, by decide⟩ : B)))) = (⟨148, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_2 : (D (D (S (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_3 : (D (D (S (⟨3, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_4 : (D (D (S (⟨4, by decide⟩ : B)))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_9 : (D (D (S (⟨9, by decide⟩ : B)))) = (⟨40, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDD_5 : (D (D (S (⟨5, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_7 : (Q (D (S (⟨7, by decide⟩ : B)))) = (⟨256, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_25 : (Q (D (S (⟨25, by decide⟩ : B)))) = (⟨2704, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_36 : (Q (D (S (⟨36, by decide⟩ : B)))) = (⟨5476, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_2 : (Q (D (S (⟨2, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_3 : (Q (D (S (⟨3, by decide⟩ : B)))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_4 : (Q (D (S (⟨4, by decide⟩ : B)))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDQ_9 : (Q (D (S (⟨9, by decide⟩ : B)))) = (⟨400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDF_2 : (F (D (S (⟨2, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDF_3 : (F (D (S (⟨3, by decide⟩ : B)))) = (⟨40320, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDF_4 : (F (D (S (⟨4, by decide⟩ : B)))) = (⟨3628800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDF_9 : (F (D (S (⟨9, by decide⟩ : B)))) = (⟨2432902008176640000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDL_2 : (L (D (S (⟨2, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDL_3 : (L (D (S (⟨3, by decide⟩ : B)))) = (⟨840, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDL_4 : (L (D (S (⟨4, by decide⟩ : B)))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDL_9 : (L (D (S (⟨9, by decide⟩ : B)))) = (⟨232792560, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_5 : (P (D (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_25 : (P (D (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_36 : (P (D (S (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_2 : (P (D (S (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_3 : (P (D (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_4 : (P (D (S (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SDP_9 : (P (D (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_3 : (S (Q (S (⟨3, by decide⟩ : B)))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_9 : (S (Q (S (⟨9, by decide⟩ : B)))) = (⟨101, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_36 : (S (Q (S (⟨36, by decide⟩ : B)))) = (⟨1370, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_2 : (S (Q (S (⟨2, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_4 : (S (Q (S (⟨4, by decide⟩ : B)))) = (⟨26, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_7 : (S (Q (S (⟨7, by decide⟩ : B)))) = (⟨65, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_121 : (S (Q (S (⟨121, by decide⟩ : B)))) = (⟨14885, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQS_49 : (S (Q (S (⟨49, by decide⟩ : B)))) = (⟨2501, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_7 : (D (Q (S (⟨7, by decide⟩ : B)))) = (⟨128, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_25 : (D (Q (S (⟨25, by decide⟩ : B)))) = (⟨1352, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_36 : (D (Q (S (⟨36, by decide⟩ : B)))) = (⟨2738, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_2 : (D (Q (S (⟨2, by decide⟩ : B)))) = (⟨18, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_3 : (D (Q (S (⟨3, by decide⟩ : B)))) = (⟨32, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_4 : (D (Q (S (⟨4, by decide⟩ : B)))) = (⟨50, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQD_9 : (D (Q (S (⟨9, by decide⟩ : B)))) = (⟨200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_2 : (Q (Q (S (⟨2, by decide⟩ : B)))) = (⟨81, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_4 : (Q (Q (S (⟨4, by decide⟩ : B)))) = (⟨625, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_7 : (Q (Q (S (⟨7, by decide⟩ : B)))) = (⟨4096, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_25 : (Q (Q (S (⟨25, by decide⟩ : B)))) = (⟨456976, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_3 : (Q (Q (S (⟨3, by decide⟩ : B)))) = (⟨256, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_9 : (Q (Q (S (⟨9, by decide⟩ : B)))) = (⟨10000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQQ_64 : (Q (Q (S (⟨64, by decide⟩ : B)))) = (⟨17850625, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQF_2 : (F (Q (S (⟨2, by decide⟩ : B)))) = (⟨362880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQF_3 : (F (Q (S (⟨3, by decide⟩ : B)))) = (⟨20922789888000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQF_4 : (F (Q (S (⟨4, by decide⟩ : B)))) = (⟨15511210043330985984000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQL_2 : (L (Q (S (⟨2, by decide⟩ : B)))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQL_3 : (L (Q (S (⟨3, by decide⟩ : B)))) = (⟨720720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQL_4 : (L (Q (S (⟨4, by decide⟩ : B)))) = (⟨26771144400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_5 : (P (Q (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_25 : (P (Q (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_64 : (P (Q (S (⟨64, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_3 : (P (Q (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_9 : (P (Q (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_2 : (P (Q (S (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SQP_4 : (P (Q (S (⟨4, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFS_2 : (S (F (S (⟨2, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFS_3 : (S (F (S (⟨3, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFS_4 : (S (F (S (⟨4, by decide⟩ : B)))) = (⟨121, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFS_9 : (S (F (S (⟨9, by decide⟩ : B)))) = (⟨3628801, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFS_5 : (S (F (S (⟨5, by decide⟩ : B)))) = (⟨721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFS_16 : (S (F (S (⟨16, by decide⟩ : B)))) = (⟨355687428096001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFD_2 : (D (F (S (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFD_3 : (D (F (S (⟨3, by decide⟩ : B)))) = (⟨48, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFD_4 : (D (F (S (⟨4, by decide⟩ : B)))) = (⟨240, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFD_9 : (D (F (S (⟨9, by decide⟩ : B)))) = (⟨7257600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFQ_2 : (Q (F (S (⟨2, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFQ_3 : (Q (F (S (⟨3, by decide⟩ : B)))) = (⟨576, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFQ_4 : (Q (F (S (⟨4, by decide⟩ : B)))) = (⟨14400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFQ_9 : (Q (F (S (⟨9, by decide⟩ : B)))) = (⟨13168189440000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFF_2 : (F (F (S (⟨2, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFF_3 : (F (F (S (⟨3, by decide⟩ : B)))) = (⟨620448401733239439360000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFL_2 : (L (F (S (⟨2, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFL_3 : (L (F (S (⟨3, by decide⟩ : B)))) = (⟨5354228880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_5 : (P (F (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_25 : (P (F (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_36 : (P (F (S (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_2 : (P (F (S (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_3 : (P (F (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_4 : (P (F (S (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SFP_9 : (P (F (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_2 : (S (L (S (⟨2, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_3 : (S (L (S (⟨3, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_4 : (S (L (S (⟨4, by decide⟩ : B)))) = (⟨61, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_9 : (S (L (S (⟨9, by decide⟩ : B)))) = (⟨2521, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_7 : (S (L (S (⟨7, by decide⟩ : B)))) = (⟨841, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_36 : (S (L (S (⟨36, by decide⟩ : B)))) = (⟨5342931457063201, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLS_49 : (S (L (S (⟨49, by decide⟩ : B)))) = (⟨3099044504245996706401, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLD_2 : (D (L (S (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLD_3 : (D (L (S (⟨3, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLD_4 : (D (L (S (⟨4, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLD_9 : (D (L (S (⟨9, by decide⟩ : B)))) = (⟨5040, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLQ_2 : (Q (L (S (⟨2, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLQ_3 : (Q (L (S (⟨3, by decide⟩ : B)))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLQ_4 : (Q (L (S (⟨4, by decide⟩ : B)))) = (⟨3600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLQ_9 : (Q (L (S (⟨9, by decide⟩ : B)))) = (⟨6350400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLF_2 : (F (L (S (⟨2, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLF_3 : (F (L (S (⟨3, by decide⟩ : B)))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLF_4 : (F (L (S (⟨4, by decide⟩ : B)))) = (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLL_2 : (L (L (S (⟨2, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLL_3 : (L (L (S (⟨3, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLL_4 : (L (L (S (⟨4, by decide⟩ : B)))) = (⟨9690712164777231700912800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_5 : (P (L (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_25 : (P (L (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_36 : (P (L (S (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_2 : (P (L (S (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_3 : (P (L (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_4 : (P (L (S (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SLP_9 : (P (L (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_5 : (S (P (S (⟨5, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_25 : (S (P (S (⟨25, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_64 : (S (P (S (⟨64, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_3 : (S (P (S (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_9 : (S (P (S (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_36 : (S (P (S (⟨36, by decide⟩ : B)))) = (⟨38, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_2 : (S (P (S (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPS_4 : (S (P (S (⟨4, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_7 : (D (P (S (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_8 : (D (P (S (⟨8, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_49 : (D (P (S (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_5 : (D (P (S (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_25 : (D (P (S (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_64 : (D (P (S (⟨64, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_36 : (D (P (S (⟨36, by decide⟩ : B)))) = (⟨74, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_2 : (D (P (S (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_3 : (D (P (S (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_4 : (D (P (S (⟨4, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPD_9 : (D (P (S (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_7 : (Q (P (S (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_14 : (Q (P (S (⟨14, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_49 : (Q (P (S (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_5 : (Q (P (S (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_25 : (Q (P (S (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_2 : (Q (P (S (⟨2, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_4 : (Q (P (S (⟨4, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_3 : (Q (P (S (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_9 : (Q (P (S (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPQ_64 : (Q (P (S (⟨64, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_5 : (F (P (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_8 : (F (P (S (⟨8, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_25 : (F (P (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_3 : (F (P (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_9 : (F (P (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_64 : (F (P (S (⟨64, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_2 : (F (P (S (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPF_4 : (F (P (S (⟨4, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_5 : (L (P (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_8 : (L (P (S (⟨8, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_25 : (L (P (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_3 : (L (P (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_9 : (L (P (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_64 : (L (P (S (⟨64, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_2 : (L (P (S (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPL_4 : (L (P (S (⟨4, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_5 : (P (P (S (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_25 : (P (P (S (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_64 : (P (P (S (⟨64, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_3 : (P (P (S (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_9 : (P (P (S (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_2 : (P (P (S (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_SPP_4 : (P (P (S (⟨4, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem fail_SSSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S (S t)))) := by
  intro h
  have stop : ¬ G (S (S (S (S (⟨2, by decide⟩ : B))))) (S (S (S (⟨2, by decide⟩ : B)))) := beyondG (S (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSG_RE

theorem fail_SSSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S (S t)))) := by
  intro h
  have stop : ¬ G (S (S (S (S (⟨3, by decide⟩ : B))))) (S (S (S (⟨3, by decide⟩ : B)))) := beyondG (S (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSSG_RO

theorem fail_SSSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (S (S t)))) := by
  intro h
  have stop : ¬ G (S (S (S (S (⟨4, by decide⟩ : B))))) (S (S (S (⟨4, by decide⟩ : B)))) := beyondG (S (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSSG_EWC

theorem fail_SSSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (S (S t)))) := by
  intro h
  have stop : ¬ G (S (S (S (S (⟨9, by decide⟩ : B))))) (S (S (S (⟨9, by decide⟩ : B)))) := beyondG (S (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSSG_OWC

theorem fail_SSSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S (S t)))) := by
  intro h
  have stop : ¬ H (S (S (S (S (⟨2, by decide⟩ : B))))) (S (S (S (⟨2, by decide⟩ : B)))) := beyondH (S (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSH_RE

theorem fail_SSSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S (S t)))) := by
  intro h
  have stop : ¬ H (S (S (S (S (⟨3, by decide⟩ : B))))) (S (S (S (⟨3, by decide⟩ : B)))) := beyondH (S (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSSH_RO

theorem fail_SSSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (S (S t)))) := by
  intro h
  have stop : ¬ H (S (S (S (S (⟨4, by decide⟩ : B))))) (S (S (S (⟨4, by decide⟩ : B)))) := beyondH (S (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSSH_EWC

theorem fail_SSSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (S (S t)))) := by
  intro h
  have stop : ¬ H (S (S (S (S (⟨9, by decide⟩ : B))))) (S (S (S (⟨9, by decide⟩ : B)))) := beyondH (S (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSSH_OWC

theorem fail_SSSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSM_GMRE

theorem fail_SSSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSSM_GHMEWC

theorem fail_SSSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SSS_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 8) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SSSM_GHXRO

theorem fail_SSSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SSS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 28) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SSSM_GHXOWC

theorem fail_SSSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (S (S t)))) := by
  intro h
  have stop : ¬ X (S (S (S (S (⟨2, by decide⟩ : B))))) (S (S (S (⟨2, by decide⟩ : B)))) := beyondX (S (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSX_RE

theorem fail_SSSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSSX_GHXRO

theorem fail_SSSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSSX_GHXOWC

theorem fail_SSSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SSS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SSSX_GHMEWC

theorem fail_SSSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S (S t)))) := by
  intro h
  have stop : ¬ R (S (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSSR_GHXRO

theorem fail_SSSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S (S t)))) := by
  intro h
  have stop : ¬ R (S (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSSR_GHXOWC

theorem fail_SSSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S (S t)))) := by
  intro h
  have stop : ¬ R (S (S (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SSS_36]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_2_36 srcS_H_2_36 srcS_M_2_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SSSR_GHMEWC

theorem fail_SSSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (S (S t)))) := by
  intro h
  have stop : ¬ E (S (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSE_GMRE

theorem fail_SSSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (S (S t)))) := by
  intro h
  have stop : ¬ E (S (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSSE_GHMEWC

theorem fail_SSSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (S (S t)))) := by
  intro h
  have stop : ¬ O (S (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSSO_GHXRO

theorem fail_SSSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (S (S t)))) := by
  intro h
  have stop : ¬ O (S (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSSO_GHXOWC

theorem fail_SSSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (S (S t)))) := by
  intro h
  have stop : ¬ W (S (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSW_GMRE

theorem fail_SSSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S (S t)))) := by
  intro h
  have stop : ¬ W (S (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSS_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSSW_GHXRO

theorem fail_SSSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (S (S t)))) := by
  intro h
  have stop : ¬ W (S (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSS_4]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSSW_GHMEWC

theorem fail_SSSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S (S t)))) := by
  intro h
  have stop : ¬ W (S (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSS_9]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSSW_GHXOWC

theorem fail_SSSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (S (S t)))) := by
  intro h
  have stop : ¬ C (S (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSSC_GMRE

theorem fail_SSSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (S (S t)))) := by
  intro h
  have stop : ¬ C (S (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSS_4]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSSC_GHMEWC

theorem fail_SSDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S (S t)))) := by
  intro h
  have stop : ¬ G (S (D (S (S (⟨2, by decide⟩ : B))))) (D (S (S (⟨2, by decide⟩ : B)))) := beyondG (D (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDG_RE

theorem fail_SSDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S (S t)))) := by
  intro h
  have stop : ¬ G (S (D (S (S (⟨3, by decide⟩ : B))))) (D (S (S (⟨3, by decide⟩ : B)))) := beyondG (D (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSDG_RO

theorem fail_SSDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (S (S t)))) := by
  intro h
  have stop : ¬ G (S (D (S (S (⟨4, by decide⟩ : B))))) (D (S (S (⟨4, by decide⟩ : B)))) := beyondG (D (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSDG_EWC

theorem fail_SSDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (S (S t)))) := by
  intro h
  have stop : ¬ G (S (D (S (S (⟨9, by decide⟩ : B))))) (D (S (S (⟨9, by decide⟩ : B)))) := beyondG (D (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSDG_OWC

theorem fail_SSDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S (S t)))) := by
  intro h
  have stop : ¬ H (S (D (S (S (⟨2, by decide⟩ : B))))) (D (S (S (⟨2, by decide⟩ : B)))) := beyondH (D (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDH_RE

theorem fail_SSDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S (S t)))) := by
  intro h
  have stop : ¬ H (S (D (S (S (⟨3, by decide⟩ : B))))) (D (S (S (⟨3, by decide⟩ : B)))) := beyondH (D (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSDH_RO

theorem fail_SSDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (S (S t)))) := by
  intro h
  have stop : ¬ H (S (D (S (S (⟨4, by decide⟩ : B))))) (D (S (S (⟨4, by decide⟩ : B)))) := beyondH (D (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSDH_EWC

theorem fail_SSDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (S (S t)))) := by
  intro h
  have stop : ¬ H (S (D (S (S (⟨9, by decide⟩ : B))))) (D (S (S (⟨9, by decide⟩ : B)))) := beyondH (D (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSDH_OWC

theorem fail_SSDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S (S t)))) := by
  intro h
  have stop : ¬ M (S (D (S (S (⟨2, by decide⟩ : B))))) (D (S (S (⟨2, by decide⟩ : B)))) := beyondM (D (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDM_RE

theorem fail_SSDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SSD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 14) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SSDM_GHXRO

theorem fail_SSDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (D (S (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SSD_25]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 54) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_4_25 srcS_H_4_25 srcS_X_4_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SSDM_GHXOWC

theorem fail_SSDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SSD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 76) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SSDM_GHMEWC

theorem fail_SSDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDX_GMRE

theorem fail_SSDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSDX_GHXRO

theorem fail_SSDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSDX_GHMEWC

theorem fail_SSDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSDX_GHXOWC

theorem fail_SSDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S (S t)))) := by
  intro h
  have stop : ¬ R (D (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDR_GMRE

theorem fail_SSDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S (S t)))) := by
  intro h
  have stop : ¬ R (D (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSDR_GHXRO

theorem fail_SSDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S (S t)))) := by
  intro h
  have stop : ¬ R (D (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSDR_GHMEWC

theorem fail_SSDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S (S t)))) := by
  intro h
  have stop : ¬ R (D (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSDR_GHXOWC

theorem fail_SSDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S (S t)))) := by
  intro h
  have stop : ¬ O (D (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDO_GMRE

theorem fail_SSDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S (S t)))) := by
  intro h
  have stop : ¬ O (D (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSDO_GHXRO

theorem fail_SSDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S (S t)))) := by
  intro h
  have stop : ¬ O (D (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSDO_GHMEWC

theorem fail_SSDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S (S t)))) := by
  intro h
  have stop : ¬ O (D (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSDO_GHXOWC

theorem fail_SSDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S (S t)))) := by
  intro h
  have stop : ¬ W (D (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSDW_GMRE

theorem fail_SSDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S (S t)))) := by
  intro h
  have stop : ¬ W (D (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSD_3]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSDW_GHXRO

theorem fail_SSDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S (S t)))) := by
  intro h
  have stop : ¬ W (D (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSD_4]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSDW_GHMEWC

theorem fail_SSDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S (S t)))) := by
  intro h
  have stop : ¬ W (D (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSD_9]
    exact nonsquare (⟨22, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSDW_GHXOWC

theorem fail_SSQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (S (⟨2, by decide⟩ : B))))) (Q (S (S (⟨2, by decide⟩ : B)))) := beyondG (Q (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSQG_RE

theorem fail_SSQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (S (⟨3, by decide⟩ : B))))) (Q (S (S (⟨3, by decide⟩ : B)))) := beyondG (Q (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSQG_RO

theorem fail_SSQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (S (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (S (⟨4, by decide⟩ : B))))) (Q (S (S (⟨4, by decide⟩ : B)))) := beyondG (Q (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSQG_EWC

theorem fail_SSQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (S (⟨9, by decide⟩ : B))))) (Q (S (S (⟨9, by decide⟩ : B)))) := beyondG (Q (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSQG_OWC

theorem fail_SSQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (S (⟨2, by decide⟩ : B))))) (Q (S (S (⟨2, by decide⟩ : B)))) := beyondH (Q (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSQH_RE

theorem fail_SSQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (S (⟨3, by decide⟩ : B))))) (Q (S (S (⟨3, by decide⟩ : B)))) := beyondH (Q (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSQH_RO

theorem fail_SSQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (S (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (S (⟨4, by decide⟩ : B))))) (Q (S (S (⟨4, by decide⟩ : B)))) := beyondH (Q (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSQH_EWC

theorem fail_SSQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (S (⟨9, by decide⟩ : B))))) (Q (S (S (⟨9, by decide⟩ : B)))) := beyondH (Q (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSQH_OWC

theorem fail_SSQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (S (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (S (S (⟨2, by decide⟩ : B))))) (Q (S (S (⟨2, by decide⟩ : B)))) := beyondM (Q (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSQM_RE

theorem fail_SSQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSQM_GHXRO

theorem fail_SSQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 121) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSQM_GHXOWC

theorem fail_SSQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SSQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1444) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SSQM_GHMEWC

theorem fail_SSQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSQX_GMRE

theorem fail_SSQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSQX_GHMEWC

theorem fail_SSQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (S (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SSQ_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SSQX_GHXRO

theorem fail_SSQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (S (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SSQ_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SSQX_GHXOWC

theorem fail_SSQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S (S t)))) := by
  intro h
  have stop : ¬ R (Q (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSQR_GMRE

theorem fail_SSQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S (S t)))) := by
  intro h
  have stop : ¬ R (Q (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSQ_3]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSQR_GHXRO

theorem fail_SSQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S (S t)))) := by
  intro h
  have stop : ¬ R (Q (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSQR_GHMEWC

theorem fail_SSQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S (S t)))) := by
  intro h
  have stop : ¬ R (Q (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSQ_9]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSQR_GHXOWC

theorem fail_SSQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (S (S t)))) := by
  intro h
  have stop : ¬ E (Q (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSQE_GHXRO

theorem fail_SSQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (S (S t)))) := by
  intro h
  have stop : ¬ E (Q (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSQE_GHXOWC

theorem fail_SSQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (S (S t)))) := by
  intro h
  have stop : ¬ O (Q (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSQO_GMRE

theorem fail_SSQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (S (S t)))) := by
  intro h
  have stop : ¬ O (Q (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSQO_GHMEWC

theorem fail_SSFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S (S t)))) := by
  intro h
  have stop : ¬ G (S (F (S (S (⟨2, by decide⟩ : B))))) (F (S (S (⟨2, by decide⟩ : B)))) := beyondG (F (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFG_RE

theorem fail_SSFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S (S t)))) := by
  intro h
  have stop : ¬ G (S (F (S (S (⟨3, by decide⟩ : B))))) (F (S (S (⟨3, by decide⟩ : B)))) := beyondG (F (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFG_RO

theorem fail_SSFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (S (S t)))) := by
  intro h
  have stop : ¬ G (S (F (S (S (⟨4, by decide⟩ : B))))) (F (S (S (⟨4, by decide⟩ : B)))) := beyondG (F (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFG_EWC

theorem fail_SSFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S (S t)))) := by
  intro h
  have stop : ¬ G (S (F (S (S (⟨9, by decide⟩ : B))))) (F (S (S (⟨9, by decide⟩ : B)))) := beyondG (F (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFG_OWC

theorem fail_SSFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S (S t)))) := by
  intro h
  have stop : ¬ H (S (F (S (S (⟨2, by decide⟩ : B))))) (F (S (S (⟨2, by decide⟩ : B)))) := beyondH (F (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFH_RE

theorem fail_SSFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S (S t)))) := by
  intro h
  have stop : ¬ H (S (F (S (S (⟨3, by decide⟩ : B))))) (F (S (S (⟨3, by decide⟩ : B)))) := beyondH (F (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFH_RO

theorem fail_SSFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (S (S t)))) := by
  intro h
  have stop : ¬ H (S (F (S (S (⟨4, by decide⟩ : B))))) (F (S (S (⟨4, by decide⟩ : B)))) := beyondH (F (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFH_EWC

theorem fail_SSFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S (S t)))) := by
  intro h
  have stop : ¬ H (S (F (S (S (⟨9, by decide⟩ : B))))) (F (S (S (⟨9, by decide⟩ : B)))) := beyondH (F (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFH_OWC

theorem fail_SSFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S (S t)))) := by
  intro h
  have stop : ¬ M (S (F (S (S (⟨2, by decide⟩ : B))))) (F (S (S (⟨2, by decide⟩ : B)))) := beyondM (F (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFM_RE

theorem fail_SSFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S (S t)))) := by
  intro h
  have stop : ¬ M (S (F (S (S (⟨3, by decide⟩ : B))))) (F (S (S (⟨3, by decide⟩ : B)))) := beyondM (F (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFM_RO

theorem fail_SSFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (S (S t)))) := by
  intro h
  have stop : ¬ M (S (F (S (S (⟨4, by decide⟩ : B))))) (F (S (S (⟨4, by decide⟩ : B)))) := beyondM (F (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFM_EWC

theorem fail_SSFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (S (S t)))) := by
  intro h
  have stop : ¬ M (S (F (S (S (⟨9, by decide⟩ : B))))) (F (S (S (⟨9, by decide⟩ : B)))) := beyondM (F (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFM_OWC

theorem fail_SSFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFX_GMRE

theorem fail_SSFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFX_GHXRO

theorem fail_SSFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFX_GHMEWC

theorem fail_SSFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFX_GHXOWC

theorem fail_SSFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S (S t)))) := by
  intro h
  have stop : ¬ R (F (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFR_GMRE

theorem fail_SSFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S (S t)))) := by
  intro h
  have stop : ¬ R (F (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFR_GHXRO

theorem fail_SSFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S (S t)))) := by
  intro h
  have stop : ¬ R (F (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFR_GHMEWC

theorem fail_SSFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S (S t)))) := by
  intro h
  have stop : ¬ R (F (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFR_GHXOWC

theorem fail_SSFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S (S t)))) := by
  intro h
  have stop : ¬ O (F (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFO_GMRE

theorem fail_SSFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S (S t)))) := by
  intro h
  have stop : ¬ O (F (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFO_GHXRO

theorem fail_SSFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S (S t)))) := by
  intro h
  have stop : ¬ O (F (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFO_GHMEWC

theorem fail_SSFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S (S t)))) := by
  intro h
  have stop : ¬ O (F (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFO_GHXOWC

theorem fail_SSFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S (S t)))) := by
  intro h
  have stop : ¬ W (F (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSFW_GMRE

theorem fail_SSFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S (S t)))) := by
  intro h
  have stop : ¬ W (F (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSF_3]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSFW_GHXRO

theorem fail_SSFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S (S t)))) := by
  intro h
  have stop : ¬ W (F (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSF_4]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSFW_GHMEWC

theorem fail_SSFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S (S t)))) := by
  intro h
  have stop : ¬ W (F (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSF_9]
    exact nonsquare (⟨39916800, by decide⟩ : B) 6317 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSFW_GHXOWC

theorem fail_SSLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S (S t)))) := by
  intro h
  have stop : ¬ G (S (L (S (S (⟨2, by decide⟩ : B))))) (L (S (S (⟨2, by decide⟩ : B)))) := beyondG (L (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLG_RE

theorem fail_SSLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S (S t)))) := by
  intro h
  have stop : ¬ G (S (L (S (S (⟨3, by decide⟩ : B))))) (L (S (S (⟨3, by decide⟩ : B)))) := beyondG (L (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLG_RO

theorem fail_SSLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (S (S t)))) := by
  intro h
  have stop : ¬ G (S (L (S (S (⟨4, by decide⟩ : B))))) (L (S (S (⟨4, by decide⟩ : B)))) := beyondG (L (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLG_EWC

theorem fail_SSLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S (S t)))) := by
  intro h
  have stop : ¬ G (S (L (S (S (⟨9, by decide⟩ : B))))) (L (S (S (⟨9, by decide⟩ : B)))) := beyondG (L (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLG_OWC

theorem fail_SSLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S (S t)))) := by
  intro h
  have stop : ¬ H (S (L (S (S (⟨2, by decide⟩ : B))))) (L (S (S (⟨2, by decide⟩ : B)))) := beyondH (L (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLH_RE

theorem fail_SSLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S (S t)))) := by
  intro h
  have stop : ¬ H (S (L (S (S (⟨3, by decide⟩ : B))))) (L (S (S (⟨3, by decide⟩ : B)))) := beyondH (L (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLH_RO

theorem fail_SSLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (S (S t)))) := by
  intro h
  have stop : ¬ H (S (L (S (S (⟨4, by decide⟩ : B))))) (L (S (S (⟨4, by decide⟩ : B)))) := beyondH (L (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLH_EWC

theorem fail_SSLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S (S t)))) := by
  intro h
  have stop : ¬ H (S (L (S (S (⟨9, by decide⟩ : B))))) (L (S (S (⟨9, by decide⟩ : B)))) := beyondH (L (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLH_OWC

theorem fail_SSLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S (S t)))) := by
  intro h
  have stop : ¬ M (S (L (S (S (⟨2, by decide⟩ : B))))) (L (S (S (⟨2, by decide⟩ : B)))) := beyondM (L (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLM_RE

theorem fail_SSLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S (S t)))) := by
  intro h
  have stop : ¬ M (S (L (S (S (⟨3, by decide⟩ : B))))) (L (S (S (⟨3, by decide⟩ : B)))) := beyondM (L (S (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLM_RO

theorem fail_SSLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (S (S t)))) := by
  intro h
  have stop : ¬ M (S (L (S (S (⟨4, by decide⟩ : B))))) (L (S (S (⟨4, by decide⟩ : B)))) := beyondM (L (S (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLM_EWC

theorem fail_SSLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (S (S t)))) := by
  intro h
  have stop : ¬ M (S (L (S (S (⟨9, by decide⟩ : B))))) (L (S (S (⟨9, by decide⟩ : B)))) := beyondM (L (S (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLM_OWC

theorem fail_SSLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLX_GMRE

theorem fail_SSLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLX_GHXRO

theorem fail_SSLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLX_GHMEWC

theorem fail_SSLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLX_GHXOWC

theorem fail_SSLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S (S t)))) := by
  intro h
  have stop : ¬ R (L (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLR_GMRE

theorem fail_SSLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S (S t)))) := by
  intro h
  have stop : ¬ R (L (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLR_GHXRO

theorem fail_SSLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S (S t)))) := by
  intro h
  have stop : ¬ R (L (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLR_GHMEWC

theorem fail_SSLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S (S t)))) := by
  intro h
  have stop : ¬ R (L (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLR_GHXOWC

theorem fail_SSLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S (S t)))) := by
  intro h
  have stop : ¬ O (L (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLO_GMRE

theorem fail_SSLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S (S t)))) := by
  intro h
  have stop : ¬ O (L (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLO_GHXRO

theorem fail_SSLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S (S t)))) := by
  intro h
  have stop : ¬ O (L (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLO_GHMEWC

theorem fail_SSLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S (S t)))) := by
  intro h
  have stop : ¬ O (L (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLO_GHXOWC

theorem fail_SSLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S (S t)))) := by
  intro h
  have stop : ¬ W (L (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSLW_GMRE

theorem fail_SSLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S (S t)))) := by
  intro h
  have stop : ¬ W (L (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSLW_GHXRO

theorem fail_SSLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S (S t)))) := by
  intro h
  have stop : ¬ W (L (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSL_4]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSLW_GHMEWC

theorem fail_SSLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S (S t)))) := by
  intro h
  have stop : ¬ W (L (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSL_9]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSLW_GHXOWC

theorem fail_SSPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S (S t)))) := by
  intro h
  have stop : ¬ G (S (P (S (S (⟨2, by decide⟩ : B))))) (P (S (S (⟨2, by decide⟩ : B)))) := beyondG (P (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPG_RE

theorem fail_SSPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (S (S t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (S (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SSP_7]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_4_7 srcS_H_4_7 srcS_X_4_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SSPG_GHXRO

theorem fail_SSPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (S (S t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (S (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SSP_25]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_4_25 srcS_H_4_25 srcS_X_4_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SSPG_GHXOWC

theorem fail_SSPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (S (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SSP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SSPG_GHMEWC

theorem fail_SSPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (S (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPH_GMRE

theorem fail_SSPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (S (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSPH_GHMEWC

theorem fail_SSPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (S (S t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (S (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SSP_7]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SSPH_GHXRO

theorem fail_SSPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (S (S t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (S (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SSP_25]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SSPH_GHXOWC

theorem fail_SSPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (S (S t)))) := by
  intro h
  have stop : ¬ M (S (P (S (S (⟨2, by decide⟩ : B))))) (P (S (S (⟨2, by decide⟩ : B)))) := beyondM (P (S (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPM_RE

theorem fail_SSPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSPM_GHXRO

theorem fail_SSPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 11) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSPM_GHXOWC

theorem fail_SSPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SSP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SSPM_GHMEWC

theorem fail_SSPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPX_GMRE

theorem fail_SSPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSPX_GHMEWC

theorem fail_SSPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (S (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SSP_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SSPX_GHXRO

theorem fail_SSPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (S (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (S (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SSP_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SSPX_GHXOWC

theorem fail_SSPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (S (S t)))) := by
  intro h
  have stop : ¬ E (P (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSPE_GHXRO

theorem fail_SSPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (S (S t)))) := by
  intro h
  have stop : ¬ E (P (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSPE_GHXOWC

theorem fail_SSPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (S (S t)))) := by
  intro h
  have stop : ¬ O (P (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPO_GMRE

theorem fail_SSPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (S (S t)))) := by
  intro h
  have stop : ¬ O (P (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSPO_GHMEWC

theorem fail_SSPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S (S t)))) := by
  intro h
  have stop : ¬ W (P (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPW_GMRE

theorem fail_SSPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S (S t)))) := by
  intro h
  have stop : ¬ W (P (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSP_3]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSPW_GHXRO

theorem fail_SSPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S (S t)))) := by
  intro h
  have stop : ¬ W (P (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSPW_GHMEWC

theorem fail_SSPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S (S t)))) := by
  intro h
  have stop : ¬ W (P (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSP_9]
    exact nonsquare (⟨11, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSPW_GHXOWC

theorem fail_SSPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S (S t)))) := by
  intro h
  have stop : ¬ C (P (S (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SSP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SSPC_GMRE

theorem fail_SSPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S (S t)))) := by
  intro h
  have stop : ¬ C (P (S (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SSP_3]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SSPC_GHXRO

theorem fail_SSPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S (S t)))) := by
  intro h
  have stop : ¬ C (P (S (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SSP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SSPC_GHMEWC

theorem fail_SSPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S (S t)))) := by
  intro h
  have stop : ¬ C (P (S (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SSP_9]
    exact fun h => incompatible (show R (⟨11, by decide⟩ : B) from primeCert 11 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SSPC_GHXOWC

theorem fail_SDSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D (S t)))) := by
  intro h
  have stop : ¬ G (S (S (D (S (⟨2, by decide⟩ : B))))) (S (D (S (⟨2, by decide⟩ : B)))) := beyondG (S (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSG_RE

theorem fail_SDSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D (S t)))) := by
  intro h
  have stop : ¬ G (S (S (D (S (⟨3, by decide⟩ : B))))) (S (D (S (⟨3, by decide⟩ : B)))) := beyondG (S (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDSG_RO

theorem fail_SDSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (D (S t)))) := by
  intro h
  have stop : ¬ G (S (S (D (S (⟨4, by decide⟩ : B))))) (S (D (S (⟨4, by decide⟩ : B)))) := beyondG (S (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDSG_EWC

theorem fail_SDSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (D (S t)))) := by
  intro h
  have stop : ¬ G (S (S (D (S (⟨9, by decide⟩ : B))))) (S (D (S (⟨9, by decide⟩ : B)))) := beyondG (S (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDSG_OWC

theorem fail_SDSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D (S t)))) := by
  intro h
  have stop : ¬ H (S (S (D (S (⟨2, by decide⟩ : B))))) (S (D (S (⟨2, by decide⟩ : B)))) := beyondH (S (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSH_RE

theorem fail_SDSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D (S t)))) := by
  intro h
  have stop : ¬ H (S (S (D (S (⟨3, by decide⟩ : B))))) (S (D (S (⟨3, by decide⟩ : B)))) := beyondH (S (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDSH_RO

theorem fail_SDSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (D (S t)))) := by
  intro h
  have stop : ¬ H (S (S (D (S (⟨4, by decide⟩ : B))))) (S (D (S (⟨4, by decide⟩ : B)))) := beyondH (S (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDSH_EWC

theorem fail_SDSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (D (S t)))) := by
  intro h
  have stop : ¬ H (S (S (D (S (⟨9, by decide⟩ : B))))) (S (D (S (⟨9, by decide⟩ : B)))) := beyondH (S (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDSH_OWC

theorem fail_SDSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSM_GMRE

theorem fail_SDSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDSM_GHXRO

theorem fail_SDSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 11) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDSM_GHMEWC

theorem fail_SDSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 21) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDSM_GHXOWC

theorem fail_SDSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D (S t)))) := by
  intro h
  have stop : ¬ X (S (S (D (S (⟨2, by decide⟩ : B))))) (S (D (S (⟨2, by decide⟩ : B)))) := beyondX (S (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSX_RE

theorem fail_SDSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (D (S (⟨11, by decide⟩ : B)))) := by
    rw [value_SDS_11]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) srcS_G_5_11 srcS_H_5_11 srcS_X_5_11 srcS_R_0_11 srcS_O_0_11)
#print axioms fail_SDSX_GHXRO

theorem fail_SDSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SDS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SDSX_GHMEWC

theorem fail_SDSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (D (S (⟨121, by decide⟩ : B)))) := by
    rw [value_SDS_121]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) srcS_G_5_121 srcS_H_5_121 srcS_X_5_121 srcS_O_0_121 srcS_W_0_121 srcS_C_0_121)
#print axioms fail_SDSX_GHXOWC

theorem fail_SDSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D (S t)))) := by
  intro h
  have stop : ¬ R (S (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDS_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDSR_GHXRO

theorem fail_SDSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D (S t)))) := by
  intro h
  have stop : ¬ R (S (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDS_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDSR_GHXOWC

theorem fail_SDSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (D (S t)))) := by
  intro h
  have stop : ¬ R (S (D (S (⟨16, by decide⟩ : B)))) := by
    rw [value_SDS_16]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcS_G_2_16 srcS_H_2_16 srcS_M_2_16 srcS_E_0_16 srcS_W_0_16 srcS_C_0_16)
#print axioms fail_SDSR_GHMEWC

theorem fail_SDSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D (S t)))) := by
  intro h
  have stop : ¬ E (S (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSE_GMRE

theorem fail_SDSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D (S t)))) := by
  intro h
  have stop : ¬ E (S (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDSE_GHXRO

theorem fail_SDSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D (S t)))) := by
  intro h
  have stop : ¬ E (S (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDSE_GHMEWC

theorem fail_SDSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D (S t)))) := by
  intro h
  have stop : ¬ E (S (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDSE_GHXOWC

theorem fail_SDSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (D (S t)))) := by
  intro h
  have stop : ¬ W (S (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDS_2]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSW_GMRE

theorem fail_SDSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D (S t)))) := by
  intro h
  have stop : ¬ W (S (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDS_4]
    exact nonsquare (⟨11, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDSW_GHMEWC

theorem fail_SDSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D (S t)))) := by
  intro h
  have stop : ¬ W (S (D (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SDS_5]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_2_5 srcS_H_2_5 srcS_X_2_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SDSW_GHXRO

theorem fail_SDSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D (S t)))) := by
  intro h
  have stop : ¬ W (S (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDS_9]
    exact nonsquare (⟨21, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDSW_GHXOWC

theorem fail_SDSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (D (S t)))) := by
  intro h
  have stop : ¬ C (S (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDS_2]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDSC_GMRE

theorem fail_SDSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (D (S t)))) := by
  intro h
  have stop : ¬ C (S (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDS_4]
    exact fun h => incompatible (show R (⟨11, by decide⟩ : B) from primeCert 11 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDSC_GHMEWC

theorem fail_SDSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D (S t)))) := by
  intro h
  have stop : ¬ C (S (D (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SDS_5]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_2_5 srcS_H_2_5 srcS_X_2_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SDSC_GHXRO

theorem fail_SDSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (D (S t)))) := by
  intro h
  have stop : ¬ C (S (D (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SDS_25]
    exact fun h => incompatible (show R (⟨53, by decide⟩ : B) from primeCert 53 6 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_2_25 srcS_H_2_25 srcS_X_2_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SDSC_GHXOWC

theorem fail_SDDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D (S t)))) := by
  intro h
  have stop : ¬ G (S (D (D (S (⟨2, by decide⟩ : B))))) (D (D (S (⟨2, by decide⟩ : B)))) := beyondG (D (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDG_RE

theorem fail_SDDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D (S t)))) := by
  intro h
  have stop : ¬ G (S (D (D (S (⟨3, by decide⟩ : B))))) (D (D (S (⟨3, by decide⟩ : B)))) := beyondG (D (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDDG_RO

theorem fail_SDDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (D (S t)))) := by
  intro h
  have stop : ¬ G (S (D (D (S (⟨4, by decide⟩ : B))))) (D (D (S (⟨4, by decide⟩ : B)))) := beyondG (D (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDDG_EWC

theorem fail_SDDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D (S t)))) := by
  intro h
  have stop : ¬ G (S (D (D (S (⟨9, by decide⟩ : B))))) (D (D (S (⟨9, by decide⟩ : B)))) := beyondG (D (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDDG_OWC

theorem fail_SDDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D (S t)))) := by
  intro h
  have stop : ¬ H (S (D (D (S (⟨2, by decide⟩ : B))))) (D (D (S (⟨2, by decide⟩ : B)))) := beyondH (D (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDH_RE

theorem fail_SDDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D (S t)))) := by
  intro h
  have stop : ¬ H (S (D (D (S (⟨3, by decide⟩ : B))))) (D (D (S (⟨3, by decide⟩ : B)))) := beyondH (D (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDDH_RO

theorem fail_SDDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (D (S t)))) := by
  intro h
  have stop : ¬ H (S (D (D (S (⟨4, by decide⟩ : B))))) (D (D (S (⟨4, by decide⟩ : B)))) := beyondH (D (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDDH_EWC

theorem fail_SDDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D (S t)))) := by
  intro h
  have stop : ¬ H (S (D (D (S (⟨9, by decide⟩ : B))))) (D (D (S (⟨9, by decide⟩ : B)))) := beyondH (D (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDDH_OWC

theorem fail_SDDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D (S t)))) := by
  intro h
  have stop : ¬ M (S (D (D (S (⟨2, by decide⟩ : B))))) (D (D (S (⟨2, by decide⟩ : B)))) := beyondM (D (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDM_RE

theorem fail_SDDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SDD_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 32) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SDDM_GHXRO

theorem fail_SDDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SDD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 104) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SDDM_GHXOWC

theorem fail_SDDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SDD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 148) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SDDM_GHMEWC

theorem fail_SDDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDX_GMRE

theorem fail_SDDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDDX_GHXRO

theorem fail_SDDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDDX_GHMEWC

theorem fail_SDDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDDX_GHXOWC

theorem fail_SDDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D (S t)))) := by
  intro h
  have stop : ¬ R (D (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDR_GMRE

theorem fail_SDDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D (S t)))) := by
  intro h
  have stop : ¬ R (D (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDDR_GHXRO

theorem fail_SDDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D (S t)))) := by
  intro h
  have stop : ¬ R (D (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDDR_GHMEWC

theorem fail_SDDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D (S t)))) := by
  intro h
  have stop : ¬ R (D (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDDR_GHXOWC

theorem fail_SDDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D (S t)))) := by
  intro h
  have stop : ¬ O (D (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDO_GMRE

theorem fail_SDDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D (S t)))) := by
  intro h
  have stop : ¬ O (D (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDDO_GHXRO

theorem fail_SDDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D (S t)))) := by
  intro h
  have stop : ¬ O (D (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDDO_GHMEWC

theorem fail_SDDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D (S t)))) := by
  intro h
  have stop : ¬ O (D (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDDO_GHXOWC

theorem fail_SDDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (D (S t)))) := by
  intro h
  have stop : ¬ W (D (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDD_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDDW_GMRE

theorem fail_SDDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (D (S t)))) := by
  intro h
  have stop : ¬ W (D (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDD_4]
    exact nonsquare (⟨20, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDDW_GHMEWC

theorem fail_SDDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (D (S t)))) := by
  intro h
  have stop : ¬ W (D (D (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SDD_5]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_2_5 srcS_H_2_5 srcS_X_2_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SDDW_GHXRO

theorem fail_SDDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (D (S t)))) := by
  intro h
  have stop : ¬ W (D (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDD_9]
    exact nonsquare (⟨40, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDDW_GHXOWC

theorem fail_SDQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (S (⟨2, by decide⟩ : B))))) (Q (D (S (⟨2, by decide⟩ : B)))) := beyondG (Q (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDQG_RE

theorem fail_SDQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (S (⟨3, by decide⟩ : B))))) (Q (D (S (⟨3, by decide⟩ : B)))) := beyondG (Q (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDQG_RO

theorem fail_SDQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (S (⟨4, by decide⟩ : B))))) (Q (D (S (⟨4, by decide⟩ : B)))) := beyondG (Q (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDQG_EWC

theorem fail_SDQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (S (⟨9, by decide⟩ : B))))) (Q (D (S (⟨9, by decide⟩ : B)))) := beyondG (Q (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDQG_OWC

theorem fail_SDQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (S (⟨2, by decide⟩ : B))))) (Q (D (S (⟨2, by decide⟩ : B)))) := beyondH (Q (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDQH_RE

theorem fail_SDQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (S (⟨3, by decide⟩ : B))))) (Q (D (S (⟨3, by decide⟩ : B)))) := beyondH (Q (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDQH_RO

theorem fail_SDQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (S (⟨4, by decide⟩ : B))))) (Q (D (S (⟨4, by decide⟩ : B)))) := beyondH (Q (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDQH_EWC

theorem fail_SDQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (S (⟨9, by decide⟩ : B))))) (Q (D (S (⟨9, by decide⟩ : B)))) := beyondH (Q (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDQH_OWC

theorem fail_SDQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (S (⟨2, by decide⟩ : B))))) (Q (D (S (⟨2, by decide⟩ : B)))) := beyondM (Q (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDQM_RE

theorem fail_SDQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SDQ_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 256) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SDQM_GHXRO

theorem fail_SDQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SDQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2704) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SDQM_GHXOWC

theorem fail_SDQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SDQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 5476) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SDQM_GHMEWC

theorem fail_SDQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDQX_GMRE

theorem fail_SDQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDQX_GHXRO

theorem fail_SDQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDQX_GHMEWC

theorem fail_SDQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDQX_GHXOWC

theorem fail_SDQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D (S t)))) := by
  intro h
  have stop : ¬ R (Q (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDQR_GMRE

theorem fail_SDQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D (S t)))) := by
  intro h
  have stop : ¬ R (Q (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDQR_GHXRO

theorem fail_SDQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D (S t)))) := by
  intro h
  have stop : ¬ R (Q (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDQR_GHMEWC

theorem fail_SDQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D (S t)))) := by
  intro h
  have stop : ¬ R (Q (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDQR_GHXOWC

theorem fail_SDQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D (S t)))) := by
  intro h
  have stop : ¬ O (Q (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDQO_GMRE

theorem fail_SDQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D (S t)))) := by
  intro h
  have stop : ¬ O (Q (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDQO_GHXRO

theorem fail_SDQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D (S t)))) := by
  intro h
  have stop : ¬ O (Q (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDQO_GHMEWC

theorem fail_SDQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D (S t)))) := by
  intro h
  have stop : ¬ O (Q (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDQO_GHXOWC

theorem fail_SDFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D (S t)))) := by
  intro h
  have stop : ¬ G (S (F (D (S (⟨2, by decide⟩ : B))))) (F (D (S (⟨2, by decide⟩ : B)))) := beyondG (F (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFG_RE

theorem fail_SDFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D (S t)))) := by
  intro h
  have stop : ¬ G (S (F (D (S (⟨3, by decide⟩ : B))))) (F (D (S (⟨3, by decide⟩ : B)))) := beyondG (F (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFG_RO

theorem fail_SDFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D (S t)))) := by
  intro h
  have stop : ¬ G (S (F (D (S (⟨4, by decide⟩ : B))))) (F (D (S (⟨4, by decide⟩ : B)))) := beyondG (F (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFG_EWC

theorem fail_SDFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D (S t)))) := by
  intro h
  have stop : ¬ G (S (F (D (S (⟨9, by decide⟩ : B))))) (F (D (S (⟨9, by decide⟩ : B)))) := beyondG (F (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFG_OWC

theorem fail_SDFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D (S t)))) := by
  intro h
  have stop : ¬ H (S (F (D (S (⟨2, by decide⟩ : B))))) (F (D (S (⟨2, by decide⟩ : B)))) := beyondH (F (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFH_RE

theorem fail_SDFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D (S t)))) := by
  intro h
  have stop : ¬ H (S (F (D (S (⟨3, by decide⟩ : B))))) (F (D (S (⟨3, by decide⟩ : B)))) := beyondH (F (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFH_RO

theorem fail_SDFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D (S t)))) := by
  intro h
  have stop : ¬ H (S (F (D (S (⟨4, by decide⟩ : B))))) (F (D (S (⟨4, by decide⟩ : B)))) := beyondH (F (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFH_EWC

theorem fail_SDFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D (S t)))) := by
  intro h
  have stop : ¬ H (S (F (D (S (⟨9, by decide⟩ : B))))) (F (D (S (⟨9, by decide⟩ : B)))) := beyondH (F (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFH_OWC

theorem fail_SDFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D (S t)))) := by
  intro h
  have stop : ¬ M (S (F (D (S (⟨2, by decide⟩ : B))))) (F (D (S (⟨2, by decide⟩ : B)))) := beyondM (F (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFM_RE

theorem fail_SDFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D (S t)))) := by
  intro h
  have stop : ¬ M (S (F (D (S (⟨3, by decide⟩ : B))))) (F (D (S (⟨3, by decide⟩ : B)))) := beyondM (F (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFM_RO

theorem fail_SDFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (D (S t)))) := by
  intro h
  have stop : ¬ M (S (F (D (S (⟨4, by decide⟩ : B))))) (F (D (S (⟨4, by decide⟩ : B)))) := beyondM (F (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFM_EWC

theorem fail_SDFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (D (S t)))) := by
  intro h
  have stop : ¬ M (S (F (D (S (⟨9, by decide⟩ : B))))) (F (D (S (⟨9, by decide⟩ : B)))) := beyondM (F (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFM_OWC

theorem fail_SDFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFX_GMRE

theorem fail_SDFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFX_GHXRO

theorem fail_SDFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFX_GHMEWC

theorem fail_SDFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFX_GHXOWC

theorem fail_SDFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D (S t)))) := by
  intro h
  have stop : ¬ R (F (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFR_GMRE

theorem fail_SDFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D (S t)))) := by
  intro h
  have stop : ¬ R (F (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFR_GHXRO

theorem fail_SDFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D (S t)))) := by
  intro h
  have stop : ¬ R (F (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFR_GHMEWC

theorem fail_SDFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D (S t)))) := by
  intro h
  have stop : ¬ R (F (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFR_GHXOWC

theorem fail_SDFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D (S t)))) := by
  intro h
  have stop : ¬ O (F (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFO_GMRE

theorem fail_SDFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D (S t)))) := by
  intro h
  have stop : ¬ O (F (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFO_GHXRO

theorem fail_SDFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D (S t)))) := by
  intro h
  have stop : ¬ O (F (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFO_GHMEWC

theorem fail_SDFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D (S t)))) := by
  intro h
  have stop : ¬ O (F (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFO_GHXOWC

theorem fail_SDFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D (S t)))) := by
  intro h
  have stop : ¬ W (F (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDF_2]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDFW_GMRE

theorem fail_SDFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D (S t)))) := by
  intro h
  have stop : ¬ W (F (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDF_3]
    exact nonsquare (⟨40320, by decide⟩ : B) 200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDFW_GHXRO

theorem fail_SDFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D (S t)))) := by
  intro h
  have stop : ¬ W (F (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDF_4]
    exact nonsquare (⟨3628800, by decide⟩ : B) 1904 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDFW_GHMEWC

theorem fail_SDFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (D (S t)))) := by
  intro h
  have stop : ¬ W (F (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDF_9]
    exact nonsquare (⟨2432902008176640000, by decide⟩ : B) 1559776268 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDFW_GHXOWC

theorem fail_SDLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D (S t)))) := by
  intro h
  have stop : ¬ G (S (L (D (S (⟨2, by decide⟩ : B))))) (L (D (S (⟨2, by decide⟩ : B)))) := beyondG (L (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLG_RE

theorem fail_SDLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D (S t)))) := by
  intro h
  have stop : ¬ G (S (L (D (S (⟨3, by decide⟩ : B))))) (L (D (S (⟨3, by decide⟩ : B)))) := beyondG (L (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLG_RO

theorem fail_SDLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D (S t)))) := by
  intro h
  have stop : ¬ G (S (L (D (S (⟨4, by decide⟩ : B))))) (L (D (S (⟨4, by decide⟩ : B)))) := beyondG (L (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLG_EWC

theorem fail_SDLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D (S t)))) := by
  intro h
  have stop : ¬ G (S (L (D (S (⟨9, by decide⟩ : B))))) (L (D (S (⟨9, by decide⟩ : B)))) := beyondG (L (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLG_OWC

theorem fail_SDLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D (S t)))) := by
  intro h
  have stop : ¬ H (S (L (D (S (⟨2, by decide⟩ : B))))) (L (D (S (⟨2, by decide⟩ : B)))) := beyondH (L (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLH_RE

theorem fail_SDLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D (S t)))) := by
  intro h
  have stop : ¬ H (S (L (D (S (⟨3, by decide⟩ : B))))) (L (D (S (⟨3, by decide⟩ : B)))) := beyondH (L (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLH_RO

theorem fail_SDLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D (S t)))) := by
  intro h
  have stop : ¬ H (S (L (D (S (⟨4, by decide⟩ : B))))) (L (D (S (⟨4, by decide⟩ : B)))) := beyondH (L (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLH_EWC

theorem fail_SDLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D (S t)))) := by
  intro h
  have stop : ¬ H (S (L (D (S (⟨9, by decide⟩ : B))))) (L (D (S (⟨9, by decide⟩ : B)))) := beyondH (L (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLH_OWC

theorem fail_SDLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D (S t)))) := by
  intro h
  have stop : ¬ M (S (L (D (S (⟨2, by decide⟩ : B))))) (L (D (S (⟨2, by decide⟩ : B)))) := beyondM (L (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLM_RE

theorem fail_SDLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D (S t)))) := by
  intro h
  have stop : ¬ M (S (L (D (S (⟨3, by decide⟩ : B))))) (L (D (S (⟨3, by decide⟩ : B)))) := beyondM (L (D (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLM_RO

theorem fail_SDLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (D (S t)))) := by
  intro h
  have stop : ¬ M (S (L (D (S (⟨4, by decide⟩ : B))))) (L (D (S (⟨4, by decide⟩ : B)))) := beyondM (L (D (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLM_EWC

theorem fail_SDLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (D (S t)))) := by
  intro h
  have stop : ¬ M (S (L (D (S (⟨9, by decide⟩ : B))))) (L (D (S (⟨9, by decide⟩ : B)))) := beyondM (L (D (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLM_OWC

theorem fail_SDLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLX_GMRE

theorem fail_SDLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLX_GHXRO

theorem fail_SDLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLX_GHMEWC

theorem fail_SDLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLX_GHXOWC

theorem fail_SDLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D (S t)))) := by
  intro h
  have stop : ¬ R (L (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLR_GMRE

theorem fail_SDLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D (S t)))) := by
  intro h
  have stop : ¬ R (L (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLR_GHXRO

theorem fail_SDLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D (S t)))) := by
  intro h
  have stop : ¬ R (L (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLR_GHMEWC

theorem fail_SDLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D (S t)))) := by
  intro h
  have stop : ¬ R (L (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLR_GHXOWC

theorem fail_SDLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D (S t)))) := by
  intro h
  have stop : ¬ O (L (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLO_GMRE

theorem fail_SDLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D (S t)))) := by
  intro h
  have stop : ¬ O (L (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLO_GHXRO

theorem fail_SDLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D (S t)))) := by
  intro h
  have stop : ¬ O (L (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLO_GHMEWC

theorem fail_SDLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D (S t)))) := by
  intro h
  have stop : ¬ O (L (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLO_GHXOWC

theorem fail_SDLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D (S t)))) := by
  intro h
  have stop : ¬ W (L (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDL_2]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDLW_GMRE

theorem fail_SDLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D (S t)))) := by
  intro h
  have stop : ¬ W (L (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDL_3]
    exact nonsquare (⟨840, by decide⟩ : B) 28 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDLW_GHXRO

theorem fail_SDLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D (S t)))) := by
  intro h
  have stop : ¬ W (L (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDL_4]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDLW_GHMEWC

theorem fail_SDLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (D (S t)))) := by
  intro h
  have stop : ¬ W (L (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDL_9]
    exact nonsquare (⟨232792560, by decide⟩ : B) 15257 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDLW_GHXOWC

theorem fail_SDPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D (S t)))) := by
  intro h
  have stop : ¬ G (S (P (D (S (⟨2, by decide⟩ : B))))) (P (D (S (⟨2, by decide⟩ : B)))) := beyondG (P (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPG_RE

theorem fail_SDPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SDP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SDPG_GHXRO

theorem fail_SDPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SDP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SDPG_GHXOWC

theorem fail_SDPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SDP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SDPG_GHMEWC

theorem fail_SDPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPH_GMRE

theorem fail_SDPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDPH_GHXRO

theorem fail_SDPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDPH_GHMEWC

theorem fail_SDPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDPH_GHXOWC

theorem fail_SDPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D (S t)))) := by
  intro h
  have stop : ¬ M (S (P (D (S (⟨2, by decide⟩ : B))))) (P (D (S (⟨2, by decide⟩ : B)))) := beyondM (P (D (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPM_RE

theorem fail_SDPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SDP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SDPM_GHXRO

theorem fail_SDPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SDP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SDPM_GHXOWC

theorem fail_SDPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SDP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SDPM_GHMEWC

theorem fail_SDPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPX_GMRE

theorem fail_SDPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDPX_GHXRO

theorem fail_SDPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDPX_GHMEWC

theorem fail_SDPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDPX_GHXOWC

theorem fail_SDPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D (S t)))) := by
  intro h
  have stop : ¬ O (P (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPO_GMRE

theorem fail_SDPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D (S t)))) := by
  intro h
  have stop : ¬ O (P (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDPO_GHXRO

theorem fail_SDPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D (S t)))) := by
  intro h
  have stop : ¬ O (P (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDPO_GHMEWC

theorem fail_SDPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D (S t)))) := by
  intro h
  have stop : ¬ O (P (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDPO_GHXOWC

theorem fail_SDPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D (S t)))) := by
  intro h
  have stop : ¬ W (P (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPW_GMRE

theorem fail_SDPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D (S t)))) := by
  intro h
  have stop : ¬ W (P (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDPW_GHXRO

theorem fail_SDPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D (S t)))) := by
  intro h
  have stop : ¬ W (P (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDPW_GHMEWC

theorem fail_SDPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D (S t)))) := by
  intro h
  have stop : ¬ W (P (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDPW_GHXOWC

theorem fail_SDPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D (S t)))) := by
  intro h
  have stop : ¬ C (P (D (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SDP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SDPC_GMRE

theorem fail_SDPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D (S t)))) := by
  intro h
  have stop : ¬ C (P (D (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SDP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SDPC_GHXRO

theorem fail_SDPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D (S t)))) := by
  intro h
  have stop : ¬ C (P (D (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SDP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SDPC_GHMEWC

theorem fail_SDPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D (S t)))) := by
  intro h
  have stop : ¬ C (P (D (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SDP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SDPC_GHXOWC

theorem fail_SQSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (S (⟨2, by decide⟩ : B))))) (S (Q (S (⟨2, by decide⟩ : B)))) := beyondG (S (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSG_RE

theorem fail_SQSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (S (⟨3, by decide⟩ : B))))) (S (Q (S (⟨3, by decide⟩ : B)))) := beyondG (S (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQSG_RO

theorem fail_SQSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (S (⟨4, by decide⟩ : B))))) (S (Q (S (⟨4, by decide⟩ : B)))) := beyondG (S (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQSG_EWC

theorem fail_SQSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (S (⟨9, by decide⟩ : B))))) (S (Q (S (⟨9, by decide⟩ : B)))) := beyondG (S (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQSG_OWC

theorem fail_SQSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (S (⟨2, by decide⟩ : B))))) (S (Q (S (⟨2, by decide⟩ : B)))) := beyondH (S (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSH_RE

theorem fail_SQSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (S (⟨3, by decide⟩ : B))))) (S (Q (S (⟨3, by decide⟩ : B)))) := beyondH (S (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQSH_RO

theorem fail_SQSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (S (⟨4, by decide⟩ : B))))) (S (Q (S (⟨4, by decide⟩ : B)))) := beyondH (S (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQSH_EWC

theorem fail_SQSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (S (⟨9, by decide⟩ : B))))) (S (Q (S (⟨9, by decide⟩ : B)))) := beyondH (S (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQSH_OWC

theorem fail_SQSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (S (Q (S (⟨2, by decide⟩ : B))))) (S (Q (S (⟨2, by decide⟩ : B)))) := beyondM (S (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSM_RE

theorem fail_SQSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 17) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQSM_GHXRO

theorem fail_SQSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 101) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQSM_GHXOWC

theorem fail_SQSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SQS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1370) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SQSM_GHMEWC

theorem fail_SQSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSX_GMRE

theorem fail_SQSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQSX_GHMEWC

theorem fail_SQSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (Q (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SQS_7]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_5_7 srcS_H_5_7 srcS_X_5_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SQSX_GHXRO

theorem fail_SQSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (Q (S (⟨121, by decide⟩ : B)))) := by
    rw [value_SQS_121]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) srcS_G_5_121 srcS_H_5_121 srcS_X_5_121 srcS_O_0_121 srcS_W_0_121 srcS_C_0_121)
#print axioms fail_SQSX_GHXOWC

theorem fail_SQSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (Q (S t)))) := by
  intro h
  have stop : ¬ R (S (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSR_GMRE

theorem fail_SQSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (Q (S t)))) := by
  intro h
  have stop : ¬ R (S (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQSR_GHMEWC

theorem fail_SQSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q (S t)))) := by
  intro h
  have stop : ¬ R (S (Q (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SQS_7]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_2_7 srcS_H_2_7 srcS_X_2_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SQSR_GHXRO

theorem fail_SQSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q (S t)))) := by
  intro h
  have stop : ¬ R (S (Q (S (⟨49, by decide⟩ : B)))) := by
    rw [value_SQS_49]
    exact fun h => incompatible h ⟨41, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) srcS_G_2_49 srcS_H_2_49 srcS_X_2_49 srcS_O_0_49 srcS_W_0_49 srcS_C_0_49)
#print axioms fail_SQSR_GHXOWC

theorem fail_SQSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (Q (S t)))) := by
  intro h
  have stop : ¬ E (S (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQSE_GHXRO

theorem fail_SQSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (Q (S t)))) := by
  intro h
  have stop : ¬ E (S (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQSE_GHXOWC

theorem fail_SQSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (Q (S t)))) := by
  intro h
  have stop : ¬ O (S (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSO_GMRE

theorem fail_SQSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (Q (S t)))) := by
  intro h
  have stop : ¬ O (S (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQSO_GHMEWC

theorem fail_SQSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q (S t)))) := by
  intro h
  have stop : ¬ W (S (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQS_2]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQSW_GMRE

theorem fail_SQSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q (S t)))) := by
  intro h
  have stop : ¬ W (S (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQS_3]
    exact nonsquare (⟨17, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQSW_GHXRO

theorem fail_SQSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q (S t)))) := by
  intro h
  have stop : ¬ W (S (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQS_4]
    exact nonsquare (⟨26, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQSW_GHMEWC

theorem fail_SQSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q (S t)))) := by
  intro h
  have stop : ¬ W (S (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQS_9]
    exact nonsquare (⟨101, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQSW_GHXOWC

theorem fail_SQSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (Q (S t)))) := by
  intro h
  have stop : ¬ C (S (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQS_3]
    exact fun h => incompatible (show R (⟨17, by decide⟩ : B) from primeCert 17 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQSC_GHXRO

theorem fail_SQSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (Q (S t)))) := by
  intro h
  have stop : ¬ C (S (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQS_9]
    exact fun h => incompatible (show R (⟨101, by decide⟩ : B) from primeCert 101 9 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQSC_GHXOWC

theorem fail_SQDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (S (⟨2, by decide⟩ : B))))) (D (Q (S (⟨2, by decide⟩ : B)))) := beyondG (D (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDG_RE

theorem fail_SQDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (S (⟨3, by decide⟩ : B))))) (D (Q (S (⟨3, by decide⟩ : B)))) := beyondG (D (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQDG_RO

theorem fail_SQDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (S (⟨4, by decide⟩ : B))))) (D (Q (S (⟨4, by decide⟩ : B)))) := beyondG (D (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQDG_EWC

theorem fail_SQDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (S (⟨9, by decide⟩ : B))))) (D (Q (S (⟨9, by decide⟩ : B)))) := beyondG (D (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQDG_OWC

theorem fail_SQDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (S (⟨2, by decide⟩ : B))))) (D (Q (S (⟨2, by decide⟩ : B)))) := beyondH (D (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDH_RE

theorem fail_SQDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (S (⟨3, by decide⟩ : B))))) (D (Q (S (⟨3, by decide⟩ : B)))) := beyondH (D (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQDH_RO

theorem fail_SQDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (S (⟨4, by decide⟩ : B))))) (D (Q (S (⟨4, by decide⟩ : B)))) := beyondH (D (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQDH_EWC

theorem fail_SQDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (S (⟨9, by decide⟩ : B))))) (D (Q (S (⟨9, by decide⟩ : B)))) := beyondH (D (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQDH_OWC

theorem fail_SQDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (S (⟨2, by decide⟩ : B))))) (D (Q (S (⟨2, by decide⟩ : B)))) := beyondM (D (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDM_RE

theorem fail_SQDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SQD_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 128) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SQDM_GHXRO

theorem fail_SQDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SQD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1352) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SQDM_GHXOWC

theorem fail_SQDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SQD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2738) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SQDM_GHMEWC

theorem fail_SQDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDX_GMRE

theorem fail_SQDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQDX_GHXRO

theorem fail_SQDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQDX_GHMEWC

theorem fail_SQDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQDX_GHXOWC

theorem fail_SQDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q (S t)))) := by
  intro h
  have stop : ¬ R (D (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDR_GMRE

theorem fail_SQDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q (S t)))) := by
  intro h
  have stop : ¬ R (D (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQDR_GHXRO

theorem fail_SQDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q (S t)))) := by
  intro h
  have stop : ¬ R (D (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQDR_GHMEWC

theorem fail_SQDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q (S t)))) := by
  intro h
  have stop : ¬ R (D (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQDR_GHXOWC

theorem fail_SQDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q (S t)))) := by
  intro h
  have stop : ¬ O (D (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDO_GMRE

theorem fail_SQDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q (S t)))) := by
  intro h
  have stop : ¬ O (D (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQDO_GHXRO

theorem fail_SQDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q (S t)))) := by
  intro h
  have stop : ¬ O (D (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQDO_GHMEWC

theorem fail_SQDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q (S t)))) := by
  intro h
  have stop : ¬ O (D (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQDO_GHXOWC

theorem fail_SQDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q (S t)))) := by
  intro h
  have stop : ¬ W (D (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQD_2]
    exact nonsquare (⟨18, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQDW_GMRE

theorem fail_SQDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q (S t)))) := by
  intro h
  have stop : ¬ W (D (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQD_3]
    exact nonsquare (⟨32, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQDW_GHXRO

theorem fail_SQDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q (S t)))) := by
  intro h
  have stop : ¬ W (D (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQD_4]
    exact nonsquare (⟨50, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQDW_GHMEWC

theorem fail_SQDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q (S t)))) := by
  intro h
  have stop : ¬ W (D (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQD_9]
    exact nonsquare (⟨200, by decide⟩ : B) 14 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQDW_GHXOWC

theorem fail_SQQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (S (⟨2, by decide⟩ : B))))) (Q (Q (S (⟨2, by decide⟩ : B)))) := beyondG (Q (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQQG_RE

theorem fail_SQQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (S (⟨3, by decide⟩ : B))))) (Q (Q (S (⟨3, by decide⟩ : B)))) := beyondG (Q (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQQG_RO

theorem fail_SQQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (S (⟨4, by decide⟩ : B))))) (Q (Q (S (⟨4, by decide⟩ : B)))) := beyondG (Q (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQQG_EWC

theorem fail_SQQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (S (⟨9, by decide⟩ : B))))) (Q (Q (S (⟨9, by decide⟩ : B)))) := beyondG (Q (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQQG_OWC

theorem fail_SQQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (S (⟨2, by decide⟩ : B))))) (Q (Q (S (⟨2, by decide⟩ : B)))) := beyondH (Q (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQQH_RE

theorem fail_SQQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (S (⟨3, by decide⟩ : B))))) (Q (Q (S (⟨3, by decide⟩ : B)))) := beyondH (Q (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQQH_RO

theorem fail_SQQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (S (⟨4, by decide⟩ : B))))) (Q (Q (S (⟨4, by decide⟩ : B)))) := beyondH (Q (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQQH_EWC

theorem fail_SQQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (S (⟨9, by decide⟩ : B))))) (Q (Q (S (⟨9, by decide⟩ : B)))) := beyondH (Q (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQQH_OWC

theorem fail_SQQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 81) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQQM_GMRE

theorem fail_SQQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 625) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQQM_GHMEWC

theorem fail_SQQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SQQ_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4096) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_3_7 srcS_H_3_7 srcS_X_3_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SQQM_GHXRO

theorem fail_SQQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SQQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 456976) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SQQM_GHXOWC

theorem fail_SQQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ X (S (Q (Q (S (⟨2, by decide⟩ : B))))) (Q (Q (S (⟨2, by decide⟩ : B)))) := beyondX (Q (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQQX_RE

theorem fail_SQQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQQX_GHXRO

theorem fail_SQQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQQX_GHXOWC

theorem fail_SQQX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (Q (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (Q (Q (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SQQ_64]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_5_64 srcS_H_5_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SQQX_GHEWC

theorem fail_SQQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q (S t)))) := by
  intro h
  have stop : ¬ R (Q (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQQ_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQQR_GMRE

theorem fail_SQQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q (S t)))) := by
  intro h
  have stop : ¬ R (Q (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQQR_GHXRO

theorem fail_SQQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q (S t)))) := by
  intro h
  have stop : ¬ R (Q (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQQ_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQQR_GHMEWC

theorem fail_SQQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q (S t)))) := by
  intro h
  have stop : ¬ R (Q (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQQR_GHXOWC

theorem fail_SQQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (Q (S t)))) := by
  intro h
  have stop : ¬ E (Q (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQQE_GMRE

theorem fail_SQQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (Q (S t)))) := by
  intro h
  have stop : ¬ E (Q (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQQE_GHMEWC

theorem fail_SQQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (Q (S t)))) := by
  intro h
  have stop : ¬ O (Q (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQQO_GHXRO

theorem fail_SQQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (Q (S t)))) := by
  intro h
  have stop : ¬ O (Q (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQQO_GHXOWC

theorem fail_SQFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (S (⟨2, by decide⟩ : B))))) (F (Q (S (⟨2, by decide⟩ : B)))) := beyondG (F (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFG_RE

theorem fail_SQFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (S (⟨3, by decide⟩ : B))))) (F (Q (S (⟨3, by decide⟩ : B)))) := beyondG (F (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFG_RO

theorem fail_SQFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (S (⟨4, by decide⟩ : B))))) (F (Q (S (⟨4, by decide⟩ : B)))) := beyondG (F (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFG_EWC

theorem fail_SQFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (S (⟨9, by decide⟩ : B))))) (F (Q (S (⟨9, by decide⟩ : B)))) := beyondG (F (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQFG_OWC

theorem fail_SQFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (S (⟨2, by decide⟩ : B))))) (F (Q (S (⟨2, by decide⟩ : B)))) := beyondH (F (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFH_RE

theorem fail_SQFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (S (⟨3, by decide⟩ : B))))) (F (Q (S (⟨3, by decide⟩ : B)))) := beyondH (F (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFH_RO

theorem fail_SQFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (S (⟨4, by decide⟩ : B))))) (F (Q (S (⟨4, by decide⟩ : B)))) := beyondH (F (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFH_EWC

theorem fail_SQFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (S (⟨9, by decide⟩ : B))))) (F (Q (S (⟨9, by decide⟩ : B)))) := beyondH (F (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQFH_OWC

theorem fail_SQFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (S (⟨2, by decide⟩ : B))))) (F (Q (S (⟨2, by decide⟩ : B)))) := beyondM (F (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFM_RE

theorem fail_SQFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (S (⟨3, by decide⟩ : B))))) (F (Q (S (⟨3, by decide⟩ : B)))) := beyondM (F (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFM_RO

theorem fail_SQFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (S (⟨4, by decide⟩ : B))))) (F (Q (S (⟨4, by decide⟩ : B)))) := beyondM (F (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFM_EWC

theorem fail_SQFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (S (⟨9, by decide⟩ : B))))) (F (Q (S (⟨9, by decide⟩ : B)))) := beyondM (F (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQFM_OWC

theorem fail_SQFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFX_GMRE

theorem fail_SQFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFX_GHXRO

theorem fail_SQFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFX_GHMEWC

theorem fail_SQFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (Q (S t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (S (⟨9, by decide⟩ : B))))) (F (Q (S (⟨9, by decide⟩ : B)))) := beyondX (F (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQFX_OWC

theorem fail_SQFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q (S t)))) := by
  intro h
  have stop : ¬ R (F (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFR_GMRE

theorem fail_SQFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q (S t)))) := by
  intro h
  have stop : ¬ R (F (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFR_GHXRO

theorem fail_SQFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q (S t)))) := by
  intro h
  have stop : ¬ R (F (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFR_GHMEWC

theorem fail_SQFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q (S t)))) := by
  intro h
  have stop : ¬ O (F (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFO_GMRE

theorem fail_SQFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q (S t)))) := by
  intro h
  have stop : ¬ O (F (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFO_GHXRO

theorem fail_SQFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q (S t)))) := by
  intro h
  have stop : ¬ O (F (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFO_GHMEWC

theorem fail_SQFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q (S t)))) := by
  intro h
  have stop : ¬ W (F (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQF_2]
    exact nonsquare (⟨362880, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQFW_GMRE

theorem fail_SQFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q (S t)))) := by
  intro h
  have stop : ¬ W (F (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQF_3]
    exact nonsquare (⟨20922789888000, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQFW_GHXRO

theorem fail_SQFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q (S t)))) := by
  intro h
  have stop : ¬ W (F (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQF_4]
    exact nonsquare (⟨15511210043330985984000000, by decide⟩ : B) 3938427356614 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQFW_GHMEWC

theorem fail_SQLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (S (⟨2, by decide⟩ : B))))) (L (Q (S (⟨2, by decide⟩ : B)))) := beyondG (L (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLG_RE

theorem fail_SQLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (S (⟨3, by decide⟩ : B))))) (L (Q (S (⟨3, by decide⟩ : B)))) := beyondG (L (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLG_RO

theorem fail_SQLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (S (⟨4, by decide⟩ : B))))) (L (Q (S (⟨4, by decide⟩ : B)))) := beyondG (L (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLG_EWC

theorem fail_SQLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (S (⟨9, by decide⟩ : B))))) (L (Q (S (⟨9, by decide⟩ : B)))) := beyondG (L (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQLG_OWC

theorem fail_SQLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (S (⟨2, by decide⟩ : B))))) (L (Q (S (⟨2, by decide⟩ : B)))) := beyondH (L (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLH_RE

theorem fail_SQLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (S (⟨3, by decide⟩ : B))))) (L (Q (S (⟨3, by decide⟩ : B)))) := beyondH (L (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLH_RO

theorem fail_SQLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (S (⟨4, by decide⟩ : B))))) (L (Q (S (⟨4, by decide⟩ : B)))) := beyondH (L (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLH_EWC

theorem fail_SQLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (S (⟨9, by decide⟩ : B))))) (L (Q (S (⟨9, by decide⟩ : B)))) := beyondH (L (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQLH_OWC

theorem fail_SQLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (S (⟨2, by decide⟩ : B))))) (L (Q (S (⟨2, by decide⟩ : B)))) := beyondM (L (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLM_RE

theorem fail_SQLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (S (⟨3, by decide⟩ : B))))) (L (Q (S (⟨3, by decide⟩ : B)))) := beyondM (L (Q (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLM_RO

theorem fail_SQLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (S (⟨4, by decide⟩ : B))))) (L (Q (S (⟨4, by decide⟩ : B)))) := beyondM (L (Q (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLM_EWC

theorem fail_SQLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q (S t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (S (⟨9, by decide⟩ : B))))) (L (Q (S (⟨9, by decide⟩ : B)))) := beyondM (L (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQLM_OWC

theorem fail_SQLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLX_GMRE

theorem fail_SQLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLX_GHXRO

theorem fail_SQLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLX_GHMEWC

theorem fail_SQLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (Q (S t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (S (⟨9, by decide⟩ : B))))) (L (Q (S (⟨9, by decide⟩ : B)))) := beyondX (L (Q (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQLX_OWC

theorem fail_SQLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q (S t)))) := by
  intro h
  have stop : ¬ R (L (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLR_GMRE

theorem fail_SQLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q (S t)))) := by
  intro h
  have stop : ¬ R (L (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLR_GHXRO

theorem fail_SQLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q (S t)))) := by
  intro h
  have stop : ¬ R (L (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLR_GHMEWC

theorem fail_SQLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q (S t)))) := by
  intro h
  have stop : ¬ O (L (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLO_GMRE

theorem fail_SQLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q (S t)))) := by
  intro h
  have stop : ¬ O (L (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLO_GHXRO

theorem fail_SQLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q (S t)))) := by
  intro h
  have stop : ¬ O (L (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLO_GHMEWC

theorem fail_SQLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q (S t)))) := by
  intro h
  have stop : ¬ W (L (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQL_2]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQLW_GMRE

theorem fail_SQLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q (S t)))) := by
  intro h
  have stop : ¬ W (L (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQL_3]
    exact nonsquare (⟨720720, by decide⟩ : B) 848 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQLW_GHXRO

theorem fail_SQLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q (S t)))) := by
  intro h
  have stop : ¬ W (L (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQL_4]
    exact nonsquare (⟨26771144400, by decide⟩ : B) 163618 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQLW_GHMEWC

theorem fail_SQPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q (S t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (S (⟨2, by decide⟩ : B))))) (P (Q (S (⟨2, by decide⟩ : B)))) := beyondG (P (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPG_RE

theorem fail_SQPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (Q (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SQP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SQPG_GHXRO

theorem fail_SQPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (Q (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SQP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SQPG_GHXOWC

theorem fail_SQPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (Q (S t)))) := by
  intro h
  have stop : ¬ G (⟨6, by decide⟩ : B) (P (Q (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SQP_64]
    exact by unfold G; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_6_64 srcS_H_6_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SQPG_GHEWC

theorem fail_SQPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (Q (S t)))) := by
  intro h
  have stop : ¬ H (S (P (Q (S (⟨2, by decide⟩ : B))))) (P (Q (S (⟨2, by decide⟩ : B)))) := beyondH (P (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPH_RE

theorem fail_SQPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (Q (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQPH_GHXRO

theorem fail_SQPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (Q (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQPH_GHXOWC

theorem fail_SQPH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (P (Q (S t)))) := by
  intro h
  have stop : ¬ H (⟨5, by decide⟩ : B) (P (Q (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SQP_64]
    exact by unfold H; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_5_64 srcS_H_5_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SQPH_GHEWC

theorem fail_SQPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPM_GMRE

theorem fail_SQPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQPM_GHMEWC

theorem fail_SQPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SQP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SQPM_GHXRO

theorem fail_SQPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SQP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SQPM_GHXOWC

theorem fail_SQPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (Q (S t)))) := by
  intro h
  have stop : ¬ X (S (P (Q (S (⟨2, by decide⟩ : B))))) (P (Q (S (⟨2, by decide⟩ : B)))) := beyondX (P (Q (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPX_RE

theorem fail_SQPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQPX_GHXRO

theorem fail_SQPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQPX_GHXOWC

theorem fail_SQPX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (P (Q (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (P (Q (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SQP_64]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_5_64 srcS_H_5_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SQPX_GHEWC

theorem fail_SQPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (Q (S t)))) := by
  intro h
  have stop : ¬ E (P (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPE_GMRE

theorem fail_SQPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (Q (S t)))) := by
  intro h
  have stop : ¬ E (P (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQPE_GHMEWC

theorem fail_SQPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (Q (S t)))) := by
  intro h
  have stop : ¬ O (P (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQPO_GHXRO

theorem fail_SQPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (Q (S t)))) := by
  intro h
  have stop : ¬ O (P (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQPO_GHXOWC

theorem fail_SQPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q (S t)))) := by
  intro h
  have stop : ¬ W (P (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQP_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPW_GMRE

theorem fail_SQPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q (S t)))) := by
  intro h
  have stop : ¬ W (P (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQPW_GHXRO

theorem fail_SQPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q (S t)))) := by
  intro h
  have stop : ¬ W (P (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQP_4]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQPW_GHMEWC

theorem fail_SQPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q (S t)))) := by
  intro h
  have stop : ¬ W (P (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQPW_GHXOWC

theorem fail_SQPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q (S t)))) := by
  intro h
  have stop : ¬ C (P (Q (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SQP_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SQPC_GMRE

theorem fail_SQPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q (S t)))) := by
  intro h
  have stop : ¬ C (P (Q (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SQP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SQPC_GHXRO

theorem fail_SQPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q (S t)))) := by
  intro h
  have stop : ¬ C (P (Q (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SQP_4]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SQPC_GHMEWC

theorem fail_SQPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q (S t)))) := by
  intro h
  have stop : ¬ C (P (Q (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SQP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SQPC_GHXOWC

theorem fail_SFSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F (S t)))) := by
  intro h
  have stop : ¬ G (S (S (F (S (⟨2, by decide⟩ : B))))) (S (F (S (⟨2, by decide⟩ : B)))) := beyondG (S (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSG_RE

theorem fail_SFSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F (S t)))) := by
  intro h
  have stop : ¬ G (S (S (F (S (⟨3, by decide⟩ : B))))) (S (F (S (⟨3, by decide⟩ : B)))) := beyondG (S (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFSG_RO

theorem fail_SFSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (F (S t)))) := by
  intro h
  have stop : ¬ G (S (S (F (S (⟨4, by decide⟩ : B))))) (S (F (S (⟨4, by decide⟩ : B)))) := beyondG (S (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFSG_EWC

theorem fail_SFSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (F (S t)))) := by
  intro h
  have stop : ¬ G (S (S (F (S (⟨9, by decide⟩ : B))))) (S (F (S (⟨9, by decide⟩ : B)))) := beyondG (S (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSG_OWC

theorem fail_SFSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F (S t)))) := by
  intro h
  have stop : ¬ H (S (S (F (S (⟨2, by decide⟩ : B))))) (S (F (S (⟨2, by decide⟩ : B)))) := beyondH (S (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSH_RE

theorem fail_SFSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F (S t)))) := by
  intro h
  have stop : ¬ H (S (S (F (S (⟨3, by decide⟩ : B))))) (S (F (S (⟨3, by decide⟩ : B)))) := beyondH (S (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFSH_RO

theorem fail_SFSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (F (S t)))) := by
  intro h
  have stop : ¬ H (S (S (F (S (⟨4, by decide⟩ : B))))) (S (F (S (⟨4, by decide⟩ : B)))) := beyondH (S (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFSH_EWC

theorem fail_SFSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (F (S t)))) := by
  intro h
  have stop : ¬ H (S (S (F (S (⟨9, by decide⟩ : B))))) (S (F (S (⟨9, by decide⟩ : B)))) := beyondH (S (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSH_OWC

theorem fail_SFSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSM_GMRE

theorem fail_SFSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFSM_GHXRO

theorem fail_SFSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 121) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFSM_GHMEWC

theorem fail_SFSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3628801) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSM_GHXOWC

theorem fail_SFSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F (S t)))) := by
  intro h
  have stop : ¬ X (S (S (F (S (⟨2, by decide⟩ : B))))) (S (F (S (⟨2, by decide⟩ : B)))) := beyondX (S (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSX_RE

theorem fail_SFSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F (S t)))) := by
  intro h
  have stop : ¬ X (S (S (F (S (⟨3, by decide⟩ : B))))) (S (F (S (⟨3, by decide⟩ : B)))) := beyondX (S (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFSX_RO

theorem fail_SFSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (F (S t)))) := by
  intro h
  have stop : ¬ X (S (S (F (S (⟨4, by decide⟩ : B))))) (S (F (S (⟨4, by decide⟩ : B)))) := beyondX (S (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFSX_EWC

theorem fail_SFSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (F (S t)))) := by
  intro h
  have stop : ¬ X (S (S (F (S (⟨9, by decide⟩ : B))))) (S (F (S (⟨9, by decide⟩ : B)))) := beyondX (S (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSX_OWC

theorem fail_SFSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F (S t)))) := by
  intro h
  have stop : ¬ R (S (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFS_3]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFSR_GHXRO

theorem fail_SFSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (F (S t)))) := by
  intro h
  have stop : ¬ R (S (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFS_4]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFSR_GHMEWC

theorem fail_SFSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (F (S t)))) := by
  intro h
  have stop : ¬ R (S (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFS_9]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSR_GHXOWC

theorem fail_SFSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F (S t)))) := by
  intro h
  have stop : ¬ E (S (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSE_GMRE

theorem fail_SFSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F (S t)))) := by
  intro h
  have stop : ¬ E (S (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFSE_GHXRO

theorem fail_SFSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F (S t)))) := by
  intro h
  have stop : ¬ E (S (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFSE_GHMEWC

theorem fail_SFSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F (S t)))) := by
  intro h
  have stop : ¬ E (S (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSE_GHXOWC

theorem fail_SFSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (F (S t)))) := by
  intro h
  have stop : ¬ W (S (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFS_2]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSW_GMRE

theorem fail_SFSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F (S t)))) := by
  intro h
  have stop : ¬ W (S (F (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SFS_5]
    exact nonsquare (⟨721, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_2_5 srcS_H_2_5 srcS_X_2_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SFSW_GHXRO

theorem fail_SFSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (F (S t)))) := by
  intro h
  have stop : ¬ W (S (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFS_9]
    exact nonsquare (⟨3628801, by decide⟩ : B) 1904 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFSW_GHXOWC

theorem fail_SFSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F (S t)))) := by
  intro h
  have stop : ¬ W (S (F (S (⟨16, by decide⟩ : B)))) := by
    rw [value_SFS_16]
    exact nonsquare (⟨355687428096001, by decide⟩ : B) 18859677 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcS_G_2_16 srcS_H_2_16 srcS_M_2_16 srcS_E_0_16 srcS_W_0_16 srcS_C_0_16)
#print axioms fail_SFSW_GHMEWC

theorem fail_SFSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (F (S t)))) := by
  intro h
  have stop : ¬ C (S (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFS_2]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFSC_GMRE

theorem fail_SFDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F (S t)))) := by
  intro h
  have stop : ¬ G (S (D (F (S (⟨2, by decide⟩ : B))))) (D (F (S (⟨2, by decide⟩ : B)))) := beyondG (D (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDG_RE

theorem fail_SFDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F (S t)))) := by
  intro h
  have stop : ¬ G (S (D (F (S (⟨3, by decide⟩ : B))))) (D (F (S (⟨3, by decide⟩ : B)))) := beyondG (D (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDG_RO

theorem fail_SFDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (F (S t)))) := by
  intro h
  have stop : ¬ G (S (D (F (S (⟨4, by decide⟩ : B))))) (D (F (S (⟨4, by decide⟩ : B)))) := beyondG (D (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDG_EWC

theorem fail_SFDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F (S t)))) := by
  intro h
  have stop : ¬ G (S (D (F (S (⟨9, by decide⟩ : B))))) (D (F (S (⟨9, by decide⟩ : B)))) := beyondG (D (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDG_OWC

theorem fail_SFDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F (S t)))) := by
  intro h
  have stop : ¬ H (S (D (F (S (⟨2, by decide⟩ : B))))) (D (F (S (⟨2, by decide⟩ : B)))) := beyondH (D (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDH_RE

theorem fail_SFDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F (S t)))) := by
  intro h
  have stop : ¬ H (S (D (F (S (⟨3, by decide⟩ : B))))) (D (F (S (⟨3, by decide⟩ : B)))) := beyondH (D (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDH_RO

theorem fail_SFDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (F (S t)))) := by
  intro h
  have stop : ¬ H (S (D (F (S (⟨4, by decide⟩ : B))))) (D (F (S (⟨4, by decide⟩ : B)))) := beyondH (D (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDH_EWC

theorem fail_SFDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F (S t)))) := by
  intro h
  have stop : ¬ H (S (D (F (S (⟨9, by decide⟩ : B))))) (D (F (S (⟨9, by decide⟩ : B)))) := beyondH (D (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDH_OWC

theorem fail_SFDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F (S t)))) := by
  intro h
  have stop : ¬ M (S (D (F (S (⟨2, by decide⟩ : B))))) (D (F (S (⟨2, by decide⟩ : B)))) := beyondM (D (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDM_RE

theorem fail_SFDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F (S t)))) := by
  intro h
  have stop : ¬ M (S (D (F (S (⟨3, by decide⟩ : B))))) (D (F (S (⟨3, by decide⟩ : B)))) := beyondM (D (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDM_RO

theorem fail_SFDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (F (S t)))) := by
  intro h
  have stop : ¬ M (S (D (F (S (⟨4, by decide⟩ : B))))) (D (F (S (⟨4, by decide⟩ : B)))) := beyondM (D (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDM_EWC

theorem fail_SFDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (F (S t)))) := by
  intro h
  have stop : ¬ M (S (D (F (S (⟨9, by decide⟩ : B))))) (D (F (S (⟨9, by decide⟩ : B)))) := beyondM (D (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDM_OWC

theorem fail_SFDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDX_GMRE

theorem fail_SFDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDX_GHXRO

theorem fail_SFDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDX_GHMEWC

theorem fail_SFDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDX_GHXOWC

theorem fail_SFDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F (S t)))) := by
  intro h
  have stop : ¬ R (D (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDR_GMRE

theorem fail_SFDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F (S t)))) := by
  intro h
  have stop : ¬ R (D (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDR_GHXRO

theorem fail_SFDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F (S t)))) := by
  intro h
  have stop : ¬ R (D (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDR_GHMEWC

theorem fail_SFDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F (S t)))) := by
  intro h
  have stop : ¬ R (D (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDR_GHXOWC

theorem fail_SFDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F (S t)))) := by
  intro h
  have stop : ¬ O (D (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDO_GMRE

theorem fail_SFDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F (S t)))) := by
  intro h
  have stop : ¬ O (D (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDO_GHXRO

theorem fail_SFDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F (S t)))) := by
  intro h
  have stop : ¬ O (D (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDO_GHMEWC

theorem fail_SFDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F (S t)))) := by
  intro h
  have stop : ¬ O (D (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDO_GHXOWC

theorem fail_SFDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (F (S t)))) := by
  intro h
  have stop : ¬ W (D (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFD_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFDW_GMRE

theorem fail_SFDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F (S t)))) := by
  intro h
  have stop : ¬ W (D (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFD_3]
    exact nonsquare (⟨48, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFDW_GHXRO

theorem fail_SFDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (F (S t)))) := by
  intro h
  have stop : ¬ W (D (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFD_4]
    exact nonsquare (⟨240, by decide⟩ : B) 15 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFDW_GHMEWC

theorem fail_SFDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (F (S t)))) := by
  intro h
  have stop : ¬ W (D (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFD_9]
    exact nonsquare (⟨7257600, by decide⟩ : B) 2693 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFDW_GHXOWC

theorem fail_SFQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (S (⟨2, by decide⟩ : B))))) (Q (F (S (⟨2, by decide⟩ : B)))) := beyondG (Q (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFQG_RE

theorem fail_SFQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (S (⟨3, by decide⟩ : B))))) (Q (F (S (⟨3, by decide⟩ : B)))) := beyondG (Q (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFQG_RO

theorem fail_SFQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (F (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (S (⟨4, by decide⟩ : B))))) (Q (F (S (⟨4, by decide⟩ : B)))) := beyondG (Q (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFQG_EWC

theorem fail_SFQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (S (⟨9, by decide⟩ : B))))) (Q (F (S (⟨9, by decide⟩ : B)))) := beyondG (Q (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFQG_OWC

theorem fail_SFQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (S (⟨2, by decide⟩ : B))))) (Q (F (S (⟨2, by decide⟩ : B)))) := beyondH (Q (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFQH_RE

theorem fail_SFQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (S (⟨3, by decide⟩ : B))))) (Q (F (S (⟨3, by decide⟩ : B)))) := beyondH (Q (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFQH_RO

theorem fail_SFQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (F (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (S (⟨4, by decide⟩ : B))))) (Q (F (S (⟨4, by decide⟩ : B)))) := beyondH (Q (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFQH_EWC

theorem fail_SFQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (S (⟨9, by decide⟩ : B))))) (Q (F (S (⟨9, by decide⟩ : B)))) := beyondH (Q (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFQH_OWC

theorem fail_SFQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (S (⟨2, by decide⟩ : B))))) (Q (F (S (⟨2, by decide⟩ : B)))) := beyondM (Q (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFQM_RE

theorem fail_SFQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (S (⟨3, by decide⟩ : B))))) (Q (F (S (⟨3, by decide⟩ : B)))) := beyondM (Q (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFQM_RO

theorem fail_SFQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (F (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (S (⟨4, by decide⟩ : B))))) (Q (F (S (⟨4, by decide⟩ : B)))) := beyondM (Q (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFQM_EWC

theorem fail_SFQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (F (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (S (⟨9, by decide⟩ : B))))) (Q (F (S (⟨9, by decide⟩ : B)))) := beyondM (Q (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFQM_OWC

theorem fail_SFQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFQX_GMRE

theorem fail_SFQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFQX_GHXRO

theorem fail_SFQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFQX_GHMEWC

theorem fail_SFQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFQX_GHXOWC

theorem fail_SFQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F (S t)))) := by
  intro h
  have stop : ¬ R (Q (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFQR_GMRE

theorem fail_SFQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F (S t)))) := by
  intro h
  have stop : ¬ R (Q (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFQR_GHXRO

theorem fail_SFQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F (S t)))) := by
  intro h
  have stop : ¬ R (Q (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFQR_GHMEWC

theorem fail_SFQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F (S t)))) := by
  intro h
  have stop : ¬ R (Q (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFQR_GHXOWC

theorem fail_SFQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F (S t)))) := by
  intro h
  have stop : ¬ O (Q (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFQO_GMRE

theorem fail_SFQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F (S t)))) := by
  intro h
  have stop : ¬ O (Q (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFQO_GHXRO

theorem fail_SFQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F (S t)))) := by
  intro h
  have stop : ¬ O (Q (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFQO_GHMEWC

theorem fail_SFQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F (S t)))) := by
  intro h
  have stop : ¬ O (Q (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFQO_GHXOWC

theorem fail_SFFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F (S t)))) := by
  intro h
  have stop : ¬ G (S (F (F (S (⟨2, by decide⟩ : B))))) (F (F (S (⟨2, by decide⟩ : B)))) := beyondG (F (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFG_RE

theorem fail_SFFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F (S t)))) := by
  intro h
  have stop : ¬ G (S (F (F (S (⟨3, by decide⟩ : B))))) (F (F (S (⟨3, by decide⟩ : B)))) := beyondG (F (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFG_RO

theorem fail_SFFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (F (S t)))) := by
  intro h
  have stop : ¬ G (S (F (F (S (⟨4, by decide⟩ : B))))) (F (F (S (⟨4, by decide⟩ : B)))) := beyondG (F (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFFG_EWC

theorem fail_SFFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F (S t)))) := by
  intro h
  have stop : ¬ G (S (F (F (S (⟨9, by decide⟩ : B))))) (F (F (S (⟨9, by decide⟩ : B)))) := beyondG (F (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFFG_OWC

theorem fail_SFFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (F (S t)))) := by
  intro h
  have stop : ¬ H (S (F (F (S (⟨2, by decide⟩ : B))))) (F (F (S (⟨2, by decide⟩ : B)))) := beyondH (F (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFH_RE

theorem fail_SFFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F (S t)))) := by
  intro h
  have stop : ¬ H (S (F (F (S (⟨3, by decide⟩ : B))))) (F (F (S (⟨3, by decide⟩ : B)))) := beyondH (F (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFH_RO

theorem fail_SFFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (F (S t)))) := by
  intro h
  have stop : ¬ H (S (F (F (S (⟨4, by decide⟩ : B))))) (F (F (S (⟨4, by decide⟩ : B)))) := beyondH (F (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFFH_EWC

theorem fail_SFFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F (S t)))) := by
  intro h
  have stop : ¬ H (S (F (F (S (⟨9, by decide⟩ : B))))) (F (F (S (⟨9, by decide⟩ : B)))) := beyondH (F (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFFH_OWC

theorem fail_SFFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F (S t)))) := by
  intro h
  have stop : ¬ M (S (F (F (S (⟨2, by decide⟩ : B))))) (F (F (S (⟨2, by decide⟩ : B)))) := beyondM (F (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFM_RE

theorem fail_SFFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F (S t)))) := by
  intro h
  have stop : ¬ M (S (F (F (S (⟨3, by decide⟩ : B))))) (F (F (S (⟨3, by decide⟩ : B)))) := beyondM (F (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFM_RO

theorem fail_SFFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (F (S t)))) := by
  intro h
  have stop : ¬ M (S (F (F (S (⟨4, by decide⟩ : B))))) (F (F (S (⟨4, by decide⟩ : B)))) := beyondM (F (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFFM_EWC

theorem fail_SFFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (F (S t)))) := by
  intro h
  have stop : ¬ M (S (F (F (S (⟨9, by decide⟩ : B))))) (F (F (S (⟨9, by decide⟩ : B)))) := beyondM (F (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFFM_OWC

theorem fail_SFFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFX_GMRE

theorem fail_SFFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFX_GHXRO

theorem fail_SFFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (F (S t)))) := by
  intro h
  have stop : ¬ X (S (F (F (S (⟨4, by decide⟩ : B))))) (F (F (S (⟨4, by decide⟩ : B)))) := beyondX (F (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFFX_EWC

theorem fail_SFFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (F (S t)))) := by
  intro h
  have stop : ¬ X (S (F (F (S (⟨9, by decide⟩ : B))))) (F (F (S (⟨9, by decide⟩ : B)))) := beyondX (F (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFFX_OWC

theorem fail_SFFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (F (S t)))) := by
  intro h
  have stop : ¬ R (F (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFR_GMRE

theorem fail_SFFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F (S t)))) := by
  intro h
  have stop : ¬ R (F (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFR_GHXRO

theorem fail_SFFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F (S t)))) := by
  intro h
  have stop : ¬ O (F (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFO_GMRE

theorem fail_SFFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F (S t)))) := by
  intro h
  have stop : ¬ O (F (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFO_GHXRO

theorem fail_SFFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F (S t)))) := by
  intro h
  have stop : ¬ W (F (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFF_2]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFFW_GMRE

theorem fail_SFFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F (S t)))) := by
  intro h
  have stop : ¬ W (F (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFF_3]
    exact nonsquare (⟨620448401733239439360000, by decide⟩ : B) 787685471322 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFFW_GHXRO

theorem fail_SFLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F (S t)))) := by
  intro h
  have stop : ¬ G (S (L (F (S (⟨2, by decide⟩ : B))))) (L (F (S (⟨2, by decide⟩ : B)))) := beyondG (L (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLG_RE

theorem fail_SFLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F (S t)))) := by
  intro h
  have stop : ¬ G (S (L (F (S (⟨3, by decide⟩ : B))))) (L (F (S (⟨3, by decide⟩ : B)))) := beyondG (L (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLG_RO

theorem fail_SFLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (F (S t)))) := by
  intro h
  have stop : ¬ G (S (L (F (S (⟨4, by decide⟩ : B))))) (L (F (S (⟨4, by decide⟩ : B)))) := beyondG (L (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFLG_EWC

theorem fail_SFLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F (S t)))) := by
  intro h
  have stop : ¬ G (S (L (F (S (⟨9, by decide⟩ : B))))) (L (F (S (⟨9, by decide⟩ : B)))) := beyondG (L (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFLG_OWC

theorem fail_SFLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (F (S t)))) := by
  intro h
  have stop : ¬ H (S (L (F (S (⟨2, by decide⟩ : B))))) (L (F (S (⟨2, by decide⟩ : B)))) := beyondH (L (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLH_RE

theorem fail_SFLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F (S t)))) := by
  intro h
  have stop : ¬ H (S (L (F (S (⟨3, by decide⟩ : B))))) (L (F (S (⟨3, by decide⟩ : B)))) := beyondH (L (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLH_RO

theorem fail_SFLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (F (S t)))) := by
  intro h
  have stop : ¬ H (S (L (F (S (⟨4, by decide⟩ : B))))) (L (F (S (⟨4, by decide⟩ : B)))) := beyondH (L (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFLH_EWC

theorem fail_SFLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F (S t)))) := by
  intro h
  have stop : ¬ H (S (L (F (S (⟨9, by decide⟩ : B))))) (L (F (S (⟨9, by decide⟩ : B)))) := beyondH (L (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFLH_OWC

theorem fail_SFLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F (S t)))) := by
  intro h
  have stop : ¬ M (S (L (F (S (⟨2, by decide⟩ : B))))) (L (F (S (⟨2, by decide⟩ : B)))) := beyondM (L (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLM_RE

theorem fail_SFLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F (S t)))) := by
  intro h
  have stop : ¬ M (S (L (F (S (⟨3, by decide⟩ : B))))) (L (F (S (⟨3, by decide⟩ : B)))) := beyondM (L (F (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLM_RO

theorem fail_SFLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (F (S t)))) := by
  intro h
  have stop : ¬ M (S (L (F (S (⟨4, by decide⟩ : B))))) (L (F (S (⟨4, by decide⟩ : B)))) := beyondM (L (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFLM_EWC

theorem fail_SFLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (F (S t)))) := by
  intro h
  have stop : ¬ M (S (L (F (S (⟨9, by decide⟩ : B))))) (L (F (S (⟨9, by decide⟩ : B)))) := beyondM (L (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFLM_OWC

theorem fail_SFLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLX_GMRE

theorem fail_SFLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLX_GHXRO

theorem fail_SFLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (F (S t)))) := by
  intro h
  have stop : ¬ X (S (L (F (S (⟨4, by decide⟩ : B))))) (L (F (S (⟨4, by decide⟩ : B)))) := beyondX (L (F (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFLX_EWC

theorem fail_SFLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (F (S t)))) := by
  intro h
  have stop : ¬ X (S (L (F (S (⟨9, by decide⟩ : B))))) (L (F (S (⟨9, by decide⟩ : B)))) := beyondX (L (F (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFLX_OWC

theorem fail_SFLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (F (S t)))) := by
  intro h
  have stop : ¬ R (L (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLR_GMRE

theorem fail_SFLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F (S t)))) := by
  intro h
  have stop : ¬ R (L (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLR_GHXRO

theorem fail_SFLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F (S t)))) := by
  intro h
  have stop : ¬ O (L (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLO_GMRE

theorem fail_SFLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F (S t)))) := by
  intro h
  have stop : ¬ O (L (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLO_GHXRO

theorem fail_SFLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F (S t)))) := by
  intro h
  have stop : ¬ W (L (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFL_2]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFLW_GMRE

theorem fail_SFLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F (S t)))) := by
  intro h
  have stop : ¬ W (L (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFL_3]
    exact nonsquare (⟨5354228880, by decide⟩ : B) 73172 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFLW_GHXRO

theorem fail_SFPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F (S t)))) := by
  intro h
  have stop : ¬ G (S (P (F (S (⟨2, by decide⟩ : B))))) (P (F (S (⟨2, by decide⟩ : B)))) := beyondG (P (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPG_RE

theorem fail_SFPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SFP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SFPG_GHXRO

theorem fail_SFPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SFP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SFPG_GHXOWC

theorem fail_SFPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SFP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SFPG_GHMEWC

theorem fail_SFPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPH_GMRE

theorem fail_SFPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFPH_GHXRO

theorem fail_SFPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFPH_GHMEWC

theorem fail_SFPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFPH_GHXOWC

theorem fail_SFPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F (S t)))) := by
  intro h
  have stop : ¬ M (S (P (F (S (⟨2, by decide⟩ : B))))) (P (F (S (⟨2, by decide⟩ : B)))) := beyondM (P (F (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPM_RE

theorem fail_SFPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SFP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SFPM_GHXRO

theorem fail_SFPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SFP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SFPM_GHXOWC

theorem fail_SFPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SFP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SFPM_GHMEWC

theorem fail_SFPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPX_GMRE

theorem fail_SFPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFPX_GHXRO

theorem fail_SFPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFPX_GHMEWC

theorem fail_SFPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFPX_GHXOWC

theorem fail_SFPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F (S t)))) := by
  intro h
  have stop : ¬ O (P (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPO_GMRE

theorem fail_SFPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F (S t)))) := by
  intro h
  have stop : ¬ O (P (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFPO_GHXRO

theorem fail_SFPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F (S t)))) := by
  intro h
  have stop : ¬ O (P (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFPO_GHMEWC

theorem fail_SFPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F (S t)))) := by
  intro h
  have stop : ¬ O (P (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFPO_GHXOWC

theorem fail_SFPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F (S t)))) := by
  intro h
  have stop : ¬ W (P (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPW_GMRE

theorem fail_SFPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F (S t)))) := by
  intro h
  have stop : ¬ W (P (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFPW_GHXRO

theorem fail_SFPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F (S t)))) := by
  intro h
  have stop : ¬ W (P (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFPW_GHMEWC

theorem fail_SFPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F (S t)))) := by
  intro h
  have stop : ¬ W (P (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFPW_GHXOWC

theorem fail_SFPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F (S t)))) := by
  intro h
  have stop : ¬ C (P (F (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SFP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SFPC_GMRE

theorem fail_SFPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F (S t)))) := by
  intro h
  have stop : ¬ C (P (F (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SFP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SFPC_GHXRO

theorem fail_SFPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F (S t)))) := by
  intro h
  have stop : ¬ C (P (F (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SFP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SFPC_GHMEWC

theorem fail_SFPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F (S t)))) := by
  intro h
  have stop : ¬ C (P (F (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SFP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SFPC_GHXOWC

theorem fail_SLSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L (S t)))) := by
  intro h
  have stop : ¬ G (S (S (L (S (⟨2, by decide⟩ : B))))) (S (L (S (⟨2, by decide⟩ : B)))) := beyondG (S (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSG_RE

theorem fail_SLSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L (S t)))) := by
  intro h
  have stop : ¬ G (S (S (L (S (⟨3, by decide⟩ : B))))) (S (L (S (⟨3, by decide⟩ : B)))) := beyondG (S (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSG_RO

theorem fail_SLSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (L (S t)))) := by
  intro h
  have stop : ¬ G (S (S (L (S (⟨4, by decide⟩ : B))))) (S (L (S (⟨4, by decide⟩ : B)))) := beyondG (S (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSG_EWC

theorem fail_SLSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (L (S t)))) := by
  intro h
  have stop : ¬ G (S (S (L (S (⟨9, by decide⟩ : B))))) (S (L (S (⟨9, by decide⟩ : B)))) := beyondG (S (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSG_OWC

theorem fail_SLSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L (S t)))) := by
  intro h
  have stop : ¬ H (S (S (L (S (⟨2, by decide⟩ : B))))) (S (L (S (⟨2, by decide⟩ : B)))) := beyondH (S (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSH_RE

theorem fail_SLSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L (S t)))) := by
  intro h
  have stop : ¬ H (S (S (L (S (⟨3, by decide⟩ : B))))) (S (L (S (⟨3, by decide⟩ : B)))) := beyondH (S (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSH_RO

theorem fail_SLSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (L (S t)))) := by
  intro h
  have stop : ¬ H (S (S (L (S (⟨4, by decide⟩ : B))))) (S (L (S (⟨4, by decide⟩ : B)))) := beyondH (S (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSH_EWC

theorem fail_SLSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (L (S t)))) := by
  intro h
  have stop : ¬ H (S (S (L (S (⟨9, by decide⟩ : B))))) (S (L (S (⟨9, by decide⟩ : B)))) := beyondH (S (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSH_OWC

theorem fail_SLSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSM_GMRE

theorem fail_SLSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSM_GHXRO

theorem fail_SLSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 61) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSM_GHMEWC

theorem fail_SLSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 2521) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSM_GHXOWC

theorem fail_SLSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L (S t)))) := by
  intro h
  have stop : ¬ X (S (S (L (S (⟨2, by decide⟩ : B))))) (S (L (S (⟨2, by decide⟩ : B)))) := beyondX (S (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSX_RE

theorem fail_SLSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L (S t)))) := by
  intro h
  have stop : ¬ X (S (S (L (S (⟨3, by decide⟩ : B))))) (S (L (S (⟨3, by decide⟩ : B)))) := beyondX (S (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSX_RO

theorem fail_SLSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (L (S t)))) := by
  intro h
  have stop : ¬ X (S (S (L (S (⟨4, by decide⟩ : B))))) (S (L (S (⟨4, by decide⟩ : B)))) := beyondX (S (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSX_EWC

theorem fail_SLSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (L (S t)))) := by
  intro h
  have stop : ¬ X (S (S (L (S (⟨9, by decide⟩ : B))))) (S (L (S (⟨9, by decide⟩ : B)))) := beyondX (S (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSX_OWC

theorem fail_SLSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L (S t)))) := by
  intro h
  have stop : ¬ R (S (L (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SLS_7]
    exact fun h => incompatible h ⟨29, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_2_7 srcS_H_2_7 srcS_X_2_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SLSR_GHXRO

theorem fail_SLSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (L (S t)))) := by
  intro h
  have stop : ¬ R (S (L (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SLS_36]
    exact fun h => incompatible h ⟨173, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_2_36 srcS_H_2_36 srcS_M_2_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SLSR_GHMEWC

theorem fail_SLSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (L (S t)))) := by
  intro h
  have stop : ¬ R (S (L (S (⟨49, by decide⟩ : B)))) := by
    rw [value_SLS_49]
    exact fun h => incompatible h ⟨593, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) srcS_G_2_49 srcS_H_2_49 srcS_X_2_49 srcS_O_0_49 srcS_W_0_49 srcS_C_0_49)
#print axioms fail_SLSR_GHXOWC

theorem fail_SLSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L (S t)))) := by
  intro h
  have stop : ¬ E (S (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSE_GMRE

theorem fail_SLSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L (S t)))) := by
  intro h
  have stop : ¬ E (S (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSE_GHXRO

theorem fail_SLSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L (S t)))) := by
  intro h
  have stop : ¬ E (S (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSE_GHMEWC

theorem fail_SLSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L (S t)))) := by
  intro h
  have stop : ¬ E (S (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSE_GHXOWC

theorem fail_SLSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L (S t)))) := by
  intro h
  have stop : ¬ W (S (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLS_2]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSW_GMRE

theorem fail_SLSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L (S t)))) := by
  intro h
  have stop : ¬ W (S (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLS_3]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSW_GHXRO

theorem fail_SLSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L (S t)))) := by
  intro h
  have stop : ¬ W (S (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLS_4]
    exact nonsquare (⟨61, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSW_GHMEWC

theorem fail_SLSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (L (S t)))) := by
  intro h
  have stop : ¬ W (S (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLS_9]
    exact nonsquare (⟨2521, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSW_GHXOWC

theorem fail_SLSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L (S t)))) := by
  intro h
  have stop : ¬ C (S (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLS_2]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLSC_GMRE

theorem fail_SLSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L (S t)))) := by
  intro h
  have stop : ¬ C (S (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLS_3]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLSC_GHXRO

theorem fail_SLSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (L (S t)))) := by
  intro h
  have stop : ¬ C (S (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLS_4]
    exact fun h => incompatible (show R (⟨61, by decide⟩ : B) from primeCert 61 6 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLSC_GHMEWC

theorem fail_SLSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (L (S t)))) := by
  intro h
  have stop : ¬ C (S (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLS_9]
    exact fun h => incompatible (show R (⟨2521, by decide⟩ : B) from primeCert 2521 49 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLSC_GHXOWC

theorem fail_SLDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L (S t)))) := by
  intro h
  have stop : ¬ G (S (D (L (S (⟨2, by decide⟩ : B))))) (D (L (S (⟨2, by decide⟩ : B)))) := beyondG (D (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDG_RE

theorem fail_SLDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L (S t)))) := by
  intro h
  have stop : ¬ G (S (D (L (S (⟨3, by decide⟩ : B))))) (D (L (S (⟨3, by decide⟩ : B)))) := beyondG (D (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDG_RO

theorem fail_SLDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (L (S t)))) := by
  intro h
  have stop : ¬ G (S (D (L (S (⟨4, by decide⟩ : B))))) (D (L (S (⟨4, by decide⟩ : B)))) := beyondG (D (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDG_EWC

theorem fail_SLDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L (S t)))) := by
  intro h
  have stop : ¬ G (S (D (L (S (⟨9, by decide⟩ : B))))) (D (L (S (⟨9, by decide⟩ : B)))) := beyondG (D (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDG_OWC

theorem fail_SLDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L (S t)))) := by
  intro h
  have stop : ¬ H (S (D (L (S (⟨2, by decide⟩ : B))))) (D (L (S (⟨2, by decide⟩ : B)))) := beyondH (D (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDH_RE

theorem fail_SLDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L (S t)))) := by
  intro h
  have stop : ¬ H (S (D (L (S (⟨3, by decide⟩ : B))))) (D (L (S (⟨3, by decide⟩ : B)))) := beyondH (D (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDH_RO

theorem fail_SLDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (L (S t)))) := by
  intro h
  have stop : ¬ H (S (D (L (S (⟨4, by decide⟩ : B))))) (D (L (S (⟨4, by decide⟩ : B)))) := beyondH (D (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDH_EWC

theorem fail_SLDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L (S t)))) := by
  intro h
  have stop : ¬ H (S (D (L (S (⟨9, by decide⟩ : B))))) (D (L (S (⟨9, by decide⟩ : B)))) := beyondH (D (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDH_OWC

theorem fail_SLDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L (S t)))) := by
  intro h
  have stop : ¬ M (S (D (L (S (⟨2, by decide⟩ : B))))) (D (L (S (⟨2, by decide⟩ : B)))) := beyondM (D (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDM_RE

theorem fail_SLDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L (S t)))) := by
  intro h
  have stop : ¬ M (S (D (L (S (⟨3, by decide⟩ : B))))) (D (L (S (⟨3, by decide⟩ : B)))) := beyondM (D (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDM_RO

theorem fail_SLDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (L (S t)))) := by
  intro h
  have stop : ¬ M (S (D (L (S (⟨4, by decide⟩ : B))))) (D (L (S (⟨4, by decide⟩ : B)))) := beyondM (D (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDM_EWC

theorem fail_SLDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (L (S t)))) := by
  intro h
  have stop : ¬ M (S (D (L (S (⟨9, by decide⟩ : B))))) (D (L (S (⟨9, by decide⟩ : B)))) := beyondM (D (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDM_OWC

theorem fail_SLDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDX_GMRE

theorem fail_SLDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDX_GHXRO

theorem fail_SLDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDX_GHMEWC

theorem fail_SLDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDX_GHXOWC

theorem fail_SLDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L (S t)))) := by
  intro h
  have stop : ¬ R (D (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDR_GMRE

theorem fail_SLDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L (S t)))) := by
  intro h
  have stop : ¬ R (D (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDR_GHXRO

theorem fail_SLDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L (S t)))) := by
  intro h
  have stop : ¬ R (D (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDR_GHMEWC

theorem fail_SLDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L (S t)))) := by
  intro h
  have stop : ¬ R (D (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDR_GHXOWC

theorem fail_SLDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L (S t)))) := by
  intro h
  have stop : ¬ O (D (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDO_GMRE

theorem fail_SLDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L (S t)))) := by
  intro h
  have stop : ¬ O (D (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDO_GHXRO

theorem fail_SLDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L (S t)))) := by
  intro h
  have stop : ¬ O (D (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDO_GHMEWC

theorem fail_SLDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L (S t)))) := by
  intro h
  have stop : ¬ O (D (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDO_GHXOWC

theorem fail_SLDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (L (S t)))) := by
  intro h
  have stop : ¬ W (D (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLD_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLDW_GMRE

theorem fail_SLDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L (S t)))) := by
  intro h
  have stop : ¬ W (D (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLD_3]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLDW_GHXRO

theorem fail_SLDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (L (S t)))) := by
  intro h
  have stop : ¬ W (D (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLD_4]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLDW_GHMEWC

theorem fail_SLDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (L (S t)))) := by
  intro h
  have stop : ¬ W (D (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLD_9]
    exact nonsquare (⟨5040, by decide⟩ : B) 70 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLDW_GHXOWC

theorem fail_SLQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (S (⟨2, by decide⟩ : B))))) (Q (L (S (⟨2, by decide⟩ : B)))) := beyondG (Q (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLQG_RE

theorem fail_SLQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (S (⟨3, by decide⟩ : B))))) (Q (L (S (⟨3, by decide⟩ : B)))) := beyondG (Q (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLQG_RO

theorem fail_SLQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (L (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (S (⟨4, by decide⟩ : B))))) (Q (L (S (⟨4, by decide⟩ : B)))) := beyondG (Q (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLQG_EWC

theorem fail_SLQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (S (⟨9, by decide⟩ : B))))) (Q (L (S (⟨9, by decide⟩ : B)))) := beyondG (Q (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLQG_OWC

theorem fail_SLQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (S (⟨2, by decide⟩ : B))))) (Q (L (S (⟨2, by decide⟩ : B)))) := beyondH (Q (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLQH_RE

theorem fail_SLQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (S (⟨3, by decide⟩ : B))))) (Q (L (S (⟨3, by decide⟩ : B)))) := beyondH (Q (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLQH_RO

theorem fail_SLQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (L (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (S (⟨4, by decide⟩ : B))))) (Q (L (S (⟨4, by decide⟩ : B)))) := beyondH (Q (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLQH_EWC

theorem fail_SLQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (S (⟨9, by decide⟩ : B))))) (Q (L (S (⟨9, by decide⟩ : B)))) := beyondH (Q (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLQH_OWC

theorem fail_SLQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (S (⟨2, by decide⟩ : B))))) (Q (L (S (⟨2, by decide⟩ : B)))) := beyondM (Q (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLQM_RE

theorem fail_SLQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (S (⟨3, by decide⟩ : B))))) (Q (L (S (⟨3, by decide⟩ : B)))) := beyondM (Q (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLQM_RO

theorem fail_SLQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (L (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (S (⟨4, by decide⟩ : B))))) (Q (L (S (⟨4, by decide⟩ : B)))) := beyondM (Q (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLQM_EWC

theorem fail_SLQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (L (S t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (S (⟨9, by decide⟩ : B))))) (Q (L (S (⟨9, by decide⟩ : B)))) := beyondM (Q (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLQM_OWC

theorem fail_SLQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLQX_GMRE

theorem fail_SLQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLQX_GHXRO

theorem fail_SLQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLQX_GHMEWC

theorem fail_SLQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLQX_GHXOWC

theorem fail_SLQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L (S t)))) := by
  intro h
  have stop : ¬ R (Q (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLQR_GMRE

theorem fail_SLQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L (S t)))) := by
  intro h
  have stop : ¬ R (Q (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLQR_GHXRO

theorem fail_SLQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L (S t)))) := by
  intro h
  have stop : ¬ R (Q (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLQR_GHMEWC

theorem fail_SLQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L (S t)))) := by
  intro h
  have stop : ¬ R (Q (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLQR_GHXOWC

theorem fail_SLQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L (S t)))) := by
  intro h
  have stop : ¬ O (Q (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLQO_GMRE

theorem fail_SLQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L (S t)))) := by
  intro h
  have stop : ¬ O (Q (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLQO_GHXRO

theorem fail_SLQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L (S t)))) := by
  intro h
  have stop : ¬ O (Q (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLQO_GHMEWC

theorem fail_SLQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L (S t)))) := by
  intro h
  have stop : ¬ O (Q (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLQO_GHXOWC

theorem fail_SLFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L (S t)))) := by
  intro h
  have stop : ¬ G (S (F (L (S (⟨2, by decide⟩ : B))))) (F (L (S (⟨2, by decide⟩ : B)))) := beyondG (F (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFG_RE

theorem fail_SLFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L (S t)))) := by
  intro h
  have stop : ¬ G (S (F (L (S (⟨3, by decide⟩ : B))))) (F (L (S (⟨3, by decide⟩ : B)))) := beyondG (F (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFG_RO

theorem fail_SLFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (L (S t)))) := by
  intro h
  have stop : ¬ G (S (F (L (S (⟨4, by decide⟩ : B))))) (F (L (S (⟨4, by decide⟩ : B)))) := beyondG (F (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFG_EWC

theorem fail_SLFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L (S t)))) := by
  intro h
  have stop : ¬ G (S (F (L (S (⟨9, by decide⟩ : B))))) (F (L (S (⟨9, by decide⟩ : B)))) := beyondG (F (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLFG_OWC

theorem fail_SLFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (L (S t)))) := by
  intro h
  have stop : ¬ H (S (F (L (S (⟨2, by decide⟩ : B))))) (F (L (S (⟨2, by decide⟩ : B)))) := beyondH (F (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFH_RE

theorem fail_SLFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L (S t)))) := by
  intro h
  have stop : ¬ H (S (F (L (S (⟨3, by decide⟩ : B))))) (F (L (S (⟨3, by decide⟩ : B)))) := beyondH (F (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFH_RO

theorem fail_SLFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (L (S t)))) := by
  intro h
  have stop : ¬ H (S (F (L (S (⟨4, by decide⟩ : B))))) (F (L (S (⟨4, by decide⟩ : B)))) := beyondH (F (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFH_EWC

theorem fail_SLFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L (S t)))) := by
  intro h
  have stop : ¬ H (S (F (L (S (⟨9, by decide⟩ : B))))) (F (L (S (⟨9, by decide⟩ : B)))) := beyondH (F (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLFH_OWC

theorem fail_SLFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L (S t)))) := by
  intro h
  have stop : ¬ M (S (F (L (S (⟨2, by decide⟩ : B))))) (F (L (S (⟨2, by decide⟩ : B)))) := beyondM (F (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFM_RE

theorem fail_SLFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L (S t)))) := by
  intro h
  have stop : ¬ M (S (F (L (S (⟨3, by decide⟩ : B))))) (F (L (S (⟨3, by decide⟩ : B)))) := beyondM (F (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFM_RO

theorem fail_SLFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (L (S t)))) := by
  intro h
  have stop : ¬ M (S (F (L (S (⟨4, by decide⟩ : B))))) (F (L (S (⟨4, by decide⟩ : B)))) := beyondM (F (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFM_EWC

theorem fail_SLFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (L (S t)))) := by
  intro h
  have stop : ¬ M (S (F (L (S (⟨9, by decide⟩ : B))))) (F (L (S (⟨9, by decide⟩ : B)))) := beyondM (F (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLFM_OWC

theorem fail_SLFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFX_GMRE

theorem fail_SLFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFX_GHXRO

theorem fail_SLFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFX_GHMEWC

theorem fail_SLFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (L (S t)))) := by
  intro h
  have stop : ¬ X (S (F (L (S (⟨9, by decide⟩ : B))))) (F (L (S (⟨9, by decide⟩ : B)))) := beyondX (F (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLFX_OWC

theorem fail_SLFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (L (S t)))) := by
  intro h
  have stop : ¬ R (F (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFR_GMRE

theorem fail_SLFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L (S t)))) := by
  intro h
  have stop : ¬ R (F (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFR_GHXRO

theorem fail_SLFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (L (S t)))) := by
  intro h
  have stop : ¬ R (F (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFR_GHMEWC

theorem fail_SLFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L (S t)))) := by
  intro h
  have stop : ¬ O (F (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFO_GMRE

theorem fail_SLFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L (S t)))) := by
  intro h
  have stop : ¬ O (F (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFO_GHXRO

theorem fail_SLFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L (S t)))) := by
  intro h
  have stop : ¬ O (F (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFO_GHMEWC

theorem fail_SLFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L (S t)))) := by
  intro h
  have stop : ¬ W (F (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLF_2]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLFW_GMRE

theorem fail_SLFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L (S t)))) := by
  intro h
  have stop : ¬ W (F (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLF_3]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLFW_GHXRO

theorem fail_SLFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (L (S t)))) := by
  intro h
  have stop : ¬ W (F (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLF_4]
    exact nonsquare (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) 91219444817107882594696857529818207676198 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLFW_GHMEWC

theorem fail_SLLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L (S t)))) := by
  intro h
  have stop : ¬ G (S (L (L (S (⟨2, by decide⟩ : B))))) (L (L (S (⟨2, by decide⟩ : B)))) := beyondG (L (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLG_RE

theorem fail_SLLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L (S t)))) := by
  intro h
  have stop : ¬ G (S (L (L (S (⟨3, by decide⟩ : B))))) (L (L (S (⟨3, by decide⟩ : B)))) := beyondG (L (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLG_RO

theorem fail_SLLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (L (S t)))) := by
  intro h
  have stop : ¬ G (S (L (L (S (⟨4, by decide⟩ : B))))) (L (L (S (⟨4, by decide⟩ : B)))) := beyondG (L (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLG_EWC

theorem fail_SLLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L (S t)))) := by
  intro h
  have stop : ¬ G (S (L (L (S (⟨9, by decide⟩ : B))))) (L (L (S (⟨9, by decide⟩ : B)))) := beyondG (L (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLLG_OWC

theorem fail_SLLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (L (S t)))) := by
  intro h
  have stop : ¬ H (S (L (L (S (⟨2, by decide⟩ : B))))) (L (L (S (⟨2, by decide⟩ : B)))) := beyondH (L (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLH_RE

theorem fail_SLLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L (S t)))) := by
  intro h
  have stop : ¬ H (S (L (L (S (⟨3, by decide⟩ : B))))) (L (L (S (⟨3, by decide⟩ : B)))) := beyondH (L (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLH_RO

theorem fail_SLLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (L (S t)))) := by
  intro h
  have stop : ¬ H (S (L (L (S (⟨4, by decide⟩ : B))))) (L (L (S (⟨4, by decide⟩ : B)))) := beyondH (L (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLH_EWC

theorem fail_SLLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L (S t)))) := by
  intro h
  have stop : ¬ H (S (L (L (S (⟨9, by decide⟩ : B))))) (L (L (S (⟨9, by decide⟩ : B)))) := beyondH (L (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLLH_OWC

theorem fail_SLLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L (S t)))) := by
  intro h
  have stop : ¬ M (S (L (L (S (⟨2, by decide⟩ : B))))) (L (L (S (⟨2, by decide⟩ : B)))) := beyondM (L (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLM_RE

theorem fail_SLLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L (S t)))) := by
  intro h
  have stop : ¬ M (S (L (L (S (⟨3, by decide⟩ : B))))) (L (L (S (⟨3, by decide⟩ : B)))) := beyondM (L (L (S (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLM_RO

theorem fail_SLLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (L (S t)))) := by
  intro h
  have stop : ¬ M (S (L (L (S (⟨4, by decide⟩ : B))))) (L (L (S (⟨4, by decide⟩ : B)))) := beyondM (L (L (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLM_EWC

theorem fail_SLLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (L (S t)))) := by
  intro h
  have stop : ¬ M (S (L (L (S (⟨9, by decide⟩ : B))))) (L (L (S (⟨9, by decide⟩ : B)))) := beyondM (L (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLLM_OWC

theorem fail_SLLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLX_GMRE

theorem fail_SLLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLX_GHXRO

theorem fail_SLLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLX_GHMEWC

theorem fail_SLLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (L (S t)))) := by
  intro h
  have stop : ¬ X (S (L (L (S (⟨9, by decide⟩ : B))))) (L (L (S (⟨9, by decide⟩ : B)))) := beyondX (L (L (S (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (S (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLLX_OWC

theorem fail_SLLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (L (S t)))) := by
  intro h
  have stop : ¬ R (L (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLR_GMRE

theorem fail_SLLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L (S t)))) := by
  intro h
  have stop : ¬ R (L (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLR_GHXRO

theorem fail_SLLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (L (S t)))) := by
  intro h
  have stop : ¬ R (L (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLR_GHMEWC

theorem fail_SLLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L (S t)))) := by
  intro h
  have stop : ¬ O (L (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLO_GMRE

theorem fail_SLLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L (S t)))) := by
  intro h
  have stop : ¬ O (L (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLO_GHXRO

theorem fail_SLLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L (S t)))) := by
  intro h
  have stop : ¬ O (L (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLO_GHMEWC

theorem fail_SLLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L (S t)))) := by
  intro h
  have stop : ¬ W (L (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLL_2]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLLW_GMRE

theorem fail_SLLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L (S t)))) := by
  intro h
  have stop : ¬ W (L (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLL_3]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLLW_GHXRO

theorem fail_SLLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (L (S t)))) := by
  intro h
  have stop : ¬ W (L (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLL_4]
    exact nonsquare (⟨9690712164777231700912800, by decide⟩ : B) 3112990871296 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLLW_GHMEWC

theorem fail_SLPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L (S t)))) := by
  intro h
  have stop : ¬ G (S (P (L (S (⟨2, by decide⟩ : B))))) (P (L (S (⟨2, by decide⟩ : B)))) := beyondG (P (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPG_RE

theorem fail_SLPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SLP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SLPG_GHXRO

theorem fail_SLPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SLP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SLPG_GHXOWC

theorem fail_SLPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SLP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SLPG_GHMEWC

theorem fail_SLPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPH_GMRE

theorem fail_SLPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLPH_GHXRO

theorem fail_SLPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLPH_GHMEWC

theorem fail_SLPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLPH_GHXOWC

theorem fail_SLPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L (S t)))) := by
  intro h
  have stop : ¬ M (S (P (L (S (⟨2, by decide⟩ : B))))) (P (L (S (⟨2, by decide⟩ : B)))) := beyondM (P (L (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPM_RE

theorem fail_SLPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SLP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SLPM_GHXRO

theorem fail_SLPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SLP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SLPM_GHXOWC

theorem fail_SLPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SLP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SLPM_GHMEWC

theorem fail_SLPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPX_GMRE

theorem fail_SLPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLPX_GHXRO

theorem fail_SLPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLPX_GHMEWC

theorem fail_SLPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLPX_GHXOWC

theorem fail_SLPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L (S t)))) := by
  intro h
  have stop : ¬ O (P (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPO_GMRE

theorem fail_SLPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L (S t)))) := by
  intro h
  have stop : ¬ O (P (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLPO_GHXRO

theorem fail_SLPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L (S t)))) := by
  intro h
  have stop : ¬ O (P (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLPO_GHMEWC

theorem fail_SLPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L (S t)))) := by
  intro h
  have stop : ¬ O (P (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLPO_GHXOWC

theorem fail_SLPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L (S t)))) := by
  intro h
  have stop : ¬ W (P (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPW_GMRE

theorem fail_SLPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L (S t)))) := by
  intro h
  have stop : ¬ W (P (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLPW_GHXRO

theorem fail_SLPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L (S t)))) := by
  intro h
  have stop : ¬ W (P (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLPW_GHMEWC

theorem fail_SLPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L (S t)))) := by
  intro h
  have stop : ¬ W (P (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLPW_GHXOWC

theorem fail_SLPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L (S t)))) := by
  intro h
  have stop : ¬ C (P (L (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SLP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SLPC_GMRE

theorem fail_SLPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L (S t)))) := by
  intro h
  have stop : ¬ C (P (L (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SLP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SLPC_GHXRO

theorem fail_SLPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L (S t)))) := by
  intro h
  have stop : ¬ C (P (L (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SLP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SLPC_GHMEWC

theorem fail_SLPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L (S t)))) := by
  intro h
  have stop : ¬ C (P (L (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SLP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SLPC_GHXOWC

theorem fail_SPSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P (S t)))) := by
  intro h
  have stop : ¬ G (S (S (P (S (⟨2, by decide⟩ : B))))) (S (P (S (⟨2, by decide⟩ : B)))) := beyondG (S (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPSG_RE

theorem fail_SPSG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (S (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPS_5]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_4_5 srcS_H_4_5 srcS_X_4_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPSG_GHXRO

theorem fail_SPSG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (S (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPS_25]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_4_25 srcS_H_4_25 srcS_X_4_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPSG_GHXOWC

theorem fail_SPSG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (S (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (S (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPS_64]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_7_64 srcS_H_7_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPSG_GHEWC

theorem fail_SPSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P (S t)))) := by
  intro h
  have stop : ¬ H (S (S (P (S (⟨2, by decide⟩ : B))))) (S (P (S (⟨2, by decide⟩ : B)))) := beyondH (S (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPSH_RE

theorem fail_SPSH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (S (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPS_5]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPSH_GHXRO

theorem fail_SPSH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (S (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPS_25]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPSH_GHXOWC

theorem fail_SPSH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (S (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (S (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPS_64]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_6_64 srcS_H_6_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPSH_GHEWC

theorem fail_SPSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (P (S t)))) := by
  intro h
  have stop : ¬ M (S (S (P (S (⟨2, by decide⟩ : B))))) (S (P (S (⟨2, by decide⟩ : B)))) := beyondM (S (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPSM_RE

theorem fail_SPSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPSM_GHXRO

theorem fail_SPSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPSM_GHXOWC

theorem fail_SPSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (P (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SPS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 38) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SPSM_GHMEWC

theorem fail_SPSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPSX_GMRE

theorem fail_SPSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPSX_GHMEWC

theorem fail_SPSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPSX_GHXRO

theorem fail_SPSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPSX_GHXOWC

theorem fail_SPSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (P (S t)))) := by
  intro h
  have stop : ¬ R (S (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPSR_GMRE

theorem fail_SPSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (P (S t)))) := by
  intro h
  have stop : ¬ R (S (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPSR_GHMEWC

theorem fail_SPSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (P (S t)))) := by
  intro h
  have stop : ¬ E (S (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPSE_GHXRO

theorem fail_SPSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (P (S t)))) := by
  intro h
  have stop : ¬ E (S (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPSE_GHXOWC

theorem fail_SPSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (P (S t)))) := by
  intro h
  have stop : ¬ O (S (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPSO_GMRE

theorem fail_SPSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (P (S t)))) := by
  intro h
  have stop : ¬ O (S (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPSO_GHMEWC

theorem fail_SPSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P (S t)))) := by
  intro h
  have stop : ¬ W (S (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPS_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPSW_GHXRO

theorem fail_SPSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P (S t)))) := by
  intro h
  have stop : ¬ W (S (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPS_4]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPSW_GHMEWC

theorem fail_SPSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P (S t)))) := by
  intro h
  have stop : ¬ W (S (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPS_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPSW_GHXOWC

theorem fail_SPSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (P (S t)))) := by
  intro h
  have stop : ¬ C (S (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPS_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPSC_GHXRO

theorem fail_SPSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (P (S t)))) := by
  intro h
  have stop : ¬ C (S (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPS_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPSC_GHXOWC

theorem fail_SPDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P (S t)))) := by
  intro h
  have stop : ¬ G (S (D (P (S (⟨2, by decide⟩ : B))))) (D (P (S (⟨2, by decide⟩ : B)))) := beyondG (D (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDG_RE

theorem fail_SPDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (P (S t)))) := by
  intro h
  have stop : ¬ G (S (D (P (S (⟨4, by decide⟩ : B))))) (D (P (S (⟨4, by decide⟩ : B)))) := beyondG (D (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPDG_EWC

theorem fail_SPDG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (D (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SPD_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_5_7 srcS_H_5_7 srcS_X_5_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SPDG_GHXRO

theorem fail_SPDG_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → G n (D (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (D (P (S (⟨8, by decide⟩ : B)))) := by
    rw [value_SPD_8]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨8, by decide⟩ : B) srcS_G_7_8 srcS_H_7_8 srcS_E_0_8 srcS_C_0_8)
#print axioms fail_SPDG_GHEC

theorem fail_SPDG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (D (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (S (⟨49, by decide⟩ : B)))) := by
    rw [value_SPD_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcS_G_5_49 srcS_H_5_49 srcS_X_5_49 srcS_O_0_49 srcS_W_0_49 srcS_C_0_49)
#print axioms fail_SPDG_GHXOWC

theorem fail_SPDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P (S t)))) := by
  intro h
  have stop : ¬ H (S (D (P (S (⟨2, by decide⟩ : B))))) (D (P (S (⟨2, by decide⟩ : B)))) := beyondH (D (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDH_RE

theorem fail_SPDH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (D (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPD_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_4_5 srcS_H_4_5 srcS_X_4_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPDH_GHXRO

theorem fail_SPDH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (D (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPD_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_4_25 srcS_H_4_25 srcS_X_4_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPDH_GHXOWC

theorem fail_SPDH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (D (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨10, by decide⟩ : B) (D (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPD_64]
    exact by unfold H; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_10_64 srcS_H_10_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPDH_GHEWC

theorem fail_SPDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P (S t)))) := by
  intro h
  have stop : ¬ M (S (D (P (S (⟨2, by decide⟩ : B))))) (D (P (S (⟨2, by decide⟩ : B)))) := beyondM (D (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDM_RE

theorem fail_SPDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPDM_GHXRO

theorem fail_SPDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPDM_GHXOWC

theorem fail_SPDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (S (⟨36, by decide⟩ : B)))) := by
    rw [value_SPD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 74) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcS_G_3_36 srcS_H_3_36 srcS_M_3_36 srcS_E_0_36 srcS_W_0_36 srcS_C_0_36)
#print axioms fail_SPDM_GHMEWC

theorem fail_SPDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDX_GMRE

theorem fail_SPDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPDX_GHXRO

theorem fail_SPDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPDX_GHMEWC

theorem fail_SPDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPDX_GHXOWC

theorem fail_SPDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P (S t)))) := by
  intro h
  have stop : ¬ R (D (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDR_GMRE

theorem fail_SPDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P (S t)))) := by
  intro h
  have stop : ¬ R (D (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPDR_GHXRO

theorem fail_SPDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P (S t)))) := by
  intro h
  have stop : ¬ R (D (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPDR_GHMEWC

theorem fail_SPDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P (S t)))) := by
  intro h
  have stop : ¬ R (D (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPDR_GHXOWC

theorem fail_SPDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P (S t)))) := by
  intro h
  have stop : ¬ O (D (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDO_GMRE

theorem fail_SPDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P (S t)))) := by
  intro h
  have stop : ¬ O (D (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPDO_GHXRO

theorem fail_SPDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P (S t)))) := by
  intro h
  have stop : ¬ O (D (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPDO_GHMEWC

theorem fail_SPDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P (S t)))) := by
  intro h
  have stop : ¬ O (D (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPDO_GHXOWC

theorem fail_SPDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (P (S t)))) := by
  intro h
  have stop : ¬ W (D (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPD_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPDW_GMRE

theorem fail_SPDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (P (S t)))) := by
  intro h
  have stop : ¬ W (D (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPD_4]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPDW_GHMEWC

theorem fail_SPQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (S (⟨2, by decide⟩ : B))))) (Q (P (S (⟨2, by decide⟩ : B)))) := beyondG (Q (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPQG_RE

theorem fail_SPQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (P (S t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (S (⟨4, by decide⟩ : B))))) (Q (P (S (⟨4, by decide⟩ : B)))) := beyondG (Q (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPQG_EWC

theorem fail_SPQG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (Q (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (S (⟨7, by decide⟩ : B)))) := by
    rw [value_SPQ_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcS_G_5_7 srcS_H_5_7 srcS_X_5_7 srcS_R_0_7 srcS_O_0_7)
#print axioms fail_SPQG_GHXRO

theorem fail_SPQG_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → G n (Q (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨10, by decide⟩ : B) (Q (P (S (⟨14, by decide⟩ : B)))) := by
    rw [value_SPQ_14]
    exact by unfold G; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨14, by decide⟩ : B) srcS_G_10_14 srcS_H_10_14 srcS_E_0_14 srcS_C_0_14)
#print axioms fail_SPQG_GHEC

theorem fail_SPQG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (Q (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (S (⟨49, by decide⟩ : B)))) := by
    rw [value_SPQ_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcS_G_5_49 srcS_H_5_49 srcS_X_5_49 srcS_O_0_49 srcS_W_0_49 srcS_C_0_49)
#print axioms fail_SPQG_GHXOWC

theorem fail_SPQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (S (⟨2, by decide⟩ : B))))) (Q (P (S (⟨2, by decide⟩ : B)))) := beyondH (Q (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPQH_RE

theorem fail_SPQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (P (S t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (S (⟨4, by decide⟩ : B))))) (Q (P (S (⟨4, by decide⟩ : B)))) := beyondH (Q (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPQH_EWC

theorem fail_SPQH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (Q (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPQ_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_4_5 srcS_H_4_5 srcS_X_4_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPQH_GHXRO

theorem fail_SPQH_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → H n (Q (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨9, by decide⟩ : B) (Q (P (S (⟨14, by decide⟩ : B)))) := by
    rw [value_SPQ_14]
    exact by unfold H; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨14, by decide⟩ : B) srcS_G_9_14 srcS_H_9_14 srcS_E_0_14 srcS_C_0_14)
#print axioms fail_SPQH_GHEC

theorem fail_SPQH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (Q (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPQ_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_4_25 srcS_H_4_25 srcS_X_4_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPQH_GHXOWC

theorem fail_SPQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPQM_GMRE

theorem fail_SPQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPQM_GHMEWC

theorem fail_SPQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPQM_GHXRO

theorem fail_SPQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPQM_GHXOWC

theorem fail_SPQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (P (S t)))) := by
  intro h
  have stop : ¬ X (S (Q (P (S (⟨2, by decide⟩ : B))))) (Q (P (S (⟨2, by decide⟩ : B)))) := beyondX (Q (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPQX_RE

theorem fail_SPQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPQX_GHXRO

theorem fail_SPQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPQX_GHXOWC

theorem fail_SPQX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (Q (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (Q (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPQ_64]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_5_64 srcS_H_5_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPQX_GHEWC

theorem fail_SPQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P (S t)))) := by
  intro h
  have stop : ¬ R (Q (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPQ_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPQR_GMRE

theorem fail_SPQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P (S t)))) := by
  intro h
  have stop : ¬ R (Q (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPQR_GHXRO

theorem fail_SPQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P (S t)))) := by
  intro h
  have stop : ¬ R (Q (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPQ_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPQR_GHMEWC

theorem fail_SPQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P (S t)))) := by
  intro h
  have stop : ¬ R (Q (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPQR_GHXOWC

theorem fail_SPQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (P (S t)))) := by
  intro h
  have stop : ¬ E (Q (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPQE_GMRE

theorem fail_SPQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (P (S t)))) := by
  intro h
  have stop : ¬ E (Q (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPQE_GHMEWC

theorem fail_SPQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (P (S t)))) := by
  intro h
  have stop : ¬ O (Q (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPQO_GHXRO

theorem fail_SPQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (P (S t)))) := by
  intro h
  have stop : ¬ O (Q (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPQO_GHXOWC

theorem fail_SPFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P (S t)))) := by
  intro h
  have stop : ¬ G (S (F (P (S (⟨2, by decide⟩ : B))))) (F (P (S (⟨2, by decide⟩ : B)))) := beyondG (F (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFG_RE

theorem fail_SPFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (P (S t)))) := by
  intro h
  have stop : ¬ G (S (F (P (S (⟨4, by decide⟩ : B))))) (F (P (S (⟨4, by decide⟩ : B)))) := beyondG (F (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPFG_EWC

theorem fail_SPFG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (F (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPF_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPFG_GHXRO

theorem fail_SPFG_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → G n (F (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (F (P (S (⟨8, by decide⟩ : B)))) := by
    rw [value_SPF_8]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨8, by decide⟩ : B) srcS_G_7_8 srcS_H_7_8 srcS_E_0_8 srcS_C_0_8)
#print axioms fail_SPFG_GHEC

theorem fail_SPFG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (F (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPF_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPFG_GHXOWC

theorem fail_SPFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (P (S t)))) := by
  intro h
  have stop : ¬ H (S (F (P (S (⟨2, by decide⟩ : B))))) (F (P (S (⟨2, by decide⟩ : B)))) := beyondH (F (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFH_RE

theorem fail_SPFH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (F (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPF_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPFH_GHXRO

theorem fail_SPFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (P (S t)))) := by
  intro h
  have stop : ¬ H (S (F (P (S (⟨4, by decide⟩ : B))))) (F (P (S (⟨4, by decide⟩ : B)))) := beyondH (F (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPFH_EWC

theorem fail_SPFH_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → H n (F (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (F (P (S (⟨8, by decide⟩ : B)))) := by
    rw [value_SPF_8]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨8, by decide⟩ : B) srcS_G_6_8 srcS_H_6_8 srcS_E_0_8 srcS_C_0_8)
#print axioms fail_SPFH_GHEC

theorem fail_SPFH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (F (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPF_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPFH_GHXOWC

theorem fail_SPFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P (S t)))) := by
  intro h
  have stop : ¬ M (S (F (P (S (⟨2, by decide⟩ : B))))) (F (P (S (⟨2, by decide⟩ : B)))) := beyondM (F (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFM_RE

theorem fail_SPFM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (F (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPF_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPFM_GHXRO

theorem fail_SPFM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (F (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPF_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPFM_GHXOWC

theorem fail_SPFM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (F (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (F (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPF_64]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 120) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_7_64 srcS_H_7_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPFM_GHEWC

theorem fail_SPFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFX_GMRE

theorem fail_SPFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPFX_GHXRO

theorem fail_SPFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPFX_GHMEWC

theorem fail_SPFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPFX_GHXOWC

theorem fail_SPFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (P (S t)))) := by
  intro h
  have stop : ¬ R (F (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFR_GMRE

theorem fail_SPFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (P (S t)))) := by
  intro h
  have stop : ¬ R (F (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPFR_GHMEWC

theorem fail_SPFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P (S t)))) := by
  intro h
  have stop : ¬ O (F (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFO_GMRE

theorem fail_SPFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P (S t)))) := by
  intro h
  have stop : ¬ O (F (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPFO_GHXRO

theorem fail_SPFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P (S t)))) := by
  intro h
  have stop : ¬ O (F (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPFO_GHMEWC

theorem fail_SPFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P (S t)))) := by
  intro h
  have stop : ¬ O (F (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPFO_GHXOWC

theorem fail_SPFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P (S t)))) := by
  intro h
  have stop : ¬ W (F (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPF_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPFW_GMRE

theorem fail_SPFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P (S t)))) := by
  intro h
  have stop : ¬ W (F (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPF_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPFW_GHXRO

theorem fail_SPFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P (S t)))) := by
  intro h
  have stop : ¬ W (F (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPF_4]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPFW_GHMEWC

theorem fail_SPFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P (S t)))) := by
  intro h
  have stop : ¬ W (F (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPF_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPFW_GHXOWC

theorem fail_SPFC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (F (P (S t)))) := by
  intro h
  have stop : ¬ C (F (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPF_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPFC_GHXRO

theorem fail_SPFC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (F (P (S t)))) := by
  intro h
  have stop : ¬ C (F (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPF_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPFC_GHXOWC

theorem fail_SPLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P (S t)))) := by
  intro h
  have stop : ¬ G (S (L (P (S (⟨2, by decide⟩ : B))))) (L (P (S (⟨2, by decide⟩ : B)))) := beyondG (L (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLG_RE

theorem fail_SPLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (P (S t)))) := by
  intro h
  have stop : ¬ G (S (L (P (S (⟨4, by decide⟩ : B))))) (L (P (S (⟨4, by decide⟩ : B)))) := beyondG (L (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPLG_EWC

theorem fail_SPLG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (L (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPL_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPLG_GHXRO

theorem fail_SPLG_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → G n (L (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (L (P (S (⟨8, by decide⟩ : B)))) := by
    rw [value_SPL_8]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨8, by decide⟩ : B) srcS_G_7_8 srcS_H_7_8 srcS_E_0_8 srcS_C_0_8)
#print axioms fail_SPLG_GHEC

theorem fail_SPLG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (L (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPL_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPLG_GHXOWC

theorem fail_SPLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (P (S t)))) := by
  intro h
  have stop : ¬ H (S (L (P (S (⟨2, by decide⟩ : B))))) (L (P (S (⟨2, by decide⟩ : B)))) := beyondH (L (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLH_RE

theorem fail_SPLH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (L (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPL_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPLH_GHXRO

theorem fail_SPLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (P (S t)))) := by
  intro h
  have stop : ¬ H (S (L (P (S (⟨4, by decide⟩ : B))))) (L (P (S (⟨4, by decide⟩ : B)))) := beyondH (L (P (S (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (P (S (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPLH_EWC

theorem fail_SPLH_GHEC : ¬ (∀ n t : B, G n t → H n t → E t → C t → H n (L (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (L (P (S (⟨8, by decide⟩ : B)))) := by
    rw [value_SPL_8]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨8, by decide⟩ : B) srcS_G_6_8 srcS_H_6_8 srcS_E_0_8 srcS_C_0_8)
#print axioms fail_SPLH_GHEC

theorem fail_SPLH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (L (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPL_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPLH_GHXOWC

theorem fail_SPLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P (S t)))) := by
  intro h
  have stop : ¬ M (S (L (P (S (⟨2, by decide⟩ : B))))) (L (P (S (⟨2, by decide⟩ : B)))) := beyondM (L (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLM_RE

theorem fail_SPLM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (L (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPL_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPLM_GHXRO

theorem fail_SPLM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (L (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPL_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPLM_GHXOWC

theorem fail_SPLM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (L (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (L (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPL_64]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 60) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_7_64 srcS_H_7_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPLM_GHEWC

theorem fail_SPLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLX_GMRE

theorem fail_SPLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPLX_GHXRO

theorem fail_SPLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPLX_GHMEWC

theorem fail_SPLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPLX_GHXOWC

theorem fail_SPLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (P (S t)))) := by
  intro h
  have stop : ¬ R (L (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLR_GMRE

theorem fail_SPLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (P (S t)))) := by
  intro h
  have stop : ¬ R (L (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPLR_GHMEWC

theorem fail_SPLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P (S t)))) := by
  intro h
  have stop : ¬ O (L (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLO_GMRE

theorem fail_SPLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P (S t)))) := by
  intro h
  have stop : ¬ O (L (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPLO_GHXRO

theorem fail_SPLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P (S t)))) := by
  intro h
  have stop : ¬ O (L (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPLO_GHMEWC

theorem fail_SPLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P (S t)))) := by
  intro h
  have stop : ¬ O (L (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPLO_GHXOWC

theorem fail_SPLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P (S t)))) := by
  intro h
  have stop : ¬ W (L (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPL_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPLW_GMRE

theorem fail_SPLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P (S t)))) := by
  intro h
  have stop : ¬ W (L (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPL_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPLW_GHXRO

theorem fail_SPLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P (S t)))) := by
  intro h
  have stop : ¬ W (L (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPL_4]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPLW_GHMEWC

theorem fail_SPLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P (S t)))) := by
  intro h
  have stop : ¬ W (L (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPL_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPLW_GHXOWC

theorem fail_SPLC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (L (P (S t)))) := by
  intro h
  have stop : ¬ C (L (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPL_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPLC_GHXRO

theorem fail_SPLC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (L (P (S t)))) := by
  intro h
  have stop : ¬ C (L (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPL_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPLC_GHXOWC

theorem fail_SPPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P (S t)))) := by
  intro h
  have stop : ¬ G (S (P (P (S (⟨2, by decide⟩ : B))))) (P (P (S (⟨2, by decide⟩ : B)))) := beyondG (P (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPG_RE

theorem fail_SPPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPPG_GHXRO

theorem fail_SPPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPPG_GHXOWC

theorem fail_SPPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (P (S t)))) := by
  intro h
  have stop : ¬ G (⟨6, by decide⟩ : B) (P (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPP_64]
    exact by unfold G; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_6_64 srcS_H_6_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPPG_GHEWC

theorem fail_SPPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (P (S t)))) := by
  intro h
  have stop : ¬ H (S (P (P (S (⟨2, by decide⟩ : B))))) (P (P (S (⟨2, by decide⟩ : B)))) := beyondH (P (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPH_RE

theorem fail_SPPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPPH_GHXRO

theorem fail_SPPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPPH_GHXOWC

theorem fail_SPPH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (P (P (S t)))) := by
  intro h
  have stop : ¬ H (⟨5, by decide⟩ : B) (P (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPP_64]
    exact by unfold H; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_5_64 srcS_H_5_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPPH_GHEWC

theorem fail_SPPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPM_GMRE

theorem fail_SPPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPPM_GHMEWC

theorem fail_SPPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (S (⟨5, by decide⟩ : B)))) := by
    rw [value_SPP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcS_G_3_5 srcS_H_3_5 srcS_X_3_5 srcS_R_0_5 srcS_O_0_5)
#print axioms fail_SPPM_GHXRO

theorem fail_SPPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P (S t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (S (⟨25, by decide⟩ : B)))) := by
    rw [value_SPP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcS_G_3_25 srcS_H_3_25 srcS_X_3_25 srcS_O_0_25 srcS_W_0_25 srcS_C_0_25)
#print axioms fail_SPPM_GHXOWC

theorem fail_SPPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (P (S t)))) := by
  intro h
  have stop : ¬ X (S (P (P (S (⟨2, by decide⟩ : B))))) (P (P (S (⟨2, by decide⟩ : B)))) := beyondX (P (P (S (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (S (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPX_RE

theorem fail_SPPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPPX_GHXRO

theorem fail_SPPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPPX_GHXOWC

theorem fail_SPPX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (P (P (S t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (P (P (S (⟨64, by decide⟩ : B)))) := by
    rw [value_SPP_64]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨64, by decide⟩ : B) srcS_G_5_64 srcS_H_5_64 srcS_E_0_64 srcS_W_0_64 srcS_C_0_64)
#print axioms fail_SPPX_GHEWC

theorem fail_SPPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (P (S t)))) := by
  intro h
  have stop : ¬ E (P (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPE_GMRE

theorem fail_SPPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (P (S t)))) := by
  intro h
  have stop : ¬ E (P (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPPE_GHMEWC

theorem fail_SPPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (P (S t)))) := by
  intro h
  have stop : ¬ O (P (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPPO_GHXRO

theorem fail_SPPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (P (S t)))) := by
  intro h
  have stop : ¬ O (P (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPPO_GHXOWC

theorem fail_SPPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P (S t)))) := by
  intro h
  have stop : ¬ W (P (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPP_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPW_GMRE

theorem fail_SPPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P (S t)))) := by
  intro h
  have stop : ¬ W (P (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPPW_GHXRO

theorem fail_SPPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P (S t)))) := by
  intro h
  have stop : ¬ W (P (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPP_4]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPPW_GHMEWC

theorem fail_SPPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P (S t)))) := by
  intro h
  have stop : ¬ W (P (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPPW_GHXOWC

theorem fail_SPPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P (S t)))) := by
  intro h
  have stop : ¬ C (P (P (S (⟨2, by decide⟩ : B)))) := by
    rw [value_SPP_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcS_G_2_2 srcS_M_2_2 srcS_R_0_2 srcS_E_0_2)
#print axioms fail_SPPC_GMRE

theorem fail_SPPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P (S t)))) := by
  intro h
  have stop : ¬ C (P (P (S (⟨3, by decide⟩ : B)))) := by
    rw [value_SPP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcS_G_2_3 srcS_H_2_3 srcS_X_2_3 srcS_R_0_3 srcS_O_0_3)
#print axioms fail_SPPC_GHXRO

theorem fail_SPPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P (S t)))) := by
  intro h
  have stop : ¬ C (P (P (S (⟨4, by decide⟩ : B)))) := by
    rw [value_SPP_4]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcS_G_2_4 srcS_H_2_4 srcS_M_2_4 srcS_E_0_4 srcS_W_0_4 srcS_C_0_4)
#print axioms fail_SPPC_GHMEWC

theorem fail_SPPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P (S t)))) := by
  intro h
  have stop : ¬ C (P (P (S (⟨9, by decide⟩ : B)))) := by
    rw [value_SPP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcS_G_2_9 srcS_H_2_9 srcS_X_2_9 srcS_O_0_9 srcS_W_0_9 srcS_C_0_9)
#print axioms fail_SPPC_GHXOWC

end ProofNodes
