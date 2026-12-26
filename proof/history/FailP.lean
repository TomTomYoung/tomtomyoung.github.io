import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem srcP_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)
theorem srcP_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide
theorem srcP_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)
theorem srcP_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide
theorem srcP_G_6_9 : G (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_6_9 : H (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide
theorem srcP_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩
theorem srcP_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcP_G_5_16 : G (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_5_16 : H (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcP_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide
theorem srcP_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩
theorem srcP_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcP_G_5_9 : G (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_5_9 : H (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_4_36 : G (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_4_36 : H (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcP_M_4_36 : M (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcP_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide
theorem srcP_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩
theorem srcP_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcP_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcP_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcP_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide
theorem srcP_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcP_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide
theorem srcP_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩
theorem srcP_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcP_G_3_7 : G (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_3_7 : H (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_3_7 : X (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcP_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)
theorem srcP_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide
theorem srcP_G_3_49 : G (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_3_49 : H (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_3_49 : X (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcP_O_0_49 : O (⟨49, by decide⟩ : B) := by unfold O; decide
theorem srcP_W_0_49 : W (⟨49, by decide⟩ : B) := ⟨7, by decide⟩
theorem srcP_C_0_49 : C (⟨49, by decide⟩ : B) := ⟨7, by decide, by decide, by decide⟩
theorem srcP_G_2_7 : G (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_7 : H (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_7 : X (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_2_49 : G (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_49 : H (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_49 : X (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_7_16 : G (⟨7, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_7_16 : H (⟨7, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_9_81 : G (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_9_81 : H (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide
theorem srcP_O_0_81 : O (⟨81, by decide⟩ : B) := by unfold O; decide
theorem srcP_W_0_81 : W (⟨81, by decide⟩ : B) := ⟨9, by decide⟩
theorem srcP_C_0_81 : C (⟨81, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcP_G_8_9 : G (⟨8, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_8_9 : H (⟨8, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_6_16 : G (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_6_16 : H (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_10_16 : G (⟨10, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_10_16 : H (⟨10, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_9_16 : G (⟨9, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_9_16 : H (⟨9, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcP_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)
theorem srcP_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide
theorem srcP_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcP_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide
theorem srcP_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩
theorem srcP_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩
theorem srcP_G_7_9 : G (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_7_9 : H (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_8_16 : G (⟨8, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_8_16 : H (⟨8, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_10_81 : G (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_10_81 : H (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_3_3 : G (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcP_G_3_9 : G (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_3_9 : H (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_4_9 : G (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_4_9 : H (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcP_G_2_5 : G (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_5 : H (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_5 : X (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_G_2_11 : G (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_2_11 : H (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_2_11 : X (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcP_R_0_11 : R (⟨11, by decide⟩ : B) := primeCert 11 2 (by decide) (by decide) (by decide)
theorem srcP_O_0_11 : O (⟨11, by decide⟩ : B) := by unfold O; decide
theorem srcP_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcP_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcP_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcP_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem value_PSS_9 : (S (S (P (⟨9, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_16 : (S (S (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_36 : (S (S (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_3 : (S (S (P (⟨3, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_2 : (S (S (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_4 : (S (S (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_7 : (S (S (P (⟨7, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSS_49 : (S (S (P (⟨49, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_16 : (D (S (P (⟨16, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_81 : (D (S (P (⟨81, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_9 : (D (S (P (⟨9, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_7 : (D (S (P (⟨7, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_36 : (D (S (P (⟨36, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_49 : (D (S (P (⟨49, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_2 : (D (S (P (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_3 : (D (S (P (⟨3, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSD_4 : (D (S (P (⟨4, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_16 : (Q (S (P (⟨16, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_2 : (Q (S (P (⟨2, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_4 : (Q (S (P (⟨4, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_7 : (Q (S (P (⟨7, by decide⟩ : B)))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_49 : (Q (S (P (⟨49, by decide⟩ : B)))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_3 : (Q (S (P (⟨3, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_9 : (Q (S (P (⟨9, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSQ_36 : (Q (S (P (⟨36, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSF_16 : (F (S (P (⟨16, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSF_9 : (F (S (P (⟨9, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSF_36 : (F (S (P (⟨36, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSF_2 : (F (S (P (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSF_3 : (F (S (P (⟨3, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSF_4 : (F (S (P (⟨4, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSL_16 : (L (S (P (⟨16, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSL_9 : (L (S (P (⟨9, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSL_36 : (L (S (P (⟨36, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSL_2 : (L (S (P (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSL_3 : (L (S (P (⟨3, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSL_4 : (L (S (P (⟨4, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_5 : (P (S (P (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_25 : (P (S (P (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_36 : (P (S (P (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_3 : (P (S (P (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_9 : (P (S (P (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_2 : (P (S (P (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PSP_4 : (P (S (P (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_9 : (S (D (P (⟨9, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_16 : (S (D (P (⟨16, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_2 : (S (D (P (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_3 : (S (D (P (⟨3, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_4 : (S (D (P (⟨4, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_7 : (S (D (P (⟨7, by decide⟩ : B)))) = (⟨15, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDS_49 : (S (D (P (⟨49, by decide⟩ : B)))) = (⟨15, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_16 : (D (D (P (⟨16, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_5 : (D (D (P (⟨5, by decide⟩ : B)))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_25 : (D (D (P (⟨25, by decide⟩ : B)))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_36 : (D (D (P (⟨36, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_2 : (D (D (P (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_3 : (D (D (P (⟨3, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_4 : (D (D (P (⟨4, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDD_9 : (D (D (P (⟨9, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_5 : (Q (D (P (⟨5, by decide⟩ : B)))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_25 : (Q (D (P (⟨25, by decide⟩ : B)))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_36 : (Q (D (P (⟨36, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_2 : (Q (D (P (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_3 : (Q (D (P (⟨3, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_4 : (Q (D (P (⟨4, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDQ_9 : (Q (D (P (⟨9, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDF_9 : (F (D (P (⟨9, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDF_16 : (F (D (P (⟨16, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDF_2 : (F (D (P (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDF_3 : (F (D (P (⟨3, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDF_4 : (F (D (P (⟨4, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDL_9 : (L (D (P (⟨9, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDL_16 : (L (D (P (⟨16, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDL_2 : (L (D (P (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDL_3 : (L (D (P (⟨3, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDL_4 : (L (D (P (⟨4, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_5 : (P (D (P (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_25 : (P (D (P (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_36 : (P (D (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_2 : (P (D (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_3 : (P (D (P (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_4 : (P (D (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PDP_9 : (P (D (P (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_16 : (S (Q (P (⟨16, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_81 : (S (Q (P (⟨81, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_2 : (S (Q (P (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_4 : (S (Q (P (⟨4, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_5 : (S (Q (P (⟨5, by decide⟩ : B)))) = (⟨26, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_25 : (S (Q (P (⟨25, by decide⟩ : B)))) = (⟨26, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_3 : (S (Q (P (⟨3, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQS_9 : (S (Q (P (⟨9, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_16 : (D (Q (P (⟨16, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_5 : (D (Q (P (⟨5, by decide⟩ : B)))) = (⟨50, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_25 : (D (Q (P (⟨25, by decide⟩ : B)))) = (⟨50, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_36 : (D (Q (P (⟨36, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_2 : (D (Q (P (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_3 : (D (Q (P (⟨3, by decide⟩ : B)))) = (⟨18, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_4 : (D (Q (P (⟨4, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQD_9 : (D (Q (P (⟨9, by decide⟩ : B)))) = (⟨18, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQQ_3 : (Q (Q (P (⟨3, by decide⟩ : B)))) = (⟨81, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQQ_9 : (Q (Q (P (⟨9, by decide⟩ : B)))) = (⟨81, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQQ_36 : (Q (Q (P (⟨36, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQQ_2 : (Q (Q (P (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQQ_4 : (Q (Q (P (⟨4, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQF_16 : (F (Q (P (⟨16, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQF_2 : (F (Q (P (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQF_3 : (F (Q (P (⟨3, by decide⟩ : B)))) = (⟨362880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQF_4 : (F (Q (P (⟨4, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQF_9 : (F (Q (P (⟨9, by decide⟩ : B)))) = (⟨362880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQL_16 : (L (Q (P (⟨16, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQL_2 : (L (Q (P (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQL_3 : (L (Q (P (⟨3, by decide⟩ : B)))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQL_4 : (L (Q (P (⟨4, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQL_9 : (L (Q (P (⟨9, by decide⟩ : B)))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQP_9 : (P (Q (P (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQP_36 : (P (Q (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQP_2 : (P (Q (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQP_3 : (P (Q (P (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PQP_4 : (P (Q (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_9 : (S (F (P (⟨9, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_36 : (S (F (P (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_2 : (S (F (P (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_3 : (S (F (P (⟨3, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_4 : (S (F (P (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_5 : (S (F (P (⟨5, by decide⟩ : B)))) = (⟨121, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFS_25 : (S (F (P (⟨25, by decide⟩ : B)))) = (⟨121, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFD_16 : (D (F (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFD_36 : (D (F (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFD_9 : (D (F (P (⟨9, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFD_2 : (D (F (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFD_3 : (D (F (P (⟨3, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFD_4 : (D (F (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFQ_16 : (Q (F (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFQ_36 : (Q (F (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFQ_9 : (Q (F (P (⟨9, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFQ_2 : (Q (F (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFQ_3 : (Q (F (P (⟨3, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFQ_4 : (Q (F (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFF_36 : (F (F (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFF_2 : (F (F (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFF_4 : (F (F (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFF_9 : (F (F (P (⟨9, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFF_3 : (F (F (P (⟨3, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFL_36 : (L (F (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFL_2 : (L (F (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFL_4 : (L (F (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFL_9 : (L (F (P (⟨9, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFL_3 : (L (F (P (⟨3, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_5 : (P (F (P (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_25 : (P (F (P (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_36 : (P (F (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_2 : (P (F (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_3 : (P (F (P (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_4 : (P (F (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PFP_9 : (P (F (P (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLS_9 : (S (L (P (⟨9, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLS_36 : (S (L (P (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLS_2 : (S (L (P (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLS_3 : (S (L (P (⟨3, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLS_4 : (S (L (P (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLS_11 : (S (L (P (⟨11, by decide⟩ : B)))) = (⟨27721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLD_16 : (D (L (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLD_36 : (D (L (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLD_9 : (D (L (P (⟨9, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLD_2 : (D (L (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLD_3 : (D (L (P (⟨3, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLD_4 : (D (L (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLQ_16 : (Q (L (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLQ_36 : (Q (L (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLQ_9 : (Q (L (P (⟨9, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLQ_2 : (Q (L (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLQ_3 : (Q (L (P (⟨3, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLQ_4 : (Q (L (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLF_36 : (F (L (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLF_2 : (F (L (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLF_4 : (F (L (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLF_9 : (F (L (P (⟨9, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLF_3 : (F (L (P (⟨3, by decide⟩ : B)))) = (⟨720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLL_36 : (L (L (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLL_2 : (L (L (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLL_4 : (L (L (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLL_9 : (L (L (P (⟨9, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLL_3 : (L (L (P (⟨3, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_5 : (P (L (P (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_25 : (P (L (P (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_36 : (P (L (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_2 : (P (L (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_3 : (P (L (P (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_4 : (P (L (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PLP_9 : (P (L (P (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_9 : (S (P (P (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_36 : (S (P (P (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_2 : (S (P (P (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_4 : (S (P (P (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_5 : (S (P (P (⟨5, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_25 : (S (P (P (⟨25, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPS_3 : (S (P (P (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_9 : (D (P (P (⟨9, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_16 : (D (P (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_36 : (D (P (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_5 : (D (P (P (⟨5, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_25 : (D (P (P (⟨25, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_2 : (D (P (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_3 : (D (P (P (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPD_4 : (D (P (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_16 : (Q (P (P (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_81 : (Q (P (P (⟨81, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_36 : (Q (P (P (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_3 : (Q (P (P (⟨3, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_9 : (Q (P (P (⟨9, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_2 : (Q (P (P (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPQ_4 : (Q (P (P (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPF_9 : (F (P (P (⟨9, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPF_36 : (F (P (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPF_2 : (F (P (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPF_4 : (F (P (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPF_3 : (F (P (P (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPL_9 : (L (P (P (⟨9, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPL_36 : (L (P (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPL_2 : (L (P (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPL_4 : (L (P (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPL_3 : (L (P (P (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPP_9 : (P (P (P (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPP_36 : (P (P (P (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPP_2 : (P (P (P (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPP_3 : (P (P (P (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_PPP_4 : (P (P (P (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem fail_PSSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S (P t)))) := by
  intro h
  have stop : ¬ G (S (S (S (P (⟨2, by decide⟩ : B))))) (S (S (P (⟨2, by decide⟩ : B)))) := beyondG (S (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSSG_RE

theorem fail_PSSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S (P t)))) := by
  intro h
  have stop : ¬ G (S (S (S (P (⟨3, by decide⟩ : B))))) (S (S (P (⟨3, by decide⟩ : B)))) := beyondG (S (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSSG_RO

theorem fail_PSSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨6, by decide⟩ : B) (S (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSS_9]
    exact by unfold G; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_6_9 srcP_H_6_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSSG_GHOWC

theorem fail_PSSG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (S (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (S (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSS_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSSG_GHEWC

theorem fail_PSSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S (P t)))) := by
  intro h
  have stop : ¬ H (S (S (S (P (⟨2, by decide⟩ : B))))) (S (S (P (⟨2, by decide⟩ : B)))) := beyondH (S (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSSH_RE

theorem fail_PSSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S (P t)))) := by
  intro h
  have stop : ¬ H (S (S (S (P (⟨3, by decide⟩ : B))))) (S (S (P (⟨3, by decide⟩ : B)))) := beyondH (S (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSSH_RO

theorem fail_PSSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨5, by decide⟩ : B) (S (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSS_9]
    exact by unfold H; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSSH_GHOWC

theorem fail_PSSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (S (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSS_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSSH_GHMEWC

theorem fail_PSSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (S (P t)))) := by
  intro h
  have stop : ¬ M (S (S (S (P (⟨2, by decide⟩ : B))))) (S (S (P (⟨2, by decide⟩ : B)))) := beyondM (S (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSSM_RE

theorem fail_PSSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSSM_GHXRO

theorem fail_PSSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSSM_GHXOWC

theorem fail_PSSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSSM_GHMEWC

theorem fail_PSSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSSX_GMRE

theorem fail_PSSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSSX_GHMEWC

theorem fail_PSSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (P (⟨7, by decide⟩ : B)))) := by
    rw [value_PSS_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcP_G_3_7 srcP_H_3_7 srcP_X_3_7 srcP_R_0_7 srcP_O_0_7)
#print axioms fail_PSSX_GHXRO

theorem fail_PSSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (P (⟨49, by decide⟩ : B)))) := by
    rw [value_PSS_49]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) srcP_G_3_49 srcP_H_3_49 srcP_X_3_49 srcP_O_0_49 srcP_W_0_49 srcP_C_0_49)
#print axioms fail_PSSX_GHXOWC

theorem fail_PSSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (S (P t)))) := by
  intro h
  have stop : ¬ R (S (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSSR_GMRE

theorem fail_PSSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S (P t)))) := by
  intro h
  have stop : ¬ R (S (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSSR_GHMEWC

theorem fail_PSSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S (P t)))) := by
  intro h
  have stop : ¬ R (S (S (P (⟨7, by decide⟩ : B)))) := by
    rw [value_PSS_7]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcP_G_2_7 srcP_H_2_7 srcP_X_2_7 srcP_R_0_7 srcP_O_0_7)
#print axioms fail_PSSR_GHXRO

theorem fail_PSSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S (P t)))) := by
  intro h
  have stop : ¬ R (S (S (P (⟨49, by decide⟩ : B)))) := by
    rw [value_PSS_49]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) srcP_G_2_49 srcP_H_2_49 srcP_X_2_49 srcP_O_0_49 srcP_W_0_49 srcP_C_0_49)
#print axioms fail_PSSR_GHXOWC

theorem fail_PSSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (S (P t)))) := by
  intro h
  have stop : ¬ E (S (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSSE_GHXRO

theorem fail_PSSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (S (P t)))) := by
  intro h
  have stop : ¬ E (S (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSSE_GHXOWC

theorem fail_PSSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (S (P t)))) := by
  intro h
  have stop : ¬ O (S (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSSO_GMRE

theorem fail_PSSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (S (P t)))) := by
  intro h
  have stop : ¬ O (S (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSSO_GHMEWC

theorem fail_PSSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S (P t)))) := by
  intro h
  have stop : ¬ W (S (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSS_3]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSSW_GHXRO

theorem fail_PSSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S (P t)))) := by
  intro h
  have stop : ¬ W (S (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSS_9]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSSW_GHXOWC

theorem fail_PSSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (S (P t)))) := by
  intro h
  have stop : ¬ C (S (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSS_3]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSSC_GHXRO

theorem fail_PSSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (S (P t)))) := by
  intro h
  have stop : ¬ C (S (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSS_9]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSSC_GHXOWC

theorem fail_PSDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S (P t)))) := by
  intro h
  have stop : ¬ G (S (D (S (P (⟨2, by decide⟩ : B))))) (D (S (P (⟨2, by decide⟩ : B)))) := beyondG (D (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDG_RE

theorem fail_PSDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S (P t)))) := by
  intro h
  have stop : ¬ G (S (D (S (P (⟨3, by decide⟩ : B))))) (D (S (P (⟨3, by decide⟩ : B)))) := beyondG (D (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSDG_RO

theorem fail_PSDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (D (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSD_16]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_7_16 srcP_H_7_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSDG_GHEWC

theorem fail_PSDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨9, by decide⟩ : B) (D (S (P (⟨81, by decide⟩ : B)))) := by
    rw [value_PSD_81]
    exact by unfold G; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) srcP_G_9_81 srcP_H_9_81 srcP_O_0_81 srcP_W_0_81 srcP_C_0_81)
#print axioms fail_PSDG_GHOWC

theorem fail_PSDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S (P t)))) := by
  intro h
  have stop : ¬ H (S (D (S (P (⟨2, by decide⟩ : B))))) (D (S (P (⟨2, by decide⟩ : B)))) := beyondH (D (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDH_RE

theorem fail_PSDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S (P t)))) := by
  intro h
  have stop : ¬ H (S (D (S (P (⟨3, by decide⟩ : B))))) (D (S (P (⟨3, by decide⟩ : B)))) := beyondH (D (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSDH_RO

theorem fail_PSDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨8, by decide⟩ : B) (D (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSD_9]
    exact by unfold H; decide
  exact stop (h (⟨8, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_8_9 srcP_H_8_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSDH_GHOWC

theorem fail_PSDH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (D (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (D (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSD_16]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_6_16 srcP_H_6_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSDH_GHEWC

theorem fail_PSDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S (P t)))) := by
  intro h
  have stop : ¬ M (S (D (S (P (⟨2, by decide⟩ : B))))) (D (S (P (⟨2, by decide⟩ : B)))) := beyondM (D (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDM_RE

theorem fail_PSDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (P (⟨7, by decide⟩ : B)))) := by
    rw [value_PSD_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcP_G_3_7 srcP_H_3_7 srcP_X_3_7 srcP_R_0_7 srcP_O_0_7)
#print axioms fail_PSDM_GHXRO

theorem fail_PSDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (D (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSD_36]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSDM_GHMEWC

theorem fail_PSDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (P (⟨49, by decide⟩ : B)))) := by
    rw [value_PSD_49]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) srcP_G_3_49 srcP_H_3_49 srcP_X_3_49 srcP_O_0_49 srcP_W_0_49 srcP_C_0_49)
#print axioms fail_PSDM_GHXOWC

theorem fail_PSDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDX_GMRE

theorem fail_PSDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSDX_GHXRO

theorem fail_PSDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSDX_GHMEWC

theorem fail_PSDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSDX_GHXOWC

theorem fail_PSDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S (P t)))) := by
  intro h
  have stop : ¬ R (D (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDR_GMRE

theorem fail_PSDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S (P t)))) := by
  intro h
  have stop : ¬ R (D (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSDR_GHXRO

theorem fail_PSDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S (P t)))) := by
  intro h
  have stop : ¬ R (D (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSDR_GHMEWC

theorem fail_PSDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S (P t)))) := by
  intro h
  have stop : ¬ R (D (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSDR_GHXOWC

theorem fail_PSDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S (P t)))) := by
  intro h
  have stop : ¬ O (D (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDO_GMRE

theorem fail_PSDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S (P t)))) := by
  intro h
  have stop : ¬ O (D (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSDO_GHXRO

theorem fail_PSDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S (P t)))) := by
  intro h
  have stop : ¬ O (D (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSDO_GHMEWC

theorem fail_PSDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S (P t)))) := by
  intro h
  have stop : ¬ O (D (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSDO_GHXOWC

theorem fail_PSDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S (P t)))) := by
  intro h
  have stop : ¬ W (D (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSD_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSDW_GMRE

theorem fail_PSDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S (P t)))) := by
  intro h
  have stop : ¬ W (D (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSD_3]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSDW_GHXRO

theorem fail_PSDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S (P t)))) := by
  intro h
  have stop : ¬ W (D (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSD_4]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSDW_GHMEWC

theorem fail_PSDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S (P t)))) := by
  intro h
  have stop : ¬ W (D (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSD_9]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSDW_GHXOWC

theorem fail_PSQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (P (⟨2, by decide⟩ : B))))) (Q (S (P (⟨2, by decide⟩ : B)))) := beyondG (Q (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSQG_RE

theorem fail_PSQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (P (⟨3, by decide⟩ : B))))) (Q (S (P (⟨3, by decide⟩ : B)))) := beyondG (Q (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSQG_RO

theorem fail_PSQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (P (⟨9, by decide⟩ : B))))) (Q (S (P (⟨9, by decide⟩ : B)))) := beyondG (Q (S (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSQG_OWC

theorem fail_PSQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨10, by decide⟩ : B) (Q (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSQ_16]
    exact by unfold G; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_10_16 srcP_H_10_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSQG_GHEWC

theorem fail_PSQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (P (⟨2, by decide⟩ : B))))) (Q (S (P (⟨2, by decide⟩ : B)))) := beyondH (Q (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSQH_RE

theorem fail_PSQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (P (⟨3, by decide⟩ : B))))) (Q (S (P (⟨3, by decide⟩ : B)))) := beyondH (Q (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSQH_RO

theorem fail_PSQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (P (⟨9, by decide⟩ : B))))) (Q (S (P (⟨9, by decide⟩ : B)))) := beyondH (Q (S (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSQH_OWC

theorem fail_PSQH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (Q (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨9, by decide⟩ : B) (Q (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSQ_16]
    exact by unfold H; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_9_16 srcP_H_9_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSQH_GHEWC

theorem fail_PSQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSQM_GMRE

theorem fail_PSQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSQM_GHMEWC

theorem fail_PSQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (P (⟨7, by decide⟩ : B)))) := by
    rw [value_PSQ_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 64) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcP_G_3_7 srcP_H_3_7 srcP_X_3_7 srcP_R_0_7 srcP_O_0_7)
#print axioms fail_PSQM_GHXRO

theorem fail_PSQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (P (⟨49, by decide⟩ : B)))) := by
    rw [value_PSQ_49]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 64) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) srcP_G_3_49 srcP_H_3_49 srcP_X_3_49 srcP_O_0_49 srcP_W_0_49 srcP_C_0_49)
#print axioms fail_PSQM_GHXOWC

theorem fail_PSQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (S (P t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (P (⟨2, by decide⟩ : B))))) (Q (S (P (⟨2, by decide⟩ : B)))) := beyondX (Q (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSQX_RE

theorem fail_PSQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSQX_GHXRO

theorem fail_PSQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSQX_GHXOWC

theorem fail_PSQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSQ_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSQX_GHMEWC

theorem fail_PSQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S (P t)))) := by
  intro h
  have stop : ¬ R (Q (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSQ_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSQR_GMRE

theorem fail_PSQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S (P t)))) := by
  intro h
  have stop : ¬ R (Q (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSQR_GHXRO

theorem fail_PSQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S (P t)))) := by
  intro h
  have stop : ¬ R (Q (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSQ_4]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSQR_GHMEWC

theorem fail_PSQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S (P t)))) := by
  intro h
  have stop : ¬ R (Q (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSQR_GHXOWC

theorem fail_PSQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (S (P t)))) := by
  intro h
  have stop : ¬ E (Q (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSQE_GMRE

theorem fail_PSQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (S (P t)))) := by
  intro h
  have stop : ¬ E (Q (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSQE_GHMEWC

theorem fail_PSQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (S (P t)))) := by
  intro h
  have stop : ¬ O (Q (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSQO_GHXRO

theorem fail_PSQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (S (P t)))) := by
  intro h
  have stop : ¬ O (Q (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSQO_GHXOWC

theorem fail_PSFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S (P t)))) := by
  intro h
  have stop : ¬ G (S (F (S (P (⟨2, by decide⟩ : B))))) (F (S (P (⟨2, by decide⟩ : B)))) := beyondG (F (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFG_RE

theorem fail_PSFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S (P t)))) := by
  intro h
  have stop : ¬ G (S (F (S (P (⟨3, by decide⟩ : B))))) (F (S (P (⟨3, by decide⟩ : B)))) := beyondG (F (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFG_RO

theorem fail_PSFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S (P t)))) := by
  intro h
  have stop : ¬ G (S (F (S (P (⟨9, by decide⟩ : B))))) (F (S (P (⟨9, by decide⟩ : B)))) := beyondG (F (S (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFG_OWC

theorem fail_PSFG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (F (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (F (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSF_16]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_7_16 srcP_H_7_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSFG_GHEWC

theorem fail_PSFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S (P t)))) := by
  intro h
  have stop : ¬ H (S (F (S (P (⟨2, by decide⟩ : B))))) (F (S (P (⟨2, by decide⟩ : B)))) := beyondH (F (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFH_RE

theorem fail_PSFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S (P t)))) := by
  intro h
  have stop : ¬ H (S (F (S (P (⟨3, by decide⟩ : B))))) (F (S (P (⟨3, by decide⟩ : B)))) := beyondH (F (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFH_RO

theorem fail_PSFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S (P t)))) := by
  intro h
  have stop : ¬ H (S (F (S (P (⟨9, by decide⟩ : B))))) (F (S (P (⟨9, by decide⟩ : B)))) := beyondH (F (S (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFH_OWC

theorem fail_PSFH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (F (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (F (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSF_16]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_6_16 srcP_H_6_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSFH_GHEWC

theorem fail_PSFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S (P t)))) := by
  intro h
  have stop : ¬ M (S (F (S (P (⟨2, by decide⟩ : B))))) (F (S (P (⟨2, by decide⟩ : B)))) := beyondM (F (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFM_RE

theorem fail_PSFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S (P t)))) := by
  intro h
  have stop : ¬ M (S (F (S (P (⟨3, by decide⟩ : B))))) (F (S (P (⟨3, by decide⟩ : B)))) := beyondM (F (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFM_RO

theorem fail_PSFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (F (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSF_9]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 24) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFM_GHOWC

theorem fail_PSFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (F (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSF_36]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSFM_GHMEWC

theorem fail_PSFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFX_GMRE

theorem fail_PSFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFX_GHXRO

theorem fail_PSFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSFX_GHMEWC

theorem fail_PSFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFX_GHXOWC

theorem fail_PSFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S (P t)))) := by
  intro h
  have stop : ¬ R (F (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFR_GMRE

theorem fail_PSFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S (P t)))) := by
  intro h
  have stop : ¬ R (F (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFR_GHXRO

theorem fail_PSFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S (P t)))) := by
  intro h
  have stop : ¬ R (F (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSFR_GHMEWC

theorem fail_PSFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S (P t)))) := by
  intro h
  have stop : ¬ R (F (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFR_GHXOWC

theorem fail_PSFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S (P t)))) := by
  intro h
  have stop : ¬ O (F (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFO_GMRE

theorem fail_PSFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S (P t)))) := by
  intro h
  have stop : ¬ O (F (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFO_GHXRO

theorem fail_PSFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S (P t)))) := by
  intro h
  have stop : ¬ O (F (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSFO_GHMEWC

theorem fail_PSFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S (P t)))) := by
  intro h
  have stop : ¬ O (F (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFO_GHXOWC

theorem fail_PSFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S (P t)))) := by
  intro h
  have stop : ¬ W (F (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSF_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSFW_GMRE

theorem fail_PSFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S (P t)))) := by
  intro h
  have stop : ¬ W (F (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSF_3]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSFW_GHXRO

theorem fail_PSFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S (P t)))) := by
  intro h
  have stop : ¬ W (F (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSF_4]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSFW_GHMEWC

theorem fail_PSFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S (P t)))) := by
  intro h
  have stop : ¬ W (F (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSF_9]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSFW_GHXOWC

theorem fail_PSLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S (P t)))) := by
  intro h
  have stop : ¬ G (S (L (S (P (⟨2, by decide⟩ : B))))) (L (S (P (⟨2, by decide⟩ : B)))) := beyondG (L (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLG_RE

theorem fail_PSLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S (P t)))) := by
  intro h
  have stop : ¬ G (S (L (S (P (⟨3, by decide⟩ : B))))) (L (S (P (⟨3, by decide⟩ : B)))) := beyondG (L (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLG_RO

theorem fail_PSLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S (P t)))) := by
  intro h
  have stop : ¬ G (S (L (S (P (⟨9, by decide⟩ : B))))) (L (S (P (⟨9, by decide⟩ : B)))) := beyondG (L (S (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLG_OWC

theorem fail_PSLG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (L (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (L (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSL_16]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_7_16 srcP_H_7_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSLG_GHEWC

theorem fail_PSLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S (P t)))) := by
  intro h
  have stop : ¬ H (S (L (S (P (⟨2, by decide⟩ : B))))) (L (S (P (⟨2, by decide⟩ : B)))) := beyondH (L (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLH_RE

theorem fail_PSLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S (P t)))) := by
  intro h
  have stop : ¬ H (S (L (S (P (⟨3, by decide⟩ : B))))) (L (S (P (⟨3, by decide⟩ : B)))) := beyondH (L (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLH_RO

theorem fail_PSLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S (P t)))) := by
  intro h
  have stop : ¬ H (S (L (S (P (⟨9, by decide⟩ : B))))) (L (S (P (⟨9, by decide⟩ : B)))) := beyondH (L (S (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLH_OWC

theorem fail_PSLH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (L (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (L (S (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PSL_16]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_6_16 srcP_H_6_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PSLH_GHEWC

theorem fail_PSLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S (P t)))) := by
  intro h
  have stop : ¬ M (S (L (S (P (⟨2, by decide⟩ : B))))) (L (S (P (⟨2, by decide⟩ : B)))) := beyondM (L (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLM_RE

theorem fail_PSLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S (P t)))) := by
  intro h
  have stop : ¬ M (S (L (S (P (⟨3, by decide⟩ : B))))) (L (S (P (⟨3, by decide⟩ : B)))) := beyondM (L (S (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLM_RO

theorem fail_PSLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (L (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSL_9]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 12) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLM_GHOWC

theorem fail_PSLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (L (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSL_36]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSLM_GHMEWC

theorem fail_PSLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLX_GMRE

theorem fail_PSLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLX_GHXRO

theorem fail_PSLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSLX_GHMEWC

theorem fail_PSLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLX_GHXOWC

theorem fail_PSLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S (P t)))) := by
  intro h
  have stop : ¬ R (L (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLR_GMRE

theorem fail_PSLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S (P t)))) := by
  intro h
  have stop : ¬ R (L (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLR_GHXRO

theorem fail_PSLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S (P t)))) := by
  intro h
  have stop : ¬ R (L (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSLR_GHMEWC

theorem fail_PSLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S (P t)))) := by
  intro h
  have stop : ¬ R (L (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLR_GHXOWC

theorem fail_PSLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S (P t)))) := by
  intro h
  have stop : ¬ O (L (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLO_GMRE

theorem fail_PSLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S (P t)))) := by
  intro h
  have stop : ¬ O (L (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLO_GHXRO

theorem fail_PSLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S (P t)))) := by
  intro h
  have stop : ¬ O (L (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSLO_GHMEWC

theorem fail_PSLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S (P t)))) := by
  intro h
  have stop : ¬ O (L (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLO_GHXOWC

theorem fail_PSLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S (P t)))) := by
  intro h
  have stop : ¬ W (L (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSL_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSLW_GMRE

theorem fail_PSLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S (P t)))) := by
  intro h
  have stop : ¬ W (L (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSL_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSLW_GHXRO

theorem fail_PSLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S (P t)))) := by
  intro h
  have stop : ¬ W (L (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSL_4]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSLW_GHMEWC

theorem fail_PSLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S (P t)))) := by
  intro h
  have stop : ¬ W (L (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSL_9]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSLW_GHXOWC

theorem fail_PSPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S (P t)))) := by
  intro h
  have stop : ¬ G (S (P (S (P (⟨2, by decide⟩ : B))))) (P (S (P (⟨2, by decide⟩ : B)))) := beyondG (P (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPG_RE

theorem fail_PSPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PSP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PSPG_GHXRO

theorem fail_PSPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PSP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PSPG_GHXOWC

theorem fail_PSPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (S (P t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSP_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSPG_GHMEWC

theorem fail_PSPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (S (P t)))) := by
  intro h
  have stop : ¬ H (S (P (S (P (⟨2, by decide⟩ : B))))) (P (S (P (⟨2, by decide⟩ : B)))) := beyondH (P (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPH_RE

theorem fail_PSPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSPH_GHXRO

theorem fail_PSPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSPH_GHXOWC

theorem fail_PSPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (S (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSP_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSPH_GHMEWC

theorem fail_PSPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPM_GMRE

theorem fail_PSPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSPM_GHMEWC

theorem fail_PSPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PSP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PSPM_GHXRO

theorem fail_PSPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PSP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PSPM_GHXOWC

theorem fail_PSPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (S (P t)))) := by
  intro h
  have stop : ¬ X (S (P (S (P (⟨2, by decide⟩ : B))))) (P (S (P (⟨2, by decide⟩ : B)))) := beyondX (P (S (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPX_RE

theorem fail_PSPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSPX_GHXRO

theorem fail_PSPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSPX_GHXOWC

theorem fail_PSPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (S (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (S (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PSP_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PSPX_GHMEWC

theorem fail_PSPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (S (P t)))) := by
  intro h
  have stop : ¬ E (P (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPE_GMRE

theorem fail_PSPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (S (P t)))) := by
  intro h
  have stop : ¬ E (P (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSPE_GHMEWC

theorem fail_PSPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (S (P t)))) := by
  intro h
  have stop : ¬ O (P (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSPO_GHXRO

theorem fail_PSPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (S (P t)))) := by
  intro h
  have stop : ¬ O (P (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSPO_GHXOWC

theorem fail_PSPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S (P t)))) := by
  intro h
  have stop : ¬ W (P (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSP_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPW_GMRE

theorem fail_PSPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S (P t)))) := by
  intro h
  have stop : ¬ W (P (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSPW_GHXRO

theorem fail_PSPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S (P t)))) := by
  intro h
  have stop : ¬ W (P (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSP_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSPW_GHMEWC

theorem fail_PSPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S (P t)))) := by
  intro h
  have stop : ¬ W (P (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSPW_GHXOWC

theorem fail_PSPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S (P t)))) := by
  intro h
  have stop : ¬ C (P (S (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PSP_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PSPC_GMRE

theorem fail_PSPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S (P t)))) := by
  intro h
  have stop : ¬ C (P (S (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PSP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PSPC_GHXRO

theorem fail_PSPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S (P t)))) := by
  intro h
  have stop : ¬ C (P (S (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PSP_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PSPC_GHMEWC

theorem fail_PSPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S (P t)))) := by
  intro h
  have stop : ¬ C (P (S (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PSP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PSPC_GHXOWC

theorem fail_PDSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D (P t)))) := by
  intro h
  have stop : ¬ G (S (S (D (P (⟨2, by decide⟩ : B))))) (S (D (P (⟨2, by decide⟩ : B)))) := beyondG (S (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSG_RE

theorem fail_PDSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D (P t)))) := by
  intro h
  have stop : ¬ G (S (S (D (P (⟨3, by decide⟩ : B))))) (S (D (P (⟨3, by decide⟩ : B)))) := beyondG (S (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDSG_RO

theorem fail_PDSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (D (P t)))) := by
  intro h
  have stop : ¬ G (⟨8, by decide⟩ : B) (S (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDS_9]
    exact by unfold G; decide
  exact stop (h (⟨8, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_8_9 srcP_H_8_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDSG_GHOWC

theorem fail_PDSG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (S (D (P t)))) := by
  intro h
  have stop : ¬ G (⟨6, by decide⟩ : B) (S (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDS_16]
    exact by unfold G; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_6_16 srcP_H_6_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDSG_GHEWC

theorem fail_PDSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D (P t)))) := by
  intro h
  have stop : ¬ H (S (S (D (P (⟨2, by decide⟩ : B))))) (S (D (P (⟨2, by decide⟩ : B)))) := beyondH (S (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSH_RE

theorem fail_PDSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D (P t)))) := by
  intro h
  have stop : ¬ H (S (S (D (P (⟨3, by decide⟩ : B))))) (S (D (P (⟨3, by decide⟩ : B)))) := beyondH (S (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDSH_RO

theorem fail_PDSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨7, by decide⟩ : B) (S (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDS_9]
    exact by unfold H; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDSH_GHOWC

theorem fail_PDSH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (S (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨5, by decide⟩ : B) (S (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDS_16]
    exact by unfold H; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDSH_GHEWC

theorem fail_PDSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSM_GMRE

theorem fail_PDSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDSM_GHXRO

theorem fail_PDSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDSM_GHMEWC

theorem fail_PDSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDSM_GHXOWC

theorem fail_PDSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D (P t)))) := by
  intro h
  have stop : ¬ X (S (S (D (P (⟨2, by decide⟩ : B))))) (S (D (P (⟨2, by decide⟩ : B)))) := beyondX (S (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSX_RE

theorem fail_PDSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (P (⟨7, by decide⟩ : B)))) := by
    rw [value_PDS_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcP_G_3_7 srcP_H_3_7 srcP_X_3_7 srcP_R_0_7 srcP_O_0_7)
#print axioms fail_PDSX_GHXRO

theorem fail_PDSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDS_16]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDSX_GHEWC

theorem fail_PDSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (P (⟨49, by decide⟩ : B)))) := by
    rw [value_PDS_49]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨49, by decide⟩ : B) srcP_G_3_49 srcP_H_3_49 srcP_X_3_49 srcP_O_0_49 srcP_W_0_49 srcP_C_0_49)
#print axioms fail_PDSX_GHXOWC

theorem fail_PDSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D (P t)))) := by
  intro h
  have stop : ¬ R (S (D (P (⟨7, by decide⟩ : B)))) := by
    rw [value_PDS_7]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcP_G_2_7 srcP_H_2_7 srcP_X_2_7 srcP_R_0_7 srcP_O_0_7)
#print axioms fail_PDSR_GHXRO

theorem fail_PDSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D (P t)))) := by
  intro h
  have stop : ¬ R (S (D (P (⟨49, by decide⟩ : B)))) := by
    rw [value_PDS_49]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) srcP_G_2_49 srcP_H_2_49 srcP_X_2_49 srcP_O_0_49 srcP_W_0_49 srcP_C_0_49)
#print axioms fail_PDSR_GHXOWC

theorem fail_PDSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D (P t)))) := by
  intro h
  have stop : ¬ E (S (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSE_GMRE

theorem fail_PDSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D (P t)))) := by
  intro h
  have stop : ¬ E (S (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDSE_GHXRO

theorem fail_PDSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D (P t)))) := by
  intro h
  have stop : ¬ E (S (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDSE_GHMEWC

theorem fail_PDSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D (P t)))) := by
  intro h
  have stop : ¬ E (S (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDSE_GHXOWC

theorem fail_PDSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (D (P t)))) := by
  intro h
  have stop : ¬ W (S (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSW_GMRE

theorem fail_PDSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D (P t)))) := by
  intro h
  have stop : ¬ W (S (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDS_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDSW_GHXRO

theorem fail_PDSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D (P t)))) := by
  intro h
  have stop : ¬ W (S (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDS_4]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDSW_GHMEWC

theorem fail_PDSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D (P t)))) := by
  intro h
  have stop : ¬ W (S (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDS_9]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDSW_GHXOWC

theorem fail_PDSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (D (P t)))) := by
  intro h
  have stop : ¬ C (S (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDSC_GMRE

theorem fail_PDSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D (P t)))) := by
  intro h
  have stop : ¬ C (S (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDS_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDSC_GHXRO

theorem fail_PDSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (D (P t)))) := by
  intro h
  have stop : ¬ C (S (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDS_4]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDSC_GHMEWC

theorem fail_PDSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (D (P t)))) := by
  intro h
  have stop : ¬ C (S (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDS_9]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDSC_GHXOWC

theorem fail_PDDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D (P t)))) := by
  intro h
  have stop : ¬ G (S (D (D (P (⟨2, by decide⟩ : B))))) (D (D (P (⟨2, by decide⟩ : B)))) := beyondG (D (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDG_RE

theorem fail_PDDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D (P t)))) := by
  intro h
  have stop : ¬ G (S (D (D (P (⟨3, by decide⟩ : B))))) (D (D (P (⟨3, by decide⟩ : B)))) := beyondG (D (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDDG_RO

theorem fail_PDDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D (P t)))) := by
  intro h
  have stop : ¬ G (S (D (D (P (⟨9, by decide⟩ : B))))) (D (D (P (⟨9, by decide⟩ : B)))) := beyondG (D (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDDG_OWC

theorem fail_PDDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (D (P t)))) := by
  intro h
  have stop : ¬ G (⟨9, by decide⟩ : B) (D (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDD_16]
    exact by unfold G; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_9_16 srcP_H_9_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDDG_GHEWC

theorem fail_PDDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D (P t)))) := by
  intro h
  have stop : ¬ H (S (D (D (P (⟨2, by decide⟩ : B))))) (D (D (P (⟨2, by decide⟩ : B)))) := beyondH (D (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDH_RE

theorem fail_PDDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D (P t)))) := by
  intro h
  have stop : ¬ H (S (D (D (P (⟨3, by decide⟩ : B))))) (D (D (P (⟨3, by decide⟩ : B)))) := beyondH (D (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDDH_RO

theorem fail_PDDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D (P t)))) := by
  intro h
  have stop : ¬ H (S (D (D (P (⟨9, by decide⟩ : B))))) (D (D (P (⟨9, by decide⟩ : B)))) := beyondH (D (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDDH_OWC

theorem fail_PDDH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (D (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨8, by decide⟩ : B) (D (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDD_16]
    exact by unfold H; decide
  exact stop (h (⟨8, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_8_16 srcP_H_8_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDDH_GHEWC

theorem fail_PDDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D (P t)))) := by
  intro h
  have stop : ¬ M (S (D (D (P (⟨2, by decide⟩ : B))))) (D (D (P (⟨2, by decide⟩ : B)))) := beyondM (D (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDM_RE

theorem fail_PDDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PDD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 20) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PDDM_GHXRO

theorem fail_PDDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PDD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 20) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PDDM_GHXOWC

theorem fail_PDDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PDD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 8) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PDDM_GHMEWC

theorem fail_PDDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDX_GMRE

theorem fail_PDDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDDX_GHXRO

theorem fail_PDDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDDX_GHMEWC

theorem fail_PDDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDDX_GHXOWC

theorem fail_PDDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D (P t)))) := by
  intro h
  have stop : ¬ R (D (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDR_GMRE

theorem fail_PDDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D (P t)))) := by
  intro h
  have stop : ¬ R (D (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDDR_GHXRO

theorem fail_PDDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D (P t)))) := by
  intro h
  have stop : ¬ R (D (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDDR_GHMEWC

theorem fail_PDDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D (P t)))) := by
  intro h
  have stop : ¬ R (D (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDDR_GHXOWC

theorem fail_PDDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D (P t)))) := by
  intro h
  have stop : ¬ O (D (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDO_GMRE

theorem fail_PDDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D (P t)))) := by
  intro h
  have stop : ¬ O (D (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDDO_GHXRO

theorem fail_PDDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D (P t)))) := by
  intro h
  have stop : ¬ O (D (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDDO_GHMEWC

theorem fail_PDDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D (P t)))) := by
  intro h
  have stop : ¬ O (D (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDDO_GHXOWC

theorem fail_PDDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (D (P t)))) := by
  intro h
  have stop : ¬ W (D (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDDW_GMRE

theorem fail_PDDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (D (P t)))) := by
  intro h
  have stop : ¬ W (D (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDD_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDDW_GHXRO

theorem fail_PDDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (D (P t)))) := by
  intro h
  have stop : ¬ W (D (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDD_4]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDDW_GHMEWC

theorem fail_PDDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (D (P t)))) := by
  intro h
  have stop : ¬ W (D (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDD_9]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDDW_GHXOWC

theorem fail_PDQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (P (⟨2, by decide⟩ : B))))) (Q (D (P (⟨2, by decide⟩ : B)))) := beyondG (Q (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDQG_RE

theorem fail_PDQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (P (⟨3, by decide⟩ : B))))) (Q (D (P (⟨3, by decide⟩ : B)))) := beyondG (Q (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDQG_RO

theorem fail_PDQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (P (⟨4, by decide⟩ : B))))) (Q (D (P (⟨4, by decide⟩ : B)))) := beyondG (Q (D (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDQG_EWC

theorem fail_PDQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (P (⟨9, by decide⟩ : B))))) (Q (D (P (⟨9, by decide⟩ : B)))) := beyondG (Q (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDQG_OWC

theorem fail_PDQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (P (⟨2, by decide⟩ : B))))) (Q (D (P (⟨2, by decide⟩ : B)))) := beyondH (Q (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDQH_RE

theorem fail_PDQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (P (⟨3, by decide⟩ : B))))) (Q (D (P (⟨3, by decide⟩ : B)))) := beyondH (Q (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDQH_RO

theorem fail_PDQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (P (⟨4, by decide⟩ : B))))) (Q (D (P (⟨4, by decide⟩ : B)))) := beyondH (Q (D (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDQH_EWC

theorem fail_PDQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (P (⟨9, by decide⟩ : B))))) (Q (D (P (⟨9, by decide⟩ : B)))) := beyondH (Q (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDQH_OWC

theorem fail_PDQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (P (⟨2, by decide⟩ : B))))) (Q (D (P (⟨2, by decide⟩ : B)))) := beyondM (Q (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDQM_RE

theorem fail_PDQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PDQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 100) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PDQM_GHXRO

theorem fail_PDQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PDQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 100) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PDQM_GHXOWC

theorem fail_PDQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PDQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PDQM_GHMEWC

theorem fail_PDQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDQX_GMRE

theorem fail_PDQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDQX_GHXRO

theorem fail_PDQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDQX_GHMEWC

theorem fail_PDQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDQX_GHXOWC

theorem fail_PDQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D (P t)))) := by
  intro h
  have stop : ¬ R (Q (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDQR_GMRE

theorem fail_PDQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D (P t)))) := by
  intro h
  have stop : ¬ R (Q (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDQR_GHXRO

theorem fail_PDQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D (P t)))) := by
  intro h
  have stop : ¬ R (Q (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDQR_GHMEWC

theorem fail_PDQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D (P t)))) := by
  intro h
  have stop : ¬ R (Q (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDQR_GHXOWC

theorem fail_PDQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D (P t)))) := by
  intro h
  have stop : ¬ O (Q (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDQO_GMRE

theorem fail_PDQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D (P t)))) := by
  intro h
  have stop : ¬ O (Q (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDQO_GHXRO

theorem fail_PDQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D (P t)))) := by
  intro h
  have stop : ¬ O (Q (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDQO_GHMEWC

theorem fail_PDQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D (P t)))) := by
  intro h
  have stop : ¬ O (Q (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDQO_GHXOWC

theorem fail_PDFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D (P t)))) := by
  intro h
  have stop : ¬ G (S (F (D (P (⟨2, by decide⟩ : B))))) (F (D (P (⟨2, by decide⟩ : B)))) := beyondG (F (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFG_RE

theorem fail_PDFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D (P t)))) := by
  intro h
  have stop : ¬ G (S (F (D (P (⟨3, by decide⟩ : B))))) (F (D (P (⟨3, by decide⟩ : B)))) := beyondG (F (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFG_RO

theorem fail_PDFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D (P t)))) := by
  intro h
  have stop : ¬ G (S (F (D (P (⟨4, by decide⟩ : B))))) (F (D (P (⟨4, by decide⟩ : B)))) := beyondG (F (D (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDFG_EWC

theorem fail_PDFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D (P t)))) := by
  intro h
  have stop : ¬ G (S (F (D (P (⟨9, by decide⟩ : B))))) (F (D (P (⟨9, by decide⟩ : B)))) := beyondG (F (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFG_OWC

theorem fail_PDFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D (P t)))) := by
  intro h
  have stop : ¬ H (S (F (D (P (⟨2, by decide⟩ : B))))) (F (D (P (⟨2, by decide⟩ : B)))) := beyondH (F (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFH_RE

theorem fail_PDFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D (P t)))) := by
  intro h
  have stop : ¬ H (S (F (D (P (⟨3, by decide⟩ : B))))) (F (D (P (⟨3, by decide⟩ : B)))) := beyondH (F (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFH_RO

theorem fail_PDFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D (P t)))) := by
  intro h
  have stop : ¬ H (S (F (D (P (⟨4, by decide⟩ : B))))) (F (D (P (⟨4, by decide⟩ : B)))) := beyondH (F (D (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDFH_EWC

theorem fail_PDFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D (P t)))) := by
  intro h
  have stop : ¬ H (S (F (D (P (⟨9, by decide⟩ : B))))) (F (D (P (⟨9, by decide⟩ : B)))) := beyondH (F (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFH_OWC

theorem fail_PDFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D (P t)))) := by
  intro h
  have stop : ¬ M (S (F (D (P (⟨2, by decide⟩ : B))))) (F (D (P (⟨2, by decide⟩ : B)))) := beyondM (F (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFM_RE

theorem fail_PDFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D (P t)))) := by
  intro h
  have stop : ¬ M (S (F (D (P (⟨3, by decide⟩ : B))))) (F (D (P (⟨3, by decide⟩ : B)))) := beyondM (F (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFM_RO

theorem fail_PDFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (F (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDF_9]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 720) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFM_GHOWC

theorem fail_PDFM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (F (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (F (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDF_16]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 24) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDFM_GHEWC

theorem fail_PDFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFX_GMRE

theorem fail_PDFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFX_GHXRO

theorem fail_PDFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDFX_GHMEWC

theorem fail_PDFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFX_GHXOWC

theorem fail_PDFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D (P t)))) := by
  intro h
  have stop : ¬ R (F (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFR_GMRE

theorem fail_PDFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D (P t)))) := by
  intro h
  have stop : ¬ R (F (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFR_GHXRO

theorem fail_PDFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D (P t)))) := by
  intro h
  have stop : ¬ R (F (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDFR_GHMEWC

theorem fail_PDFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D (P t)))) := by
  intro h
  have stop : ¬ R (F (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFR_GHXOWC

theorem fail_PDFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D (P t)))) := by
  intro h
  have stop : ¬ O (F (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFO_GMRE

theorem fail_PDFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D (P t)))) := by
  intro h
  have stop : ¬ O (F (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFO_GHXRO

theorem fail_PDFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D (P t)))) := by
  intro h
  have stop : ¬ O (F (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDFO_GHMEWC

theorem fail_PDFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D (P t)))) := by
  intro h
  have stop : ¬ O (F (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFO_GHXOWC

theorem fail_PDFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D (P t)))) := by
  intro h
  have stop : ¬ W (F (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDFW_GMRE

theorem fail_PDFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D (P t)))) := by
  intro h
  have stop : ¬ W (F (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDF_3]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDFW_GHXRO

theorem fail_PDFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D (P t)))) := by
  intro h
  have stop : ¬ W (F (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDF_4]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDFW_GHMEWC

theorem fail_PDFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (D (P t)))) := by
  intro h
  have stop : ¬ W (F (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDF_9]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDFW_GHXOWC

theorem fail_PDLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D (P t)))) := by
  intro h
  have stop : ¬ G (S (L (D (P (⟨2, by decide⟩ : B))))) (L (D (P (⟨2, by decide⟩ : B)))) := beyondG (L (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLG_RE

theorem fail_PDLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D (P t)))) := by
  intro h
  have stop : ¬ G (S (L (D (P (⟨3, by decide⟩ : B))))) (L (D (P (⟨3, by decide⟩ : B)))) := beyondG (L (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLG_RO

theorem fail_PDLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D (P t)))) := by
  intro h
  have stop : ¬ G (S (L (D (P (⟨4, by decide⟩ : B))))) (L (D (P (⟨4, by decide⟩ : B)))) := beyondG (L (D (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDLG_EWC

theorem fail_PDLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D (P t)))) := by
  intro h
  have stop : ¬ G (S (L (D (P (⟨9, by decide⟩ : B))))) (L (D (P (⟨9, by decide⟩ : B)))) := beyondG (L (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLG_OWC

theorem fail_PDLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D (P t)))) := by
  intro h
  have stop : ¬ H (S (L (D (P (⟨2, by decide⟩ : B))))) (L (D (P (⟨2, by decide⟩ : B)))) := beyondH (L (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLH_RE

theorem fail_PDLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D (P t)))) := by
  intro h
  have stop : ¬ H (S (L (D (P (⟨3, by decide⟩ : B))))) (L (D (P (⟨3, by decide⟩ : B)))) := beyondH (L (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLH_RO

theorem fail_PDLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D (P t)))) := by
  intro h
  have stop : ¬ H (S (L (D (P (⟨4, by decide⟩ : B))))) (L (D (P (⟨4, by decide⟩ : B)))) := beyondH (L (D (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDLH_EWC

theorem fail_PDLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D (P t)))) := by
  intro h
  have stop : ¬ H (S (L (D (P (⟨9, by decide⟩ : B))))) (L (D (P (⟨9, by decide⟩ : B)))) := beyondH (L (D (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLH_OWC

theorem fail_PDLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D (P t)))) := by
  intro h
  have stop : ¬ M (S (L (D (P (⟨2, by decide⟩ : B))))) (L (D (P (⟨2, by decide⟩ : B)))) := beyondM (L (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLM_RE

theorem fail_PDLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D (P t)))) := by
  intro h
  have stop : ¬ M (S (L (D (P (⟨3, by decide⟩ : B))))) (L (D (P (⟨3, by decide⟩ : B)))) := beyondM (L (D (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLM_RO

theorem fail_PDLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (L (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDL_9]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 60) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLM_GHOWC

theorem fail_PDLM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (L (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (L (D (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PDL_16]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 12) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PDLM_GHEWC

theorem fail_PDLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLX_GMRE

theorem fail_PDLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLX_GHXRO

theorem fail_PDLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDLX_GHMEWC

theorem fail_PDLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLX_GHXOWC

theorem fail_PDLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D (P t)))) := by
  intro h
  have stop : ¬ R (L (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLR_GMRE

theorem fail_PDLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D (P t)))) := by
  intro h
  have stop : ¬ R (L (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLR_GHXRO

theorem fail_PDLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D (P t)))) := by
  intro h
  have stop : ¬ R (L (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDLR_GHMEWC

theorem fail_PDLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D (P t)))) := by
  intro h
  have stop : ¬ R (L (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLR_GHXOWC

theorem fail_PDLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D (P t)))) := by
  intro h
  have stop : ¬ O (L (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLO_GMRE

theorem fail_PDLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D (P t)))) := by
  intro h
  have stop : ¬ O (L (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLO_GHXRO

theorem fail_PDLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D (P t)))) := by
  intro h
  have stop : ¬ O (L (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDLO_GHMEWC

theorem fail_PDLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D (P t)))) := by
  intro h
  have stop : ¬ O (L (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLO_GHXOWC

theorem fail_PDLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D (P t)))) := by
  intro h
  have stop : ¬ W (L (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDLW_GMRE

theorem fail_PDLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D (P t)))) := by
  intro h
  have stop : ¬ W (L (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDLW_GHXRO

theorem fail_PDLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D (P t)))) := by
  intro h
  have stop : ¬ W (L (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDL_4]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDLW_GHMEWC

theorem fail_PDLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (D (P t)))) := by
  intro h
  have stop : ¬ W (L (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDL_9]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDLW_GHXOWC

theorem fail_PDPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D (P t)))) := by
  intro h
  have stop : ¬ G (S (P (D (P (⟨2, by decide⟩ : B))))) (P (D (P (⟨2, by decide⟩ : B)))) := beyondG (P (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPG_RE

theorem fail_PDPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PDP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PDPG_GHXRO

theorem fail_PDPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PDP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PDPG_GHXOWC

theorem fail_PDPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PDP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PDPG_GHMEWC

theorem fail_PDPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPH_GMRE

theorem fail_PDPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDPH_GHXRO

theorem fail_PDPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDPH_GHMEWC

theorem fail_PDPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDPH_GHXOWC

theorem fail_PDPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D (P t)))) := by
  intro h
  have stop : ¬ M (S (P (D (P (⟨2, by decide⟩ : B))))) (P (D (P (⟨2, by decide⟩ : B)))) := beyondM (P (D (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPM_RE

theorem fail_PDPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PDP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PDPM_GHXRO

theorem fail_PDPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PDP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PDPM_GHXOWC

theorem fail_PDPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PDP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PDPM_GHMEWC

theorem fail_PDPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPX_GMRE

theorem fail_PDPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDPX_GHXRO

theorem fail_PDPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDPX_GHMEWC

theorem fail_PDPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDPX_GHXOWC

theorem fail_PDPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D (P t)))) := by
  intro h
  have stop : ¬ O (P (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPO_GMRE

theorem fail_PDPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D (P t)))) := by
  intro h
  have stop : ¬ O (P (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDPO_GHXRO

theorem fail_PDPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D (P t)))) := by
  intro h
  have stop : ¬ O (P (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDPO_GHMEWC

theorem fail_PDPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D (P t)))) := by
  intro h
  have stop : ¬ O (P (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDPO_GHXOWC

theorem fail_PDPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D (P t)))) := by
  intro h
  have stop : ¬ W (P (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPW_GMRE

theorem fail_PDPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D (P t)))) := by
  intro h
  have stop : ¬ W (P (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDPW_GHXRO

theorem fail_PDPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D (P t)))) := by
  intro h
  have stop : ¬ W (P (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDPW_GHMEWC

theorem fail_PDPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D (P t)))) := by
  intro h
  have stop : ¬ W (P (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDPW_GHXOWC

theorem fail_PDPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D (P t)))) := by
  intro h
  have stop : ¬ C (P (D (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PDP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PDPC_GMRE

theorem fail_PDPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D (P t)))) := by
  intro h
  have stop : ¬ C (P (D (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PDP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PDPC_GHXRO

theorem fail_PDPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D (P t)))) := by
  intro h
  have stop : ¬ C (P (D (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PDP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PDPC_GHMEWC

theorem fail_PDPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D (P t)))) := by
  intro h
  have stop : ¬ C (P (D (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PDP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PDPC_GHXOWC

theorem fail_PQSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (P (⟨2, by decide⟩ : B))))) (S (Q (P (⟨2, by decide⟩ : B)))) := beyondG (S (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSG_RE

theorem fail_PQSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (P (⟨3, by decide⟩ : B))))) (S (Q (P (⟨3, by decide⟩ : B)))) := beyondG (S (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQSG_RO

theorem fail_PQSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (P (⟨9, by decide⟩ : B))))) (S (Q (P (⟨9, by decide⟩ : B)))) := beyondG (S (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQSG_OWC

theorem fail_PQSG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (S (Q (P t)))) := by
  intro h
  have stop : ¬ G (⟨6, by decide⟩ : B) (S (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQS_16]
    exact by unfold G; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_6_16 srcP_H_6_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQSG_GHEWC

theorem fail_PQSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (P (⟨2, by decide⟩ : B))))) (S (Q (P (⟨2, by decide⟩ : B)))) := beyondH (S (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSH_RE

theorem fail_PQSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (P (⟨3, by decide⟩ : B))))) (S (Q (P (⟨3, by decide⟩ : B)))) := beyondH (S (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQSH_RO

theorem fail_PQSH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (S (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨5, by decide⟩ : B) (S (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQS_16]
    exact by unfold H; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQSH_GHEWC

theorem fail_PQSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨10, by decide⟩ : B) (S (Q (P (⟨81, by decide⟩ : B)))) := by
    rw [value_PQS_81]
    exact by unfold H; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) srcP_G_10_81 srcP_H_10_81 srcP_O_0_81 srcP_W_0_81 srcP_C_0_81)
#print axioms fail_PQSH_GHOWC

theorem fail_PQSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSM_GMRE

theorem fail_PQSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQSM_GHMEWC

theorem fail_PQSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PQS_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 26) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PQSM_GHXRO

theorem fail_PQSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PQS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 26) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PQSM_GHXOWC

theorem fail_PQSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (Q (P t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (P (⟨2, by decide⟩ : B))))) (S (Q (P (⟨2, by decide⟩ : B)))) := beyondX (S (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSX_RE

theorem fail_PQSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQSX_GHXRO

theorem fail_PQSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQSX_GHXOWC

theorem fail_PQSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQS_16]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQSX_GHEWC

theorem fail_PQSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q (P t)))) := by
  intro h
  have stop : ¬ R (S (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQSR_GHXRO

theorem fail_PQSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q (P t)))) := by
  intro h
  have stop : ¬ R (S (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQSR_GHXOWC

theorem fail_PQSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (Q (P t)))) := by
  intro h
  have stop : ¬ E (S (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSE_GMRE

theorem fail_PQSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (Q (P t)))) := by
  intro h
  have stop : ¬ E (S (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQSE_GHMEWC

theorem fail_PQSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (Q (P t)))) := by
  intro h
  have stop : ¬ O (S (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQSO_GHXRO

theorem fail_PQSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (Q (P t)))) := by
  intro h
  have stop : ¬ O (S (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQSO_GHXOWC

theorem fail_PQSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q (P t)))) := by
  intro h
  have stop : ¬ W (S (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSW_GMRE

theorem fail_PQSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q (P t)))) := by
  intro h
  have stop : ¬ W (S (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQS_3]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQSW_GHXRO

theorem fail_PQSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q (P t)))) := by
  intro h
  have stop : ¬ W (S (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQS_4]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQSW_GHMEWC

theorem fail_PQSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q (P t)))) := by
  intro h
  have stop : ¬ W (S (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQS_9]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQSW_GHXOWC

theorem fail_PQSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (Q (P t)))) := by
  intro h
  have stop : ¬ C (S (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQSC_GMRE

theorem fail_PQSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (Q (P t)))) := by
  intro h
  have stop : ¬ C (S (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQS_4]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQSC_GHMEWC

theorem fail_PQDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (P (⟨2, by decide⟩ : B))))) (D (Q (P (⟨2, by decide⟩ : B)))) := beyondG (D (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDG_RE

theorem fail_PQDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (P (⟨3, by decide⟩ : B))))) (D (Q (P (⟨3, by decide⟩ : B)))) := beyondG (D (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQDG_RO

theorem fail_PQDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (P (⟨9, by decide⟩ : B))))) (D (Q (P (⟨9, by decide⟩ : B)))) := beyondG (D (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQDG_OWC

theorem fail_PQDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (Q (P t)))) := by
  intro h
  have stop : ¬ G (⟨9, by decide⟩ : B) (D (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQD_16]
    exact by unfold G; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_9_16 srcP_H_9_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQDG_GHEWC

theorem fail_PQDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (P (⟨2, by decide⟩ : B))))) (D (Q (P (⟨2, by decide⟩ : B)))) := beyondH (D (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDH_RE

theorem fail_PQDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (P (⟨3, by decide⟩ : B))))) (D (Q (P (⟨3, by decide⟩ : B)))) := beyondH (D (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQDH_RO

theorem fail_PQDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (P (⟨9, by decide⟩ : B))))) (D (Q (P (⟨9, by decide⟩ : B)))) := beyondH (D (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQDH_OWC

theorem fail_PQDH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (D (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨8, by decide⟩ : B) (D (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQD_16]
    exact by unfold H; decide
  exact stop (h (⟨8, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_8_16 srcP_H_8_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQDH_GHEWC

theorem fail_PQDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (P (⟨2, by decide⟩ : B))))) (D (Q (P (⟨2, by decide⟩ : B)))) := beyondM (D (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDM_RE

theorem fail_PQDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PQD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 50) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PQDM_GHXRO

theorem fail_PQDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PQD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 50) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PQDM_GHXOWC

theorem fail_PQDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PQD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 8) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PQDM_GHMEWC

theorem fail_PQDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDX_GMRE

theorem fail_PQDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQDX_GHXRO

theorem fail_PQDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQDX_GHMEWC

theorem fail_PQDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQDX_GHXOWC

theorem fail_PQDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q (P t)))) := by
  intro h
  have stop : ¬ R (D (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDR_GMRE

theorem fail_PQDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q (P t)))) := by
  intro h
  have stop : ¬ R (D (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQDR_GHXRO

theorem fail_PQDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q (P t)))) := by
  intro h
  have stop : ¬ R (D (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQDR_GHMEWC

theorem fail_PQDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q (P t)))) := by
  intro h
  have stop : ¬ R (D (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQDR_GHXOWC

theorem fail_PQDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q (P t)))) := by
  intro h
  have stop : ¬ O (D (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDO_GMRE

theorem fail_PQDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q (P t)))) := by
  intro h
  have stop : ¬ O (D (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQDO_GHXRO

theorem fail_PQDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q (P t)))) := by
  intro h
  have stop : ¬ O (D (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQDO_GHMEWC

theorem fail_PQDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q (P t)))) := by
  intro h
  have stop : ¬ O (D (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQDO_GHXOWC

theorem fail_PQDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q (P t)))) := by
  intro h
  have stop : ¬ W (D (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQDW_GMRE

theorem fail_PQDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q (P t)))) := by
  intro h
  have stop : ¬ W (D (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQD_3]
    exact nonsquare (⟨18, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQDW_GHXRO

theorem fail_PQDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q (P t)))) := by
  intro h
  have stop : ¬ W (D (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQD_4]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQDW_GHMEWC

theorem fail_PQDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q (P t)))) := by
  intro h
  have stop : ¬ W (D (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQD_9]
    exact nonsquare (⟨18, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQDW_GHXOWC

theorem fail_PQQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (P (⟨2, by decide⟩ : B))))) (Q (Q (P (⟨2, by decide⟩ : B)))) := beyondG (Q (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQQG_RE

theorem fail_PQQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (P (⟨3, by decide⟩ : B))))) (Q (Q (P (⟨3, by decide⟩ : B)))) := beyondG (Q (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQQG_RO

theorem fail_PQQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (P (⟨4, by decide⟩ : B))))) (Q (Q (P (⟨4, by decide⟩ : B)))) := beyondG (Q (Q (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQQG_EWC

theorem fail_PQQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (P (⟨9, by decide⟩ : B))))) (Q (Q (P (⟨9, by decide⟩ : B)))) := beyondG (Q (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQQG_OWC

theorem fail_PQQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (P (⟨2, by decide⟩ : B))))) (Q (Q (P (⟨2, by decide⟩ : B)))) := beyondH (Q (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQQH_RE

theorem fail_PQQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (P (⟨3, by decide⟩ : B))))) (Q (Q (P (⟨3, by decide⟩ : B)))) := beyondH (Q (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQQH_RO

theorem fail_PQQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (P (⟨4, by decide⟩ : B))))) (Q (Q (P (⟨4, by decide⟩ : B)))) := beyondH (Q (Q (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQQH_EWC

theorem fail_PQQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (P (⟨9, by decide⟩ : B))))) (Q (Q (P (⟨9, by decide⟩ : B)))) := beyondH (Q (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQQH_OWC

theorem fail_PQQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (P (⟨2, by decide⟩ : B))))) (Q (Q (P (⟨2, by decide⟩ : B)))) := beyondM (Q (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQQM_RE

theorem fail_PQQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 81) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQQM_GHXRO

theorem fail_PQQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 81) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQQM_GHXOWC

theorem fail_PQQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PQQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PQQM_GHMEWC

theorem fail_PQQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQQX_GMRE

theorem fail_PQQX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQQ_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_3_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQQX_GRO

theorem fail_PQQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQQX_GHMEWC

theorem fail_PQQX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQQ_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_3_9 srcP_H_3_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQQX_GHOWC

theorem fail_PQQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q (P t)))) := by
  intro h
  have stop : ¬ R (Q (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQQR_GMRE

theorem fail_PQQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q (P t)))) := by
  intro h
  have stop : ¬ R (Q (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQQ_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQQR_GHXRO

theorem fail_PQQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q (P t)))) := by
  intro h
  have stop : ¬ R (Q (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQQR_GHMEWC

theorem fail_PQQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q (P t)))) := by
  intro h
  have stop : ¬ R (Q (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQQ_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQQR_GHXOWC

theorem fail_PQQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (Q (P t)))) := by
  intro h
  have stop : ¬ E (Q (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQQE_GHXRO

theorem fail_PQQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (Q (P t)))) := by
  intro h
  have stop : ¬ E (Q (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQQE_GHXOWC

theorem fail_PQQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (Q (P t)))) := by
  intro h
  have stop : ¬ O (Q (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQQO_GMRE

theorem fail_PQQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (Q (P t)))) := by
  intro h
  have stop : ¬ O (Q (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQQO_GHMEWC

theorem fail_PQFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (P (⟨2, by decide⟩ : B))))) (F (Q (P (⟨2, by decide⟩ : B)))) := beyondG (F (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFG_RE

theorem fail_PQFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (P (⟨3, by decide⟩ : B))))) (F (Q (P (⟨3, by decide⟩ : B)))) := beyondG (F (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFG_RO

theorem fail_PQFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (P (⟨4, by decide⟩ : B))))) (F (Q (P (⟨4, by decide⟩ : B)))) := beyondG (F (Q (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQFG_EWC

theorem fail_PQFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (P (⟨9, by decide⟩ : B))))) (F (Q (P (⟨9, by decide⟩ : B)))) := beyondG (F (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFG_OWC

theorem fail_PQFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (P (⟨2, by decide⟩ : B))))) (F (Q (P (⟨2, by decide⟩ : B)))) := beyondH (F (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFH_RE

theorem fail_PQFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (P (⟨3, by decide⟩ : B))))) (F (Q (P (⟨3, by decide⟩ : B)))) := beyondH (F (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFH_RO

theorem fail_PQFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (P (⟨4, by decide⟩ : B))))) (F (Q (P (⟨4, by decide⟩ : B)))) := beyondH (F (Q (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQFH_EWC

theorem fail_PQFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (P (⟨9, by decide⟩ : B))))) (F (Q (P (⟨9, by decide⟩ : B)))) := beyondH (F (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFH_OWC

theorem fail_PQFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (P (⟨2, by decide⟩ : B))))) (F (Q (P (⟨2, by decide⟩ : B)))) := beyondM (F (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFM_RE

theorem fail_PQFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (P (⟨3, by decide⟩ : B))))) (F (Q (P (⟨3, by decide⟩ : B)))) := beyondM (F (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFM_RO

theorem fail_PQFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (P (⟨9, by decide⟩ : B))))) (F (Q (P (⟨9, by decide⟩ : B)))) := beyondM (F (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFM_OWC

theorem fail_PQFM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (F (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (F (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQF_16]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 24) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQFM_GHEWC

theorem fail_PQFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFX_GMRE

theorem fail_PQFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFX_GHXRO

theorem fail_PQFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQFX_GHMEWC

theorem fail_PQFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFX_GHXOWC

theorem fail_PQFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q (P t)))) := by
  intro h
  have stop : ¬ R (F (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFR_GMRE

theorem fail_PQFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q (P t)))) := by
  intro h
  have stop : ¬ R (F (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFR_GHXRO

theorem fail_PQFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q (P t)))) := by
  intro h
  have stop : ¬ R (F (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQFR_GHMEWC

theorem fail_PQFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q (P t)))) := by
  intro h
  have stop : ¬ R (F (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFR_GHXOWC

theorem fail_PQFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q (P t)))) := by
  intro h
  have stop : ¬ O (F (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFO_GMRE

theorem fail_PQFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q (P t)))) := by
  intro h
  have stop : ¬ O (F (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFO_GHXRO

theorem fail_PQFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q (P t)))) := by
  intro h
  have stop : ¬ O (F (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQFO_GHMEWC

theorem fail_PQFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q (P t)))) := by
  intro h
  have stop : ¬ O (F (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFO_GHXOWC

theorem fail_PQFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q (P t)))) := by
  intro h
  have stop : ¬ W (F (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQFW_GMRE

theorem fail_PQFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q (P t)))) := by
  intro h
  have stop : ¬ W (F (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQF_3]
    exact nonsquare (⟨362880, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQFW_GHXRO

theorem fail_PQFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q (P t)))) := by
  intro h
  have stop : ¬ W (F (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQF_4]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQFW_GHMEWC

theorem fail_PQFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (Q (P t)))) := by
  intro h
  have stop : ¬ W (F (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQF_9]
    exact nonsquare (⟨362880, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQFW_GHXOWC

theorem fail_PQLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (P (⟨2, by decide⟩ : B))))) (L (Q (P (⟨2, by decide⟩ : B)))) := beyondG (L (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLG_RE

theorem fail_PQLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (P (⟨3, by decide⟩ : B))))) (L (Q (P (⟨3, by decide⟩ : B)))) := beyondG (L (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLG_RO

theorem fail_PQLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (P (⟨4, by decide⟩ : B))))) (L (Q (P (⟨4, by decide⟩ : B)))) := beyondG (L (Q (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQLG_EWC

theorem fail_PQLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (P (⟨9, by decide⟩ : B))))) (L (Q (P (⟨9, by decide⟩ : B)))) := beyondG (L (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLG_OWC

theorem fail_PQLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (P (⟨2, by decide⟩ : B))))) (L (Q (P (⟨2, by decide⟩ : B)))) := beyondH (L (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLH_RE

theorem fail_PQLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (P (⟨3, by decide⟩ : B))))) (L (Q (P (⟨3, by decide⟩ : B)))) := beyondH (L (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLH_RO

theorem fail_PQLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (P (⟨4, by decide⟩ : B))))) (L (Q (P (⟨4, by decide⟩ : B)))) := beyondH (L (Q (P (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQLH_EWC

theorem fail_PQLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q (P t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (P (⟨9, by decide⟩ : B))))) (L (Q (P (⟨9, by decide⟩ : B)))) := beyondH (L (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLH_OWC

theorem fail_PQLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (P (⟨2, by decide⟩ : B))))) (L (Q (P (⟨2, by decide⟩ : B)))) := beyondM (L (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLM_RE

theorem fail_PQLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (P (⟨3, by decide⟩ : B))))) (L (Q (P (⟨3, by decide⟩ : B)))) := beyondM (L (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLM_RO

theorem fail_PQLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (P (⟨9, by decide⟩ : B))))) (L (Q (P (⟨9, by decide⟩ : B)))) := beyondM (L (Q (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLM_OWC

theorem fail_PQLM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (L (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (L (Q (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PQL_16]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 12) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PQLM_GHEWC

theorem fail_PQLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLX_GMRE

theorem fail_PQLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLX_GHXRO

theorem fail_PQLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQLX_GHMEWC

theorem fail_PQLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLX_GHXOWC

theorem fail_PQLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q (P t)))) := by
  intro h
  have stop : ¬ R (L (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLR_GMRE

theorem fail_PQLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q (P t)))) := by
  intro h
  have stop : ¬ R (L (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLR_GHXRO

theorem fail_PQLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q (P t)))) := by
  intro h
  have stop : ¬ R (L (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQLR_GHMEWC

theorem fail_PQLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q (P t)))) := by
  intro h
  have stop : ¬ R (L (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLR_GHXOWC

theorem fail_PQLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q (P t)))) := by
  intro h
  have stop : ¬ O (L (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLO_GMRE

theorem fail_PQLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q (P t)))) := by
  intro h
  have stop : ¬ O (L (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLO_GHXRO

theorem fail_PQLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q (P t)))) := by
  intro h
  have stop : ¬ O (L (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQLO_GHMEWC

theorem fail_PQLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q (P t)))) := by
  intro h
  have stop : ¬ O (L (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLO_GHXOWC

theorem fail_PQLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q (P t)))) := by
  intro h
  have stop : ¬ W (L (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQLW_GMRE

theorem fail_PQLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q (P t)))) := by
  intro h
  have stop : ¬ W (L (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQL_3]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQLW_GHXRO

theorem fail_PQLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q (P t)))) := by
  intro h
  have stop : ¬ W (L (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQL_4]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQLW_GHMEWC

theorem fail_PQLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (Q (P t)))) := by
  intro h
  have stop : ¬ W (L (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQL_9]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQLW_GHXOWC

theorem fail_PQPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (P (⟨2, by decide⟩ : B))))) (P (Q (P (⟨2, by decide⟩ : B)))) := beyondG (P (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPG_RE

theorem fail_PQPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (Q (P t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (P (⟨3, by decide⟩ : B))))) (P (Q (P (⟨3, by decide⟩ : B)))) := beyondG (P (Q (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (Q (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPG_RO

theorem fail_PQPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (Q (P t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_4_9 srcP_H_4_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPG_GHOWC

theorem fail_PQPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (Q (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PQP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PQPG_GHMEWC

theorem fail_PQPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPH_GMRE

theorem fail_PQPH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQP_3]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_3_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPH_GRO

theorem fail_PQPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQPH_GHMEWC

theorem fail_PQPH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P (Q (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_3_9 srcP_H_3_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPH_GHOWC

theorem fail_PQPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (Q (P t)))) := by
  intro h
  have stop : ¬ M (S (P (Q (P (⟨2, by decide⟩ : B))))) (P (Q (P (⟨2, by decide⟩ : B)))) := beyondM (P (Q (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPM_RE

theorem fail_PQPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPM_GHXRO

theorem fail_PQPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPM_GHXOWC

theorem fail_PQPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PQP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PQPM_GHMEWC

theorem fail_PQPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPX_GMRE

theorem fail_PQPX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQP_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_3_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPX_GRO

theorem fail_PQPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQPX_GHMEWC

theorem fail_PQPX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P (Q (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_3_9 srcP_H_3_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPX_GHOWC

theorem fail_PQPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (Q (P t)))) := by
  intro h
  have stop : ¬ E (P (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPE_GHXRO

theorem fail_PQPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (Q (P t)))) := by
  intro h
  have stop : ¬ E (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPE_GHXOWC

theorem fail_PQPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (Q (P t)))) := by
  intro h
  have stop : ¬ O (P (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPO_GMRE

theorem fail_PQPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (Q (P t)))) := by
  intro h
  have stop : ¬ O (P (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQPO_GHMEWC

theorem fail_PQPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q (P t)))) := by
  intro h
  have stop : ¬ W (P (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPW_GMRE

theorem fail_PQPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q (P t)))) := by
  intro h
  have stop : ¬ W (P (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQP_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPW_GHXRO

theorem fail_PQPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q (P t)))) := by
  intro h
  have stop : ¬ W (P (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQPW_GHMEWC

theorem fail_PQPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q (P t)))) := by
  intro h
  have stop : ¬ W (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPW_GHXOWC

theorem fail_PQPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q (P t)))) := by
  intro h
  have stop : ¬ C (P (Q (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PQP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PQPC_GMRE

theorem fail_PQPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q (P t)))) := by
  intro h
  have stop : ¬ C (P (Q (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PQP_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PQPC_GHXRO

theorem fail_PQPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q (P t)))) := by
  intro h
  have stop : ¬ C (P (Q (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PQP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PQPC_GHMEWC

theorem fail_PQPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q (P t)))) := by
  intro h
  have stop : ¬ C (P (Q (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PQP_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PQPC_GHXOWC

theorem fail_PFSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F (P t)))) := by
  intro h
  have stop : ¬ G (S (S (F (P (⟨2, by decide⟩ : B))))) (S (F (P (⟨2, by decide⟩ : B)))) := beyondG (S (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSG_RE

theorem fail_PFSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F (P t)))) := by
  intro h
  have stop : ¬ G (S (S (F (P (⟨3, by decide⟩ : B))))) (S (F (P (⟨3, by decide⟩ : B)))) := beyondG (S (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSG_RO

theorem fail_PFSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨8, by decide⟩ : B) (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact by unfold G; decide
  exact stop (h (⟨8, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_8_9 srcP_H_8_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSG_GHOWC

theorem fail_PFSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFSG_GHMEWC

theorem fail_PFSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F (P t)))) := by
  intro h
  have stop : ¬ H (S (S (F (P (⟨2, by decide⟩ : B))))) (S (F (P (⟨2, by decide⟩ : B)))) := beyondH (S (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSH_RE

theorem fail_PFSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F (P t)))) := by
  intro h
  have stop : ¬ H (S (S (F (P (⟨3, by decide⟩ : B))))) (S (F (P (⟨3, by decide⟩ : B)))) := beyondH (S (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSH_RO

theorem fail_PFSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨7, by decide⟩ : B) (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact by unfold H; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSH_GHOWC

theorem fail_PFSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFSH_GHMEWC

theorem fail_PFSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSM_GMRE

theorem fail_PFSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSM_GHXRO

theorem fail_PFSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFSM_GHMEWC

theorem fail_PFSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSM_GHXOWC

theorem fail_PFSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F (P t)))) := by
  intro h
  have stop : ¬ X (S (S (F (P (⟨2, by decide⟩ : B))))) (S (F (P (⟨2, by decide⟩ : B)))) := beyondX (S (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSX_RE

theorem fail_PFSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F (P t)))) := by
  intro h
  have stop : ¬ X (S (S (F (P (⟨3, by decide⟩ : B))))) (S (F (P (⟨3, by decide⟩ : B)))) := beyondX (S (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSX_RO

theorem fail_PFSX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (S (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨7, by decide⟩ : B) (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact fun h => h 7 (by decide) (by decide) (by decide)
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSX_GHOWC

theorem fail_PFSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFSX_GHMEWC

theorem fail_PFSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F (P t)))) := by
  intro h
  have stop : ¬ R (S (F (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PFS_5]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_2_5 srcP_H_2_5 srcP_X_2_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PFSR_GHXRO

theorem fail_PFSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (F (P t)))) := by
  intro h
  have stop : ¬ R (S (F (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PFS_25]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_2_25 srcP_H_2_25 srcP_X_2_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PFSR_GHXOWC

theorem fail_PFSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F (P t)))) := by
  intro h
  have stop : ¬ E (S (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSE_GMRE

theorem fail_PFSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F (P t)))) := by
  intro h
  have stop : ¬ E (S (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSE_GHXRO

theorem fail_PFSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F (P t)))) := by
  intro h
  have stop : ¬ E (S (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFSE_GHMEWC

theorem fail_PFSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F (P t)))) := by
  intro h
  have stop : ¬ E (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSE_GHXOWC

theorem fail_PFSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (F (P t)))) := by
  intro h
  have stop : ¬ W (S (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSW_GMRE

theorem fail_PFSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F (P t)))) := by
  intro h
  have stop : ¬ W (S (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFS_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSW_GHXRO

theorem fail_PFSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F (P t)))) := by
  intro h
  have stop : ¬ W (S (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFSW_GHMEWC

theorem fail_PFSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (F (P t)))) := by
  intro h
  have stop : ¬ W (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSW_GHXOWC

theorem fail_PFSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (F (P t)))) := by
  intro h
  have stop : ¬ C (S (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFSC_GMRE

theorem fail_PFSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (F (P t)))) := by
  intro h
  have stop : ¬ C (S (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFS_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFSC_GHXRO

theorem fail_PFSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (F (P t)))) := by
  intro h
  have stop : ¬ C (S (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFSC_GHMEWC

theorem fail_PFSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (F (P t)))) := by
  intro h
  have stop : ¬ C (S (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFS_9]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFSC_GHXOWC

theorem fail_PFDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F (P t)))) := by
  intro h
  have stop : ¬ G (S (D (F (P (⟨2, by decide⟩ : B))))) (D (F (P (⟨2, by decide⟩ : B)))) := beyondG (D (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFDG_RE

theorem fail_PFDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F (P t)))) := by
  intro h
  have stop : ¬ G (S (D (F (P (⟨3, by decide⟩ : B))))) (D (F (P (⟨3, by decide⟩ : B)))) := beyondG (D (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDG_RO

theorem fail_PFDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F (P t)))) := by
  intro h
  have stop : ¬ G (S (D (F (P (⟨9, by decide⟩ : B))))) (D (F (P (⟨9, by decide⟩ : B)))) := beyondG (D (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDG_OWC

theorem fail_PFDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (F (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PFD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PFDG_GHEWC

theorem fail_PFDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F (P t)))) := by
  intro h
  have stop : ¬ H (S (D (F (P (⟨2, by decide⟩ : B))))) (D (F (P (⟨2, by decide⟩ : B)))) := beyondH (D (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFDH_RE

theorem fail_PFDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F (P t)))) := by
  intro h
  have stop : ¬ H (S (D (F (P (⟨3, by decide⟩ : B))))) (D (F (P (⟨3, by decide⟩ : B)))) := beyondH (D (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDH_RO

theorem fail_PFDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F (P t)))) := by
  intro h
  have stop : ¬ H (S (D (F (P (⟨9, by decide⟩ : B))))) (D (F (P (⟨9, by decide⟩ : B)))) := beyondH (D (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDH_OWC

theorem fail_PFDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFDH_GHMEWC

theorem fail_PFDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F (P t)))) := by
  intro h
  have stop : ¬ M (S (D (F (P (⟨2, by decide⟩ : B))))) (D (F (P (⟨2, by decide⟩ : B)))) := beyondM (D (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFDM_RE

theorem fail_PFDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F (P t)))) := by
  intro h
  have stop : ¬ M (S (D (F (P (⟨3, by decide⟩ : B))))) (D (F (P (⟨3, by decide⟩ : B)))) := beyondM (D (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDM_RO

theorem fail_PFDM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (D (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (D (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFD_9]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 12) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDM_GHOWC

theorem fail_PFDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFDM_GHMEWC

theorem fail_PFDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFDX_GMRE

theorem fail_PFDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDX_GHXRO

theorem fail_PFDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFDX_GHMEWC

theorem fail_PFDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDX_GHXOWC

theorem fail_PFDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F (P t)))) := by
  intro h
  have stop : ¬ R (D (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFDR_GMRE

theorem fail_PFDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F (P t)))) := by
  intro h
  have stop : ¬ R (D (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDR_GHXRO

theorem fail_PFDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F (P t)))) := by
  intro h
  have stop : ¬ R (D (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFDR_GHMEWC

theorem fail_PFDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F (P t)))) := by
  intro h
  have stop : ¬ R (D (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDR_GHXOWC

theorem fail_PFDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F (P t)))) := by
  intro h
  have stop : ¬ O (D (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFDO_GMRE

theorem fail_PFDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F (P t)))) := by
  intro h
  have stop : ¬ O (D (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDO_GHXRO

theorem fail_PFDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F (P t)))) := by
  intro h
  have stop : ¬ O (D (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFDO_GHMEWC

theorem fail_PFDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F (P t)))) := by
  intro h
  have stop : ¬ O (D (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDO_GHXOWC

theorem fail_PFDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F (P t)))) := by
  intro h
  have stop : ¬ W (D (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFD_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFDW_GHXRO

theorem fail_PFDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (F (P t)))) := by
  intro h
  have stop : ¬ W (D (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFD_9]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFDW_GHXOWC

theorem fail_PFQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (P (⟨2, by decide⟩ : B))))) (Q (F (P (⟨2, by decide⟩ : B)))) := beyondG (Q (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFQG_RE

theorem fail_PFQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (P (⟨3, by decide⟩ : B))))) (Q (F (P (⟨3, by decide⟩ : B)))) := beyondG (Q (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFQG_RO

theorem fail_PFQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (P (⟨9, by decide⟩ : B))))) (Q (F (P (⟨9, by decide⟩ : B)))) := beyondG (Q (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFQG_OWC

theorem fail_PFQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (F (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PFQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PFQG_GHEWC

theorem fail_PFQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (P (⟨2, by decide⟩ : B))))) (Q (F (P (⟨2, by decide⟩ : B)))) := beyondH (Q (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFQH_RE

theorem fail_PFQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (P (⟨3, by decide⟩ : B))))) (Q (F (P (⟨3, by decide⟩ : B)))) := beyondH (Q (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFQH_RO

theorem fail_PFQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (P (⟨9, by decide⟩ : B))))) (Q (F (P (⟨9, by decide⟩ : B)))) := beyondH (Q (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFQH_OWC

theorem fail_PFQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFQH_GHMEWC

theorem fail_PFQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (P (⟨2, by decide⟩ : B))))) (Q (F (P (⟨2, by decide⟩ : B)))) := beyondM (Q (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFQM_RE

theorem fail_PFQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (P (⟨3, by decide⟩ : B))))) (Q (F (P (⟨3, by decide⟩ : B)))) := beyondM (Q (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFQM_RO

theorem fail_PFQM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (Q (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (Q (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFQ_9]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 36) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFQM_GHOWC

theorem fail_PFQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFQM_GHMEWC

theorem fail_PFQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFQX_GMRE

theorem fail_PFQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFQX_GHXRO

theorem fail_PFQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFQX_GHMEWC

theorem fail_PFQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFQX_GHXOWC

theorem fail_PFQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F (P t)))) := by
  intro h
  have stop : ¬ R (Q (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFQR_GMRE

theorem fail_PFQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F (P t)))) := by
  intro h
  have stop : ¬ R (Q (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFQR_GHXRO

theorem fail_PFQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F (P t)))) := by
  intro h
  have stop : ¬ R (Q (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFQR_GHMEWC

theorem fail_PFQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F (P t)))) := by
  intro h
  have stop : ¬ R (Q (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFQR_GHXOWC

theorem fail_PFQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F (P t)))) := by
  intro h
  have stop : ¬ O (Q (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFQO_GMRE

theorem fail_PFQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F (P t)))) := by
  intro h
  have stop : ¬ O (Q (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFQO_GHXRO

theorem fail_PFQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F (P t)))) := by
  intro h
  have stop : ¬ O (Q (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFQO_GHMEWC

theorem fail_PFQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F (P t)))) := by
  intro h
  have stop : ¬ O (Q (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFQO_GHXOWC

theorem fail_PFFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F (P t)))) := by
  intro h
  have stop : ¬ G (S (F (F (P (⟨2, by decide⟩ : B))))) (F (F (P (⟨2, by decide⟩ : B)))) := beyondG (F (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFG_RE

theorem fail_PFFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F (P t)))) := by
  intro h
  have stop : ¬ G (S (F (F (P (⟨3, by decide⟩ : B))))) (F (F (P (⟨3, by decide⟩ : B)))) := beyondG (F (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFG_RO

theorem fail_PFFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F (P t)))) := by
  intro h
  have stop : ¬ G (S (F (F (P (⟨9, by decide⟩ : B))))) (F (F (P (⟨9, by decide⟩ : B)))) := beyondG (F (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFG_OWC

theorem fail_PFFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFFG_GHMEWC

theorem fail_PFFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFH_GMRE

theorem fail_PFFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F (P t)))) := by
  intro h
  have stop : ¬ H (S (F (F (P (⟨3, by decide⟩ : B))))) (F (F (P (⟨3, by decide⟩ : B)))) := beyondH (F (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFH_RO

theorem fail_PFFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFFH_GHMEWC

theorem fail_PFFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F (P t)))) := by
  intro h
  have stop : ¬ H (S (F (F (P (⟨9, by decide⟩ : B))))) (F (F (P (⟨9, by decide⟩ : B)))) := beyondH (F (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFH_OWC

theorem fail_PFFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F (P t)))) := by
  intro h
  have stop : ¬ M (S (F (F (P (⟨2, by decide⟩ : B))))) (F (F (P (⟨2, by decide⟩ : B)))) := beyondM (F (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFM_RE

theorem fail_PFFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F (P t)))) := by
  intro h
  have stop : ¬ M (S (F (F (P (⟨3, by decide⟩ : B))))) (F (F (P (⟨3, by decide⟩ : B)))) := beyondM (F (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFM_RO

theorem fail_PFFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (F (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFF_9]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 720) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFM_GHOWC

theorem fail_PFFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFFM_GHMEWC

theorem fail_PFFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFX_GMRE

theorem fail_PFFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFX_GHXRO

theorem fail_PFFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFFX_GHMEWC

theorem fail_PFFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFX_GHXOWC

theorem fail_PFFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F (P t)))) := by
  intro h
  have stop : ¬ R (F (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFR_GHXRO

theorem fail_PFFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F (P t)))) := by
  intro h
  have stop : ¬ R (F (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFR_GHXOWC

theorem fail_PFFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F (P t)))) := by
  intro h
  have stop : ¬ O (F (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFO_GMRE

theorem fail_PFFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F (P t)))) := by
  intro h
  have stop : ¬ O (F (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFO_GHXRO

theorem fail_PFFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F (P t)))) := by
  intro h
  have stop : ¬ O (F (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFFO_GHMEWC

theorem fail_PFFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F (P t)))) := by
  intro h
  have stop : ¬ O (F (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFO_GHXOWC

theorem fail_PFFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F (P t)))) := by
  intro h
  have stop : ¬ W (F (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFW_GMRE

theorem fail_PFFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F (P t)))) := by
  intro h
  have stop : ¬ W (F (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFF_3]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFFW_GHXRO

theorem fail_PFFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (F (P t)))) := by
  intro h
  have stop : ¬ W (F (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFFW_GHMEWC

theorem fail_PFFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (F (P t)))) := by
  intro h
  have stop : ¬ W (F (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFF_9]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFFW_GHXOWC

theorem fail_PFFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (F (P t)))) := by
  intro h
  have stop : ¬ C (F (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFFC_GMRE

theorem fail_PFFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (F (P t)))) := by
  intro h
  have stop : ¬ C (F (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFFC_GHMEWC

theorem fail_PFLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F (P t)))) := by
  intro h
  have stop : ¬ G (S (L (F (P (⟨2, by decide⟩ : B))))) (L (F (P (⟨2, by decide⟩ : B)))) := beyondG (L (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLG_RE

theorem fail_PFLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F (P t)))) := by
  intro h
  have stop : ¬ G (S (L (F (P (⟨3, by decide⟩ : B))))) (L (F (P (⟨3, by decide⟩ : B)))) := beyondG (L (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLG_RO

theorem fail_PFLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F (P t)))) := by
  intro h
  have stop : ¬ G (S (L (F (P (⟨9, by decide⟩ : B))))) (L (F (P (⟨9, by decide⟩ : B)))) := beyondG (L (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLG_OWC

theorem fail_PFLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFLG_GHMEWC

theorem fail_PFLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLH_GMRE

theorem fail_PFLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F (P t)))) := by
  intro h
  have stop : ¬ H (S (L (F (P (⟨3, by decide⟩ : B))))) (L (F (P (⟨3, by decide⟩ : B)))) := beyondH (L (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLH_RO

theorem fail_PFLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFLH_GHMEWC

theorem fail_PFLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F (P t)))) := by
  intro h
  have stop : ¬ H (S (L (F (P (⟨9, by decide⟩ : B))))) (L (F (P (⟨9, by decide⟩ : B)))) := beyondH (L (F (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLH_OWC

theorem fail_PFLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F (P t)))) := by
  intro h
  have stop : ¬ M (S (L (F (P (⟨2, by decide⟩ : B))))) (L (F (P (⟨2, by decide⟩ : B)))) := beyondM (L (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLM_RE

theorem fail_PFLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F (P t)))) := by
  intro h
  have stop : ¬ M (S (L (F (P (⟨3, by decide⟩ : B))))) (L (F (P (⟨3, by decide⟩ : B)))) := beyondM (L (F (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLM_RO

theorem fail_PFLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (L (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFL_9]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 60) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLM_GHOWC

theorem fail_PFLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFLM_GHMEWC

theorem fail_PFLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLX_GMRE

theorem fail_PFLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLX_GHXRO

theorem fail_PFLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFLX_GHMEWC

theorem fail_PFLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLX_GHXOWC

theorem fail_PFLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F (P t)))) := by
  intro h
  have stop : ¬ R (L (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLR_GHXRO

theorem fail_PFLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F (P t)))) := by
  intro h
  have stop : ¬ R (L (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLR_GHXOWC

theorem fail_PFLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F (P t)))) := by
  intro h
  have stop : ¬ O (L (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLO_GMRE

theorem fail_PFLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F (P t)))) := by
  intro h
  have stop : ¬ O (L (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLO_GHXRO

theorem fail_PFLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F (P t)))) := by
  intro h
  have stop : ¬ O (L (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFLO_GHMEWC

theorem fail_PFLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F (P t)))) := by
  intro h
  have stop : ¬ O (L (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLO_GHXOWC

theorem fail_PFLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F (P t)))) := by
  intro h
  have stop : ¬ W (L (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLW_GMRE

theorem fail_PFLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F (P t)))) := by
  intro h
  have stop : ¬ W (L (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFLW_GHXRO

theorem fail_PFLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (F (P t)))) := by
  intro h
  have stop : ¬ W (L (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFLW_GHMEWC

theorem fail_PFLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (F (P t)))) := by
  intro h
  have stop : ¬ W (L (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFL_9]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFLW_GHXOWC

theorem fail_PFLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (F (P t)))) := by
  intro h
  have stop : ¬ C (L (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFLC_GMRE

theorem fail_PFLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (F (P t)))) := by
  intro h
  have stop : ¬ C (L (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFLC_GHMEWC

theorem fail_PFPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F (P t)))) := by
  intro h
  have stop : ¬ G (S (P (F (P (⟨2, by decide⟩ : B))))) (P (F (P (⟨2, by decide⟩ : B)))) := beyondG (P (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPG_RE

theorem fail_PFPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PFP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PFPG_GHXRO

theorem fail_PFPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PFP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PFPG_GHXOWC

theorem fail_PFPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFPG_GHMEWC

theorem fail_PFPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPH_GMRE

theorem fail_PFPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFPH_GHXRO

theorem fail_PFPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFPH_GHMEWC

theorem fail_PFPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFPH_GHXOWC

theorem fail_PFPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F (P t)))) := by
  intro h
  have stop : ¬ M (S (P (F (P (⟨2, by decide⟩ : B))))) (P (F (P (⟨2, by decide⟩ : B)))) := beyondM (P (F (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPM_RE

theorem fail_PFPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PFP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PFPM_GHXRO

theorem fail_PFPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PFP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PFPM_GHXOWC

theorem fail_PFPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PFP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PFPM_GHMEWC

theorem fail_PFPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPX_GMRE

theorem fail_PFPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFPX_GHXRO

theorem fail_PFPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFPX_GHMEWC

theorem fail_PFPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFPX_GHXOWC

theorem fail_PFPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F (P t)))) := by
  intro h
  have stop : ¬ O (P (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPO_GMRE

theorem fail_PFPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F (P t)))) := by
  intro h
  have stop : ¬ O (P (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFPO_GHXRO

theorem fail_PFPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F (P t)))) := by
  intro h
  have stop : ¬ O (P (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFPO_GHMEWC

theorem fail_PFPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F (P t)))) := by
  intro h
  have stop : ¬ O (P (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFPO_GHXOWC

theorem fail_PFPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F (P t)))) := by
  intro h
  have stop : ¬ W (P (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPW_GMRE

theorem fail_PFPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F (P t)))) := by
  intro h
  have stop : ¬ W (P (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFPW_GHXRO

theorem fail_PFPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F (P t)))) := by
  intro h
  have stop : ¬ W (P (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFPW_GHMEWC

theorem fail_PFPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F (P t)))) := by
  intro h
  have stop : ¬ W (P (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFPW_GHXOWC

theorem fail_PFPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F (P t)))) := by
  intro h
  have stop : ¬ C (P (F (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PFP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PFPC_GMRE

theorem fail_PFPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F (P t)))) := by
  intro h
  have stop : ¬ C (P (F (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PFP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PFPC_GHXRO

theorem fail_PFPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F (P t)))) := by
  intro h
  have stop : ¬ C (P (F (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PFP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PFPC_GHMEWC

theorem fail_PFPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F (P t)))) := by
  intro h
  have stop : ¬ C (P (F (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PFP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PFPC_GHXOWC

theorem fail_PLSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L (P t)))) := by
  intro h
  have stop : ¬ G (S (S (L (P (⟨2, by decide⟩ : B))))) (S (L (P (⟨2, by decide⟩ : B)))) := beyondG (S (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSG_RE

theorem fail_PLSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L (P t)))) := by
  intro h
  have stop : ¬ G (S (S (L (P (⟨3, by decide⟩ : B))))) (S (L (P (⟨3, by decide⟩ : B)))) := beyondG (S (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSG_RO

theorem fail_PLSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨8, by decide⟩ : B) (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact by unfold G; decide
  exact stop (h (⟨8, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_8_9 srcP_H_8_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSG_GHOWC

theorem fail_PLSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLSG_GHMEWC

theorem fail_PLSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L (P t)))) := by
  intro h
  have stop : ¬ H (S (S (L (P (⟨2, by decide⟩ : B))))) (S (L (P (⟨2, by decide⟩ : B)))) := beyondH (S (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSH_RE

theorem fail_PLSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L (P t)))) := by
  intro h
  have stop : ¬ H (S (S (L (P (⟨3, by decide⟩ : B))))) (S (L (P (⟨3, by decide⟩ : B)))) := beyondH (S (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSH_RO

theorem fail_PLSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨7, by decide⟩ : B) (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact by unfold H; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSH_GHOWC

theorem fail_PLSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLSH_GHMEWC

theorem fail_PLSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSM_GMRE

theorem fail_PLSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSM_GHXRO

theorem fail_PLSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLSM_GHMEWC

theorem fail_PLSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSM_GHXOWC

theorem fail_PLSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L (P t)))) := by
  intro h
  have stop : ¬ X (S (S (L (P (⟨2, by decide⟩ : B))))) (S (L (P (⟨2, by decide⟩ : B)))) := beyondX (S (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSX_RE

theorem fail_PLSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L (P t)))) := by
  intro h
  have stop : ¬ X (S (S (L (P (⟨3, by decide⟩ : B))))) (S (L (P (⟨3, by decide⟩ : B)))) := beyondX (S (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSX_RO

theorem fail_PLSX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (S (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨7, by decide⟩ : B) (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact fun h => h 7 (by decide) (by decide) (by decide)
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSX_GHOWC

theorem fail_PLSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLSX_GHMEWC

theorem fail_PLSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L (P t)))) := by
  intro h
  have stop : ¬ R (S (L (P (⟨11, by decide⟩ : B)))) := by
    rw [value_PLS_11]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) srcP_G_2_11 srcP_H_2_11 srcP_X_2_11 srcP_R_0_11 srcP_O_0_11)
#print axioms fail_PLSR_GHXRO

theorem fail_PLSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L (P t)))) := by
  intro h
  have stop : ¬ E (S (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSE_GMRE

theorem fail_PLSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L (P t)))) := by
  intro h
  have stop : ¬ E (S (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSE_GHXRO

theorem fail_PLSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L (P t)))) := by
  intro h
  have stop : ¬ E (S (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLSE_GHMEWC

theorem fail_PLSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L (P t)))) := by
  intro h
  have stop : ¬ E (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSE_GHXOWC

theorem fail_PLSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L (P t)))) := by
  intro h
  have stop : ¬ W (S (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSW_GMRE

theorem fail_PLSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L (P t)))) := by
  intro h
  have stop : ¬ W (S (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLS_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSW_GHXRO

theorem fail_PLSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L (P t)))) := by
  intro h
  have stop : ¬ W (S (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLSW_GHMEWC

theorem fail_PLSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (L (P t)))) := by
  intro h
  have stop : ¬ W (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSW_GHXOWC

theorem fail_PLSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L (P t)))) := by
  intro h
  have stop : ¬ C (S (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLSC_GMRE

theorem fail_PLSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L (P t)))) := by
  intro h
  have stop : ¬ C (S (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLS_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLSC_GHXRO

theorem fail_PLSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (L (P t)))) := by
  intro h
  have stop : ¬ C (S (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLSC_GHMEWC

theorem fail_PLSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (L (P t)))) := by
  intro h
  have stop : ¬ C (S (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLS_9]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLSC_GHXOWC

theorem fail_PLDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L (P t)))) := by
  intro h
  have stop : ¬ G (S (D (L (P (⟨2, by decide⟩ : B))))) (D (L (P (⟨2, by decide⟩ : B)))) := beyondG (D (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLDG_RE

theorem fail_PLDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L (P t)))) := by
  intro h
  have stop : ¬ G (S (D (L (P (⟨3, by decide⟩ : B))))) (D (L (P (⟨3, by decide⟩ : B)))) := beyondG (D (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDG_RO

theorem fail_PLDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L (P t)))) := by
  intro h
  have stop : ¬ G (S (D (L (P (⟨9, by decide⟩ : B))))) (D (L (P (⟨9, by decide⟩ : B)))) := beyondG (D (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDG_OWC

theorem fail_PLDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (L (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PLD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PLDG_GHEWC

theorem fail_PLDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L (P t)))) := by
  intro h
  have stop : ¬ H (S (D (L (P (⟨2, by decide⟩ : B))))) (D (L (P (⟨2, by decide⟩ : B)))) := beyondH (D (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLDH_RE

theorem fail_PLDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L (P t)))) := by
  intro h
  have stop : ¬ H (S (D (L (P (⟨3, by decide⟩ : B))))) (D (L (P (⟨3, by decide⟩ : B)))) := beyondH (D (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDH_RO

theorem fail_PLDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L (P t)))) := by
  intro h
  have stop : ¬ H (S (D (L (P (⟨9, by decide⟩ : B))))) (D (L (P (⟨9, by decide⟩ : B)))) := beyondH (D (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDH_OWC

theorem fail_PLDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLDH_GHMEWC

theorem fail_PLDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L (P t)))) := by
  intro h
  have stop : ¬ M (S (D (L (P (⟨2, by decide⟩ : B))))) (D (L (P (⟨2, by decide⟩ : B)))) := beyondM (D (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLDM_RE

theorem fail_PLDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L (P t)))) := by
  intro h
  have stop : ¬ M (S (D (L (P (⟨3, by decide⟩ : B))))) (D (L (P (⟨3, by decide⟩ : B)))) := beyondM (D (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDM_RO

theorem fail_PLDM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (D (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (D (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLD_9]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 12) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDM_GHOWC

theorem fail_PLDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLDM_GHMEWC

theorem fail_PLDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLDX_GMRE

theorem fail_PLDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDX_GHXRO

theorem fail_PLDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLDX_GHMEWC

theorem fail_PLDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDX_GHXOWC

theorem fail_PLDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L (P t)))) := by
  intro h
  have stop : ¬ R (D (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLDR_GMRE

theorem fail_PLDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L (P t)))) := by
  intro h
  have stop : ¬ R (D (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDR_GHXRO

theorem fail_PLDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L (P t)))) := by
  intro h
  have stop : ¬ R (D (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLDR_GHMEWC

theorem fail_PLDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L (P t)))) := by
  intro h
  have stop : ¬ R (D (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDR_GHXOWC

theorem fail_PLDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L (P t)))) := by
  intro h
  have stop : ¬ O (D (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLDO_GMRE

theorem fail_PLDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L (P t)))) := by
  intro h
  have stop : ¬ O (D (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDO_GHXRO

theorem fail_PLDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L (P t)))) := by
  intro h
  have stop : ¬ O (D (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLDO_GHMEWC

theorem fail_PLDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L (P t)))) := by
  intro h
  have stop : ¬ O (D (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDO_GHXOWC

theorem fail_PLDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L (P t)))) := by
  intro h
  have stop : ¬ W (D (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLD_3]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLDW_GHXRO

theorem fail_PLDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (L (P t)))) := by
  intro h
  have stop : ¬ W (D (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLD_9]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLDW_GHXOWC

theorem fail_PLQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (P (⟨2, by decide⟩ : B))))) (Q (L (P (⟨2, by decide⟩ : B)))) := beyondG (Q (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLQG_RE

theorem fail_PLQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (P (⟨3, by decide⟩ : B))))) (Q (L (P (⟨3, by decide⟩ : B)))) := beyondG (Q (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLQG_RO

theorem fail_PLQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (P (⟨9, by decide⟩ : B))))) (Q (L (P (⟨9, by decide⟩ : B)))) := beyondG (Q (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLQG_OWC

theorem fail_PLQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (L (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PLQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PLQG_GHEWC

theorem fail_PLQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (P (⟨2, by decide⟩ : B))))) (Q (L (P (⟨2, by decide⟩ : B)))) := beyondH (Q (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLQH_RE

theorem fail_PLQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (P (⟨3, by decide⟩ : B))))) (Q (L (P (⟨3, by decide⟩ : B)))) := beyondH (Q (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLQH_RO

theorem fail_PLQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (P (⟨9, by decide⟩ : B))))) (Q (L (P (⟨9, by decide⟩ : B)))) := beyondH (Q (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLQH_OWC

theorem fail_PLQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLQH_GHMEWC

theorem fail_PLQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (P (⟨2, by decide⟩ : B))))) (Q (L (P (⟨2, by decide⟩ : B)))) := beyondM (Q (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLQM_RE

theorem fail_PLQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (P (⟨3, by decide⟩ : B))))) (Q (L (P (⟨3, by decide⟩ : B)))) := beyondM (Q (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLQM_RO

theorem fail_PLQM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (Q (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨5, by decide⟩ : B) (Q (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLQ_9]
    exact fun h => (by decide : ¬ (5 : Nat) ∣ 36) (h 5 (by decide) (by decide))
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLQM_GHOWC

theorem fail_PLQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLQM_GHMEWC

theorem fail_PLQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLQX_GMRE

theorem fail_PLQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLQX_GHXRO

theorem fail_PLQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLQX_GHMEWC

theorem fail_PLQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLQX_GHXOWC

theorem fail_PLQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L (P t)))) := by
  intro h
  have stop : ¬ R (Q (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLQR_GMRE

theorem fail_PLQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L (P t)))) := by
  intro h
  have stop : ¬ R (Q (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLQR_GHXRO

theorem fail_PLQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L (P t)))) := by
  intro h
  have stop : ¬ R (Q (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLQR_GHMEWC

theorem fail_PLQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L (P t)))) := by
  intro h
  have stop : ¬ R (Q (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLQR_GHXOWC

theorem fail_PLQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L (P t)))) := by
  intro h
  have stop : ¬ O (Q (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLQO_GMRE

theorem fail_PLQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L (P t)))) := by
  intro h
  have stop : ¬ O (Q (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLQO_GHXRO

theorem fail_PLQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L (P t)))) := by
  intro h
  have stop : ¬ O (Q (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLQO_GHMEWC

theorem fail_PLQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L (P t)))) := by
  intro h
  have stop : ¬ O (Q (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLQO_GHXOWC

theorem fail_PLFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L (P t)))) := by
  intro h
  have stop : ¬ G (S (F (L (P (⟨2, by decide⟩ : B))))) (F (L (P (⟨2, by decide⟩ : B)))) := beyondG (F (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFG_RE

theorem fail_PLFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L (P t)))) := by
  intro h
  have stop : ¬ G (S (F (L (P (⟨3, by decide⟩ : B))))) (F (L (P (⟨3, by decide⟩ : B)))) := beyondG (F (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFG_RO

theorem fail_PLFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L (P t)))) := by
  intro h
  have stop : ¬ G (S (F (L (P (⟨9, by decide⟩ : B))))) (F (L (P (⟨9, by decide⟩ : B)))) := beyondG (F (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFG_OWC

theorem fail_PLFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLFG_GHMEWC

theorem fail_PLFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFH_GMRE

theorem fail_PLFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L (P t)))) := by
  intro h
  have stop : ¬ H (S (F (L (P (⟨3, by decide⟩ : B))))) (F (L (P (⟨3, by decide⟩ : B)))) := beyondH (F (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFH_RO

theorem fail_PLFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLFH_GHMEWC

theorem fail_PLFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L (P t)))) := by
  intro h
  have stop : ¬ H (S (F (L (P (⟨9, by decide⟩ : B))))) (F (L (P (⟨9, by decide⟩ : B)))) := beyondH (F (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFH_OWC

theorem fail_PLFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L (P t)))) := by
  intro h
  have stop : ¬ M (S (F (L (P (⟨2, by decide⟩ : B))))) (F (L (P (⟨2, by decide⟩ : B)))) := beyondM (F (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFM_RE

theorem fail_PLFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L (P t)))) := by
  intro h
  have stop : ¬ M (S (F (L (P (⟨3, by decide⟩ : B))))) (F (L (P (⟨3, by decide⟩ : B)))) := beyondM (F (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFM_RO

theorem fail_PLFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (F (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLF_9]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 720) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFM_GHOWC

theorem fail_PLFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLFM_GHMEWC

theorem fail_PLFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFX_GMRE

theorem fail_PLFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFX_GHXRO

theorem fail_PLFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLFX_GHMEWC

theorem fail_PLFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFX_GHXOWC

theorem fail_PLFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L (P t)))) := by
  intro h
  have stop : ¬ R (F (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFR_GHXRO

theorem fail_PLFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L (P t)))) := by
  intro h
  have stop : ¬ R (F (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFR_GHXOWC

theorem fail_PLFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L (P t)))) := by
  intro h
  have stop : ¬ O (F (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFO_GMRE

theorem fail_PLFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L (P t)))) := by
  intro h
  have stop : ¬ O (F (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFO_GHXRO

theorem fail_PLFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L (P t)))) := by
  intro h
  have stop : ¬ O (F (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLFO_GHMEWC

theorem fail_PLFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L (P t)))) := by
  intro h
  have stop : ¬ O (F (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFO_GHXOWC

theorem fail_PLFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L (P t)))) := by
  intro h
  have stop : ¬ W (F (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFW_GMRE

theorem fail_PLFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L (P t)))) := by
  intro h
  have stop : ¬ W (F (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLF_3]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLFW_GHXRO

theorem fail_PLFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (L (P t)))) := by
  intro h
  have stop : ¬ W (F (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLFW_GHMEWC

theorem fail_PLFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (L (P t)))) := by
  intro h
  have stop : ¬ W (F (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLF_9]
    exact nonsquare (⟨720, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLFW_GHXOWC

theorem fail_PLFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (L (P t)))) := by
  intro h
  have stop : ¬ C (F (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLFC_GMRE

theorem fail_PLFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (L (P t)))) := by
  intro h
  have stop : ¬ C (F (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLFC_GHMEWC

theorem fail_PLLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L (P t)))) := by
  intro h
  have stop : ¬ G (S (L (L (P (⟨2, by decide⟩ : B))))) (L (L (P (⟨2, by decide⟩ : B)))) := beyondG (L (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLG_RE

theorem fail_PLLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L (P t)))) := by
  intro h
  have stop : ¬ G (S (L (L (P (⟨3, by decide⟩ : B))))) (L (L (P (⟨3, by decide⟩ : B)))) := beyondG (L (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLG_RO

theorem fail_PLLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L (P t)))) := by
  intro h
  have stop : ¬ G (S (L (L (P (⟨9, by decide⟩ : B))))) (L (L (P (⟨9, by decide⟩ : B)))) := beyondG (L (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLG_OWC

theorem fail_PLLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLLG_GHMEWC

theorem fail_PLLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLH_GMRE

theorem fail_PLLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L (P t)))) := by
  intro h
  have stop : ¬ H (S (L (L (P (⟨3, by decide⟩ : B))))) (L (L (P (⟨3, by decide⟩ : B)))) := beyondH (L (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLH_RO

theorem fail_PLLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLLH_GHMEWC

theorem fail_PLLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L (P t)))) := by
  intro h
  have stop : ¬ H (S (L (L (P (⟨9, by decide⟩ : B))))) (L (L (P (⟨9, by decide⟩ : B)))) := beyondH (L (L (P (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLH_OWC

theorem fail_PLLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L (P t)))) := by
  intro h
  have stop : ¬ M (S (L (L (P (⟨2, by decide⟩ : B))))) (L (L (P (⟨2, by decide⟩ : B)))) := beyondM (L (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLM_RE

theorem fail_PLLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L (P t)))) := by
  intro h
  have stop : ¬ M (S (L (L (P (⟨3, by decide⟩ : B))))) (L (L (P (⟨3, by decide⟩ : B)))) := beyondM (L (L (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLM_RO

theorem fail_PLLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨7, by decide⟩ : B) (L (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLL_9]
    exact fun h => (by decide : ¬ (7 : Nat) ∣ 60) (h 7 (by decide) (by decide))
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLM_GHOWC

theorem fail_PLLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLLM_GHMEWC

theorem fail_PLLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLX_GMRE

theorem fail_PLLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLX_GHXRO

theorem fail_PLLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLLX_GHMEWC

theorem fail_PLLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLX_GHXOWC

theorem fail_PLLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L (P t)))) := by
  intro h
  have stop : ¬ R (L (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLR_GHXRO

theorem fail_PLLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L (P t)))) := by
  intro h
  have stop : ¬ R (L (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLR_GHXOWC

theorem fail_PLLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L (P t)))) := by
  intro h
  have stop : ¬ O (L (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLO_GMRE

theorem fail_PLLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L (P t)))) := by
  intro h
  have stop : ¬ O (L (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLO_GHXRO

theorem fail_PLLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L (P t)))) := by
  intro h
  have stop : ¬ O (L (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLLO_GHMEWC

theorem fail_PLLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L (P t)))) := by
  intro h
  have stop : ¬ O (L (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLO_GHXOWC

theorem fail_PLLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L (P t)))) := by
  intro h
  have stop : ¬ W (L (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLW_GMRE

theorem fail_PLLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L (P t)))) := by
  intro h
  have stop : ¬ W (L (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLL_3]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLLW_GHXRO

theorem fail_PLLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (L (P t)))) := by
  intro h
  have stop : ¬ W (L (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLLW_GHMEWC

theorem fail_PLLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (L (P t)))) := by
  intro h
  have stop : ¬ W (L (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLL_9]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLLW_GHXOWC

theorem fail_PLLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (L (P t)))) := by
  intro h
  have stop : ¬ C (L (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLLC_GMRE

theorem fail_PLLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (L (P t)))) := by
  intro h
  have stop : ¬ C (L (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLLC_GHMEWC

theorem fail_PLPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L (P t)))) := by
  intro h
  have stop : ¬ G (S (P (L (P (⟨2, by decide⟩ : B))))) (P (L (P (⟨2, by decide⟩ : B)))) := beyondG (P (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPG_RE

theorem fail_PLPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PLP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PLPG_GHXRO

theorem fail_PLPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PLP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PLPG_GHXOWC

theorem fail_PLPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLPG_GHMEWC

theorem fail_PLPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPH_GMRE

theorem fail_PLPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLPH_GHXRO

theorem fail_PLPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLPH_GHMEWC

theorem fail_PLPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLPH_GHXOWC

theorem fail_PLPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L (P t)))) := by
  intro h
  have stop : ¬ M (S (P (L (P (⟨2, by decide⟩ : B))))) (P (L (P (⟨2, by decide⟩ : B)))) := beyondM (P (L (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPM_RE

theorem fail_PLPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PLP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PLPM_GHXRO

theorem fail_PLPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PLP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PLPM_GHXOWC

theorem fail_PLPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PLP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PLPM_GHMEWC

theorem fail_PLPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPX_GMRE

theorem fail_PLPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLPX_GHXRO

theorem fail_PLPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLPX_GHMEWC

theorem fail_PLPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLPX_GHXOWC

theorem fail_PLPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L (P t)))) := by
  intro h
  have stop : ¬ O (P (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPO_GMRE

theorem fail_PLPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L (P t)))) := by
  intro h
  have stop : ¬ O (P (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLPO_GHXRO

theorem fail_PLPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L (P t)))) := by
  intro h
  have stop : ¬ O (P (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLPO_GHMEWC

theorem fail_PLPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L (P t)))) := by
  intro h
  have stop : ¬ O (P (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLPO_GHXOWC

theorem fail_PLPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L (P t)))) := by
  intro h
  have stop : ¬ W (P (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPW_GMRE

theorem fail_PLPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L (P t)))) := by
  intro h
  have stop : ¬ W (P (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLPW_GHXRO

theorem fail_PLPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L (P t)))) := by
  intro h
  have stop : ¬ W (P (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLPW_GHMEWC

theorem fail_PLPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L (P t)))) := by
  intro h
  have stop : ¬ W (P (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLPW_GHXOWC

theorem fail_PLPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L (P t)))) := by
  intro h
  have stop : ¬ C (P (L (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PLP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PLPC_GMRE

theorem fail_PLPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L (P t)))) := by
  intro h
  have stop : ¬ C (P (L (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PLP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PLPC_GHXRO

theorem fail_PLPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L (P t)))) := by
  intro h
  have stop : ¬ C (P (L (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PLP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PLPC_GHMEWC

theorem fail_PLPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L (P t)))) := by
  intro h
  have stop : ¬ C (P (L (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PLP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PLPC_GHXOWC

theorem fail_PPSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P (P t)))) := by
  intro h
  have stop : ¬ G (S (S (P (P (⟨2, by decide⟩ : B))))) (S (P (P (⟨2, by decide⟩ : B)))) := beyondG (S (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSG_RE

theorem fail_PPSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (P (P t)))) := by
  intro h
  have stop : ¬ G (S (S (P (P (⟨3, by decide⟩ : B))))) (S (P (P (⟨3, by decide⟩ : B)))) := beyondG (S (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPSG_RO

theorem fail_PPSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (S (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPS_9]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_5_9 srcP_H_5_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPSG_GHOWC

theorem fail_PPSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPSG_GHMEWC

theorem fail_PPSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P (P t)))) := by
  intro h
  have stop : ¬ H (S (S (P (P (⟨2, by decide⟩ : B))))) (S (P (P (⟨2, by decide⟩ : B)))) := beyondH (S (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSH_RE

theorem fail_PPSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (P (P t)))) := by
  intro h
  have stop : ¬ H (S (S (P (P (⟨3, by decide⟩ : B))))) (S (P (P (⟨3, by decide⟩ : B)))) := beyondH (S (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPSH_RO

theorem fail_PPSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (S (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPS_9]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_4_9 srcP_H_4_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPSH_GHOWC

theorem fail_PPSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPSH_GHMEWC

theorem fail_PPSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSM_GMRE

theorem fail_PPSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPSM_GHMEWC

theorem fail_PPSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (S (P (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PPS_5]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_4_5 srcP_H_4_5 srcP_X_4_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PPSM_GHXRO

theorem fail_PPSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (S (P (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PPS_25]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_4_25 srcP_H_4_25 srcP_X_4_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PPSM_GHXOWC

theorem fail_PPSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (P (P t)))) := by
  intro h
  have stop : ¬ X (S (S (P (P (⟨2, by decide⟩ : B))))) (S (P (P (⟨2, by decide⟩ : B)))) := beyondX (S (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSX_RE

theorem fail_PPSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPSX_GHXRO

theorem fail_PPSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPSX_GHXOWC

theorem fail_PPSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPSX_GHMEWC

theorem fail_PPSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (P (P t)))) := by
  intro h
  have stop : ¬ R (S (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPSR_GHXRO

theorem fail_PPSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (P (P t)))) := by
  intro h
  have stop : ¬ R (S (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPSR_GHXOWC

theorem fail_PPSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (P (P t)))) := by
  intro h
  have stop : ¬ E (S (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSE_GMRE

theorem fail_PPSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (P (P t)))) := by
  intro h
  have stop : ¬ E (S (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPSE_GHMEWC

theorem fail_PPSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (P (P t)))) := by
  intro h
  have stop : ¬ O (S (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPSO_GHXRO

theorem fail_PPSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (P (P t)))) := by
  intro h
  have stop : ¬ O (S (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPSO_GHXOWC

theorem fail_PPSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (P (P t)))) := by
  intro h
  have stop : ¬ W (S (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSW_GMRE

theorem fail_PPSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P (P t)))) := by
  intro h
  have stop : ¬ W (S (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPSW_GHMEWC

theorem fail_PPSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P (P t)))) := by
  intro h
  have stop : ¬ W (S (P (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PPS_5]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_2_5 srcP_H_2_5 srcP_X_2_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PPSW_GHXRO

theorem fail_PPSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P (P t)))) := by
  intro h
  have stop : ¬ W (S (P (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PPS_25]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_2_25 srcP_H_2_25 srcP_X_2_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PPSW_GHXOWC

theorem fail_PPSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (P (P t)))) := by
  intro h
  have stop : ¬ C (S (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPSC_GMRE

theorem fail_PPSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (P (P t)))) := by
  intro h
  have stop : ¬ C (S (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPSC_GHMEWC

theorem fail_PPDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P (P t)))) := by
  intro h
  have stop : ¬ G (S (D (P (P (⟨2, by decide⟩ : B))))) (D (P (P (⟨2, by decide⟩ : B)))) := beyondG (D (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPDG_RE

theorem fail_PPDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (P (P t)))) := by
  intro h
  have stop : ¬ G (S (D (P (P (⟨3, by decide⟩ : B))))) (D (P (P (⟨3, by decide⟩ : B)))) := beyondG (D (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPDG_RO

theorem fail_PPDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (D (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPD_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPDG_GHOWC

theorem fail_PPDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PPD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PPDG_GHEWC

theorem fail_PPDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P (P t)))) := by
  intro h
  have stop : ¬ H (S (D (P (P (⟨2, by decide⟩ : B))))) (D (P (P (⟨2, by decide⟩ : B)))) := beyondH (D (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPDH_RE

theorem fail_PPDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (P (P t)))) := by
  intro h
  have stop : ¬ H (S (D (P (P (⟨3, by decide⟩ : B))))) (D (P (P (⟨3, by decide⟩ : B)))) := beyondH (D (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPDH_RO

theorem fail_PPDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (D (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPD_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_6_9 srcP_H_6_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPDH_GHOWC

theorem fail_PPDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPDH_GHMEWC

theorem fail_PPDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P (P t)))) := by
  intro h
  have stop : ¬ M (S (D (P (P (⟨2, by decide⟩ : B))))) (D (P (P (⟨2, by decide⟩ : B)))) := beyondM (D (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPDM_RE

theorem fail_PPDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (P (⟨5, by decide⟩ : B)))) := by
    rw [value_PPD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcP_G_3_5 srcP_H_3_5 srcP_X_3_5 srcP_R_0_5 srcP_O_0_5)
#print axioms fail_PPDM_GHXRO

theorem fail_PPDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (P (⟨25, by decide⟩ : B)))) := by
    rw [value_PPD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcP_G_3_25 srcP_H_3_25 srcP_X_3_25 srcP_O_0_25 srcP_W_0_25 srcP_C_0_25)
#print axioms fail_PPDM_GHXOWC

theorem fail_PPDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPDM_GHMEWC

theorem fail_PPDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPDX_GMRE

theorem fail_PPDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPDX_GHXRO

theorem fail_PPDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPDX_GHMEWC

theorem fail_PPDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPDX_GHXOWC

theorem fail_PPDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P (P t)))) := by
  intro h
  have stop : ¬ R (D (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPDR_GMRE

theorem fail_PPDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P (P t)))) := by
  intro h
  have stop : ¬ R (D (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPDR_GHXRO

theorem fail_PPDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P (P t)))) := by
  intro h
  have stop : ¬ R (D (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPDR_GHMEWC

theorem fail_PPDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P (P t)))) := by
  intro h
  have stop : ¬ R (D (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPDR_GHXOWC

theorem fail_PPDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P (P t)))) := by
  intro h
  have stop : ¬ O (D (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPDO_GMRE

theorem fail_PPDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P (P t)))) := by
  intro h
  have stop : ¬ O (D (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPDO_GHXRO

theorem fail_PPDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P (P t)))) := by
  intro h
  have stop : ¬ O (D (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPDO_GHMEWC

theorem fail_PPDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P (P t)))) := by
  intro h
  have stop : ¬ O (D (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPDO_GHXOWC

theorem fail_PPDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (P (P t)))) := by
  intro h
  have stop : ¬ W (D (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPD_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPDW_GHXRO

theorem fail_PPDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (P (P t)))) := by
  intro h
  have stop : ¬ W (D (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPD_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPDW_GHXOWC

theorem fail_PPQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (P (⟨2, by decide⟩ : B))))) (Q (P (P (⟨2, by decide⟩ : B)))) := beyondG (Q (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPQG_RE

theorem fail_PPQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (P (P t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (P (⟨3, by decide⟩ : B))))) (Q (P (P (⟨3, by decide⟩ : B)))) := beyondG (Q (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPQG_RO

theorem fail_PPQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (P (⟨16, by decide⟩ : B)))) := by
    rw [value_PPQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcP_G_5_16 srcP_H_5_16 srcP_E_0_16 srcP_W_0_16 srcP_C_0_16)
#print axioms fail_PPQG_GHEWC

theorem fail_PPQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨10, by decide⟩ : B) (Q (P (P (⟨81, by decide⟩ : B)))) := by
    rw [value_PPQ_81]
    exact by unfold G; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) srcP_G_10_81 srcP_H_10_81 srcP_O_0_81 srcP_W_0_81 srcP_C_0_81)
#print axioms fail_PPQG_GHOWC

theorem fail_PPQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (P (⟨2, by decide⟩ : B))))) (Q (P (P (⟨2, by decide⟩ : B)))) := beyondH (Q (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPQH_RE

theorem fail_PPQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (P (P t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (P (⟨3, by decide⟩ : B))))) (Q (P (P (⟨3, by decide⟩ : B)))) := beyondH (Q (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPQH_RO

theorem fail_PPQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_4_36 srcP_H_4_36 srcP_M_4_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPQH_GHMEWC

theorem fail_PPQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨9, by decide⟩ : B) (Q (P (P (⟨81, by decide⟩ : B)))) := by
    rw [value_PPQ_81]
    exact by unfold H; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) srcP_G_9_81 srcP_H_9_81 srcP_O_0_81 srcP_W_0_81 srcP_C_0_81)
#print axioms fail_PPQH_GHOWC

theorem fail_PPQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (P (P t)))) := by
  intro h
  have stop : ¬ M (S (Q (P (P (⟨2, by decide⟩ : B))))) (Q (P (P (⟨2, by decide⟩ : B)))) := beyondM (Q (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPQM_RE

theorem fail_PPQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPQM_GHXRO

theorem fail_PPQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPQM_GHXOWC

theorem fail_PPQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPQM_GHMEWC

theorem fail_PPQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPQX_GMRE

theorem fail_PPQX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPQ_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_3_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPQX_GRO

theorem fail_PPQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPQX_GHMEWC

theorem fail_PPQX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPQ_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_3_9 srcP_H_3_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPQX_GHOWC

theorem fail_PPQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P (P t)))) := by
  intro h
  have stop : ¬ R (Q (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPQR_GMRE

theorem fail_PPQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P (P t)))) := by
  intro h
  have stop : ¬ R (Q (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPQ_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPQR_GHXRO

theorem fail_PPQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P (P t)))) := by
  intro h
  have stop : ¬ R (Q (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPQR_GHMEWC

theorem fail_PPQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P (P t)))) := by
  intro h
  have stop : ¬ R (Q (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPQ_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPQR_GHXOWC

theorem fail_PPQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (P (P t)))) := by
  intro h
  have stop : ¬ E (Q (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPQE_GHXRO

theorem fail_PPQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (P (P t)))) := by
  intro h
  have stop : ¬ E (Q (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPQE_GHXOWC

theorem fail_PPQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (P (P t)))) := by
  intro h
  have stop : ¬ O (Q (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPQO_GMRE

theorem fail_PPQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (P (P t)))) := by
  intro h
  have stop : ¬ O (Q (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPQO_GHMEWC

theorem fail_PPFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P (P t)))) := by
  intro h
  have stop : ¬ G (S (F (P (P (⟨2, by decide⟩ : B))))) (F (P (P (⟨2, by decide⟩ : B)))) := beyondG (F (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFG_RE

theorem fail_PPFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (P (P t)))) := by
  intro h
  have stop : ¬ G (S (F (P (P (⟨3, by decide⟩ : B))))) (F (P (P (⟨3, by decide⟩ : B)))) := beyondG (F (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFG_RO

theorem fail_PPFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFG_GHOWC

theorem fail_PPFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPFG_GHMEWC

theorem fail_PPFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFH_GMRE

theorem fail_PPFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (P (P t)))) := by
  intro h
  have stop : ¬ H (S (F (P (P (⟨3, by decide⟩ : B))))) (F (P (P (⟨3, by decide⟩ : B)))) := beyondH (F (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFH_RO

theorem fail_PPFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPFH_GHMEWC

theorem fail_PPFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_6_9 srcP_H_6_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFH_GHOWC

theorem fail_PPFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P (P t)))) := by
  intro h
  have stop : ¬ M (S (F (P (P (⟨2, by decide⟩ : B))))) (F (P (P (⟨2, by decide⟩ : B)))) := beyondM (F (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFM_RE

theorem fail_PPFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (P (P t)))) := by
  intro h
  have stop : ¬ M (S (F (P (P (⟨3, by decide⟩ : B))))) (F (P (P (⟨3, by decide⟩ : B)))) := beyondM (F (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFM_RO

theorem fail_PPFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_4_9 srcP_H_4_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFM_GHOWC

theorem fail_PPFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPFM_GHMEWC

theorem fail_PPFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFX_GMRE

theorem fail_PPFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFX_GHXRO

theorem fail_PPFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPFX_GHMEWC

theorem fail_PPFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFX_GHXOWC

theorem fail_PPFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (P (P t)))) := by
  intro h
  have stop : ¬ R (F (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFR_GHXRO

theorem fail_PPFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (P (P t)))) := by
  intro h
  have stop : ¬ R (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFR_GHXOWC

theorem fail_PPFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P (P t)))) := by
  intro h
  have stop : ¬ O (F (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFO_GMRE

theorem fail_PPFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P (P t)))) := by
  intro h
  have stop : ¬ O (F (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFO_GHXRO

theorem fail_PPFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P (P t)))) := by
  intro h
  have stop : ¬ O (F (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPFO_GHMEWC

theorem fail_PPFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P (P t)))) := by
  intro h
  have stop : ¬ O (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFO_GHXOWC

theorem fail_PPFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P (P t)))) := by
  intro h
  have stop : ¬ W (F (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFW_GMRE

theorem fail_PPFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P (P t)))) := by
  intro h
  have stop : ¬ W (F (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPF_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPFW_GHXRO

theorem fail_PPFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P (P t)))) := by
  intro h
  have stop : ¬ W (F (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPFW_GHMEWC

theorem fail_PPFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P (P t)))) := by
  intro h
  have stop : ¬ W (F (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPF_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPFW_GHXOWC

theorem fail_PPFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (P (P t)))) := by
  intro h
  have stop : ¬ C (F (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPFC_GMRE

theorem fail_PPFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (P (P t)))) := by
  intro h
  have stop : ¬ C (F (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPFC_GHMEWC

theorem fail_PPLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P (P t)))) := by
  intro h
  have stop : ¬ G (S (L (P (P (⟨2, by decide⟩ : B))))) (L (P (P (⟨2, by decide⟩ : B)))) := beyondG (L (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLG_RE

theorem fail_PPLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (P (P t)))) := by
  intro h
  have stop : ¬ G (S (L (P (P (⟨3, by decide⟩ : B))))) (L (P (P (⟨3, by decide⟩ : B)))) := beyondG (L (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLG_RO

theorem fail_PPLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_7_9 srcP_H_7_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLG_GHOWC

theorem fail_PPLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPLG_GHMEWC

theorem fail_PPLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLH_GMRE

theorem fail_PPLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (P (P t)))) := by
  intro h
  have stop : ¬ H (S (L (P (P (⟨3, by decide⟩ : B))))) (L (P (P (⟨3, by decide⟩ : B)))) := beyondH (L (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLH_RO

theorem fail_PPLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPLH_GHMEWC

theorem fail_PPLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_6_9 srcP_H_6_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLH_GHOWC

theorem fail_PPLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P (P t)))) := by
  intro h
  have stop : ¬ M (S (L (P (P (⟨2, by decide⟩ : B))))) (L (P (P (⟨2, by decide⟩ : B)))) := beyondM (L (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLM_RE

theorem fail_PPLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (P (P t)))) := by
  intro h
  have stop : ¬ M (S (L (P (P (⟨3, by decide⟩ : B))))) (L (P (P (⟨3, by decide⟩ : B)))) := beyondM (L (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLM_RO

theorem fail_PPLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_4_9 srcP_H_4_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLM_GHOWC

theorem fail_PPLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPLM_GHMEWC

theorem fail_PPLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLX_GMRE

theorem fail_PPLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLX_GHXRO

theorem fail_PPLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPLX_GHMEWC

theorem fail_PPLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLX_GHXOWC

theorem fail_PPLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (P (P t)))) := by
  intro h
  have stop : ¬ R (L (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLR_GHXRO

theorem fail_PPLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (P (P t)))) := by
  intro h
  have stop : ¬ R (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLR_GHXOWC

theorem fail_PPLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P (P t)))) := by
  intro h
  have stop : ¬ O (L (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLO_GMRE

theorem fail_PPLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P (P t)))) := by
  intro h
  have stop : ¬ O (L (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLO_GHXRO

theorem fail_PPLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P (P t)))) := by
  intro h
  have stop : ¬ O (L (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPLO_GHMEWC

theorem fail_PPLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P (P t)))) := by
  intro h
  have stop : ¬ O (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLO_GHXOWC

theorem fail_PPLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P (P t)))) := by
  intro h
  have stop : ¬ W (L (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLW_GMRE

theorem fail_PPLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P (P t)))) := by
  intro h
  have stop : ¬ W (L (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPL_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPLW_GHXRO

theorem fail_PPLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P (P t)))) := by
  intro h
  have stop : ¬ W (L (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPLW_GHMEWC

theorem fail_PPLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P (P t)))) := by
  intro h
  have stop : ¬ W (L (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPL_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPLW_GHXOWC

theorem fail_PPLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (P (P t)))) := by
  intro h
  have stop : ¬ C (L (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPLC_GMRE

theorem fail_PPLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (P (P t)))) := by
  intro h
  have stop : ¬ C (L (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPLC_GHMEWC

theorem fail_PPPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P (P t)))) := by
  intro h
  have stop : ¬ G (S (P (P (P (⟨2, by decide⟩ : B))))) (P (P (P (⟨2, by decide⟩ : B)))) := beyondG (P (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPG_RE

theorem fail_PPPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (P (P t)))) := by
  intro h
  have stop : ¬ G (S (P (P (P (⟨3, by decide⟩ : B))))) (P (P (P (⟨3, by decide⟩ : B)))) := beyondG (P (P (P (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (P (P (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPG_RO

theorem fail_PPPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_4_9 srcP_H_4_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPG_GHOWC

theorem fail_PPPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (P (P t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPPG_GHMEWC

theorem fail_PPPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPH_GMRE

theorem fail_PPPH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPP_3]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_3_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPH_GRO

theorem fail_PPPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPPH_GHMEWC

theorem fail_PPPH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P (P (P t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_3_9 srcP_H_3_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPH_GHOWC

theorem fail_PPPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (P (P t)))) := by
  intro h
  have stop : ¬ M (S (P (P (P (⟨2, by decide⟩ : B))))) (P (P (P (⟨2, by decide⟩ : B)))) := beyondM (P (P (P (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (P (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPM_RE

theorem fail_PPPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPM_GHXRO

theorem fail_PPPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPM_GHXOWC

theorem fail_PPPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P (P t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (P (⟨36, by decide⟩ : B)))) := by
    rw [value_PPP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcP_G_3_36 srcP_H_3_36 srcP_M_3_36 srcP_E_0_36 srcP_W_0_36 srcP_C_0_36)
#print axioms fail_PPPM_GHMEWC

theorem fail_PPPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPX_GMRE

theorem fail_PPPX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPP_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_3_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPX_GRO

theorem fail_PPPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPPX_GHMEWC

theorem fail_PPPX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P (P (P t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_3_9 srcP_H_3_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPX_GHOWC

theorem fail_PPPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (P (P t)))) := by
  intro h
  have stop : ¬ E (P (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPE_GHXRO

theorem fail_PPPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (P (P t)))) := by
  intro h
  have stop : ¬ E (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPE_GHXOWC

theorem fail_PPPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (P (P t)))) := by
  intro h
  have stop : ¬ O (P (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPO_GMRE

theorem fail_PPPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (P (P t)))) := by
  intro h
  have stop : ¬ O (P (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPPO_GHMEWC

theorem fail_PPPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P (P t)))) := by
  intro h
  have stop : ¬ W (P (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPW_GMRE

theorem fail_PPPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P (P t)))) := by
  intro h
  have stop : ¬ W (P (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPP_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPW_GHXRO

theorem fail_PPPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P (P t)))) := by
  intro h
  have stop : ¬ W (P (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPPW_GHMEWC

theorem fail_PPPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P (P t)))) := by
  intro h
  have stop : ¬ W (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPW_GHXOWC

theorem fail_PPPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P (P t)))) := by
  intro h
  have stop : ¬ C (P (P (P (⟨2, by decide⟩ : B)))) := by
    rw [value_PPP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcP_G_2_2 srcP_M_2_2 srcP_R_0_2 srcP_E_0_2)
#print axioms fail_PPPC_GMRE

theorem fail_PPPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P (P t)))) := by
  intro h
  have stop : ¬ C (P (P (P (⟨3, by decide⟩ : B)))) := by
    rw [value_PPP_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcP_G_2_3 srcP_H_2_3 srcP_X_2_3 srcP_R_0_3 srcP_O_0_3)
#print axioms fail_PPPC_GHXRO

theorem fail_PPPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P (P t)))) := by
  intro h
  have stop : ¬ C (P (P (P (⟨4, by decide⟩ : B)))) := by
    rw [value_PPP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcP_G_2_4 srcP_H_2_4 srcP_M_2_4 srcP_E_0_4 srcP_W_0_4 srcP_C_0_4)
#print axioms fail_PPPC_GHMEWC

theorem fail_PPPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P (P t)))) := by
  intro h
  have stop : ¬ C (P (P (P (⟨9, by decide⟩ : B)))) := by
    rw [value_PPP_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcP_G_2_9 srcP_H_2_9 srcP_X_2_9 srcP_O_0_9 srcP_W_0_9 srcP_C_0_9)
#print axioms fail_PPPC_GHXOWC

end ProofNodes
