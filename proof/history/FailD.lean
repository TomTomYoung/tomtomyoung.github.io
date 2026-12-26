import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem srcD_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)
theorem srcD_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide
theorem srcD_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)
theorem srcD_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide
theorem srcD_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide
theorem srcD_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩
theorem srcD_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcD_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide
theorem srcD_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩
theorem srcD_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcD_G_3_7 : G (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_3_7 : H (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_3_7 : X (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcD_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)
theorem srcD_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide
theorem srcD_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcD_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide
theorem srcD_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩
theorem srcD_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩
theorem srcD_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcD_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcD_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide
theorem srcD_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩
theorem srcD_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcD_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide
theorem srcD_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcD_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcD_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)
theorem srcD_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide
theorem srcD_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcD_G_3_4 : G (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_3_4 : H (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcD_G_4_7 : G (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_4_7 : H (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_4_7 : X (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcD_G_4_16 : G (⟨4, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_4_16 : H (⟨4, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcD_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide
theorem srcD_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩
theorem srcD_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcD_G_5_16 : G (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_5_16 : H (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcD_G_5_121 : G (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_5_121 : H (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_5_121 : X (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcD_O_0_121 : O (⟨121, by decide⟩ : B) := by unfold O; decide
theorem srcD_W_0_121 : W (⟨121, by decide⟩ : B) := ⟨11, by decide⟩
theorem srcD_C_0_121 : C (⟨121, by decide⟩ : B) := ⟨11, by decide, by decide, by decide⟩
theorem srcD_G_2_5 : G (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_5 : H (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_5 : X (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_16 : G (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_16 : H (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcD_M_2_16 : M (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_81 : G (⟨2, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_81 : H (⟨2, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_81 : X (⟨2, by decide⟩ : B) (⟨81, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_O_0_81 : O (⟨81, by decide⟩ : B) := by unfold O; decide
theorem srcD_W_0_81 : W (⟨81, by decide⟩ : B) := ⟨9, by decide⟩
theorem srcD_C_0_81 : C (⟨81, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcD_G_5_11 : G (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_5_11 : H (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_5_11 : X (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcD_R_0_11 : R (⟨11, by decide⟩ : B) := primeCert 11 2 (by decide) (by decide) (by decide)
theorem srcD_O_0_11 : O (⟨11, by decide⟩ : B) := by unfold O; decide
theorem srcD_G_5_49 : G (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_5_49 : H (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_5_49 : X (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcD_O_0_49 : O (⟨49, by decide⟩ : B) := by unfold O; decide
theorem srcD_W_0_49 : W (⟨49, by decide⟩ : B) := ⟨7, by decide⟩
theorem srcD_C_0_49 : C (⟨49, by decide⟩ : B) := ⟨7, by decide, by decide, by decide⟩
theorem srcD_G_2_11 : G (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_11 : H (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_11 : X (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_8 : G (⟨2, by decide⟩ : B) (⟨8, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_8 : H (⟨2, by decide⟩ : B) (⟨8, by decide⟩ : B) := by unfold H; decide
theorem srcD_M_2_8 : M (⟨2, by decide⟩ : B) (⟨8, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_E_0_8 : E (⟨8, by decide⟩ : B) := by unfold E; decide
theorem srcD_C_0_8 : C (⟨8, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcD_G_2_27 : G (⟨2, by decide⟩ : B) (⟨27, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_27 : H (⟨2, by decide⟩ : B) (⟨27, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_27 : X (⟨2, by decide⟩ : B) (⟨27, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_O_0_27 : O (⟨27, by decide⟩ : B) := by unfold O; decide
theorem srcD_C_0_27 : C (⟨27, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcD_G_2_7 : G (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_7 : H (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_7 : X (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcD_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcD_G_4_36 : G (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_4_36 : H (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcD_M_4_36 : M (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcD_G_5_7 : G (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcD_H_5_7 : H (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcD_X_5_7 : X (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem value_DSS_7 : (S (S (D (⟨7, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSS_25 : (S (S (D (⟨25, by decide⟩ : B)))) = (⟨52, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSS_36 : (S (S (D (⟨36, by decide⟩ : B)))) = (⟨74, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSS_2 : (S (S (D (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSS_3 : (S (S (D (⟨3, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSS_4 : (S (S (D (⟨4, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSS_9 : (S (S (D (⟨9, by decide⟩ : B)))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_5 : (D (S (D (⟨5, by decide⟩ : B)))) = (⟨22, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_25 : (D (S (D (⟨25, by decide⟩ : B)))) = (⟨102, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_36 : (D (S (D (⟨36, by decide⟩ : B)))) = (⟨146, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_2 : (D (S (D (⟨2, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_3 : (D (S (D (⟨3, by decide⟩ : B)))) = (⟨14, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_4 : (D (S (D (⟨4, by decide⟩ : B)))) = (⟨18, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSD_9 : (D (S (D (⟨9, by decide⟩ : B)))) = (⟨38, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSQ_2 : (Q (S (D (⟨2, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSQ_3 : (Q (S (D (⟨3, by decide⟩ : B)))) = (⟨49, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSQ_4 : (Q (S (D (⟨4, by decide⟩ : B)))) = (⟨81, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSQ_9 : (Q (S (D (⟨9, by decide⟩ : B)))) = (⟨361, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSQ_7 : (Q (S (D (⟨7, by decide⟩ : B)))) = (⟨225, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSQ_25 : (Q (S (D (⟨25, by decide⟩ : B)))) = (⟨2601, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSF_2 : (F (S (D (⟨2, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSF_3 : (F (S (D (⟨3, by decide⟩ : B)))) = (⟨5040, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSF_4 : (F (S (D (⟨4, by decide⟩ : B)))) = (⟨362880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSF_9 : (F (S (D (⟨9, by decide⟩ : B)))) = (⟨121645100408832000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSL_2 : (L (S (D (⟨2, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSL_3 : (L (S (D (⟨3, by decide⟩ : B)))) = (⟨420, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSL_4 : (L (S (D (⟨4, by decide⟩ : B)))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSL_9 : (L (S (D (⟨9, by decide⟩ : B)))) = (⟨232792560, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_7 : (P (S (D (⟨7, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_16 : (P (S (D (⟨16, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_25 : (P (S (D (⟨25, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_4 : (P (S (D (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_2 : (P (S (D (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_3 : (P (S (D (⟨3, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DSP_9 : (P (S (D (⟨9, by decide⟩ : B)))) = (⟨19, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_2 : (S (D (D (⟨2, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_3 : (S (D (D (⟨3, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_4 : (S (D (D (⟨4, by decide⟩ : B)))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_9 : (S (D (D (⟨9, by decide⟩ : B)))) = (⟨37, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_5 : (S (D (D (⟨5, by decide⟩ : B)))) = (⟨21, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_16 : (S (D (D (⟨16, by decide⟩ : B)))) = (⟨65, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_121 : (S (D (D (⟨121, by decide⟩ : B)))) = (⟨485, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDS_81 : (S (D (D (⟨81, by decide⟩ : B)))) = (⟨325, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDD_4 : (D (D (D (⟨4, by decide⟩ : B)))) = (⟨32, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDD_5 : (D (D (D (⟨5, by decide⟩ : B)))) = (⟨40, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDD_25 : (D (D (D (⟨25, by decide⟩ : B)))) = (⟨200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDD_2 : (D (D (D (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDD_3 : (D (D (D (⟨3, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDD_9 : (D (D (D (⟨9, by decide⟩ : B)))) = (⟨72, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDQ_4 : (Q (D (D (⟨4, by decide⟩ : B)))) = (⟨256, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDQ_5 : (Q (D (D (⟨5, by decide⟩ : B)))) = (⟨400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDQ_25 : (Q (D (D (⟨25, by decide⟩ : B)))) = (⟨10000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDQ_2 : (Q (D (D (⟨2, by decide⟩ : B)))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDQ_3 : (Q (D (D (⟨3, by decide⟩ : B)))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDQ_9 : (Q (D (D (⟨9, by decide⟩ : B)))) = (⟨1296, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDF_2 : (F (D (D (⟨2, by decide⟩ : B)))) = (⟨40320, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDF_3 : (F (D (D (⟨3, by decide⟩ : B)))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDF_4 : (F (D (D (⟨4, by decide⟩ : B)))) = (⟨20922789888000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDF_9 : (F (D (D (⟨9, by decide⟩ : B)))) = (⟨371993326789901217467999448150835200000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDL_2 : (L (D (D (⟨2, by decide⟩ : B)))) = (⟨840, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDL_3 : (L (D (D (⟨3, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDL_4 : (L (D (D (⟨4, by decide⟩ : B)))) = (⟨720720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDL_9 : (L (D (D (⟨9, by decide⟩ : B)))) = (⟨144403552893600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_5 : (P (D (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_25 : (P (D (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_36 : (P (D (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_2 : (P (D (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_3 : (P (D (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_4 : (P (D (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DDP_9 : (P (D (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_2 : (S (Q (D (⟨2, by decide⟩ : B)))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_3 : (S (Q (D (⟨3, by decide⟩ : B)))) = (⟨37, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_4 : (S (Q (D (⟨4, by decide⟩ : B)))) = (⟨65, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_9 : (S (Q (D (⟨9, by decide⟩ : B)))) = (⟨325, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_11 : (S (Q (D (⟨11, by decide⟩ : B)))) = (⟨485, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_16 : (S (Q (D (⟨16, by decide⟩ : B)))) = (⟨1025, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_49 : (S (Q (D (⟨49, by decide⟩ : B)))) = (⟨9605, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_8 : (S (Q (D (⟨8, by decide⟩ : B)))) = (⟨257, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQS_27 : (S (Q (D (⟨27, by decide⟩ : B)))) = (⟨2917, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQD_4 : (D (Q (D (⟨4, by decide⟩ : B)))) = (⟨128, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQD_5 : (D (Q (D (⟨5, by decide⟩ : B)))) = (⟨200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQD_25 : (D (Q (D (⟨25, by decide⟩ : B)))) = (⟨5000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQD_2 : (D (Q (D (⟨2, by decide⟩ : B)))) = (⟨32, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQD_3 : (D (Q (D (⟨3, by decide⟩ : B)))) = (⟨72, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQD_9 : (D (Q (D (⟨9, by decide⟩ : B)))) = (⟨648, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQQ_4 : (Q (Q (D (⟨4, by decide⟩ : B)))) = (⟨4096, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQQ_5 : (Q (Q (D (⟨5, by decide⟩ : B)))) = (⟨10000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQQ_25 : (Q (Q (D (⟨25, by decide⟩ : B)))) = (⟨6250000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQQ_2 : (Q (Q (D (⟨2, by decide⟩ : B)))) = (⟨256, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQQ_3 : (Q (Q (D (⟨3, by decide⟩ : B)))) = (⟨1296, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQQ_9 : (Q (Q (D (⟨9, by decide⟩ : B)))) = (⟨104976, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQF_2 : (F (Q (D (⟨2, by decide⟩ : B)))) = (⟨20922789888000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQF_3 : (F (Q (D (⟨3, by decide⟩ : B)))) = (⟨371993326789901217467999448150835200000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQF_4 : (F (Q (D (⟨4, by decide⟩ : B)))) = (⟨126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQL_2 : (L (Q (D (⟨2, by decide⟩ : B)))) = (⟨720720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQL_3 : (L (Q (D (⟨3, by decide⟩ : B)))) = (⟨144403552893600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQL_4 : (L (Q (D (⟨4, by decide⟩ : B)))) = (⟨1182266884102822267511361600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_5 : (P (Q (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_25 : (P (Q (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_36 : (P (Q (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_2 : (P (Q (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_3 : (P (Q (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_4 : (P (Q (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DQP_9 : (P (Q (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFS_2 : (S (F (D (⟨2, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFS_3 : (S (F (D (⟨3, by decide⟩ : B)))) = (⟨721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFS_4 : (S (F (D (⟨4, by decide⟩ : B)))) = (⟨40321, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFS_9 : (S (F (D (⟨9, by decide⟩ : B)))) = (⟨6402373705728001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFD_2 : (D (F (D (⟨2, by decide⟩ : B)))) = (⟨48, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFD_3 : (D (F (D (⟨3, by decide⟩ : B)))) = (⟨1440, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFD_4 : (D (F (D (⟨4, by decide⟩ : B)))) = (⟨80640, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFD_9 : (D (F (D (⟨9, by decide⟩ : B)))) = (⟨12804747411456000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFQ_2 : (Q (F (D (⟨2, by decide⟩ : B)))) = (⟨576, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFQ_3 : (Q (F (D (⟨3, by decide⟩ : B)))) = (⟨518400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFQ_4 : (Q (F (D (⟨4, by decide⟩ : B)))) = (⟨1625702400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFQ_9 : (Q (F (D (⟨9, by decide⟩ : B)))) = (⟨40990389067797283140009984000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFF_2 : (F (F (D (⟨2, by decide⟩ : B)))) = (⟨620448401733239439360000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFL_2 : (L (F (D (⟨2, by decide⟩ : B)))) = (⟨5354228880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_5 : (P (F (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_25 : (P (F (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_36 : (P (F (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_2 : (P (F (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_3 : (P (F (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_4 : (P (F (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DFP_9 : (P (F (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_2 : (S (L (D (⟨2, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_3 : (S (L (D (⟨3, by decide⟩ : B)))) = (⟨61, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_4 : (S (L (D (⟨4, by decide⟩ : B)))) = (⟨841, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_9 : (S (L (D (⟨9, by decide⟩ : B)))) = (⟨12252241, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_7 : (S (L (D (⟨7, by decide⟩ : B)))) = (⟨360361, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_25 : (S (L (D (⟨25, by decide⟩ : B)))) = (⟨3099044504245996706401, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLS_16 : (S (L (D (⟨16, by decide⟩ : B)))) = (⟨144403552893601, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLD_2 : (D (L (D (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLD_3 : (D (L (D (⟨3, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLD_4 : (D (L (D (⟨4, by decide⟩ : B)))) = (⟨1680, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLD_9 : (D (L (D (⟨9, by decide⟩ : B)))) = (⟨24504480, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLQ_2 : (Q (L (D (⟨2, by decide⟩ : B)))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLQ_3 : (Q (L (D (⟨3, by decide⟩ : B)))) = (⟨3600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLQ_4 : (Q (L (D (⟨4, by decide⟩ : B)))) = (⟨705600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLQ_9 : (Q (L (D (⟨9, by decide⟩ : B)))) = (⟨150117385017600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLF_2 : (F (L (D (⟨2, by decide⟩ : B)))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLF_3 : (F (L (D (⟨3, by decide⟩ : B)))) = (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLL_2 : (L (L (D (⟨2, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLL_3 : (L (L (D (⟨3, by decide⟩ : B)))) = (⟨9690712164777231700912800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_5 : (P (L (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_25 : (P (L (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_36 : (P (L (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_2 : (P (L (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_3 : (P (L (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_4 : (P (L (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DLP_9 : (P (L (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_5 : (S (P (D (⟨5, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_25 : (S (P (D (⟨25, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_36 : (S (P (D (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_2 : (S (P (D (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_3 : (S (P (D (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_4 : (S (P (D (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPS_9 : (S (P (D (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_7 : (D (P (D (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_16 : (D (P (D (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_49 : (D (P (D (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_5 : (D (P (D (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_25 : (D (P (D (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_36 : (D (P (D (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_2 : (D (P (D (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_3 : (D (P (D (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_4 : (D (P (D (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPD_9 : (D (P (D (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_7 : (Q (P (D (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_16 : (Q (P (D (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_49 : (Q (P (D (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_5 : (Q (P (D (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_25 : (Q (P (D (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_36 : (Q (P (D (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_2 : (Q (P (D (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_3 : (Q (P (D (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_4 : (Q (P (D (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPQ_9 : (Q (P (D (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_5 : (F (P (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_25 : (F (P (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_36 : (F (P (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_2 : (F (P (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_3 : (F (P (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_4 : (F (P (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPF_9 : (F (P (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_5 : (L (P (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_25 : (L (P (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_36 : (L (P (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_2 : (L (P (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_3 : (L (P (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_4 : (L (P (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPL_9 : (L (P (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_5 : (P (P (D (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_25 : (P (P (D (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_36 : (P (P (D (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_2 : (P (P (D (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_3 : (P (P (D (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_4 : (P (P (D (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_DPP_9 : (P (P (D (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem fail_DSSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S (D t)))) := by
  intro h
  have stop : ¬ G (S (S (S (D (⟨2, by decide⟩ : B))))) (S (S (D (⟨2, by decide⟩ : B)))) := beyondG (S (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSG_RE

theorem fail_DSSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S (D t)))) := by
  intro h
  have stop : ¬ G (S (S (S (D (⟨3, by decide⟩ : B))))) (S (S (D (⟨3, by decide⟩ : B)))) := beyondG (S (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSSG_RO

theorem fail_DSSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (S (D t)))) := by
  intro h
  have stop : ¬ G (S (S (S (D (⟨4, by decide⟩ : B))))) (S (S (D (⟨4, by decide⟩ : B)))) := beyondG (S (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSSG_EWC

theorem fail_DSSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (S (D t)))) := by
  intro h
  have stop : ¬ G (S (S (S (D (⟨9, by decide⟩ : B))))) (S (S (D (⟨9, by decide⟩ : B)))) := beyondG (S (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSSG_OWC

theorem fail_DSSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S (D t)))) := by
  intro h
  have stop : ¬ H (S (S (S (D (⟨2, by decide⟩ : B))))) (S (S (D (⟨2, by decide⟩ : B)))) := beyondH (S (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSH_RE

theorem fail_DSSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S (D t)))) := by
  intro h
  have stop : ¬ H (S (S (S (D (⟨3, by decide⟩ : B))))) (S (S (D (⟨3, by decide⟩ : B)))) := beyondH (S (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSSH_RO

theorem fail_DSSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (S (D t)))) := by
  intro h
  have stop : ¬ H (S (S (S (D (⟨4, by decide⟩ : B))))) (S (S (D (⟨4, by decide⟩ : B)))) := beyondH (S (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSSH_EWC

theorem fail_DSSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (S (D t)))) := by
  intro h
  have stop : ¬ H (S (S (S (D (⟨9, by decide⟩ : B))))) (S (S (D (⟨9, by decide⟩ : B)))) := beyondH (S (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSSH_OWC

theorem fail_DSSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (S (D t)))) := by
  intro h
  have stop : ¬ M (S (S (S (D (⟨2, by decide⟩ : B))))) (S (S (D (⟨2, by decide⟩ : B)))) := beyondM (S (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSM_RE

theorem fail_DSSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DSS_7]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 16) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_3_7 srcD_H_3_7 srcD_X_3_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DSSM_GHXRO

theorem fail_DSSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DSS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 52) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DSSM_GHXOWC

theorem fail_DSSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DSS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 74) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DSSM_GHMEWC

theorem fail_DSSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSX_GMRE

theorem fail_DSSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSSX_GHXRO

theorem fail_DSSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSSX_GHMEWC

theorem fail_DSSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSSX_GHXOWC

theorem fail_DSSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (S (D t)))) := by
  intro h
  have stop : ¬ R (S (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSR_GMRE

theorem fail_DSSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S (D t)))) := by
  intro h
  have stop : ¬ R (S (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSSR_GHXRO

theorem fail_DSSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S (D t)))) := by
  intro h
  have stop : ¬ R (S (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSSR_GHMEWC

theorem fail_DSSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S (D t)))) := by
  intro h
  have stop : ¬ R (S (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSSR_GHXOWC

theorem fail_DSSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (S (D t)))) := by
  intro h
  have stop : ¬ O (S (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSO_GMRE

theorem fail_DSSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (S (D t)))) := by
  intro h
  have stop : ¬ O (S (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSSO_GHXRO

theorem fail_DSSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (S (D t)))) := by
  intro h
  have stop : ¬ O (S (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSSO_GHMEWC

theorem fail_DSSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (S (D t)))) := by
  intro h
  have stop : ¬ O (S (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSSO_GHXOWC

theorem fail_DSSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (S (D t)))) := by
  intro h
  have stop : ¬ W (S (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSS_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSSW_GMRE

theorem fail_DSSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S (D t)))) := by
  intro h
  have stop : ¬ W (S (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSS_3]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSSW_GHXRO

theorem fail_DSSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (S (D t)))) := by
  intro h
  have stop : ¬ W (S (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSS_4]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSSW_GHMEWC

theorem fail_DSSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S (D t)))) := by
  intro h
  have stop : ¬ W (S (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSS_9]
    exact nonsquare (⟨20, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSSW_GHXOWC

theorem fail_DSDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S (D t)))) := by
  intro h
  have stop : ¬ G (S (D (S (D (⟨2, by decide⟩ : B))))) (D (S (D (⟨2, by decide⟩ : B)))) := beyondG (D (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDG_RE

theorem fail_DSDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S (D t)))) := by
  intro h
  have stop : ¬ G (S (D (S (D (⟨3, by decide⟩ : B))))) (D (S (D (⟨3, by decide⟩ : B)))) := beyondG (D (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSDG_RO

theorem fail_DSDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (S (D t)))) := by
  intro h
  have stop : ¬ G (S (D (S (D (⟨4, by decide⟩ : B))))) (D (S (D (⟨4, by decide⟩ : B)))) := beyondG (D (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSDG_EWC

theorem fail_DSDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (S (D t)))) := by
  intro h
  have stop : ¬ G (S (D (S (D (⟨9, by decide⟩ : B))))) (D (S (D (⟨9, by decide⟩ : B)))) := beyondG (D (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSDG_OWC

theorem fail_DSDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S (D t)))) := by
  intro h
  have stop : ¬ H (S (D (S (D (⟨2, by decide⟩ : B))))) (D (S (D (⟨2, by decide⟩ : B)))) := beyondH (D (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDH_RE

theorem fail_DSDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S (D t)))) := by
  intro h
  have stop : ¬ H (S (D (S (D (⟨3, by decide⟩ : B))))) (D (S (D (⟨3, by decide⟩ : B)))) := beyondH (D (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSDH_RO

theorem fail_DSDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (S (D t)))) := by
  intro h
  have stop : ¬ H (S (D (S (D (⟨4, by decide⟩ : B))))) (D (S (D (⟨4, by decide⟩ : B)))) := beyondH (D (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSDH_EWC

theorem fail_DSDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (S (D t)))) := by
  intro h
  have stop : ¬ H (S (D (S (D (⟨9, by decide⟩ : B))))) (D (S (D (⟨9, by decide⟩ : B)))) := beyondH (D (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSDH_OWC

theorem fail_DSDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S (D t)))) := by
  intro h
  have stop : ¬ M (S (D (S (D (⟨2, by decide⟩ : B))))) (D (S (D (⟨2, by decide⟩ : B)))) := beyondM (D (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDM_RE

theorem fail_DSDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DSD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 22) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DSDM_GHXRO

theorem fail_DSDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (D (S (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DSD_25]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 102) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_4_25 srcD_H_4_25 srcD_X_4_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DSDM_GHXOWC

theorem fail_DSDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DSD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 146) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DSDM_GHMEWC

theorem fail_DSDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDX_GMRE

theorem fail_DSDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSDX_GHXRO

theorem fail_DSDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSDX_GHMEWC

theorem fail_DSDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSDX_GHXOWC

theorem fail_DSDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S (D t)))) := by
  intro h
  have stop : ¬ R (D (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDR_GMRE

theorem fail_DSDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S (D t)))) := by
  intro h
  have stop : ¬ R (D (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSDR_GHXRO

theorem fail_DSDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S (D t)))) := by
  intro h
  have stop : ¬ R (D (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSDR_GHMEWC

theorem fail_DSDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S (D t)))) := by
  intro h
  have stop : ¬ R (D (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSDR_GHXOWC

theorem fail_DSDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S (D t)))) := by
  intro h
  have stop : ¬ O (D (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDO_GMRE

theorem fail_DSDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S (D t)))) := by
  intro h
  have stop : ¬ O (D (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSDO_GHXRO

theorem fail_DSDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S (D t)))) := by
  intro h
  have stop : ¬ O (D (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSDO_GHMEWC

theorem fail_DSDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S (D t)))) := by
  intro h
  have stop : ¬ O (D (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSDO_GHXOWC

theorem fail_DSDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S (D t)))) := by
  intro h
  have stop : ¬ W (D (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSD_2]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSDW_GMRE

theorem fail_DSDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S (D t)))) := by
  intro h
  have stop : ¬ W (D (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSD_3]
    exact nonsquare (⟨14, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSDW_GHXRO

theorem fail_DSDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S (D t)))) := by
  intro h
  have stop : ¬ W (D (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSD_4]
    exact nonsquare (⟨18, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSDW_GHMEWC

theorem fail_DSDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S (D t)))) := by
  intro h
  have stop : ¬ W (D (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSD_9]
    exact nonsquare (⟨38, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSDW_GHXOWC

theorem fail_DSQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (D (⟨2, by decide⟩ : B))))) (Q (S (D (⟨2, by decide⟩ : B)))) := beyondG (Q (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSQG_RE

theorem fail_DSQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (D (⟨3, by decide⟩ : B))))) (Q (S (D (⟨3, by decide⟩ : B)))) := beyondG (Q (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSQG_RO

theorem fail_DSQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (S (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (D (⟨4, by decide⟩ : B))))) (Q (S (D (⟨4, by decide⟩ : B)))) := beyondG (Q (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSQG_EWC

theorem fail_DSQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (D (⟨9, by decide⟩ : B))))) (Q (S (D (⟨9, by decide⟩ : B)))) := beyondG (Q (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSQG_OWC

theorem fail_DSQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (D (⟨2, by decide⟩ : B))))) (Q (S (D (⟨2, by decide⟩ : B)))) := beyondH (Q (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSQH_RE

theorem fail_DSQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (D (⟨3, by decide⟩ : B))))) (Q (S (D (⟨3, by decide⟩ : B)))) := beyondH (Q (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSQH_RO

theorem fail_DSQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (S (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (D (⟨4, by decide⟩ : B))))) (Q (S (D (⟨4, by decide⟩ : B)))) := beyondH (Q (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSQH_EWC

theorem fail_DSQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (D (⟨9, by decide⟩ : B))))) (Q (S (D (⟨9, by decide⟩ : B)))) := beyondH (Q (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSQH_OWC

theorem fail_DSQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSQM_GMRE

theorem fail_DSQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 49) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSQM_GHXRO

theorem fail_DSQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 81) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSQM_GHMEWC

theorem fail_DSQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 361) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSQM_GHXOWC

theorem fail_DSQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (S (D t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (D (⟨2, by decide⟩ : B))))) (Q (S (D (⟨2, by decide⟩ : B)))) := beyondX (Q (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSQX_RE

theorem fail_DSQX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (Q (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSQ_4]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSQX_GHEWC

theorem fail_DSQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (S (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DSQ_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_3_7 srcD_H_3_7 srcD_X_3_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DSQX_GHXRO

theorem fail_DSQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (S (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DSQ_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DSQX_GHXOWC

theorem fail_DSQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S (D t)))) := by
  intro h
  have stop : ¬ R (Q (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSQ_2]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSQR_GMRE

theorem fail_DSQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S (D t)))) := by
  intro h
  have stop : ¬ R (Q (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSQ_3]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSQR_GHXRO

theorem fail_DSQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S (D t)))) := by
  intro h
  have stop : ¬ R (Q (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSQ_4]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSQR_GHMEWC

theorem fail_DSQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S (D t)))) := by
  intro h
  have stop : ¬ R (Q (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSQ_9]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSQR_GHXOWC

theorem fail_DSQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (S (D t)))) := by
  intro h
  have stop : ¬ E (Q (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSQE_GMRE

theorem fail_DSQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (S (D t)))) := by
  intro h
  have stop : ¬ E (Q (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSQE_GHXRO

theorem fail_DSQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (S (D t)))) := by
  intro h
  have stop : ¬ E (Q (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSQE_GHMEWC

theorem fail_DSQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (S (D t)))) := by
  intro h
  have stop : ¬ E (Q (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSQE_GHXOWC

theorem fail_DSFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S (D t)))) := by
  intro h
  have stop : ¬ G (S (F (S (D (⟨2, by decide⟩ : B))))) (F (S (D (⟨2, by decide⟩ : B)))) := beyondG (F (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFG_RE

theorem fail_DSFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S (D t)))) := by
  intro h
  have stop : ¬ G (S (F (S (D (⟨3, by decide⟩ : B))))) (F (S (D (⟨3, by decide⟩ : B)))) := beyondG (F (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFG_RO

theorem fail_DSFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (S (D t)))) := by
  intro h
  have stop : ¬ G (S (F (S (D (⟨4, by decide⟩ : B))))) (F (S (D (⟨4, by decide⟩ : B)))) := beyondG (F (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFG_EWC

theorem fail_DSFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S (D t)))) := by
  intro h
  have stop : ¬ G (S (F (S (D (⟨9, by decide⟩ : B))))) (F (S (D (⟨9, by decide⟩ : B)))) := beyondG (F (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFG_OWC

theorem fail_DSFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S (D t)))) := by
  intro h
  have stop : ¬ H (S (F (S (D (⟨2, by decide⟩ : B))))) (F (S (D (⟨2, by decide⟩ : B)))) := beyondH (F (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFH_RE

theorem fail_DSFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S (D t)))) := by
  intro h
  have stop : ¬ H (S (F (S (D (⟨3, by decide⟩ : B))))) (F (S (D (⟨3, by decide⟩ : B)))) := beyondH (F (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFH_RO

theorem fail_DSFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (S (D t)))) := by
  intro h
  have stop : ¬ H (S (F (S (D (⟨4, by decide⟩ : B))))) (F (S (D (⟨4, by decide⟩ : B)))) := beyondH (F (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFH_EWC

theorem fail_DSFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S (D t)))) := by
  intro h
  have stop : ¬ H (S (F (S (D (⟨9, by decide⟩ : B))))) (F (S (D (⟨9, by decide⟩ : B)))) := beyondH (F (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFH_OWC

theorem fail_DSFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S (D t)))) := by
  intro h
  have stop : ¬ M (S (F (S (D (⟨2, by decide⟩ : B))))) (F (S (D (⟨2, by decide⟩ : B)))) := beyondM (F (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFM_RE

theorem fail_DSFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S (D t)))) := by
  intro h
  have stop : ¬ M (S (F (S (D (⟨3, by decide⟩ : B))))) (F (S (D (⟨3, by decide⟩ : B)))) := beyondM (F (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFM_RO

theorem fail_DSFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (S (D t)))) := by
  intro h
  have stop : ¬ M (S (F (S (D (⟨4, by decide⟩ : B))))) (F (S (D (⟨4, by decide⟩ : B)))) := beyondM (F (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFM_EWC

theorem fail_DSFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (S (D t)))) := by
  intro h
  have stop : ¬ M (S (F (S (D (⟨9, by decide⟩ : B))))) (F (S (D (⟨9, by decide⟩ : B)))) := beyondM (F (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFM_OWC

theorem fail_DSFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFX_GMRE

theorem fail_DSFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFX_GHXRO

theorem fail_DSFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFX_GHMEWC

theorem fail_DSFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFX_GHXOWC

theorem fail_DSFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S (D t)))) := by
  intro h
  have stop : ¬ R (F (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFR_GMRE

theorem fail_DSFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S (D t)))) := by
  intro h
  have stop : ¬ R (F (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFR_GHXRO

theorem fail_DSFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S (D t)))) := by
  intro h
  have stop : ¬ R (F (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFR_GHMEWC

theorem fail_DSFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S (D t)))) := by
  intro h
  have stop : ¬ R (F (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFR_GHXOWC

theorem fail_DSFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S (D t)))) := by
  intro h
  have stop : ¬ O (F (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFO_GMRE

theorem fail_DSFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S (D t)))) := by
  intro h
  have stop : ¬ O (F (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFO_GHXRO

theorem fail_DSFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S (D t)))) := by
  intro h
  have stop : ¬ O (F (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFO_GHMEWC

theorem fail_DSFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S (D t)))) := by
  intro h
  have stop : ¬ O (F (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFO_GHXOWC

theorem fail_DSFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S (D t)))) := by
  intro h
  have stop : ¬ W (F (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSF_2]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSFW_GMRE

theorem fail_DSFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S (D t)))) := by
  intro h
  have stop : ¬ W (F (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSF_3]
    exact nonsquare (⟨5040, by decide⟩ : B) 70 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSFW_GHXRO

theorem fail_DSFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S (D t)))) := by
  intro h
  have stop : ¬ W (F (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSF_4]
    exact nonsquare (⟨362880, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSFW_GHMEWC

theorem fail_DSFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S (D t)))) := by
  intro h
  have stop : ¬ W (F (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSF_9]
    exact nonsquare (⟨121645100408832000, by decide⟩ : B) 348776576 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSFW_GHXOWC

theorem fail_DSLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S (D t)))) := by
  intro h
  have stop : ¬ G (S (L (S (D (⟨2, by decide⟩ : B))))) (L (S (D (⟨2, by decide⟩ : B)))) := beyondG (L (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLG_RE

theorem fail_DSLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S (D t)))) := by
  intro h
  have stop : ¬ G (S (L (S (D (⟨3, by decide⟩ : B))))) (L (S (D (⟨3, by decide⟩ : B)))) := beyondG (L (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLG_RO

theorem fail_DSLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (S (D t)))) := by
  intro h
  have stop : ¬ G (S (L (S (D (⟨4, by decide⟩ : B))))) (L (S (D (⟨4, by decide⟩ : B)))) := beyondG (L (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLG_EWC

theorem fail_DSLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S (D t)))) := by
  intro h
  have stop : ¬ G (S (L (S (D (⟨9, by decide⟩ : B))))) (L (S (D (⟨9, by decide⟩ : B)))) := beyondG (L (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLG_OWC

theorem fail_DSLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S (D t)))) := by
  intro h
  have stop : ¬ H (S (L (S (D (⟨2, by decide⟩ : B))))) (L (S (D (⟨2, by decide⟩ : B)))) := beyondH (L (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLH_RE

theorem fail_DSLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S (D t)))) := by
  intro h
  have stop : ¬ H (S (L (S (D (⟨3, by decide⟩ : B))))) (L (S (D (⟨3, by decide⟩ : B)))) := beyondH (L (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLH_RO

theorem fail_DSLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (S (D t)))) := by
  intro h
  have stop : ¬ H (S (L (S (D (⟨4, by decide⟩ : B))))) (L (S (D (⟨4, by decide⟩ : B)))) := beyondH (L (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLH_EWC

theorem fail_DSLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S (D t)))) := by
  intro h
  have stop : ¬ H (S (L (S (D (⟨9, by decide⟩ : B))))) (L (S (D (⟨9, by decide⟩ : B)))) := beyondH (L (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLH_OWC

theorem fail_DSLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S (D t)))) := by
  intro h
  have stop : ¬ M (S (L (S (D (⟨2, by decide⟩ : B))))) (L (S (D (⟨2, by decide⟩ : B)))) := beyondM (L (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLM_RE

theorem fail_DSLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S (D t)))) := by
  intro h
  have stop : ¬ M (S (L (S (D (⟨3, by decide⟩ : B))))) (L (S (D (⟨3, by decide⟩ : B)))) := beyondM (L (S (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLM_RO

theorem fail_DSLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (S (D t)))) := by
  intro h
  have stop : ¬ M (S (L (S (D (⟨4, by decide⟩ : B))))) (L (S (D (⟨4, by decide⟩ : B)))) := beyondM (L (S (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLM_EWC

theorem fail_DSLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (S (D t)))) := by
  intro h
  have stop : ¬ M (S (L (S (D (⟨9, by decide⟩ : B))))) (L (S (D (⟨9, by decide⟩ : B)))) := beyondM (L (S (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLM_OWC

theorem fail_DSLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLX_GMRE

theorem fail_DSLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLX_GHXRO

theorem fail_DSLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLX_GHMEWC

theorem fail_DSLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLX_GHXOWC

theorem fail_DSLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S (D t)))) := by
  intro h
  have stop : ¬ R (L (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLR_GMRE

theorem fail_DSLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S (D t)))) := by
  intro h
  have stop : ¬ R (L (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLR_GHXRO

theorem fail_DSLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S (D t)))) := by
  intro h
  have stop : ¬ R (L (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLR_GHMEWC

theorem fail_DSLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S (D t)))) := by
  intro h
  have stop : ¬ R (L (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLR_GHXOWC

theorem fail_DSLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S (D t)))) := by
  intro h
  have stop : ¬ O (L (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLO_GMRE

theorem fail_DSLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S (D t)))) := by
  intro h
  have stop : ¬ O (L (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLO_GHXRO

theorem fail_DSLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S (D t)))) := by
  intro h
  have stop : ¬ O (L (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLO_GHMEWC

theorem fail_DSLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S (D t)))) := by
  intro h
  have stop : ¬ O (L (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLO_GHXOWC

theorem fail_DSLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S (D t)))) := by
  intro h
  have stop : ¬ W (L (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSL_2]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSLW_GMRE

theorem fail_DSLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S (D t)))) := by
  intro h
  have stop : ¬ W (L (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSL_3]
    exact nonsquare (⟨420, by decide⟩ : B) 20 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSLW_GHXRO

theorem fail_DSLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S (D t)))) := by
  intro h
  have stop : ¬ W (L (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSL_4]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSLW_GHMEWC

theorem fail_DSLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S (D t)))) := by
  intro h
  have stop : ¬ W (L (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSL_9]
    exact nonsquare (⟨232792560, by decide⟩ : B) 15257 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSLW_GHXOWC

theorem fail_DSPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S (D t)))) := by
  intro h
  have stop : ¬ G (S (P (S (D (⟨2, by decide⟩ : B))))) (P (S (D (⟨2, by decide⟩ : B)))) := beyondG (P (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPG_RE

theorem fail_DSPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (S (D t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (S (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DSP_7]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_4_7 srcD_H_4_7 srcD_X_4_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DSPG_GHXRO

theorem fail_DSPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (S (D t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (S (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DSP_16]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_4_16 srcD_H_4_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DSPG_GHEWC

theorem fail_DSPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (S (D t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (S (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DSP_25]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_4_25 srcD_H_4_25 srcD_X_4_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DSPG_GHXOWC

theorem fail_DSPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (S (D t)))) := by
  intro h
  have stop : ¬ H (S (P (S (D (⟨2, by decide⟩ : B))))) (P (S (D (⟨2, by decide⟩ : B)))) := beyondH (P (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPH_RE

theorem fail_DSPH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (P (S (D t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSP_4]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSPH_GHEWC

theorem fail_DSPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (S (D t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (S (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DSP_7]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_3_7 srcD_H_3_7 srcD_X_3_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DSPH_GHXRO

theorem fail_DSPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (S (D t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (S (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DSP_25]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DSPH_GHXOWC

theorem fail_DSPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPM_GMRE

theorem fail_DSPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSPM_GHXRO

theorem fail_DSPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSPM_GHMEWC

theorem fail_DSPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 19) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSPM_GHXOWC

theorem fail_DSPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (S (D t)))) := by
  intro h
  have stop : ¬ X (S (P (S (D (⟨2, by decide⟩ : B))))) (P (S (D (⟨2, by decide⟩ : B)))) := beyondX (P (S (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPX_RE

theorem fail_DSPX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (P (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSP_4]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSPX_GHEWC

theorem fail_DSPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (S (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DSP_7]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_3_7 srcD_H_3_7 srcD_X_3_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DSPX_GHXRO

theorem fail_DSPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (S (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (S (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DSP_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DSPX_GHXOWC

theorem fail_DSPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (S (D t)))) := by
  intro h
  have stop : ¬ E (P (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPE_GMRE

theorem fail_DSPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (S (D t)))) := by
  intro h
  have stop : ¬ E (P (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSPE_GHXRO

theorem fail_DSPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (S (D t)))) := by
  intro h
  have stop : ¬ E (P (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSPE_GHMEWC

theorem fail_DSPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (S (D t)))) := by
  intro h
  have stop : ¬ E (P (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSPE_GHXOWC

theorem fail_DSPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S (D t)))) := by
  intro h
  have stop : ¬ W (P (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSP_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPW_GMRE

theorem fail_DSPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S (D t)))) := by
  intro h
  have stop : ¬ W (P (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSP_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSPW_GHXRO

theorem fail_DSPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S (D t)))) := by
  intro h
  have stop : ¬ W (P (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSP_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSPW_GHMEWC

theorem fail_DSPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S (D t)))) := by
  intro h
  have stop : ¬ W (P (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSP_9]
    exact nonsquare (⟨19, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSPW_GHXOWC

theorem fail_DSPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S (D t)))) := by
  intro h
  have stop : ¬ C (P (S (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DSP_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DSPC_GMRE

theorem fail_DSPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S (D t)))) := by
  intro h
  have stop : ¬ C (P (S (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DSP_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DSPC_GHXRO

theorem fail_DSPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S (D t)))) := by
  intro h
  have stop : ¬ C (P (S (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DSP_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DSPC_GHMEWC

theorem fail_DSPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S (D t)))) := by
  intro h
  have stop : ¬ C (P (S (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DSP_9]
    exact fun h => incompatible (show R (⟨19, by decide⟩ : B) from primeCert 19 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DSPC_GHXOWC

theorem fail_DDSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D (D t)))) := by
  intro h
  have stop : ¬ G (S (S (D (D (⟨2, by decide⟩ : B))))) (S (D (D (⟨2, by decide⟩ : B)))) := beyondG (S (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDSG_RE

theorem fail_DDSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D (D t)))) := by
  intro h
  have stop : ¬ G (S (S (D (D (⟨3, by decide⟩ : B))))) (S (D (D (⟨3, by decide⟩ : B)))) := beyondG (S (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDSG_RO

theorem fail_DDSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (D (D t)))) := by
  intro h
  have stop : ¬ G (S (S (D (D (⟨4, by decide⟩ : B))))) (S (D (D (⟨4, by decide⟩ : B)))) := beyondG (S (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDSG_EWC

theorem fail_DDSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (D (D t)))) := by
  intro h
  have stop : ¬ G (S (S (D (D (⟨9, by decide⟩ : B))))) (S (D (D (⟨9, by decide⟩ : B)))) := beyondG (S (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDSG_OWC

theorem fail_DDSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D (D t)))) := by
  intro h
  have stop : ¬ H (S (S (D (D (⟨2, by decide⟩ : B))))) (S (D (D (⟨2, by decide⟩ : B)))) := beyondH (S (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDSH_RE

theorem fail_DDSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D (D t)))) := by
  intro h
  have stop : ¬ H (S (S (D (D (⟨3, by decide⟩ : B))))) (S (D (D (⟨3, by decide⟩ : B)))) := beyondH (S (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDSH_RO

theorem fail_DDSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (D (D t)))) := by
  intro h
  have stop : ¬ H (S (S (D (D (⟨4, by decide⟩ : B))))) (S (D (D (⟨4, by decide⟩ : B)))) := beyondH (S (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDSH_EWC

theorem fail_DDSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (D (D t)))) := by
  intro h
  have stop : ¬ H (S (S (D (D (⟨9, by decide⟩ : B))))) (S (D (D (⟨9, by decide⟩ : B)))) := beyondH (S (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDSH_OWC

theorem fail_DDSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDSM_GMRE

theorem fail_DDSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDSM_GHXRO

theorem fail_DDSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 17) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDSM_GHMEWC

theorem fail_DDSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 37) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDSM_GHXOWC

theorem fail_DDSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D (D t)))) := by
  intro h
  have stop : ¬ X (S (S (D (D (⟨2, by decide⟩ : B))))) (S (D (D (⟨2, by decide⟩ : B)))) := beyondX (S (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDSX_RE

theorem fail_DDSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DDS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DDSX_GHXRO

theorem fail_DDSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (D (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DDS_16]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_5_16 srcD_H_5_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DDSX_GHEWC

theorem fail_DDSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (D (D (⟨121, by decide⟩ : B)))) := by
    rw [value_DDS_121]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨121, by decide⟩ : B) srcD_G_5_121 srcD_H_5_121 srcD_X_5_121 srcD_O_0_121 srcD_W_0_121 srcD_C_0_121)
#print axioms fail_DDSX_GHXOWC

theorem fail_DDSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (D (D t)))) := by
  intro h
  have stop : ¬ R (S (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDS_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDSR_GMRE

theorem fail_DDSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D (D t)))) := by
  intro h
  have stop : ¬ R (S (D (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DDS_5]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_2_5 srcD_H_2_5 srcD_X_2_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DDSR_GHXRO

theorem fail_DDSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (D (D t)))) := by
  intro h
  have stop : ¬ R (S (D (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DDS_16]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_2_16 srcD_H_2_16 srcD_M_2_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DDSR_GHMEWC

theorem fail_DDSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D (D t)))) := by
  intro h
  have stop : ¬ R (S (D (D (⟨81, by decide⟩ : B)))) := by
    rw [value_DDS_81]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨81, by decide⟩ : B) srcD_G_2_81 srcD_H_2_81 srcD_X_2_81 srcD_O_0_81 srcD_W_0_81 srcD_C_0_81)
#print axioms fail_DDSR_GHXOWC

theorem fail_DDSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D (D t)))) := by
  intro h
  have stop : ¬ E (S (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDSE_GMRE

theorem fail_DDSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D (D t)))) := by
  intro h
  have stop : ¬ E (S (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDSE_GHXRO

theorem fail_DDSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D (D t)))) := by
  intro h
  have stop : ¬ E (S (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDSE_GHMEWC

theorem fail_DDSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D (D t)))) := by
  intro h
  have stop : ¬ E (S (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDSE_GHXOWC

theorem fail_DDSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D (D t)))) := by
  intro h
  have stop : ¬ W (S (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDS_3]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDSW_GHXRO

theorem fail_DDSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D (D t)))) := by
  intro h
  have stop : ¬ W (S (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDS_4]
    exact nonsquare (⟨17, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDSW_GHMEWC

theorem fail_DDSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D (D t)))) := by
  intro h
  have stop : ¬ W (S (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDS_9]
    exact nonsquare (⟨37, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDSW_GHXOWC

theorem fail_DDSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D (D t)))) := by
  intro h
  have stop : ¬ C (S (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDS_3]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDSC_GHXRO

theorem fail_DDSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (D (D t)))) := by
  intro h
  have stop : ¬ C (S (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDS_4]
    exact fun h => incompatible (show R (⟨17, by decide⟩ : B) from primeCert 17 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDSC_GHMEWC

theorem fail_DDSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (D (D t)))) := by
  intro h
  have stop : ¬ C (S (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDS_9]
    exact fun h => incompatible (show R (⟨37, by decide⟩ : B) from primeCert 37 5 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDSC_GHXOWC

theorem fail_DDDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D (D t)))) := by
  intro h
  have stop : ¬ G (S (D (D (D (⟨2, by decide⟩ : B))))) (D (D (D (⟨2, by decide⟩ : B)))) := beyondG (D (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDDG_RE

theorem fail_DDDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D (D t)))) := by
  intro h
  have stop : ¬ G (S (D (D (D (⟨3, by decide⟩ : B))))) (D (D (D (⟨3, by decide⟩ : B)))) := beyondG (D (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDDG_RO

theorem fail_DDDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (D (D t)))) := by
  intro h
  have stop : ¬ G (S (D (D (D (⟨4, by decide⟩ : B))))) (D (D (D (⟨4, by decide⟩ : B)))) := beyondG (D (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDG_EWC

theorem fail_DDDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D (D t)))) := by
  intro h
  have stop : ¬ G (S (D (D (D (⟨9, by decide⟩ : B))))) (D (D (D (⟨9, by decide⟩ : B)))) := beyondG (D (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDDG_OWC

theorem fail_DDDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D (D t)))) := by
  intro h
  have stop : ¬ H (S (D (D (D (⟨2, by decide⟩ : B))))) (D (D (D (⟨2, by decide⟩ : B)))) := beyondH (D (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDDH_RE

theorem fail_DDDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D (D t)))) := by
  intro h
  have stop : ¬ H (S (D (D (D (⟨3, by decide⟩ : B))))) (D (D (D (⟨3, by decide⟩ : B)))) := beyondH (D (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDDH_RO

theorem fail_DDDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (D (D t)))) := by
  intro h
  have stop : ¬ H (S (D (D (D (⟨4, by decide⟩ : B))))) (D (D (D (⟨4, by decide⟩ : B)))) := beyondH (D (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDH_EWC

theorem fail_DDDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D (D t)))) := by
  intro h
  have stop : ¬ H (S (D (D (D (⟨9, by decide⟩ : B))))) (D (D (D (⟨9, by decide⟩ : B)))) := beyondH (D (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDDH_OWC

theorem fail_DDDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D (D t)))) := by
  intro h
  have stop : ¬ M (S (D (D (D (⟨2, by decide⟩ : B))))) (D (D (D (⟨2, by decide⟩ : B)))) := beyondM (D (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDDM_RE

theorem fail_DDDM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDD_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 32) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDM_GHEWC

theorem fail_DDDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DDD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 40) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DDDM_GHXRO

theorem fail_DDDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DDD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 200) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DDDM_GHXOWC

theorem fail_DDDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDDX_GMRE

theorem fail_DDDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDDX_GHXRO

theorem fail_DDDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDX_GHMEWC

theorem fail_DDDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDDX_GHXOWC

theorem fail_DDDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D (D t)))) := by
  intro h
  have stop : ¬ R (D (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDDR_GMRE

theorem fail_DDDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D (D t)))) := by
  intro h
  have stop : ¬ R (D (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDDR_GHXRO

theorem fail_DDDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D (D t)))) := by
  intro h
  have stop : ¬ R (D (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDR_GHMEWC

theorem fail_DDDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D (D t)))) := by
  intro h
  have stop : ¬ R (D (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDDR_GHXOWC

theorem fail_DDDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D (D t)))) := by
  intro h
  have stop : ¬ O (D (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDDO_GMRE

theorem fail_DDDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D (D t)))) := by
  intro h
  have stop : ¬ O (D (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDDO_GHXRO

theorem fail_DDDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D (D t)))) := by
  intro h
  have stop : ¬ O (D (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDO_GHMEWC

theorem fail_DDDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D (D t)))) := by
  intro h
  have stop : ¬ O (D (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDDO_GHXOWC

theorem fail_DDDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (D (D t)))) := by
  intro h
  have stop : ¬ W (D (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDD_3]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDDW_GHXRO

theorem fail_DDDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (D (D t)))) := by
  intro h
  have stop : ¬ W (D (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDD_4]
    exact nonsquare (⟨32, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDDW_GHMEWC

theorem fail_DDDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (D (D t)))) := by
  intro h
  have stop : ¬ W (D (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDD_9]
    exact nonsquare (⟨72, by decide⟩ : B) 8 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDDW_GHXOWC

theorem fail_DDQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (D (⟨2, by decide⟩ : B))))) (Q (D (D (⟨2, by decide⟩ : B)))) := beyondG (Q (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDQG_RE

theorem fail_DDQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (D (⟨3, by decide⟩ : B))))) (Q (D (D (⟨3, by decide⟩ : B)))) := beyondG (Q (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDQG_RO

theorem fail_DDQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (D (⟨4, by decide⟩ : B))))) (Q (D (D (⟨4, by decide⟩ : B)))) := beyondG (Q (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDQG_EWC

theorem fail_DDQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (D (⟨9, by decide⟩ : B))))) (Q (D (D (⟨9, by decide⟩ : B)))) := beyondG (Q (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDQG_OWC

theorem fail_DDQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (D (⟨2, by decide⟩ : B))))) (Q (D (D (⟨2, by decide⟩ : B)))) := beyondH (Q (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDQH_RE

theorem fail_DDQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (D (⟨3, by decide⟩ : B))))) (Q (D (D (⟨3, by decide⟩ : B)))) := beyondH (Q (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDQH_RO

theorem fail_DDQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (D (⟨4, by decide⟩ : B))))) (Q (D (D (⟨4, by decide⟩ : B)))) := beyondH (Q (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDQH_EWC

theorem fail_DDQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (D (⟨9, by decide⟩ : B))))) (Q (D (D (⟨9, by decide⟩ : B)))) := beyondH (Q (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDQH_OWC

theorem fail_DDQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (D (⟨2, by decide⟩ : B))))) (Q (D (D (⟨2, by decide⟩ : B)))) := beyondM (Q (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDQM_RE

theorem fail_DDQM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDQ_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 256) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDQM_GHEWC

theorem fail_DDQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DDQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 400) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DDQM_GHXRO

theorem fail_DDQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DDQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10000) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DDQM_GHXOWC

theorem fail_DDQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDQX_GMRE

theorem fail_DDQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDQX_GHXRO

theorem fail_DDQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDQX_GHMEWC

theorem fail_DDQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDQX_GHXOWC

theorem fail_DDQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D (D t)))) := by
  intro h
  have stop : ¬ R (Q (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDQR_GMRE

theorem fail_DDQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D (D t)))) := by
  intro h
  have stop : ¬ R (Q (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDQR_GHXRO

theorem fail_DDQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D (D t)))) := by
  intro h
  have stop : ¬ R (Q (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDQR_GHMEWC

theorem fail_DDQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D (D t)))) := by
  intro h
  have stop : ¬ R (Q (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDQR_GHXOWC

theorem fail_DDQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D (D t)))) := by
  intro h
  have stop : ¬ O (Q (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDQO_GMRE

theorem fail_DDQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D (D t)))) := by
  intro h
  have stop : ¬ O (Q (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDQO_GHXRO

theorem fail_DDQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D (D t)))) := by
  intro h
  have stop : ¬ O (Q (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDQO_GHMEWC

theorem fail_DDQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D (D t)))) := by
  intro h
  have stop : ¬ O (Q (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDQO_GHXOWC

theorem fail_DDFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D (D t)))) := by
  intro h
  have stop : ¬ G (S (F (D (D (⟨2, by decide⟩ : B))))) (F (D (D (⟨2, by decide⟩ : B)))) := beyondG (F (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFG_RE

theorem fail_DDFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D (D t)))) := by
  intro h
  have stop : ¬ G (S (F (D (D (⟨3, by decide⟩ : B))))) (F (D (D (⟨3, by decide⟩ : B)))) := beyondG (F (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFG_RO

theorem fail_DDFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D (D t)))) := by
  intro h
  have stop : ¬ G (S (F (D (D (⟨4, by decide⟩ : B))))) (F (D (D (⟨4, by decide⟩ : B)))) := beyondG (F (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFG_EWC

theorem fail_DDFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D (D t)))) := by
  intro h
  have stop : ¬ G (S (F (D (D (⟨9, by decide⟩ : B))))) (F (D (D (⟨9, by decide⟩ : B)))) := beyondG (F (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFG_OWC

theorem fail_DDFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D (D t)))) := by
  intro h
  have stop : ¬ H (S (F (D (D (⟨2, by decide⟩ : B))))) (F (D (D (⟨2, by decide⟩ : B)))) := beyondH (F (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFH_RE

theorem fail_DDFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D (D t)))) := by
  intro h
  have stop : ¬ H (S (F (D (D (⟨3, by decide⟩ : B))))) (F (D (D (⟨3, by decide⟩ : B)))) := beyondH (F (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFH_RO

theorem fail_DDFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D (D t)))) := by
  intro h
  have stop : ¬ H (S (F (D (D (⟨4, by decide⟩ : B))))) (F (D (D (⟨4, by decide⟩ : B)))) := beyondH (F (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFH_EWC

theorem fail_DDFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D (D t)))) := by
  intro h
  have stop : ¬ H (S (F (D (D (⟨9, by decide⟩ : B))))) (F (D (D (⟨9, by decide⟩ : B)))) := beyondH (F (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFH_OWC

theorem fail_DDFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D (D t)))) := by
  intro h
  have stop : ¬ M (S (F (D (D (⟨2, by decide⟩ : B))))) (F (D (D (⟨2, by decide⟩ : B)))) := beyondM (F (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFM_RE

theorem fail_DDFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D (D t)))) := by
  intro h
  have stop : ¬ M (S (F (D (D (⟨3, by decide⟩ : B))))) (F (D (D (⟨3, by decide⟩ : B)))) := beyondM (F (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFM_RO

theorem fail_DDFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (D (D t)))) := by
  intro h
  have stop : ¬ M (S (F (D (D (⟨4, by decide⟩ : B))))) (F (D (D (⟨4, by decide⟩ : B)))) := beyondM (F (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFM_EWC

theorem fail_DDFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (D (D t)))) := by
  intro h
  have stop : ¬ M (S (F (D (D (⟨9, by decide⟩ : B))))) (F (D (D (⟨9, by decide⟩ : B)))) := beyondM (F (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFM_OWC

theorem fail_DDFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFX_GMRE

theorem fail_DDFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFX_GHXRO

theorem fail_DDFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFX_GHMEWC

theorem fail_DDFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFX_GHXOWC

theorem fail_DDFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D (D t)))) := by
  intro h
  have stop : ¬ R (F (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFR_GMRE

theorem fail_DDFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D (D t)))) := by
  intro h
  have stop : ¬ R (F (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFR_GHXRO

theorem fail_DDFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D (D t)))) := by
  intro h
  have stop : ¬ R (F (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFR_GHMEWC

theorem fail_DDFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D (D t)))) := by
  intro h
  have stop : ¬ R (F (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFR_GHXOWC

theorem fail_DDFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D (D t)))) := by
  intro h
  have stop : ¬ O (F (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFO_GMRE

theorem fail_DDFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D (D t)))) := by
  intro h
  have stop : ¬ O (F (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFO_GHXRO

theorem fail_DDFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D (D t)))) := by
  intro h
  have stop : ¬ O (F (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFO_GHMEWC

theorem fail_DDFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D (D t)))) := by
  intro h
  have stop : ¬ O (F (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFO_GHXOWC

theorem fail_DDFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D (D t)))) := by
  intro h
  have stop : ¬ W (F (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDF_2]
    exact nonsquare (⟨40320, by decide⟩ : B) 200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDFW_GMRE

theorem fail_DDFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D (D t)))) := by
  intro h
  have stop : ¬ W (F (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDF_3]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDFW_GHXRO

theorem fail_DDFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D (D t)))) := by
  intro h
  have stop : ¬ W (F (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDF_4]
    exact nonsquare (⟨20922789888000, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDFW_GHMEWC

theorem fail_DDFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (D (D t)))) := by
  intro h
  have stop : ¬ W (F (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDF_9]
    exact nonsquare (⟨371993326789901217467999448150835200000000, by decide⟩ : B) 609912556675054213027 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDFW_GHXOWC

theorem fail_DDLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D (D t)))) := by
  intro h
  have stop : ¬ G (S (L (D (D (⟨2, by decide⟩ : B))))) (L (D (D (⟨2, by decide⟩ : B)))) := beyondG (L (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLG_RE

theorem fail_DDLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D (D t)))) := by
  intro h
  have stop : ¬ G (S (L (D (D (⟨3, by decide⟩ : B))))) (L (D (D (⟨3, by decide⟩ : B)))) := beyondG (L (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLG_RO

theorem fail_DDLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D (D t)))) := by
  intro h
  have stop : ¬ G (S (L (D (D (⟨4, by decide⟩ : B))))) (L (D (D (⟨4, by decide⟩ : B)))) := beyondG (L (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLG_EWC

theorem fail_DDLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D (D t)))) := by
  intro h
  have stop : ¬ G (S (L (D (D (⟨9, by decide⟩ : B))))) (L (D (D (⟨9, by decide⟩ : B)))) := beyondG (L (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLG_OWC

theorem fail_DDLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D (D t)))) := by
  intro h
  have stop : ¬ H (S (L (D (D (⟨2, by decide⟩ : B))))) (L (D (D (⟨2, by decide⟩ : B)))) := beyondH (L (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLH_RE

theorem fail_DDLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D (D t)))) := by
  intro h
  have stop : ¬ H (S (L (D (D (⟨3, by decide⟩ : B))))) (L (D (D (⟨3, by decide⟩ : B)))) := beyondH (L (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLH_RO

theorem fail_DDLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D (D t)))) := by
  intro h
  have stop : ¬ H (S (L (D (D (⟨4, by decide⟩ : B))))) (L (D (D (⟨4, by decide⟩ : B)))) := beyondH (L (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLH_EWC

theorem fail_DDLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D (D t)))) := by
  intro h
  have stop : ¬ H (S (L (D (D (⟨9, by decide⟩ : B))))) (L (D (D (⟨9, by decide⟩ : B)))) := beyondH (L (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLH_OWC

theorem fail_DDLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D (D t)))) := by
  intro h
  have stop : ¬ M (S (L (D (D (⟨2, by decide⟩ : B))))) (L (D (D (⟨2, by decide⟩ : B)))) := beyondM (L (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLM_RE

theorem fail_DDLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D (D t)))) := by
  intro h
  have stop : ¬ M (S (L (D (D (⟨3, by decide⟩ : B))))) (L (D (D (⟨3, by decide⟩ : B)))) := beyondM (L (D (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLM_RO

theorem fail_DDLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (D (D t)))) := by
  intro h
  have stop : ¬ M (S (L (D (D (⟨4, by decide⟩ : B))))) (L (D (D (⟨4, by decide⟩ : B)))) := beyondM (L (D (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLM_EWC

theorem fail_DDLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (D (D t)))) := by
  intro h
  have stop : ¬ M (S (L (D (D (⟨9, by decide⟩ : B))))) (L (D (D (⟨9, by decide⟩ : B)))) := beyondM (L (D (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLM_OWC

theorem fail_DDLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLX_GMRE

theorem fail_DDLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLX_GHXRO

theorem fail_DDLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLX_GHMEWC

theorem fail_DDLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLX_GHXOWC

theorem fail_DDLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D (D t)))) := by
  intro h
  have stop : ¬ R (L (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLR_GMRE

theorem fail_DDLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D (D t)))) := by
  intro h
  have stop : ¬ R (L (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLR_GHXRO

theorem fail_DDLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D (D t)))) := by
  intro h
  have stop : ¬ R (L (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLR_GHMEWC

theorem fail_DDLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D (D t)))) := by
  intro h
  have stop : ¬ R (L (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLR_GHXOWC

theorem fail_DDLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D (D t)))) := by
  intro h
  have stop : ¬ O (L (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLO_GMRE

theorem fail_DDLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D (D t)))) := by
  intro h
  have stop : ¬ O (L (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLO_GHXRO

theorem fail_DDLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D (D t)))) := by
  intro h
  have stop : ¬ O (L (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLO_GHMEWC

theorem fail_DDLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D (D t)))) := by
  intro h
  have stop : ¬ O (L (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLO_GHXOWC

theorem fail_DDLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D (D t)))) := by
  intro h
  have stop : ¬ W (L (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDL_2]
    exact nonsquare (⟨840, by decide⟩ : B) 28 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDLW_GMRE

theorem fail_DDLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D (D t)))) := by
  intro h
  have stop : ¬ W (L (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDL_3]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDLW_GHXRO

theorem fail_DDLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D (D t)))) := by
  intro h
  have stop : ¬ W (L (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDL_4]
    exact nonsquare (⟨720720, by decide⟩ : B) 848 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDLW_GHMEWC

theorem fail_DDLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (D (D t)))) := by
  intro h
  have stop : ¬ W (L (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDL_9]
    exact nonsquare (⟨144403552893600, by decide⟩ : B) 12016802 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDLW_GHXOWC

theorem fail_DDPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D (D t)))) := by
  intro h
  have stop : ¬ G (S (P (D (D (⟨2, by decide⟩ : B))))) (P (D (D (⟨2, by decide⟩ : B)))) := beyondG (P (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPG_RE

theorem fail_DDPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DDP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DDPG_GHXRO

theorem fail_DDPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DDP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DDPG_GHXOWC

theorem fail_DDPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DDP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DDPG_GHMEWC

theorem fail_DDPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPH_GMRE

theorem fail_DDPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDPH_GHXRO

theorem fail_DDPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDPH_GHMEWC

theorem fail_DDPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDPH_GHXOWC

theorem fail_DDPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D (D t)))) := by
  intro h
  have stop : ¬ M (S (P (D (D (⟨2, by decide⟩ : B))))) (P (D (D (⟨2, by decide⟩ : B)))) := beyondM (P (D (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPM_RE

theorem fail_DDPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DDP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DDPM_GHXRO

theorem fail_DDPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DDP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DDPM_GHXOWC

theorem fail_DDPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DDP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DDPM_GHMEWC

theorem fail_DDPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPX_GMRE

theorem fail_DDPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDPX_GHXRO

theorem fail_DDPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDPX_GHMEWC

theorem fail_DDPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDPX_GHXOWC

theorem fail_DDPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D (D t)))) := by
  intro h
  have stop : ¬ O (P (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPO_GMRE

theorem fail_DDPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D (D t)))) := by
  intro h
  have stop : ¬ O (P (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDPO_GHXRO

theorem fail_DDPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D (D t)))) := by
  intro h
  have stop : ¬ O (P (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDPO_GHMEWC

theorem fail_DDPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D (D t)))) := by
  intro h
  have stop : ¬ O (P (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDPO_GHXOWC

theorem fail_DDPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D (D t)))) := by
  intro h
  have stop : ¬ W (P (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPW_GMRE

theorem fail_DDPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D (D t)))) := by
  intro h
  have stop : ¬ W (P (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDPW_GHXRO

theorem fail_DDPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D (D t)))) := by
  intro h
  have stop : ¬ W (P (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDPW_GHMEWC

theorem fail_DDPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D (D t)))) := by
  intro h
  have stop : ¬ W (P (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDPW_GHXOWC

theorem fail_DDPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D (D t)))) := by
  intro h
  have stop : ¬ C (P (D (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DDP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DDPC_GMRE

theorem fail_DDPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D (D t)))) := by
  intro h
  have stop : ¬ C (P (D (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DDP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DDPC_GHXRO

theorem fail_DDPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D (D t)))) := by
  intro h
  have stop : ¬ C (P (D (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DDP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DDPC_GHMEWC

theorem fail_DDPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D (D t)))) := by
  intro h
  have stop : ¬ C (P (D (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DDP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DDPC_GHXOWC

theorem fail_DQSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (D (⟨2, by decide⟩ : B))))) (S (Q (D (⟨2, by decide⟩ : B)))) := beyondG (S (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSG_RE

theorem fail_DQSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (D (⟨3, by decide⟩ : B))))) (S (Q (D (⟨3, by decide⟩ : B)))) := beyondG (S (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQSG_RO

theorem fail_DQSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (D (⟨4, by decide⟩ : B))))) (S (Q (D (⟨4, by decide⟩ : B)))) := beyondG (S (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQSG_EWC

theorem fail_DQSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (D (⟨9, by decide⟩ : B))))) (S (Q (D (⟨9, by decide⟩ : B)))) := beyondG (S (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQSG_OWC

theorem fail_DQSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (D (⟨2, by decide⟩ : B))))) (S (Q (D (⟨2, by decide⟩ : B)))) := beyondH (S (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSH_RE

theorem fail_DQSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (D (⟨3, by decide⟩ : B))))) (S (Q (D (⟨3, by decide⟩ : B)))) := beyondH (S (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQSH_RO

theorem fail_DQSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (D (⟨4, by decide⟩ : B))))) (S (Q (D (⟨4, by decide⟩ : B)))) := beyondH (S (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQSH_EWC

theorem fail_DQSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (D (⟨9, by decide⟩ : B))))) (S (Q (D (⟨9, by decide⟩ : B)))) := beyondH (S (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQSH_OWC

theorem fail_DQSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 17) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSM_GMRE

theorem fail_DQSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 37) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQSM_GHXRO

theorem fail_DQSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 65) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQSM_GHMEWC

theorem fail_DQSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 325) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQSM_GHXOWC

theorem fail_DQSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (Q (D t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (D (⟨2, by decide⟩ : B))))) (S (Q (D (⟨2, by decide⟩ : B)))) := beyondX (S (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSX_RE

theorem fail_DQSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (Q (D (⟨11, by decide⟩ : B)))) := by
    rw [value_DQS_11]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨11, by decide⟩ : B) srcD_G_5_11 srcD_H_5_11 srcD_X_5_11 srcD_R_0_11 srcD_O_0_11)
#print axioms fail_DQSX_GHXRO

theorem fail_DQSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (Q (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DQS_16]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_5_16 srcD_H_5_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DQSX_GHEWC

theorem fail_DQSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨5, by decide⟩ : B) (S (Q (D (⟨49, by decide⟩ : B)))) := by
    rw [value_DQS_49]
    exact fun h => h 5 (by decide) (by decide) (by decide)
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcD_G_5_49 srcD_H_5_49 srcD_X_5_49 srcD_O_0_49 srcD_W_0_49 srcD_C_0_49)
#print axioms fail_DQSX_GHXOWC

theorem fail_DQSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (Q (D t)))) := by
  intro h
  have stop : ¬ R (S (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQS_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQSR_GHMEWC

theorem fail_DQSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q (D t)))) := by
  intro h
  have stop : ¬ R (S (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQS_9]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQSR_GHXOWC

theorem fail_DQSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q (D t)))) := by
  intro h
  have stop : ¬ R (S (Q (D (⟨11, by decide⟩ : B)))) := by
    rw [value_DQS_11]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨11, by decide⟩ : B) srcD_G_2_11 srcD_H_2_11 srcD_X_2_11 srcD_R_0_11 srcD_O_0_11)
#print axioms fail_DQSR_GHXRO

theorem fail_DQSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (Q (D t)))) := by
  intro h
  have stop : ¬ E (S (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSE_GMRE

theorem fail_DQSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (Q (D t)))) := by
  intro h
  have stop : ¬ E (S (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQSE_GHXRO

theorem fail_DQSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (Q (D t)))) := by
  intro h
  have stop : ¬ E (S (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQSE_GHMEWC

theorem fail_DQSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (Q (D t)))) := by
  intro h
  have stop : ¬ E (S (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQSE_GHXOWC

theorem fail_DQSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q (D t)))) := by
  intro h
  have stop : ¬ W (S (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQS_2]
    exact nonsquare (⟨17, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSW_GMRE

theorem fail_DQSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q (D t)))) := by
  intro h
  have stop : ¬ W (S (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQS_3]
    exact nonsquare (⟨37, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQSW_GHXRO

theorem fail_DQSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q (D t)))) := by
  intro h
  have stop : ¬ W (S (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQS_4]
    exact nonsquare (⟨65, by decide⟩ : B) 8 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQSW_GHMEWC

theorem fail_DQSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q (D t)))) := by
  intro h
  have stop : ¬ W (S (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQS_9]
    exact nonsquare (⟨325, by decide⟩ : B) 18 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQSW_GHXOWC

theorem fail_DQSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (Q (D t)))) := by
  intro h
  have stop : ¬ C (S (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQS_2]
    exact fun h => incompatible (show R (⟨17, by decide⟩ : B) from primeCert 17 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQSC_GMRE

theorem fail_DQSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (Q (D t)))) := by
  intro h
  have stop : ¬ C (S (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQS_3]
    exact fun h => incompatible (show R (⟨37, by decide⟩ : B) from primeCert 37 5 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQSC_GHXRO

theorem fail_DQSC_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → C (S (Q (D t)))) := by
  intro h
  have stop : ¬ C (S (Q (D (⟨8, by decide⟩ : B)))) := by
    rw [value_DQS_8]
    exact fun h => incompatible (show R (⟨257, by decide⟩ : B) from primeCert 257 15 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨8, by decide⟩ : B) srcD_G_2_8 srcD_H_2_8 srcD_M_2_8 srcD_E_0_8 srcD_C_0_8)
#print axioms fail_DQSC_GHMEC

theorem fail_DQSC_GHXOC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → C t → C (S (Q (D t)))) := by
  intro h
  have stop : ¬ C (S (Q (D (⟨27, by decide⟩ : B)))) := by
    rw [value_DQS_27]
    exact fun h => incompatible (show R (⟨2917, by decide⟩ : B) from primeCert 2917 53 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨27, by decide⟩ : B) srcD_G_2_27 srcD_H_2_27 srcD_X_2_27 srcD_O_0_27 srcD_C_0_27)
#print axioms fail_DQSC_GHXOC

theorem fail_DQDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (D (⟨2, by decide⟩ : B))))) (D (Q (D (⟨2, by decide⟩ : B)))) := beyondG (D (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDG_RE

theorem fail_DQDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (D (⟨3, by decide⟩ : B))))) (D (Q (D (⟨3, by decide⟩ : B)))) := beyondG (D (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQDG_RO

theorem fail_DQDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (D (⟨4, by decide⟩ : B))))) (D (Q (D (⟨4, by decide⟩ : B)))) := beyondG (D (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDG_EWC

theorem fail_DQDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (D (⟨9, by decide⟩ : B))))) (D (Q (D (⟨9, by decide⟩ : B)))) := beyondG (D (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQDG_OWC

theorem fail_DQDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (D (⟨2, by decide⟩ : B))))) (D (Q (D (⟨2, by decide⟩ : B)))) := beyondH (D (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDH_RE

theorem fail_DQDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (D (⟨3, by decide⟩ : B))))) (D (Q (D (⟨3, by decide⟩ : B)))) := beyondH (D (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQDH_RO

theorem fail_DQDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (D (⟨4, by decide⟩ : B))))) (D (Q (D (⟨4, by decide⟩ : B)))) := beyondH (D (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDH_EWC

theorem fail_DQDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (D (⟨9, by decide⟩ : B))))) (D (Q (D (⟨9, by decide⟩ : B)))) := beyondH (D (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQDH_OWC

theorem fail_DQDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (D (⟨2, by decide⟩ : B))))) (D (Q (D (⟨2, by decide⟩ : B)))) := beyondM (D (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDM_RE

theorem fail_DQDM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQD_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 128) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDM_GHEWC

theorem fail_DQDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DQD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 200) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DQDM_GHXRO

theorem fail_DQDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DQD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 5000) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DQDM_GHXOWC

theorem fail_DQDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDX_GMRE

theorem fail_DQDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQDX_GHXRO

theorem fail_DQDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDX_GHMEWC

theorem fail_DQDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQDX_GHXOWC

theorem fail_DQDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q (D t)))) := by
  intro h
  have stop : ¬ R (D (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDR_GMRE

theorem fail_DQDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q (D t)))) := by
  intro h
  have stop : ¬ R (D (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQDR_GHXRO

theorem fail_DQDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q (D t)))) := by
  intro h
  have stop : ¬ R (D (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDR_GHMEWC

theorem fail_DQDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q (D t)))) := by
  intro h
  have stop : ¬ R (D (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQDR_GHXOWC

theorem fail_DQDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q (D t)))) := by
  intro h
  have stop : ¬ O (D (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDO_GMRE

theorem fail_DQDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q (D t)))) := by
  intro h
  have stop : ¬ O (D (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQDO_GHXRO

theorem fail_DQDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q (D t)))) := by
  intro h
  have stop : ¬ O (D (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDO_GHMEWC

theorem fail_DQDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q (D t)))) := by
  intro h
  have stop : ¬ O (D (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQDO_GHXOWC

theorem fail_DQDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q (D t)))) := by
  intro h
  have stop : ¬ W (D (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQD_2]
    exact nonsquare (⟨32, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQDW_GMRE

theorem fail_DQDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q (D t)))) := by
  intro h
  have stop : ¬ W (D (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQD_3]
    exact nonsquare (⟨72, by decide⟩ : B) 8 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQDW_GHXRO

theorem fail_DQDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q (D t)))) := by
  intro h
  have stop : ¬ W (D (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQD_4]
    exact nonsquare (⟨128, by decide⟩ : B) 11 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQDW_GHMEWC

theorem fail_DQDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q (D t)))) := by
  intro h
  have stop : ¬ W (D (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQD_9]
    exact nonsquare (⟨648, by decide⟩ : B) 25 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQDW_GHXOWC

theorem fail_DQQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (D (⟨2, by decide⟩ : B))))) (Q (Q (D (⟨2, by decide⟩ : B)))) := beyondG (Q (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQQG_RE

theorem fail_DQQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (D (⟨3, by decide⟩ : B))))) (Q (Q (D (⟨3, by decide⟩ : B)))) := beyondG (Q (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQQG_RO

theorem fail_DQQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (D (⟨4, by decide⟩ : B))))) (Q (Q (D (⟨4, by decide⟩ : B)))) := beyondG (Q (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQQG_EWC

theorem fail_DQQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (D (⟨9, by decide⟩ : B))))) (Q (Q (D (⟨9, by decide⟩ : B)))) := beyondG (Q (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQQG_OWC

theorem fail_DQQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (D (⟨2, by decide⟩ : B))))) (Q (Q (D (⟨2, by decide⟩ : B)))) := beyondH (Q (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQQH_RE

theorem fail_DQQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (D (⟨3, by decide⟩ : B))))) (Q (Q (D (⟨3, by decide⟩ : B)))) := beyondH (Q (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQQH_RO

theorem fail_DQQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (D (⟨4, by decide⟩ : B))))) (Q (Q (D (⟨4, by decide⟩ : B)))) := beyondH (Q (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQQH_EWC

theorem fail_DQQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (D (⟨9, by decide⟩ : B))))) (Q (Q (D (⟨9, by decide⟩ : B)))) := beyondH (Q (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQQH_OWC

theorem fail_DQQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (D (⟨2, by decide⟩ : B))))) (Q (Q (D (⟨2, by decide⟩ : B)))) := beyondM (Q (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQQM_RE

theorem fail_DQQM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQQ_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4096) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_3_4 srcD_H_3_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQQM_GHEWC

theorem fail_DQQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DQQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10000) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DQQM_GHXRO

theorem fail_DQQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DQQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 6250000) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DQQM_GHXOWC

theorem fail_DQQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQQX_GMRE

theorem fail_DQQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQQX_GHXRO

theorem fail_DQQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQQX_GHMEWC

theorem fail_DQQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQQX_GHXOWC

theorem fail_DQQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q (D t)))) := by
  intro h
  have stop : ¬ R (Q (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQQR_GMRE

theorem fail_DQQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q (D t)))) := by
  intro h
  have stop : ¬ R (Q (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQQR_GHXRO

theorem fail_DQQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q (D t)))) := by
  intro h
  have stop : ¬ R (Q (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQQR_GHMEWC

theorem fail_DQQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q (D t)))) := by
  intro h
  have stop : ¬ R (Q (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQQR_GHXOWC

theorem fail_DQQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (Q (D t)))) := by
  intro h
  have stop : ¬ O (Q (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQQO_GMRE

theorem fail_DQQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (Q (D t)))) := by
  intro h
  have stop : ¬ O (Q (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQQO_GHXRO

theorem fail_DQQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (Q (D t)))) := by
  intro h
  have stop : ¬ O (Q (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQQO_GHMEWC

theorem fail_DQQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (Q (D t)))) := by
  intro h
  have stop : ¬ O (Q (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQQO_GHXOWC

theorem fail_DQFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (D (⟨2, by decide⟩ : B))))) (F (Q (D (⟨2, by decide⟩ : B)))) := beyondG (F (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFG_RE

theorem fail_DQFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (D (⟨3, by decide⟩ : B))))) (F (Q (D (⟨3, by decide⟩ : B)))) := beyondG (F (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFG_RO

theorem fail_DQFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (D (⟨4, by decide⟩ : B))))) (F (Q (D (⟨4, by decide⟩ : B)))) := beyondG (F (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFG_EWC

theorem fail_DQFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (D (⟨9, by decide⟩ : B))))) (F (Q (D (⟨9, by decide⟩ : B)))) := beyondG (F (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQFG_OWC

theorem fail_DQFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (D (⟨2, by decide⟩ : B))))) (F (Q (D (⟨2, by decide⟩ : B)))) := beyondH (F (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFH_RE

theorem fail_DQFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (D (⟨3, by decide⟩ : B))))) (F (Q (D (⟨3, by decide⟩ : B)))) := beyondH (F (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFH_RO

theorem fail_DQFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (D (⟨4, by decide⟩ : B))))) (F (Q (D (⟨4, by decide⟩ : B)))) := beyondH (F (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFH_EWC

theorem fail_DQFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (D (⟨9, by decide⟩ : B))))) (F (Q (D (⟨9, by decide⟩ : B)))) := beyondH (F (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQFH_OWC

theorem fail_DQFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (D (⟨2, by decide⟩ : B))))) (F (Q (D (⟨2, by decide⟩ : B)))) := beyondM (F (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFM_RE

theorem fail_DQFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (D (⟨3, by decide⟩ : B))))) (F (Q (D (⟨3, by decide⟩ : B)))) := beyondM (F (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFM_RO

theorem fail_DQFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (D (⟨4, by decide⟩ : B))))) (F (Q (D (⟨4, by decide⟩ : B)))) := beyondM (F (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFM_EWC

theorem fail_DQFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (D (⟨9, by decide⟩ : B))))) (F (Q (D (⟨9, by decide⟩ : B)))) := beyondM (F (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQFM_OWC

theorem fail_DQFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFX_GMRE

theorem fail_DQFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFX_GHXRO

theorem fail_DQFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFX_GHMEWC

theorem fail_DQFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (Q (D t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (D (⟨9, by decide⟩ : B))))) (F (Q (D (⟨9, by decide⟩ : B)))) := beyondX (F (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQFX_OWC

theorem fail_DQFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q (D t)))) := by
  intro h
  have stop : ¬ R (F (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFR_GMRE

theorem fail_DQFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q (D t)))) := by
  intro h
  have stop : ¬ R (F (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFR_GHXRO

theorem fail_DQFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q (D t)))) := by
  intro h
  have stop : ¬ R (F (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFR_GHMEWC

theorem fail_DQFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q (D t)))) := by
  intro h
  have stop : ¬ O (F (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFO_GMRE

theorem fail_DQFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q (D t)))) := by
  intro h
  have stop : ¬ O (F (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFO_GHXRO

theorem fail_DQFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q (D t)))) := by
  intro h
  have stop : ¬ O (F (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFO_GHMEWC

theorem fail_DQFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q (D t)))) := by
  intro h
  have stop : ¬ W (F (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQF_2]
    exact nonsquare (⟨20922789888000, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQFW_GMRE

theorem fail_DQFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q (D t)))) := by
  intro h
  have stop : ¬ W (F (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQF_3]
    exact nonsquare (⟨371993326789901217467999448150835200000000, by decide⟩ : B) 609912556675054213027 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQFW_GHXRO

theorem fail_DQFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q (D t)))) := by
  intro h
  have stop : ¬ W (F (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQF_4]
    exact nonsquare (⟨126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000, by decide⟩ : B) 356211920330979608983727843487298380979112523 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQFW_GHMEWC

theorem fail_DQLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (D (⟨2, by decide⟩ : B))))) (L (Q (D (⟨2, by decide⟩ : B)))) := beyondG (L (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLG_RE

theorem fail_DQLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (D (⟨3, by decide⟩ : B))))) (L (Q (D (⟨3, by decide⟩ : B)))) := beyondG (L (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLG_RO

theorem fail_DQLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (D (⟨4, by decide⟩ : B))))) (L (Q (D (⟨4, by decide⟩ : B)))) := beyondG (L (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLG_EWC

theorem fail_DQLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (D (⟨9, by decide⟩ : B))))) (L (Q (D (⟨9, by decide⟩ : B)))) := beyondG (L (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQLG_OWC

theorem fail_DQLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (D (⟨2, by decide⟩ : B))))) (L (Q (D (⟨2, by decide⟩ : B)))) := beyondH (L (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLH_RE

theorem fail_DQLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (D (⟨3, by decide⟩ : B))))) (L (Q (D (⟨3, by decide⟩ : B)))) := beyondH (L (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLH_RO

theorem fail_DQLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (D (⟨4, by decide⟩ : B))))) (L (Q (D (⟨4, by decide⟩ : B)))) := beyondH (L (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLH_EWC

theorem fail_DQLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q (D t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (D (⟨9, by decide⟩ : B))))) (L (Q (D (⟨9, by decide⟩ : B)))) := beyondH (L (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQLH_OWC

theorem fail_DQLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (D (⟨2, by decide⟩ : B))))) (L (Q (D (⟨2, by decide⟩ : B)))) := beyondM (L (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLM_RE

theorem fail_DQLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (D (⟨3, by decide⟩ : B))))) (L (Q (D (⟨3, by decide⟩ : B)))) := beyondM (L (Q (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLM_RO

theorem fail_DQLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (D (⟨4, by decide⟩ : B))))) (L (Q (D (⟨4, by decide⟩ : B)))) := beyondM (L (Q (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLM_EWC

theorem fail_DQLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (D (⟨9, by decide⟩ : B))))) (L (Q (D (⟨9, by decide⟩ : B)))) := beyondM (L (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQLM_OWC

theorem fail_DQLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLX_GMRE

theorem fail_DQLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLX_GHXRO

theorem fail_DQLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLX_GHMEWC

theorem fail_DQLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (Q (D t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (D (⟨9, by decide⟩ : B))))) (L (Q (D (⟨9, by decide⟩ : B)))) := beyondX (L (Q (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQLX_OWC

theorem fail_DQLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q (D t)))) := by
  intro h
  have stop : ¬ R (L (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLR_GMRE

theorem fail_DQLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q (D t)))) := by
  intro h
  have stop : ¬ R (L (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLR_GHXRO

theorem fail_DQLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q (D t)))) := by
  intro h
  have stop : ¬ R (L (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLR_GHMEWC

theorem fail_DQLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q (D t)))) := by
  intro h
  have stop : ¬ O (L (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLO_GMRE

theorem fail_DQLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q (D t)))) := by
  intro h
  have stop : ¬ O (L (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLO_GHXRO

theorem fail_DQLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q (D t)))) := by
  intro h
  have stop : ¬ O (L (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLO_GHMEWC

theorem fail_DQLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q (D t)))) := by
  intro h
  have stop : ¬ W (L (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQL_2]
    exact nonsquare (⟨720720, by decide⟩ : B) 848 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQLW_GMRE

theorem fail_DQLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q (D t)))) := by
  intro h
  have stop : ¬ W (L (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQL_3]
    exact nonsquare (⟨144403552893600, by decide⟩ : B) 12016802 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQLW_GHXRO

theorem fail_DQLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q (D t)))) := by
  intro h
  have stop : ¬ W (L (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQL_4]
    exact nonsquare (⟨1182266884102822267511361600, by decide⟩ : B) 34384108016681 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQLW_GHMEWC

theorem fail_DQPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q (D t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (D (⟨2, by decide⟩ : B))))) (P (Q (D (⟨2, by decide⟩ : B)))) := beyondG (P (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPG_RE

theorem fail_DQPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (Q (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DQP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DQPG_GHXRO

theorem fail_DQPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (Q (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DQP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DQPG_GHXOWC

theorem fail_DQPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (Q (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DQP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DQPG_GHMEWC

theorem fail_DQPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (Q (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPH_GMRE

theorem fail_DQPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (Q (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQPH_GHXRO

theorem fail_DQPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (Q (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQPH_GHMEWC

theorem fail_DQPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (Q (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQPH_GHXOWC

theorem fail_DQPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (Q (D t)))) := by
  intro h
  have stop : ¬ M (S (P (Q (D (⟨2, by decide⟩ : B))))) (P (Q (D (⟨2, by decide⟩ : B)))) := beyondM (P (Q (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPM_RE

theorem fail_DQPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DQP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DQPM_GHXRO

theorem fail_DQPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DQP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DQPM_GHXOWC

theorem fail_DQPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DQP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DQPM_GHMEWC

theorem fail_DQPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPX_GMRE

theorem fail_DQPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQPX_GHXRO

theorem fail_DQPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQPX_GHMEWC

theorem fail_DQPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (Q (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQPX_GHXOWC

theorem fail_DQPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (Q (D t)))) := by
  intro h
  have stop : ¬ O (P (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPO_GMRE

theorem fail_DQPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (Q (D t)))) := by
  intro h
  have stop : ¬ O (P (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQPO_GHXRO

theorem fail_DQPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (Q (D t)))) := by
  intro h
  have stop : ¬ O (P (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQPO_GHMEWC

theorem fail_DQPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (Q (D t)))) := by
  intro h
  have stop : ¬ O (P (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQPO_GHXOWC

theorem fail_DQPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q (D t)))) := by
  intro h
  have stop : ¬ W (P (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPW_GMRE

theorem fail_DQPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q (D t)))) := by
  intro h
  have stop : ¬ W (P (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQPW_GHXRO

theorem fail_DQPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q (D t)))) := by
  intro h
  have stop : ¬ W (P (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQPW_GHMEWC

theorem fail_DQPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q (D t)))) := by
  intro h
  have stop : ¬ W (P (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQPW_GHXOWC

theorem fail_DQPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q (D t)))) := by
  intro h
  have stop : ¬ C (P (Q (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DQP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DQPC_GMRE

theorem fail_DQPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q (D t)))) := by
  intro h
  have stop : ¬ C (P (Q (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DQP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DQPC_GHXRO

theorem fail_DQPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q (D t)))) := by
  intro h
  have stop : ¬ C (P (Q (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DQP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DQPC_GHMEWC

theorem fail_DQPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q (D t)))) := by
  intro h
  have stop : ¬ C (P (Q (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DQP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DQPC_GHXOWC

theorem fail_DFSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F (D t)))) := by
  intro h
  have stop : ¬ G (S (S (F (D (⟨2, by decide⟩ : B))))) (S (F (D (⟨2, by decide⟩ : B)))) := beyondG (S (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFSG_RE

theorem fail_DFSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F (D t)))) := by
  intro h
  have stop : ¬ G (S (S (F (D (⟨3, by decide⟩ : B))))) (S (F (D (⟨3, by decide⟩ : B)))) := beyondG (S (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSG_RO

theorem fail_DFSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (F (D t)))) := by
  intro h
  have stop : ¬ G (S (S (F (D (⟨4, by decide⟩ : B))))) (S (F (D (⟨4, by decide⟩ : B)))) := beyondG (S (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSG_EWC

theorem fail_DFSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (F (D t)))) := by
  intro h
  have stop : ¬ G (S (S (F (D (⟨9, by decide⟩ : B))))) (S (F (D (⟨9, by decide⟩ : B)))) := beyondG (S (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSG_OWC

theorem fail_DFSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F (D t)))) := by
  intro h
  have stop : ¬ H (S (S (F (D (⟨2, by decide⟩ : B))))) (S (F (D (⟨2, by decide⟩ : B)))) := beyondH (S (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFSH_RE

theorem fail_DFSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F (D t)))) := by
  intro h
  have stop : ¬ H (S (S (F (D (⟨3, by decide⟩ : B))))) (S (F (D (⟨3, by decide⟩ : B)))) := beyondH (S (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSH_RO

theorem fail_DFSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (F (D t)))) := by
  intro h
  have stop : ¬ H (S (S (F (D (⟨4, by decide⟩ : B))))) (S (F (D (⟨4, by decide⟩ : B)))) := beyondH (S (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSH_EWC

theorem fail_DFSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (F (D t)))) := by
  intro h
  have stop : ¬ H (S (S (F (D (⟨9, by decide⟩ : B))))) (S (F (D (⟨9, by decide⟩ : B)))) := beyondH (S (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSH_OWC

theorem fail_DFSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFSM_GMRE

theorem fail_DFSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 721) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSM_GHXRO

theorem fail_DFSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 40321) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSM_GHMEWC

theorem fail_DFSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 6402373705728001) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSM_GHXOWC

theorem fail_DFSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F (D t)))) := by
  intro h
  have stop : ¬ X (S (S (F (D (⟨2, by decide⟩ : B))))) (S (F (D (⟨2, by decide⟩ : B)))) := beyondX (S (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFSX_RE

theorem fail_DFSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F (D t)))) := by
  intro h
  have stop : ¬ X (S (S (F (D (⟨3, by decide⟩ : B))))) (S (F (D (⟨3, by decide⟩ : B)))) := beyondX (S (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSX_RO

theorem fail_DFSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (F (D t)))) := by
  intro h
  have stop : ¬ X (S (S (F (D (⟨4, by decide⟩ : B))))) (S (F (D (⟨4, by decide⟩ : B)))) := beyondX (S (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSX_EWC

theorem fail_DFSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (F (D t)))) := by
  intro h
  have stop : ¬ X (S (S (F (D (⟨9, by decide⟩ : B))))) (S (F (D (⟨9, by decide⟩ : B)))) := beyondX (S (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSX_OWC

theorem fail_DFSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (F (D t)))) := by
  intro h
  have stop : ¬ R (S (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFS_2]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFSR_GMRE

theorem fail_DFSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F (D t)))) := by
  intro h
  have stop : ¬ R (S (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFS_3]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSR_GHXRO

theorem fail_DFSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (F (D t)))) := by
  intro h
  have stop : ¬ R (S (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFS_4]
    exact fun h => incompatible h ⟨61, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSR_GHMEWC

theorem fail_DFSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (F (D t)))) := by
  intro h
  have stop : ¬ R (S (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFS_9]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSR_GHXOWC

theorem fail_DFSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F (D t)))) := by
  intro h
  have stop : ¬ E (S (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFSE_GMRE

theorem fail_DFSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F (D t)))) := by
  intro h
  have stop : ¬ E (S (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSE_GHXRO

theorem fail_DFSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F (D t)))) := by
  intro h
  have stop : ¬ E (S (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSE_GHMEWC

theorem fail_DFSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F (D t)))) := by
  intro h
  have stop : ¬ E (S (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSE_GHXOWC

theorem fail_DFSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F (D t)))) := by
  intro h
  have stop : ¬ W (S (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFS_3]
    exact nonsquare (⟨721, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFSW_GHXRO

theorem fail_DFSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F (D t)))) := by
  intro h
  have stop : ¬ W (S (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFS_4]
    exact nonsquare (⟨40321, by decide⟩ : B) 200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFSW_GHMEWC

theorem fail_DFSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (F (D t)))) := by
  intro h
  have stop : ¬ W (S (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFS_9]
    exact nonsquare (⟨6402373705728001, by decide⟩ : B) 80014834 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFSW_GHXOWC

theorem fail_DFDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F (D t)))) := by
  intro h
  have stop : ¬ G (S (D (F (D (⟨2, by decide⟩ : B))))) (D (F (D (⟨2, by decide⟩ : B)))) := beyondG (D (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDG_RE

theorem fail_DFDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F (D t)))) := by
  intro h
  have stop : ¬ G (S (D (F (D (⟨3, by decide⟩ : B))))) (D (F (D (⟨3, by decide⟩ : B)))) := beyondG (D (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDG_RO

theorem fail_DFDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (F (D t)))) := by
  intro h
  have stop : ¬ G (S (D (F (D (⟨4, by decide⟩ : B))))) (D (F (D (⟨4, by decide⟩ : B)))) := beyondG (D (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDG_EWC

theorem fail_DFDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F (D t)))) := by
  intro h
  have stop : ¬ G (S (D (F (D (⟨9, by decide⟩ : B))))) (D (F (D (⟨9, by decide⟩ : B)))) := beyondG (D (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDG_OWC

theorem fail_DFDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F (D t)))) := by
  intro h
  have stop : ¬ H (S (D (F (D (⟨2, by decide⟩ : B))))) (D (F (D (⟨2, by decide⟩ : B)))) := beyondH (D (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDH_RE

theorem fail_DFDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F (D t)))) := by
  intro h
  have stop : ¬ H (S (D (F (D (⟨3, by decide⟩ : B))))) (D (F (D (⟨3, by decide⟩ : B)))) := beyondH (D (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDH_RO

theorem fail_DFDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (F (D t)))) := by
  intro h
  have stop : ¬ H (S (D (F (D (⟨4, by decide⟩ : B))))) (D (F (D (⟨4, by decide⟩ : B)))) := beyondH (D (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDH_EWC

theorem fail_DFDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F (D t)))) := by
  intro h
  have stop : ¬ H (S (D (F (D (⟨9, by decide⟩ : B))))) (D (F (D (⟨9, by decide⟩ : B)))) := beyondH (D (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDH_OWC

theorem fail_DFDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F (D t)))) := by
  intro h
  have stop : ¬ M (S (D (F (D (⟨2, by decide⟩ : B))))) (D (F (D (⟨2, by decide⟩ : B)))) := beyondM (D (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDM_RE

theorem fail_DFDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F (D t)))) := by
  intro h
  have stop : ¬ M (S (D (F (D (⟨3, by decide⟩ : B))))) (D (F (D (⟨3, by decide⟩ : B)))) := beyondM (D (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDM_RO

theorem fail_DFDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (F (D t)))) := by
  intro h
  have stop : ¬ M (S (D (F (D (⟨4, by decide⟩ : B))))) (D (F (D (⟨4, by decide⟩ : B)))) := beyondM (D (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDM_EWC

theorem fail_DFDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (F (D t)))) := by
  intro h
  have stop : ¬ M (S (D (F (D (⟨9, by decide⟩ : B))))) (D (F (D (⟨9, by decide⟩ : B)))) := beyondM (D (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDM_OWC

theorem fail_DFDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDX_GMRE

theorem fail_DFDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDX_GHXRO

theorem fail_DFDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDX_GHMEWC

theorem fail_DFDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDX_GHXOWC

theorem fail_DFDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F (D t)))) := by
  intro h
  have stop : ¬ R (D (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDR_GMRE

theorem fail_DFDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F (D t)))) := by
  intro h
  have stop : ¬ R (D (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDR_GHXRO

theorem fail_DFDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F (D t)))) := by
  intro h
  have stop : ¬ R (D (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDR_GHMEWC

theorem fail_DFDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F (D t)))) := by
  intro h
  have stop : ¬ R (D (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDR_GHXOWC

theorem fail_DFDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F (D t)))) := by
  intro h
  have stop : ¬ O (D (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDO_GMRE

theorem fail_DFDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F (D t)))) := by
  intro h
  have stop : ¬ O (D (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDO_GHXRO

theorem fail_DFDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F (D t)))) := by
  intro h
  have stop : ¬ O (D (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDO_GHMEWC

theorem fail_DFDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F (D t)))) := by
  intro h
  have stop : ¬ O (D (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDO_GHXOWC

theorem fail_DFDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (F (D t)))) := by
  intro h
  have stop : ¬ W (D (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFD_2]
    exact nonsquare (⟨48, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFDW_GMRE

theorem fail_DFDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F (D t)))) := by
  intro h
  have stop : ¬ W (D (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFD_3]
    exact nonsquare (⟨1440, by decide⟩ : B) 37 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFDW_GHXRO

theorem fail_DFDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (F (D t)))) := by
  intro h
  have stop : ¬ W (D (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFD_4]
    exact nonsquare (⟨80640, by decide⟩ : B) 283 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFDW_GHMEWC

theorem fail_DFDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (F (D t)))) := by
  intro h
  have stop : ¬ W (D (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFD_9]
    exact nonsquare (⟨12804747411456000, by decide⟩ : B) 113158063 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFDW_GHXOWC

theorem fail_DFQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (D (⟨2, by decide⟩ : B))))) (Q (F (D (⟨2, by decide⟩ : B)))) := beyondG (Q (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFQG_RE

theorem fail_DFQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (D (⟨3, by decide⟩ : B))))) (Q (F (D (⟨3, by decide⟩ : B)))) := beyondG (Q (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFQG_RO

theorem fail_DFQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (F (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (D (⟨4, by decide⟩ : B))))) (Q (F (D (⟨4, by decide⟩ : B)))) := beyondG (Q (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFQG_EWC

theorem fail_DFQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (D (⟨9, by decide⟩ : B))))) (Q (F (D (⟨9, by decide⟩ : B)))) := beyondG (Q (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFQG_OWC

theorem fail_DFQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (D (⟨2, by decide⟩ : B))))) (Q (F (D (⟨2, by decide⟩ : B)))) := beyondH (Q (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFQH_RE

theorem fail_DFQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (D (⟨3, by decide⟩ : B))))) (Q (F (D (⟨3, by decide⟩ : B)))) := beyondH (Q (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFQH_RO

theorem fail_DFQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (F (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (D (⟨4, by decide⟩ : B))))) (Q (F (D (⟨4, by decide⟩ : B)))) := beyondH (Q (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFQH_EWC

theorem fail_DFQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (D (⟨9, by decide⟩ : B))))) (Q (F (D (⟨9, by decide⟩ : B)))) := beyondH (Q (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFQH_OWC

theorem fail_DFQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (D (⟨2, by decide⟩ : B))))) (Q (F (D (⟨2, by decide⟩ : B)))) := beyondM (Q (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFQM_RE

theorem fail_DFQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (D (⟨3, by decide⟩ : B))))) (Q (F (D (⟨3, by decide⟩ : B)))) := beyondM (Q (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFQM_RO

theorem fail_DFQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (F (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (D (⟨4, by decide⟩ : B))))) (Q (F (D (⟨4, by decide⟩ : B)))) := beyondM (Q (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFQM_EWC

theorem fail_DFQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (F (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (D (⟨9, by decide⟩ : B))))) (Q (F (D (⟨9, by decide⟩ : B)))) := beyondM (Q (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFQM_OWC

theorem fail_DFQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFQX_GMRE

theorem fail_DFQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFQX_GHXRO

theorem fail_DFQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFQX_GHMEWC

theorem fail_DFQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFQX_GHXOWC

theorem fail_DFQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F (D t)))) := by
  intro h
  have stop : ¬ R (Q (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFQR_GMRE

theorem fail_DFQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F (D t)))) := by
  intro h
  have stop : ¬ R (Q (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFQR_GHXRO

theorem fail_DFQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F (D t)))) := by
  intro h
  have stop : ¬ R (Q (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFQR_GHMEWC

theorem fail_DFQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F (D t)))) := by
  intro h
  have stop : ¬ R (Q (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFQR_GHXOWC

theorem fail_DFQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F (D t)))) := by
  intro h
  have stop : ¬ O (Q (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFQO_GMRE

theorem fail_DFQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F (D t)))) := by
  intro h
  have stop : ¬ O (Q (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFQO_GHXRO

theorem fail_DFQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F (D t)))) := by
  intro h
  have stop : ¬ O (Q (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFQO_GHMEWC

theorem fail_DFQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F (D t)))) := by
  intro h
  have stop : ¬ O (Q (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFQO_GHXOWC

theorem fail_DFFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F (D t)))) := by
  intro h
  have stop : ¬ G (S (F (F (D (⟨2, by decide⟩ : B))))) (F (F (D (⟨2, by decide⟩ : B)))) := beyondG (F (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFG_RE

theorem fail_DFFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F (D t)))) := by
  intro h
  have stop : ¬ G (S (F (F (D (⟨3, by decide⟩ : B))))) (F (F (D (⟨3, by decide⟩ : B)))) := beyondG (F (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFFG_RO

theorem fail_DFFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (F (D t)))) := by
  intro h
  have stop : ¬ G (S (F (F (D (⟨4, by decide⟩ : B))))) (F (F (D (⟨4, by decide⟩ : B)))) := beyondG (F (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFFG_EWC

theorem fail_DFFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F (D t)))) := by
  intro h
  have stop : ¬ G (S (F (F (D (⟨9, by decide⟩ : B))))) (F (F (D (⟨9, by decide⟩ : B)))) := beyondG (F (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFFG_OWC

theorem fail_DFFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (F (D t)))) := by
  intro h
  have stop : ¬ H (S (F (F (D (⟨2, by decide⟩ : B))))) (F (F (D (⟨2, by decide⟩ : B)))) := beyondH (F (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFH_RE

theorem fail_DFFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F (D t)))) := by
  intro h
  have stop : ¬ H (S (F (F (D (⟨3, by decide⟩ : B))))) (F (F (D (⟨3, by decide⟩ : B)))) := beyondH (F (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFFH_RO

theorem fail_DFFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (F (D t)))) := by
  intro h
  have stop : ¬ H (S (F (F (D (⟨4, by decide⟩ : B))))) (F (F (D (⟨4, by decide⟩ : B)))) := beyondH (F (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFFH_EWC

theorem fail_DFFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F (D t)))) := by
  intro h
  have stop : ¬ H (S (F (F (D (⟨9, by decide⟩ : B))))) (F (F (D (⟨9, by decide⟩ : B)))) := beyondH (F (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFFH_OWC

theorem fail_DFFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F (D t)))) := by
  intro h
  have stop : ¬ M (S (F (F (D (⟨2, by decide⟩ : B))))) (F (F (D (⟨2, by decide⟩ : B)))) := beyondM (F (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFM_RE

theorem fail_DFFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F (D t)))) := by
  intro h
  have stop : ¬ M (S (F (F (D (⟨3, by decide⟩ : B))))) (F (F (D (⟨3, by decide⟩ : B)))) := beyondM (F (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFFM_RO

theorem fail_DFFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (F (D t)))) := by
  intro h
  have stop : ¬ M (S (F (F (D (⟨4, by decide⟩ : B))))) (F (F (D (⟨4, by decide⟩ : B)))) := beyondM (F (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFFM_EWC

theorem fail_DFFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (F (D t)))) := by
  intro h
  have stop : ¬ M (S (F (F (D (⟨9, by decide⟩ : B))))) (F (F (D (⟨9, by decide⟩ : B)))) := beyondM (F (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFFM_OWC

theorem fail_DFFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFX_GMRE

theorem fail_DFFX_RO : ¬ (∀ n t : B, R t → O t → X n (F (F (D t)))) := by
  intro h
  have stop : ¬ X (S (F (F (D (⟨3, by decide⟩ : B))))) (F (F (D (⟨3, by decide⟩ : B)))) := beyondX (F (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFFX_RO

theorem fail_DFFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (F (D t)))) := by
  intro h
  have stop : ¬ X (S (F (F (D (⟨4, by decide⟩ : B))))) (F (F (D (⟨4, by decide⟩ : B)))) := beyondX (F (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFFX_EWC

theorem fail_DFFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (F (D t)))) := by
  intro h
  have stop : ¬ X (S (F (F (D (⟨9, by decide⟩ : B))))) (F (F (D (⟨9, by decide⟩ : B)))) := beyondX (F (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFFX_OWC

theorem fail_DFFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (F (D t)))) := by
  intro h
  have stop : ¬ R (F (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFR_GMRE

theorem fail_DFFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F (D t)))) := by
  intro h
  have stop : ¬ O (F (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFO_GMRE

theorem fail_DFFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F (D t)))) := by
  intro h
  have stop : ¬ W (F (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFF_2]
    exact nonsquare (⟨620448401733239439360000, by decide⟩ : B) 787685471322 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFFW_GMRE

theorem fail_DFLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F (D t)))) := by
  intro h
  have stop : ¬ G (S (L (F (D (⟨2, by decide⟩ : B))))) (L (F (D (⟨2, by decide⟩ : B)))) := beyondG (L (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLG_RE

theorem fail_DFLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F (D t)))) := by
  intro h
  have stop : ¬ G (S (L (F (D (⟨3, by decide⟩ : B))))) (L (F (D (⟨3, by decide⟩ : B)))) := beyondG (L (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFLG_RO

theorem fail_DFLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (F (D t)))) := by
  intro h
  have stop : ¬ G (S (L (F (D (⟨4, by decide⟩ : B))))) (L (F (D (⟨4, by decide⟩ : B)))) := beyondG (L (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFLG_EWC

theorem fail_DFLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F (D t)))) := by
  intro h
  have stop : ¬ G (S (L (F (D (⟨9, by decide⟩ : B))))) (L (F (D (⟨9, by decide⟩ : B)))) := beyondG (L (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFLG_OWC

theorem fail_DFLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (F (D t)))) := by
  intro h
  have stop : ¬ H (S (L (F (D (⟨2, by decide⟩ : B))))) (L (F (D (⟨2, by decide⟩ : B)))) := beyondH (L (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLH_RE

theorem fail_DFLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F (D t)))) := by
  intro h
  have stop : ¬ H (S (L (F (D (⟨3, by decide⟩ : B))))) (L (F (D (⟨3, by decide⟩ : B)))) := beyondH (L (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFLH_RO

theorem fail_DFLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (F (D t)))) := by
  intro h
  have stop : ¬ H (S (L (F (D (⟨4, by decide⟩ : B))))) (L (F (D (⟨4, by decide⟩ : B)))) := beyondH (L (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFLH_EWC

theorem fail_DFLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F (D t)))) := by
  intro h
  have stop : ¬ H (S (L (F (D (⟨9, by decide⟩ : B))))) (L (F (D (⟨9, by decide⟩ : B)))) := beyondH (L (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFLH_OWC

theorem fail_DFLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F (D t)))) := by
  intro h
  have stop : ¬ M (S (L (F (D (⟨2, by decide⟩ : B))))) (L (F (D (⟨2, by decide⟩ : B)))) := beyondM (L (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLM_RE

theorem fail_DFLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F (D t)))) := by
  intro h
  have stop : ¬ M (S (L (F (D (⟨3, by decide⟩ : B))))) (L (F (D (⟨3, by decide⟩ : B)))) := beyondM (L (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFLM_RO

theorem fail_DFLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (F (D t)))) := by
  intro h
  have stop : ¬ M (S (L (F (D (⟨4, by decide⟩ : B))))) (L (F (D (⟨4, by decide⟩ : B)))) := beyondM (L (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFLM_EWC

theorem fail_DFLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (F (D t)))) := by
  intro h
  have stop : ¬ M (S (L (F (D (⟨9, by decide⟩ : B))))) (L (F (D (⟨9, by decide⟩ : B)))) := beyondM (L (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFLM_OWC

theorem fail_DFLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLX_GMRE

theorem fail_DFLX_RO : ¬ (∀ n t : B, R t → O t → X n (L (F (D t)))) := by
  intro h
  have stop : ¬ X (S (L (F (D (⟨3, by decide⟩ : B))))) (L (F (D (⟨3, by decide⟩ : B)))) := beyondX (L (F (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFLX_RO

theorem fail_DFLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (F (D t)))) := by
  intro h
  have stop : ¬ X (S (L (F (D (⟨4, by decide⟩ : B))))) (L (F (D (⟨4, by decide⟩ : B)))) := beyondX (L (F (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFLX_EWC

theorem fail_DFLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (F (D t)))) := by
  intro h
  have stop : ¬ X (S (L (F (D (⟨9, by decide⟩ : B))))) (L (F (D (⟨9, by decide⟩ : B)))) := beyondX (L (F (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFLX_OWC

theorem fail_DFLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (F (D t)))) := by
  intro h
  have stop : ¬ R (L (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLR_GMRE

theorem fail_DFLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F (D t)))) := by
  intro h
  have stop : ¬ O (L (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLO_GMRE

theorem fail_DFLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F (D t)))) := by
  intro h
  have stop : ¬ W (L (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFL_2]
    exact nonsquare (⟨5354228880, by decide⟩ : B) 73172 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFLW_GMRE

theorem fail_DFPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F (D t)))) := by
  intro h
  have stop : ¬ G (S (P (F (D (⟨2, by decide⟩ : B))))) (P (F (D (⟨2, by decide⟩ : B)))) := beyondG (P (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPG_RE

theorem fail_DFPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DFP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DFPG_GHXRO

theorem fail_DFPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DFP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DFPG_GHXOWC

theorem fail_DFPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DFP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DFPG_GHMEWC

theorem fail_DFPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPH_GMRE

theorem fail_DFPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFPH_GHXRO

theorem fail_DFPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFPH_GHMEWC

theorem fail_DFPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFPH_GHXOWC

theorem fail_DFPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F (D t)))) := by
  intro h
  have stop : ¬ M (S (P (F (D (⟨2, by decide⟩ : B))))) (P (F (D (⟨2, by decide⟩ : B)))) := beyondM (P (F (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPM_RE

theorem fail_DFPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DFP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DFPM_GHXRO

theorem fail_DFPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DFP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DFPM_GHXOWC

theorem fail_DFPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DFP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DFPM_GHMEWC

theorem fail_DFPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPX_GMRE

theorem fail_DFPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFPX_GHXRO

theorem fail_DFPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFPX_GHMEWC

theorem fail_DFPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFPX_GHXOWC

theorem fail_DFPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F (D t)))) := by
  intro h
  have stop : ¬ O (P (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPO_GMRE

theorem fail_DFPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F (D t)))) := by
  intro h
  have stop : ¬ O (P (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFPO_GHXRO

theorem fail_DFPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F (D t)))) := by
  intro h
  have stop : ¬ O (P (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFPO_GHMEWC

theorem fail_DFPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F (D t)))) := by
  intro h
  have stop : ¬ O (P (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFPO_GHXOWC

theorem fail_DFPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F (D t)))) := by
  intro h
  have stop : ¬ W (P (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPW_GMRE

theorem fail_DFPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F (D t)))) := by
  intro h
  have stop : ¬ W (P (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFPW_GHXRO

theorem fail_DFPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F (D t)))) := by
  intro h
  have stop : ¬ W (P (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFPW_GHMEWC

theorem fail_DFPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F (D t)))) := by
  intro h
  have stop : ¬ W (P (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFPW_GHXOWC

theorem fail_DFPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F (D t)))) := by
  intro h
  have stop : ¬ C (P (F (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DFP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DFPC_GMRE

theorem fail_DFPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F (D t)))) := by
  intro h
  have stop : ¬ C (P (F (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DFP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DFPC_GHXRO

theorem fail_DFPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F (D t)))) := by
  intro h
  have stop : ¬ C (P (F (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DFP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DFPC_GHMEWC

theorem fail_DFPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F (D t)))) := by
  intro h
  have stop : ¬ C (P (F (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DFP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DFPC_GHXOWC

theorem fail_DLSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L (D t)))) := by
  intro h
  have stop : ¬ G (S (S (L (D (⟨2, by decide⟩ : B))))) (S (L (D (⟨2, by decide⟩ : B)))) := beyondG (S (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSG_RE

theorem fail_DLSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L (D t)))) := by
  intro h
  have stop : ¬ G (S (S (L (D (⟨3, by decide⟩ : B))))) (S (L (D (⟨3, by decide⟩ : B)))) := beyondG (S (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSG_RO

theorem fail_DLSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (L (D t)))) := by
  intro h
  have stop : ¬ G (S (S (L (D (⟨4, by decide⟩ : B))))) (S (L (D (⟨4, by decide⟩ : B)))) := beyondG (S (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLSG_EWC

theorem fail_DLSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (L (D t)))) := by
  intro h
  have stop : ¬ G (S (S (L (D (⟨9, by decide⟩ : B))))) (S (L (D (⟨9, by decide⟩ : B)))) := beyondG (S (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLSG_OWC

theorem fail_DLSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L (D t)))) := by
  intro h
  have stop : ¬ H (S (S (L (D (⟨2, by decide⟩ : B))))) (S (L (D (⟨2, by decide⟩ : B)))) := beyondH (S (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSH_RE

theorem fail_DLSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L (D t)))) := by
  intro h
  have stop : ¬ H (S (S (L (D (⟨3, by decide⟩ : B))))) (S (L (D (⟨3, by decide⟩ : B)))) := beyondH (S (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSH_RO

theorem fail_DLSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (L (D t)))) := by
  intro h
  have stop : ¬ H (S (S (L (D (⟨4, by decide⟩ : B))))) (S (L (D (⟨4, by decide⟩ : B)))) := beyondH (S (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLSH_EWC

theorem fail_DLSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (L (D t)))) := by
  intro h
  have stop : ¬ H (S (S (L (D (⟨9, by decide⟩ : B))))) (S (L (D (⟨9, by decide⟩ : B)))) := beyondH (S (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLSH_OWC

theorem fail_DLSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSM_GMRE

theorem fail_DLSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 61) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSM_GHXRO

theorem fail_DLSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 841) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLSM_GHMEWC

theorem fail_DLSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 12252241) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLSM_GHXOWC

theorem fail_DLSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L (D t)))) := by
  intro h
  have stop : ¬ X (S (S (L (D (⟨2, by decide⟩ : B))))) (S (L (D (⟨2, by decide⟩ : B)))) := beyondX (S (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSX_RE

theorem fail_DLSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L (D t)))) := by
  intro h
  have stop : ¬ X (S (S (L (D (⟨3, by decide⟩ : B))))) (S (L (D (⟨3, by decide⟩ : B)))) := beyondX (S (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSX_RO

theorem fail_DLSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (L (D t)))) := by
  intro h
  have stop : ¬ X (S (S (L (D (⟨4, by decide⟩ : B))))) (S (L (D (⟨4, by decide⟩ : B)))) := beyondX (S (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLSX_EWC

theorem fail_DLSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (L (D t)))) := by
  intro h
  have stop : ¬ X (S (S (L (D (⟨9, by decide⟩ : B))))) (S (L (D (⟨9, by decide⟩ : B)))) := beyondX (S (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLSX_OWC

theorem fail_DLSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (L (D t)))) := by
  intro h
  have stop : ¬ R (S (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLS_4]
    exact fun h => incompatible h ⟨29, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLSR_GHMEWC

theorem fail_DLSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L (D t)))) := by
  intro h
  have stop : ¬ R (S (L (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DLS_7]
    exact fun h => incompatible h ⟨89, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_2_7 srcD_H_2_7 srcD_X_2_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DLSR_GHXRO

theorem fail_DLSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (L (D t)))) := by
  intro h
  have stop : ¬ R (S (L (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DLS_25]
    exact fun h => incompatible h ⟨593, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_2_25 srcD_H_2_25 srcD_X_2_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DLSR_GHXOWC

theorem fail_DLSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L (D t)))) := by
  intro h
  have stop : ¬ E (S (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSE_GMRE

theorem fail_DLSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L (D t)))) := by
  intro h
  have stop : ¬ E (S (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSE_GHXRO

theorem fail_DLSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L (D t)))) := by
  intro h
  have stop : ¬ E (S (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLSE_GHMEWC

theorem fail_DLSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L (D t)))) := by
  intro h
  have stop : ¬ E (S (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLSE_GHXOWC

theorem fail_DLSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L (D t)))) := by
  intro h
  have stop : ¬ W (S (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLS_2]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSW_GMRE

theorem fail_DLSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L (D t)))) := by
  intro h
  have stop : ¬ W (S (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLS_3]
    exact nonsquare (⟨61, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSW_GHXRO

theorem fail_DLSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (L (D t)))) := by
  intro h
  have stop : ¬ W (S (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLS_9]
    exact nonsquare (⟨12252241, by decide⟩ : B) 3500 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLSW_GHXOWC

theorem fail_DLSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L (D t)))) := by
  intro h
  have stop : ¬ W (S (L (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DLS_16]
    exact nonsquare (⟨144403552893601, by decide⟩ : B) 12016802 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_2_16 srcD_H_2_16 srcD_M_2_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DLSW_GHMEWC

theorem fail_DLSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L (D t)))) := by
  intro h
  have stop : ¬ C (S (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLS_2]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLSC_GMRE

theorem fail_DLSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L (D t)))) := by
  intro h
  have stop : ¬ C (S (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLS_3]
    exact fun h => incompatible (show R (⟨61, by decide⟩ : B) from primeCert 61 6 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLSC_GHXRO

theorem fail_DLDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L (D t)))) := by
  intro h
  have stop : ¬ G (S (D (L (D (⟨2, by decide⟩ : B))))) (D (L (D (⟨2, by decide⟩ : B)))) := beyondG (D (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDG_RE

theorem fail_DLDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L (D t)))) := by
  intro h
  have stop : ¬ G (S (D (L (D (⟨3, by decide⟩ : B))))) (D (L (D (⟨3, by decide⟩ : B)))) := beyondG (D (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDG_RO

theorem fail_DLDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (L (D t)))) := by
  intro h
  have stop : ¬ G (S (D (L (D (⟨4, by decide⟩ : B))))) (D (L (D (⟨4, by decide⟩ : B)))) := beyondG (D (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDG_EWC

theorem fail_DLDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L (D t)))) := by
  intro h
  have stop : ¬ G (S (D (L (D (⟨9, by decide⟩ : B))))) (D (L (D (⟨9, by decide⟩ : B)))) := beyondG (D (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDG_OWC

theorem fail_DLDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L (D t)))) := by
  intro h
  have stop : ¬ H (S (D (L (D (⟨2, by decide⟩ : B))))) (D (L (D (⟨2, by decide⟩ : B)))) := beyondH (D (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDH_RE

theorem fail_DLDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L (D t)))) := by
  intro h
  have stop : ¬ H (S (D (L (D (⟨3, by decide⟩ : B))))) (D (L (D (⟨3, by decide⟩ : B)))) := beyondH (D (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDH_RO

theorem fail_DLDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (L (D t)))) := by
  intro h
  have stop : ¬ H (S (D (L (D (⟨4, by decide⟩ : B))))) (D (L (D (⟨4, by decide⟩ : B)))) := beyondH (D (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDH_EWC

theorem fail_DLDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L (D t)))) := by
  intro h
  have stop : ¬ H (S (D (L (D (⟨9, by decide⟩ : B))))) (D (L (D (⟨9, by decide⟩ : B)))) := beyondH (D (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDH_OWC

theorem fail_DLDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L (D t)))) := by
  intro h
  have stop : ¬ M (S (D (L (D (⟨2, by decide⟩ : B))))) (D (L (D (⟨2, by decide⟩ : B)))) := beyondM (D (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDM_RE

theorem fail_DLDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L (D t)))) := by
  intro h
  have stop : ¬ M (S (D (L (D (⟨3, by decide⟩ : B))))) (D (L (D (⟨3, by decide⟩ : B)))) := beyondM (D (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDM_RO

theorem fail_DLDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (L (D t)))) := by
  intro h
  have stop : ¬ M (S (D (L (D (⟨4, by decide⟩ : B))))) (D (L (D (⟨4, by decide⟩ : B)))) := beyondM (D (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDM_EWC

theorem fail_DLDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (L (D t)))) := by
  intro h
  have stop : ¬ M (S (D (L (D (⟨9, by decide⟩ : B))))) (D (L (D (⟨9, by decide⟩ : B)))) := beyondM (D (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDM_OWC

theorem fail_DLDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDX_GMRE

theorem fail_DLDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDX_GHXRO

theorem fail_DLDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDX_GHMEWC

theorem fail_DLDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDX_GHXOWC

theorem fail_DLDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L (D t)))) := by
  intro h
  have stop : ¬ R (D (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDR_GMRE

theorem fail_DLDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L (D t)))) := by
  intro h
  have stop : ¬ R (D (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDR_GHXRO

theorem fail_DLDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L (D t)))) := by
  intro h
  have stop : ¬ R (D (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDR_GHMEWC

theorem fail_DLDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L (D t)))) := by
  intro h
  have stop : ¬ R (D (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDR_GHXOWC

theorem fail_DLDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L (D t)))) := by
  intro h
  have stop : ¬ O (D (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDO_GMRE

theorem fail_DLDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L (D t)))) := by
  intro h
  have stop : ¬ O (D (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDO_GHXRO

theorem fail_DLDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L (D t)))) := by
  intro h
  have stop : ¬ O (D (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDO_GHMEWC

theorem fail_DLDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L (D t)))) := by
  intro h
  have stop : ¬ O (D (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDO_GHXOWC

theorem fail_DLDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (L (D t)))) := by
  intro h
  have stop : ¬ W (D (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLD_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLDW_GMRE

theorem fail_DLDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L (D t)))) := by
  intro h
  have stop : ¬ W (D (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLD_3]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLDW_GHXRO

theorem fail_DLDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (L (D t)))) := by
  intro h
  have stop : ¬ W (D (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLD_4]
    exact nonsquare (⟨1680, by decide⟩ : B) 40 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLDW_GHMEWC

theorem fail_DLDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (L (D t)))) := by
  intro h
  have stop : ¬ W (D (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLD_9]
    exact nonsquare (⟨24504480, by decide⟩ : B) 4950 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLDW_GHXOWC

theorem fail_DLQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (D (⟨2, by decide⟩ : B))))) (Q (L (D (⟨2, by decide⟩ : B)))) := beyondG (Q (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLQG_RE

theorem fail_DLQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (D (⟨3, by decide⟩ : B))))) (Q (L (D (⟨3, by decide⟩ : B)))) := beyondG (Q (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLQG_RO

theorem fail_DLQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (L (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (D (⟨4, by decide⟩ : B))))) (Q (L (D (⟨4, by decide⟩ : B)))) := beyondG (Q (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLQG_EWC

theorem fail_DLQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (D (⟨9, by decide⟩ : B))))) (Q (L (D (⟨9, by decide⟩ : B)))) := beyondG (Q (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLQG_OWC

theorem fail_DLQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (D (⟨2, by decide⟩ : B))))) (Q (L (D (⟨2, by decide⟩ : B)))) := beyondH (Q (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLQH_RE

theorem fail_DLQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (D (⟨3, by decide⟩ : B))))) (Q (L (D (⟨3, by decide⟩ : B)))) := beyondH (Q (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLQH_RO

theorem fail_DLQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (L (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (D (⟨4, by decide⟩ : B))))) (Q (L (D (⟨4, by decide⟩ : B)))) := beyondH (Q (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLQH_EWC

theorem fail_DLQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (D (⟨9, by decide⟩ : B))))) (Q (L (D (⟨9, by decide⟩ : B)))) := beyondH (Q (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLQH_OWC

theorem fail_DLQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (D (⟨2, by decide⟩ : B))))) (Q (L (D (⟨2, by decide⟩ : B)))) := beyondM (Q (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLQM_RE

theorem fail_DLQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (D (⟨3, by decide⟩ : B))))) (Q (L (D (⟨3, by decide⟩ : B)))) := beyondM (Q (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLQM_RO

theorem fail_DLQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (L (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (D (⟨4, by decide⟩ : B))))) (Q (L (D (⟨4, by decide⟩ : B)))) := beyondM (Q (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLQM_EWC

theorem fail_DLQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (L (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (D (⟨9, by decide⟩ : B))))) (Q (L (D (⟨9, by decide⟩ : B)))) := beyondM (Q (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLQM_OWC

theorem fail_DLQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLQX_GMRE

theorem fail_DLQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLQX_GHXRO

theorem fail_DLQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLQX_GHMEWC

theorem fail_DLQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLQX_GHXOWC

theorem fail_DLQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L (D t)))) := by
  intro h
  have stop : ¬ R (Q (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLQR_GMRE

theorem fail_DLQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L (D t)))) := by
  intro h
  have stop : ¬ R (Q (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLQR_GHXRO

theorem fail_DLQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L (D t)))) := by
  intro h
  have stop : ¬ R (Q (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLQR_GHMEWC

theorem fail_DLQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L (D t)))) := by
  intro h
  have stop : ¬ R (Q (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLQR_GHXOWC

theorem fail_DLQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L (D t)))) := by
  intro h
  have stop : ¬ O (Q (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLQO_GMRE

theorem fail_DLQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L (D t)))) := by
  intro h
  have stop : ¬ O (Q (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLQO_GHXRO

theorem fail_DLQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L (D t)))) := by
  intro h
  have stop : ¬ O (Q (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLQO_GHMEWC

theorem fail_DLQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L (D t)))) := by
  intro h
  have stop : ¬ O (Q (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLQO_GHXOWC

theorem fail_DLFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L (D t)))) := by
  intro h
  have stop : ¬ G (S (F (L (D (⟨2, by decide⟩ : B))))) (F (L (D (⟨2, by decide⟩ : B)))) := beyondG (F (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFG_RE

theorem fail_DLFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L (D t)))) := by
  intro h
  have stop : ¬ G (S (F (L (D (⟨3, by decide⟩ : B))))) (F (L (D (⟨3, by decide⟩ : B)))) := beyondG (F (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFG_RO

theorem fail_DLFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (L (D t)))) := by
  intro h
  have stop : ¬ G (S (F (L (D (⟨4, by decide⟩ : B))))) (F (L (D (⟨4, by decide⟩ : B)))) := beyondG (F (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLFG_EWC

theorem fail_DLFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L (D t)))) := by
  intro h
  have stop : ¬ G (S (F (L (D (⟨9, by decide⟩ : B))))) (F (L (D (⟨9, by decide⟩ : B)))) := beyondG (F (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLFG_OWC

theorem fail_DLFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (L (D t)))) := by
  intro h
  have stop : ¬ H (S (F (L (D (⟨2, by decide⟩ : B))))) (F (L (D (⟨2, by decide⟩ : B)))) := beyondH (F (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFH_RE

theorem fail_DLFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L (D t)))) := by
  intro h
  have stop : ¬ H (S (F (L (D (⟨3, by decide⟩ : B))))) (F (L (D (⟨3, by decide⟩ : B)))) := beyondH (F (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFH_RO

theorem fail_DLFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (L (D t)))) := by
  intro h
  have stop : ¬ H (S (F (L (D (⟨4, by decide⟩ : B))))) (F (L (D (⟨4, by decide⟩ : B)))) := beyondH (F (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLFH_EWC

theorem fail_DLFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L (D t)))) := by
  intro h
  have stop : ¬ H (S (F (L (D (⟨9, by decide⟩ : B))))) (F (L (D (⟨9, by decide⟩ : B)))) := beyondH (F (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLFH_OWC

theorem fail_DLFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L (D t)))) := by
  intro h
  have stop : ¬ M (S (F (L (D (⟨2, by decide⟩ : B))))) (F (L (D (⟨2, by decide⟩ : B)))) := beyondM (F (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFM_RE

theorem fail_DLFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L (D t)))) := by
  intro h
  have stop : ¬ M (S (F (L (D (⟨3, by decide⟩ : B))))) (F (L (D (⟨3, by decide⟩ : B)))) := beyondM (F (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFM_RO

theorem fail_DLFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (L (D t)))) := by
  intro h
  have stop : ¬ M (S (F (L (D (⟨4, by decide⟩ : B))))) (F (L (D (⟨4, by decide⟩ : B)))) := beyondM (F (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLFM_EWC

theorem fail_DLFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (L (D t)))) := by
  intro h
  have stop : ¬ M (S (F (L (D (⟨9, by decide⟩ : B))))) (F (L (D (⟨9, by decide⟩ : B)))) := beyondM (F (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLFM_OWC

theorem fail_DLFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFX_GMRE

theorem fail_DLFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFX_GHXRO

theorem fail_DLFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (L (D t)))) := by
  intro h
  have stop : ¬ X (S (F (L (D (⟨4, by decide⟩ : B))))) (F (L (D (⟨4, by decide⟩ : B)))) := beyondX (F (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLFX_EWC

theorem fail_DLFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (L (D t)))) := by
  intro h
  have stop : ¬ X (S (F (L (D (⟨9, by decide⟩ : B))))) (F (L (D (⟨9, by decide⟩ : B)))) := beyondX (F (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLFX_OWC

theorem fail_DLFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (L (D t)))) := by
  intro h
  have stop : ¬ R (F (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFR_GMRE

theorem fail_DLFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L (D t)))) := by
  intro h
  have stop : ¬ R (F (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFR_GHXRO

theorem fail_DLFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L (D t)))) := by
  intro h
  have stop : ¬ O (F (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFO_GMRE

theorem fail_DLFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L (D t)))) := by
  intro h
  have stop : ¬ O (F (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFO_GHXRO

theorem fail_DLFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L (D t)))) := by
  intro h
  have stop : ¬ W (F (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLF_2]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLFW_GMRE

theorem fail_DLFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L (D t)))) := by
  intro h
  have stop : ¬ W (F (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLF_3]
    exact nonsquare (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) 91219444817107882594696857529818207676198 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLFW_GHXRO

theorem fail_DLLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L (D t)))) := by
  intro h
  have stop : ¬ G (S (L (L (D (⟨2, by decide⟩ : B))))) (L (L (D (⟨2, by decide⟩ : B)))) := beyondG (L (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLG_RE

theorem fail_DLLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L (D t)))) := by
  intro h
  have stop : ¬ G (S (L (L (D (⟨3, by decide⟩ : B))))) (L (L (D (⟨3, by decide⟩ : B)))) := beyondG (L (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLG_RO

theorem fail_DLLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (L (D t)))) := by
  intro h
  have stop : ¬ G (S (L (L (D (⟨4, by decide⟩ : B))))) (L (L (D (⟨4, by decide⟩ : B)))) := beyondG (L (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLLG_EWC

theorem fail_DLLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L (D t)))) := by
  intro h
  have stop : ¬ G (S (L (L (D (⟨9, by decide⟩ : B))))) (L (L (D (⟨9, by decide⟩ : B)))) := beyondG (L (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLLG_OWC

theorem fail_DLLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (L (D t)))) := by
  intro h
  have stop : ¬ H (S (L (L (D (⟨2, by decide⟩ : B))))) (L (L (D (⟨2, by decide⟩ : B)))) := beyondH (L (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLH_RE

theorem fail_DLLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L (D t)))) := by
  intro h
  have stop : ¬ H (S (L (L (D (⟨3, by decide⟩ : B))))) (L (L (D (⟨3, by decide⟩ : B)))) := beyondH (L (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLH_RO

theorem fail_DLLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (L (D t)))) := by
  intro h
  have stop : ¬ H (S (L (L (D (⟨4, by decide⟩ : B))))) (L (L (D (⟨4, by decide⟩ : B)))) := beyondH (L (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLLH_EWC

theorem fail_DLLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L (D t)))) := by
  intro h
  have stop : ¬ H (S (L (L (D (⟨9, by decide⟩ : B))))) (L (L (D (⟨9, by decide⟩ : B)))) := beyondH (L (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLLH_OWC

theorem fail_DLLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L (D t)))) := by
  intro h
  have stop : ¬ M (S (L (L (D (⟨2, by decide⟩ : B))))) (L (L (D (⟨2, by decide⟩ : B)))) := beyondM (L (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLM_RE

theorem fail_DLLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L (D t)))) := by
  intro h
  have stop : ¬ M (S (L (L (D (⟨3, by decide⟩ : B))))) (L (L (D (⟨3, by decide⟩ : B)))) := beyondM (L (L (D (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLM_RO

theorem fail_DLLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (L (D t)))) := by
  intro h
  have stop : ¬ M (S (L (L (D (⟨4, by decide⟩ : B))))) (L (L (D (⟨4, by decide⟩ : B)))) := beyondM (L (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLLM_EWC

theorem fail_DLLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (L (D t)))) := by
  intro h
  have stop : ¬ M (S (L (L (D (⟨9, by decide⟩ : B))))) (L (L (D (⟨9, by decide⟩ : B)))) := beyondM (L (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLLM_OWC

theorem fail_DLLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLX_GMRE

theorem fail_DLLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLX_GHXRO

theorem fail_DLLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (L (D t)))) := by
  intro h
  have stop : ¬ X (S (L (L (D (⟨4, by decide⟩ : B))))) (L (L (D (⟨4, by decide⟩ : B)))) := beyondX (L (L (D (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLLX_EWC

theorem fail_DLLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (L (D t)))) := by
  intro h
  have stop : ¬ X (S (L (L (D (⟨9, by decide⟩ : B))))) (L (L (D (⟨9, by decide⟩ : B)))) := beyondX (L (L (D (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (D (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLLX_OWC

theorem fail_DLLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (L (D t)))) := by
  intro h
  have stop : ¬ R (L (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLR_GMRE

theorem fail_DLLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L (D t)))) := by
  intro h
  have stop : ¬ R (L (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLR_GHXRO

theorem fail_DLLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L (D t)))) := by
  intro h
  have stop : ¬ O (L (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLO_GMRE

theorem fail_DLLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L (D t)))) := by
  intro h
  have stop : ¬ O (L (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLO_GHXRO

theorem fail_DLLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L (D t)))) := by
  intro h
  have stop : ¬ W (L (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLL_2]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLLW_GMRE

theorem fail_DLLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L (D t)))) := by
  intro h
  have stop : ¬ W (L (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLL_3]
    exact nonsquare (⟨9690712164777231700912800, by decide⟩ : B) 3112990871296 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLLW_GHXRO

theorem fail_DLPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L (D t)))) := by
  intro h
  have stop : ¬ G (S (P (L (D (⟨2, by decide⟩ : B))))) (P (L (D (⟨2, by decide⟩ : B)))) := beyondG (P (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPG_RE

theorem fail_DLPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DLP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DLPG_GHXRO

theorem fail_DLPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DLP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DLPG_GHXOWC

theorem fail_DLPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DLP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DLPG_GHMEWC

theorem fail_DLPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPH_GMRE

theorem fail_DLPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLPH_GHXRO

theorem fail_DLPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLPH_GHMEWC

theorem fail_DLPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLPH_GHXOWC

theorem fail_DLPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L (D t)))) := by
  intro h
  have stop : ¬ M (S (P (L (D (⟨2, by decide⟩ : B))))) (P (L (D (⟨2, by decide⟩ : B)))) := beyondM (P (L (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPM_RE

theorem fail_DLPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DLP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DLPM_GHXRO

theorem fail_DLPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DLP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DLPM_GHXOWC

theorem fail_DLPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DLP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DLPM_GHMEWC

theorem fail_DLPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPX_GMRE

theorem fail_DLPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLPX_GHXRO

theorem fail_DLPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLPX_GHMEWC

theorem fail_DLPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLPX_GHXOWC

theorem fail_DLPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L (D t)))) := by
  intro h
  have stop : ¬ O (P (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPO_GMRE

theorem fail_DLPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L (D t)))) := by
  intro h
  have stop : ¬ O (P (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLPO_GHXRO

theorem fail_DLPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L (D t)))) := by
  intro h
  have stop : ¬ O (P (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLPO_GHMEWC

theorem fail_DLPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L (D t)))) := by
  intro h
  have stop : ¬ O (P (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLPO_GHXOWC

theorem fail_DLPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L (D t)))) := by
  intro h
  have stop : ¬ W (P (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPW_GMRE

theorem fail_DLPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L (D t)))) := by
  intro h
  have stop : ¬ W (P (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLPW_GHXRO

theorem fail_DLPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L (D t)))) := by
  intro h
  have stop : ¬ W (P (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLPW_GHMEWC

theorem fail_DLPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L (D t)))) := by
  intro h
  have stop : ¬ W (P (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLPW_GHXOWC

theorem fail_DLPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L (D t)))) := by
  intro h
  have stop : ¬ C (P (L (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DLP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DLPC_GMRE

theorem fail_DLPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L (D t)))) := by
  intro h
  have stop : ¬ C (P (L (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DLP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DLPC_GHXRO

theorem fail_DLPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L (D t)))) := by
  intro h
  have stop : ¬ C (P (L (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DLP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DLPC_GHMEWC

theorem fail_DLPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L (D t)))) := by
  intro h
  have stop : ¬ C (P (L (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DLP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DLPC_GHXOWC

theorem fail_DPSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P (D t)))) := by
  intro h
  have stop : ¬ G (S (S (P (D (⟨2, by decide⟩ : B))))) (S (P (D (⟨2, by decide⟩ : B)))) := beyondG (S (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSG_RE

theorem fail_DPSG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (S (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPS_5]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_4_5 srcD_H_4_5 srcD_X_4_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPSG_GHXRO

theorem fail_DPSG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (S (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPS_25]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_4_25 srcD_H_4_25 srcD_X_4_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPSG_GHXOWC

theorem fail_DPSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_4_36 srcD_H_4_36 srcD_M_4_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPSG_GHMEWC

theorem fail_DPSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P (D t)))) := by
  intro h
  have stop : ¬ H (S (S (P (D (⟨2, by decide⟩ : B))))) (S (P (D (⟨2, by decide⟩ : B)))) := beyondH (S (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSH_RE

theorem fail_DPSH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (S (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPS_5]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPSH_GHXRO

theorem fail_DPSH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (S (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPS_25]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPSH_GHXOWC

theorem fail_DPSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPSH_GHMEWC

theorem fail_DPSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSM_GMRE

theorem fail_DPSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPSM_GHXRO

theorem fail_DPSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPSM_GHMEWC

theorem fail_DPSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPSM_GHXOWC

theorem fail_DPSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (P (D t)))) := by
  intro h
  have stop : ¬ X (S (S (P (D (⟨2, by decide⟩ : B))))) (S (P (D (⟨2, by decide⟩ : B)))) := beyondX (S (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSX_RE

theorem fail_DPSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPSX_GHXRO

theorem fail_DPSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPSX_GHXOWC

theorem fail_DPSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPSX_GHMEWC

theorem fail_DPSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (P (D t)))) := by
  intro h
  have stop : ¬ E (S (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSE_GMRE

theorem fail_DPSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (P (D t)))) := by
  intro h
  have stop : ¬ E (S (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPSE_GHXRO

theorem fail_DPSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (P (D t)))) := by
  intro h
  have stop : ¬ E (S (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPSE_GHMEWC

theorem fail_DPSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (P (D t)))) := by
  intro h
  have stop : ¬ E (S (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPSE_GHXOWC

theorem fail_DPSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (P (D t)))) := by
  intro h
  have stop : ¬ W (S (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSW_GMRE

theorem fail_DPSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P (D t)))) := by
  intro h
  have stop : ¬ W (S (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPS_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPSW_GHXRO

theorem fail_DPSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P (D t)))) := by
  intro h
  have stop : ¬ W (S (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPSW_GHMEWC

theorem fail_DPSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P (D t)))) := by
  intro h
  have stop : ¬ W (S (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPS_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPSW_GHXOWC

theorem fail_DPSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (P (D t)))) := by
  intro h
  have stop : ¬ C (S (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPSC_GMRE

theorem fail_DPSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (P (D t)))) := by
  intro h
  have stop : ¬ C (S (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPS_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPSC_GHXRO

theorem fail_DPSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (P (D t)))) := by
  intro h
  have stop : ¬ C (S (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPSC_GHMEWC

theorem fail_DPSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (P (D t)))) := by
  intro h
  have stop : ¬ C (S (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPS_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPSC_GHXOWC

theorem fail_DPDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P (D t)))) := by
  intro h
  have stop : ¬ G (S (D (P (D (⟨2, by decide⟩ : B))))) (D (P (D (⟨2, by decide⟩ : B)))) := beyondG (D (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPDG_RE

theorem fail_DPDG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (D (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DPD_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_5_7 srcD_H_5_7 srcD_X_5_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DPDG_GHXRO

theorem fail_DPDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DPD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_5_16 srcD_H_5_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DPDG_GHEWC

theorem fail_DPDG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (D (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (D (⟨49, by decide⟩ : B)))) := by
    rw [value_DPD_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcD_G_5_49 srcD_H_5_49 srcD_X_5_49 srcD_O_0_49 srcD_W_0_49 srcD_C_0_49)
#print axioms fail_DPDG_GHXOWC

theorem fail_DPDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P (D t)))) := by
  intro h
  have stop : ¬ H (S (D (P (D (⟨2, by decide⟩ : B))))) (D (P (D (⟨2, by decide⟩ : B)))) := beyondH (D (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPDH_RE

theorem fail_DPDH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (D (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPD_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_4_5 srcD_H_4_5 srcD_X_4_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPDH_GHXRO

theorem fail_DPDH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (D (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPD_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_4_25 srcD_H_4_25 srcD_X_4_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPDH_GHXOWC

theorem fail_DPDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_4_36 srcD_H_4_36 srcD_M_4_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPDH_GHMEWC

theorem fail_DPDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P (D t)))) := by
  intro h
  have stop : ¬ M (S (D (P (D (⟨2, by decide⟩ : B))))) (D (P (D (⟨2, by decide⟩ : B)))) := beyondM (D (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPDM_RE

theorem fail_DPDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPDM_GHXRO

theorem fail_DPDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPDM_GHXOWC

theorem fail_DPDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPDM_GHMEWC

theorem fail_DPDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPDX_GMRE

theorem fail_DPDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPDX_GHXRO

theorem fail_DPDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPDX_GHMEWC

theorem fail_DPDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPDX_GHXOWC

theorem fail_DPDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P (D t)))) := by
  intro h
  have stop : ¬ R (D (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPDR_GMRE

theorem fail_DPDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P (D t)))) := by
  intro h
  have stop : ¬ R (D (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPDR_GHXRO

theorem fail_DPDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P (D t)))) := by
  intro h
  have stop : ¬ R (D (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPDR_GHMEWC

theorem fail_DPDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P (D t)))) := by
  intro h
  have stop : ¬ R (D (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPDR_GHXOWC

theorem fail_DPDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P (D t)))) := by
  intro h
  have stop : ¬ O (D (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPDO_GMRE

theorem fail_DPDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P (D t)))) := by
  intro h
  have stop : ¬ O (D (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPDO_GHXRO

theorem fail_DPDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P (D t)))) := by
  intro h
  have stop : ¬ O (D (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPDO_GHMEWC

theorem fail_DPDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P (D t)))) := by
  intro h
  have stop : ¬ O (D (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPDO_GHXOWC

theorem fail_DPQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P (D t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (D (⟨2, by decide⟩ : B))))) (Q (P (D (⟨2, by decide⟩ : B)))) := beyondG (Q (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPQG_RE

theorem fail_DPQG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (Q (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (D (⟨7, by decide⟩ : B)))) := by
    rw [value_DPQ_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcD_G_5_7 srcD_H_5_7 srcD_X_5_7 srcD_R_0_7 srcD_O_0_7)
#print axioms fail_DPQG_GHXRO

theorem fail_DPQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (D (⟨16, by decide⟩ : B)))) := by
    rw [value_DPQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcD_G_5_16 srcD_H_5_16 srcD_E_0_16 srcD_W_0_16 srcD_C_0_16)
#print axioms fail_DPQG_GHEWC

theorem fail_DPQG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (Q (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (D (⟨49, by decide⟩ : B)))) := by
    rw [value_DPQ_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcD_G_5_49 srcD_H_5_49 srcD_X_5_49 srcD_O_0_49 srcD_W_0_49 srcD_C_0_49)
#print axioms fail_DPQG_GHXOWC

theorem fail_DPQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P (D t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (D (⟨2, by decide⟩ : B))))) (Q (P (D (⟨2, by decide⟩ : B)))) := beyondH (Q (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPQH_RE

theorem fail_DPQH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (Q (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPQ_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_4_5 srcD_H_4_5 srcD_X_4_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPQH_GHXRO

theorem fail_DPQH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (Q (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPQ_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_4_25 srcD_H_4_25 srcD_X_4_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPQH_GHXOWC

theorem fail_DPQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_4_36 srcD_H_4_36 srcD_M_4_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPQH_GHMEWC

theorem fail_DPQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (P (D t)))) := by
  intro h
  have stop : ¬ M (S (Q (P (D (⟨2, by decide⟩ : B))))) (Q (P (D (⟨2, by decide⟩ : B)))) := beyondM (Q (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPQM_RE

theorem fail_DPQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPQM_GHXRO

theorem fail_DPQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPQM_GHXOWC

theorem fail_DPQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPQM_GHMEWC

theorem fail_DPQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPQX_GMRE

theorem fail_DPQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPQX_GHXRO

theorem fail_DPQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPQX_GHMEWC

theorem fail_DPQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPQX_GHXOWC

theorem fail_DPQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P (D t)))) := by
  intro h
  have stop : ¬ R (Q (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPQR_GMRE

theorem fail_DPQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P (D t)))) := by
  intro h
  have stop : ¬ R (Q (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPQR_GHXRO

theorem fail_DPQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P (D t)))) := by
  intro h
  have stop : ¬ R (Q (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPQR_GHMEWC

theorem fail_DPQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P (D t)))) := by
  intro h
  have stop : ¬ R (Q (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPQR_GHXOWC

theorem fail_DPQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (P (D t)))) := by
  intro h
  have stop : ¬ O (Q (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPQO_GMRE

theorem fail_DPQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (P (D t)))) := by
  intro h
  have stop : ¬ O (Q (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPQO_GHXRO

theorem fail_DPQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (P (D t)))) := by
  intro h
  have stop : ¬ O (Q (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPQO_GHMEWC

theorem fail_DPQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (P (D t)))) := by
  intro h
  have stop : ¬ O (Q (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPQO_GHXOWC

theorem fail_DPFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P (D t)))) := by
  intro h
  have stop : ¬ G (S (F (P (D (⟨2, by decide⟩ : B))))) (F (P (D (⟨2, by decide⟩ : B)))) := beyondG (F (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFG_RE

theorem fail_DPFG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (F (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPF_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPFG_GHXRO

theorem fail_DPFG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (F (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPF_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPFG_GHXOWC

theorem fail_DPFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPFG_GHMEWC

theorem fail_DPFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFH_GMRE

theorem fail_DPFH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (F (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPF_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPFH_GHXRO

theorem fail_DPFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPFH_GHMEWC

theorem fail_DPFH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (F (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPF_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPFH_GHXOWC

theorem fail_DPFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P (D t)))) := by
  intro h
  have stop : ¬ M (S (F (P (D (⟨2, by decide⟩ : B))))) (F (P (D (⟨2, by decide⟩ : B)))) := beyondM (F (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFM_RE

theorem fail_DPFM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (F (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPF_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPFM_GHXRO

theorem fail_DPFM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (F (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPF_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPFM_GHXOWC

theorem fail_DPFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPFM_GHMEWC

theorem fail_DPFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFX_GMRE

theorem fail_DPFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPFX_GHXRO

theorem fail_DPFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPFX_GHMEWC

theorem fail_DPFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPFX_GHXOWC

theorem fail_DPFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P (D t)))) := by
  intro h
  have stop : ¬ O (F (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFO_GMRE

theorem fail_DPFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P (D t)))) := by
  intro h
  have stop : ¬ O (F (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPFO_GHXRO

theorem fail_DPFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P (D t)))) := by
  intro h
  have stop : ¬ O (F (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPFO_GHMEWC

theorem fail_DPFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P (D t)))) := by
  intro h
  have stop : ¬ O (F (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPFO_GHXOWC

theorem fail_DPFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P (D t)))) := by
  intro h
  have stop : ¬ W (F (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFW_GMRE

theorem fail_DPFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P (D t)))) := by
  intro h
  have stop : ¬ W (F (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPF_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPFW_GHXRO

theorem fail_DPFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P (D t)))) := by
  intro h
  have stop : ¬ W (F (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPFW_GHMEWC

theorem fail_DPFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P (D t)))) := by
  intro h
  have stop : ¬ W (F (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPF_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPFW_GHXOWC

theorem fail_DPFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (P (D t)))) := by
  intro h
  have stop : ¬ C (F (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPFC_GMRE

theorem fail_DPFC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (F (P (D t)))) := by
  intro h
  have stop : ¬ C (F (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPF_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPFC_GHXRO

theorem fail_DPFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (P (D t)))) := by
  intro h
  have stop : ¬ C (F (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPFC_GHMEWC

theorem fail_DPFC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (F (P (D t)))) := by
  intro h
  have stop : ¬ C (F (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPF_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPFC_GHXOWC

theorem fail_DPLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P (D t)))) := by
  intro h
  have stop : ¬ G (S (L (P (D (⟨2, by decide⟩ : B))))) (L (P (D (⟨2, by decide⟩ : B)))) := beyondG (L (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLG_RE

theorem fail_DPLG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (L (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPL_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPLG_GHXRO

theorem fail_DPLG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (L (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPL_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPLG_GHXOWC

theorem fail_DPLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPLG_GHMEWC

theorem fail_DPLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLH_GMRE

theorem fail_DPLH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (L (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPL_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPLH_GHXRO

theorem fail_DPLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPLH_GHMEWC

theorem fail_DPLH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (L (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPL_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPLH_GHXOWC

theorem fail_DPLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P (D t)))) := by
  intro h
  have stop : ¬ M (S (L (P (D (⟨2, by decide⟩ : B))))) (L (P (D (⟨2, by decide⟩ : B)))) := beyondM (L (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLM_RE

theorem fail_DPLM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (L (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPL_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPLM_GHXRO

theorem fail_DPLM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (L (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPL_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPLM_GHXOWC

theorem fail_DPLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPLM_GHMEWC

theorem fail_DPLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLX_GMRE

theorem fail_DPLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPLX_GHXRO

theorem fail_DPLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPLX_GHMEWC

theorem fail_DPLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPLX_GHXOWC

theorem fail_DPLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P (D t)))) := by
  intro h
  have stop : ¬ O (L (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLO_GMRE

theorem fail_DPLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P (D t)))) := by
  intro h
  have stop : ¬ O (L (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPLO_GHXRO

theorem fail_DPLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P (D t)))) := by
  intro h
  have stop : ¬ O (L (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPLO_GHMEWC

theorem fail_DPLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P (D t)))) := by
  intro h
  have stop : ¬ O (L (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPLO_GHXOWC

theorem fail_DPLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P (D t)))) := by
  intro h
  have stop : ¬ W (L (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLW_GMRE

theorem fail_DPLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P (D t)))) := by
  intro h
  have stop : ¬ W (L (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPL_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPLW_GHXRO

theorem fail_DPLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P (D t)))) := by
  intro h
  have stop : ¬ W (L (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPLW_GHMEWC

theorem fail_DPLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P (D t)))) := by
  intro h
  have stop : ¬ W (L (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPL_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPLW_GHXOWC

theorem fail_DPLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (P (D t)))) := by
  intro h
  have stop : ¬ C (L (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPLC_GMRE

theorem fail_DPLC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (L (P (D t)))) := by
  intro h
  have stop : ¬ C (L (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPL_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPLC_GHXRO

theorem fail_DPLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (P (D t)))) := by
  intro h
  have stop : ¬ C (L (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPLC_GHMEWC

theorem fail_DPLC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (L (P (D t)))) := by
  intro h
  have stop : ¬ C (L (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPL_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPLC_GHXOWC

theorem fail_DPPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P (D t)))) := by
  intro h
  have stop : ¬ G (S (P (P (D (⟨2, by decide⟩ : B))))) (P (P (D (⟨2, by decide⟩ : B)))) := beyondG (P (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPG_RE

theorem fail_DPPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPPG_GHXRO

theorem fail_DPPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPPG_GHXOWC

theorem fail_DPPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (P (D t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPPG_GHMEWC

theorem fail_DPPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPH_GMRE

theorem fail_DPPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPPH_GHXRO

theorem fail_DPPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPPH_GHMEWC

theorem fail_DPPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (P (D t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPPH_GHXOWC

theorem fail_DPPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (P (D t)))) := by
  intro h
  have stop : ¬ M (S (P (P (D (⟨2, by decide⟩ : B))))) (P (P (D (⟨2, by decide⟩ : B)))) := beyondM (P (P (D (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (D (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPM_RE

theorem fail_DPPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (D (⟨5, by decide⟩ : B)))) := by
    rw [value_DPP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcD_G_3_5 srcD_H_3_5 srcD_X_3_5 srcD_R_0_5 srcD_O_0_5)
#print axioms fail_DPPM_GHXRO

theorem fail_DPPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (D (⟨25, by decide⟩ : B)))) := by
    rw [value_DPP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcD_G_3_25 srcD_H_3_25 srcD_X_3_25 srcD_O_0_25 srcD_W_0_25 srcD_C_0_25)
#print axioms fail_DPPM_GHXOWC

theorem fail_DPPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P (D t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (D (⟨36, by decide⟩ : B)))) := by
    rw [value_DPP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcD_G_3_36 srcD_H_3_36 srcD_M_3_36 srcD_E_0_36 srcD_W_0_36 srcD_C_0_36)
#print axioms fail_DPPM_GHMEWC

theorem fail_DPPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPX_GMRE

theorem fail_DPPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPPX_GHXRO

theorem fail_DPPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPPX_GHMEWC

theorem fail_DPPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (P (D t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPPX_GHXOWC

theorem fail_DPPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (P (D t)))) := by
  intro h
  have stop : ¬ O (P (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPO_GMRE

theorem fail_DPPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (P (D t)))) := by
  intro h
  have stop : ¬ O (P (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPPO_GHXRO

theorem fail_DPPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (P (D t)))) := by
  intro h
  have stop : ¬ O (P (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPPO_GHMEWC

theorem fail_DPPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (P (D t)))) := by
  intro h
  have stop : ¬ O (P (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPPO_GHXOWC

theorem fail_DPPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P (D t)))) := by
  intro h
  have stop : ¬ W (P (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPW_GMRE

theorem fail_DPPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P (D t)))) := by
  intro h
  have stop : ¬ W (P (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPPW_GHXRO

theorem fail_DPPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P (D t)))) := by
  intro h
  have stop : ¬ W (P (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPPW_GHMEWC

theorem fail_DPPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P (D t)))) := by
  intro h
  have stop : ¬ W (P (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPPW_GHXOWC

theorem fail_DPPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P (D t)))) := by
  intro h
  have stop : ¬ C (P (P (D (⟨2, by decide⟩ : B)))) := by
    rw [value_DPP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcD_G_2_2 srcD_M_2_2 srcD_R_0_2 srcD_E_0_2)
#print axioms fail_DPPC_GMRE

theorem fail_DPPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P (D t)))) := by
  intro h
  have stop : ¬ C (P (P (D (⟨3, by decide⟩ : B)))) := by
    rw [value_DPP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcD_G_2_3 srcD_H_2_3 srcD_X_2_3 srcD_R_0_3 srcD_O_0_3)
#print axioms fail_DPPC_GHXRO

theorem fail_DPPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P (D t)))) := by
  intro h
  have stop : ¬ C (P (P (D (⟨4, by decide⟩ : B)))) := by
    rw [value_DPP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcD_G_2_4 srcD_H_2_4 srcD_M_2_4 srcD_E_0_4 srcD_W_0_4 srcD_C_0_4)
#print axioms fail_DPPC_GHMEWC

theorem fail_DPPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P (D t)))) := by
  intro h
  have stop : ¬ C (P (P (D (⟨9, by decide⟩ : B)))) := by
    rw [value_DPP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcD_G_2_9 srcD_H_2_9 srcD_X_2_9 srcD_O_0_9 srcD_W_0_9 srcD_C_0_9)
#print axioms fail_DPPC_GHXOWC

end ProofNodes
