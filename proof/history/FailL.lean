import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem srcL_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)
theorem srcL_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide
theorem srcL_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)
theorem srcL_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide
theorem srcL_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide
theorem srcL_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩
theorem srcL_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcL_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide
theorem srcL_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩
theorem srcL_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcL_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcL_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)
theorem srcL_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide
theorem srcL_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcL_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide
theorem srcL_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩
theorem srcL_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩
theorem srcL_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcL_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcL_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide
theorem srcL_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩
theorem srcL_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcL_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide
theorem srcL_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcL_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_G_2_49 : G (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_49 : H (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_2_49 : X (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_O_0_49 : O (⟨49, by decide⟩ : B) := by unfold O; decide
theorem srcL_W_0_49 : W (⟨49, by decide⟩ : B) := ⟨7, by decide⟩
theorem srcL_C_0_49 : C (⟨49, by decide⟩ : B) := ⟨7, by decide, by decide, by decide⟩
theorem srcL_G_2_5 : G (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_5 : H (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_2_5 : X (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_G_2_16 : G (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_16 : H (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcL_M_2_16 : M (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide
theorem srcL_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩
theorem srcL_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcL_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_G_2_12 : G (⟨2, by decide⟩ : B) (⟨12, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_2_12 : H (⟨2, by decide⟩ : B) (⟨12, by decide⟩ : B) := by unfold H; decide
theorem srcL_M_2_12 : M (⟨2, by decide⟩ : B) (⟨12, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcL_E_0_12 : E (⟨12, by decide⟩ : B) := by unfold E; decide
theorem srcL_C_0_12 : C (⟨12, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcL_G_3_4 : G (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_3_4 : H (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcL_G_3_6 : G (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_3_6 : H (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) := by unfold H; decide
theorem srcL_M_3_6 : M (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcL_E_0_6 : E (⟨6, by decide⟩ : B) := by unfold E; decide
theorem srcL_C_0_6 : C (⟨6, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcL_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcL_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcL_G_4_36 : G (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_4_36 : H (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcL_M_4_36 : M (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcL_G_5_7 : G (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_5_7 : H (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_5_7 : X (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcL_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)
theorem srcL_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide
theorem srcL_G_5_16 : G (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_5_16 : H (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcL_G_5_49 : G (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcL_H_5_49 : H (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcL_X_5_49 : X (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem value_LSS_5 : (S (S (L (⟨5, by decide⟩ : B)))) = (⟨62, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSS_25 : (S (S (L (⟨25, by decide⟩ : B)))) = (⟨26771144402, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSS_36 : (S (S (L (⟨36, by decide⟩ : B)))) = (⟨144403552893602, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSS_2 : (S (S (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSS_3 : (S (S (L (⟨3, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSS_4 : (S (S (L (⟨4, by decide⟩ : B)))) = (⟨14, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSS_9 : (S (S (L (⟨9, by decide⟩ : B)))) = (⟨2522, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_5 : (D (S (L (⟨5, by decide⟩ : B)))) = (⟨122, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_25 : (D (S (L (⟨25, by decide⟩ : B)))) = (⟨53542288802, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_36 : (D (S (L (⟨36, by decide⟩ : B)))) = (⟨288807105787202, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_2 : (D (S (L (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_3 : (D (S (L (⟨3, by decide⟩ : B)))) = (⟨14, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_4 : (D (S (L (⟨4, by decide⟩ : B)))) = (⟨26, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSD_9 : (D (S (L (⟨9, by decide⟩ : B)))) = (⟨5042, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSQ_2 : (Q (S (L (⟨2, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSQ_3 : (Q (S (L (⟨3, by decide⟩ : B)))) = (⟨49, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSQ_4 : (Q (S (L (⟨4, by decide⟩ : B)))) = (⟨169, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSQ_9 : (Q (S (L (⟨9, by decide⟩ : B)))) = (⟨6355441, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSQ_49 : (Q (S (L (⟨49, by decide⟩ : B)))) = (⟨9604076839297315498008755719768139794372801, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSF_2 : (F (S (L (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSF_3 : (F (S (L (⟨3, by decide⟩ : B)))) = (⟨5040, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSF_4 : (F (S (L (⟨4, by decide⟩ : B)))) = (⟨6227020800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSL_2 : (L (S (L (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSL_3 : (L (S (L (⟨3, by decide⟩ : B)))) = (⟨420, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSL_4 : (L (S (L (⟨4, by decide⟩ : B)))) = (⟨360360, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSP_2 : (P (S (L (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSP_3 : (P (S (L (⟨3, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSP_4 : (P (S (L (⟨4, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LSP_9 : (P (S (L (⟨9, by decide⟩ : B)))) = (⟨2521, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_2 : (S (D (L (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_3 : (S (D (L (⟨3, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_4 : (S (D (L (⟨4, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_9 : (S (D (L (⟨9, by decide⟩ : B)))) = (⟨5041, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_5 : (S (D (L (⟨5, by decide⟩ : B)))) = (⟨121, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_16 : (S (D (L (⟨16, by decide⟩ : B)))) = (⟨1441441, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_25 : (S (D (L (⟨25, by decide⟩ : B)))) = (⟨53542288801, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDS_12 : (S (D (L (⟨12, by decide⟩ : B)))) = (⟨55441, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDD_2 : (D (D (L (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDD_3 : (D (D (L (⟨3, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDD_4 : (D (D (L (⟨4, by decide⟩ : B)))) = (⟨48, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDD_9 : (D (D (L (⟨9, by decide⟩ : B)))) = (⟨10080, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDQ_2 : (Q (D (L (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDQ_3 : (Q (D (L (⟨3, by decide⟩ : B)))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDQ_4 : (Q (D (L (⟨4, by decide⟩ : B)))) = (⟨576, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDQ_9 : (Q (D (L (⟨9, by decide⟩ : B)))) = (⟨25401600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDF_2 : (F (D (L (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDF_3 : (F (D (L (⟨3, by decide⟩ : B)))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDF_4 : (F (D (L (⟨4, by decide⟩ : B)))) = (⟨620448401733239439360000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDL_2 : (L (D (L (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDL_3 : (L (D (L (⟨3, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDL_4 : (L (D (L (⟨4, by decide⟩ : B)))) = (⟨5354228880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_5 : (P (D (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_25 : (P (D (L (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_36 : (P (D (L (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_2 : (P (D (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_3 : (P (D (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_4 : (P (D (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LDP_9 : (P (D (L (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQS_2 : (S (Q (L (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQS_3 : (S (Q (L (⟨3, by decide⟩ : B)))) = (⟨37, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQS_4 : (S (Q (L (⟨4, by decide⟩ : B)))) = (⟨145, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQS_9 : (S (Q (L (⟨9, by decide⟩ : B)))) = (⟨6350401, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQS_5 : (S (Q (L (⟨5, by decide⟩ : B)))) = (⟨3601, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQD_2 : (D (Q (L (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQD_3 : (D (Q (L (⟨3, by decide⟩ : B)))) = (⟨72, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQD_4 : (D (Q (L (⟨4, by decide⟩ : B)))) = (⟨288, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQD_9 : (D (Q (L (⟨9, by decide⟩ : B)))) = (⟨12700800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQQ_2 : (Q (Q (L (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQQ_3 : (Q (Q (L (⟨3, by decide⟩ : B)))) = (⟨1296, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQQ_4 : (Q (Q (L (⟨4, by decide⟩ : B)))) = (⟨20736, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQQ_9 : (Q (Q (L (⟨9, by decide⟩ : B)))) = (⟨40327580160000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQF_2 : (F (Q (L (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQF_3 : (F (Q (L (⟨3, by decide⟩ : B)))) = (⟨371993326789901217467999448150835200000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQL_2 : (L (Q (L (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQL_3 : (L (Q (L (⟨3, by decide⟩ : B)))) = (⟨144403552893600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_5 : (P (Q (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_25 : (P (Q (L (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_36 : (P (Q (L (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_2 : (P (Q (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_3 : (P (Q (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_4 : (P (Q (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LQP_9 : (P (Q (L (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFS_2 : (S (F (L (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFS_3 : (S (F (L (⟨3, by decide⟩ : B)))) = (⟨721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFS_4 : (S (F (L (⟨4, by decide⟩ : B)))) = (⟨479001601, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFD_2 : (D (F (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFD_3 : (D (F (L (⟨3, by decide⟩ : B)))) = (⟨1440, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFD_4 : (D (F (L (⟨4, by decide⟩ : B)))) = (⟨958003200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFQ_2 : (Q (F (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFQ_3 : (Q (F (L (⟨3, by decide⟩ : B)))) = (⟨518400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFQ_4 : (Q (F (L (⟨4, by decide⟩ : B)))) = (⟨229442532802560000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFF_2 : (F (F (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFL_2 : (L (F (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFP_4 : (P (F (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFP_5 : (P (F (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFP_6 : (P (F (L (⟨6, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFP_2 : (P (F (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LFP_3 : (P (F (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLS_2 : (S (L (L (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLS_3 : (S (L (L (⟨3, by decide⟩ : B)))) = (⟨61, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLS_4 : (S (L (L (⟨4, by decide⟩ : B)))) = (⟨27721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLS_5 : (S (L (L (⟨5, by decide⟩ : B)))) = (⟨9690712164777231700912801, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLD_2 : (D (L (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLD_3 : (D (L (L (⟨3, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLD_4 : (D (L (L (⟨4, by decide⟩ : B)))) = (⟨55440, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLQ_2 : (Q (L (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLQ_3 : (Q (L (L (⟨3, by decide⟩ : B)))) = (⟨3600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLQ_4 : (Q (L (L (⟨4, by decide⟩ : B)))) = (⟨768398400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLF_2 : (F (L (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLF_3 : (F (L (L (⟨3, by decide⟩ : B)))) = (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLL_2 : (L (L (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLL_3 : (L (L (L (⟨3, by decide⟩ : B)))) = (⟨9690712164777231700912800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLP_4 : (P (L (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLP_5 : (P (L (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLP_6 : (P (L (L (⟨6, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLP_2 : (P (L (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LLP_3 : (P (L (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_5 : (S (P (L (⟨5, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_25 : (S (P (L (⟨25, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_36 : (S (P (L (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_2 : (S (P (L (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_3 : (S (P (L (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_4 : (S (P (L (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPS_9 : (S (P (L (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_7 : (D (P (L (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_16 : (D (P (L (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_49 : (D (P (L (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_5 : (D (P (L (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_25 : (D (P (L (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_36 : (D (P (L (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_2 : (D (P (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_3 : (D (P (L (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_4 : (D (P (L (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPD_9 : (D (P (L (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_7 : (Q (P (L (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_16 : (Q (P (L (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_49 : (Q (P (L (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_5 : (Q (P (L (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_25 : (Q (P (L (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_36 : (Q (P (L (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_2 : (Q (P (L (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_3 : (Q (P (L (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_4 : (Q (P (L (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPQ_9 : (Q (P (L (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_5 : (F (P (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_25 : (F (P (L (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_36 : (F (P (L (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_2 : (F (P (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_3 : (F (P (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_4 : (F (P (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPF_9 : (F (P (L (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_5 : (L (P (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_25 : (L (P (L (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_36 : (L (P (L (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_2 : (L (P (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_3 : (L (P (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_4 : (L (P (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPL_9 : (L (P (L (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_5 : (P (P (L (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_25 : (P (P (L (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_36 : (P (P (L (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_2 : (P (P (L (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_3 : (P (P (L (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_4 : (P (P (L (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_LPP_9 : (P (P (L (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem fail_LSSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S (L t)))) := by
  intro h
  have stop : ¬ G (S (S (S (L (⟨2, by decide⟩ : B))))) (S (S (L (⟨2, by decide⟩ : B)))) := beyondG (S (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSSG_RE

theorem fail_LSSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S (L t)))) := by
  intro h
  have stop : ¬ G (S (S (S (L (⟨3, by decide⟩ : B))))) (S (S (L (⟨3, by decide⟩ : B)))) := beyondG (S (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSSG_RO

theorem fail_LSSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (S (L t)))) := by
  intro h
  have stop : ¬ G (S (S (S (L (⟨4, by decide⟩ : B))))) (S (S (L (⟨4, by decide⟩ : B)))) := beyondG (S (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSSG_EWC

theorem fail_LSSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (S (L t)))) := by
  intro h
  have stop : ¬ G (S (S (S (L (⟨9, by decide⟩ : B))))) (S (S (L (⟨9, by decide⟩ : B)))) := beyondG (S (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSSG_OWC

theorem fail_LSSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S (L t)))) := by
  intro h
  have stop : ¬ H (S (S (S (L (⟨2, by decide⟩ : B))))) (S (S (L (⟨2, by decide⟩ : B)))) := beyondH (S (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSSH_RE

theorem fail_LSSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S (L t)))) := by
  intro h
  have stop : ¬ H (S (S (S (L (⟨3, by decide⟩ : B))))) (S (S (L (⟨3, by decide⟩ : B)))) := beyondH (S (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSSH_RO

theorem fail_LSSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (S (L t)))) := by
  intro h
  have stop : ¬ H (S (S (S (L (⟨4, by decide⟩ : B))))) (S (S (L (⟨4, by decide⟩ : B)))) := beyondH (S (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSSH_EWC

theorem fail_LSSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (S (L t)))) := by
  intro h
  have stop : ¬ H (S (S (S (L (⟨9, by decide⟩ : B))))) (S (S (L (⟨9, by decide⟩ : B)))) := beyondH (S (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSSH_OWC

theorem fail_LSSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (S (L t)))) := by
  intro h
  have stop : ¬ M (S (S (S (L (⟨2, by decide⟩ : B))))) (S (S (L (⟨2, by decide⟩ : B)))) := beyondM (S (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSSM_RE

theorem fail_LSSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LSS_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 62) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LSSM_GHXRO

theorem fail_LSSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LSS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 26771144402) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LSSM_GHXOWC

theorem fail_LSSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LSS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 144403552893602) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LSSM_GHMEWC

theorem fail_LSSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSSX_GMRE

theorem fail_LSSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSSX_GHXRO

theorem fail_LSSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSSX_GHMEWC

theorem fail_LSSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSSX_GHXOWC

theorem fail_LSSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (S (L t)))) := by
  intro h
  have stop : ¬ R (S (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSSR_GMRE

theorem fail_LSSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S (L t)))) := by
  intro h
  have stop : ¬ R (S (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSSR_GHXRO

theorem fail_LSSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S (L t)))) := by
  intro h
  have stop : ¬ R (S (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSSR_GHMEWC

theorem fail_LSSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S (L t)))) := by
  intro h
  have stop : ¬ R (S (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSSR_GHXOWC

theorem fail_LSSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (S (L t)))) := by
  intro h
  have stop : ¬ O (S (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSSO_GMRE

theorem fail_LSSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (S (L t)))) := by
  intro h
  have stop : ¬ O (S (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSSO_GHXRO

theorem fail_LSSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (S (L t)))) := by
  intro h
  have stop : ¬ O (S (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSSO_GHMEWC

theorem fail_LSSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (S (L t)))) := by
  intro h
  have stop : ¬ O (S (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSSO_GHXOWC

theorem fail_LSSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S (L t)))) := by
  intro h
  have stop : ¬ W (S (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSS_3]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSSW_GHXRO

theorem fail_LSSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (S (L t)))) := by
  intro h
  have stop : ¬ W (S (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSS_4]
    exact nonsquare (⟨14, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSSW_GHMEWC

theorem fail_LSSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S (L t)))) := by
  intro h
  have stop : ¬ W (S (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSS_9]
    exact nonsquare (⟨2522, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSSW_GHXOWC

theorem fail_LSDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S (L t)))) := by
  intro h
  have stop : ¬ G (S (D (S (L (⟨2, by decide⟩ : B))))) (D (S (L (⟨2, by decide⟩ : B)))) := beyondG (D (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDG_RE

theorem fail_LSDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S (L t)))) := by
  intro h
  have stop : ¬ G (S (D (S (L (⟨3, by decide⟩ : B))))) (D (S (L (⟨3, by decide⟩ : B)))) := beyondG (D (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSDG_RO

theorem fail_LSDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (S (L t)))) := by
  intro h
  have stop : ¬ G (S (D (S (L (⟨4, by decide⟩ : B))))) (D (S (L (⟨4, by decide⟩ : B)))) := beyondG (D (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSDG_EWC

theorem fail_LSDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (S (L t)))) := by
  intro h
  have stop : ¬ G (S (D (S (L (⟨9, by decide⟩ : B))))) (D (S (L (⟨9, by decide⟩ : B)))) := beyondG (D (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSDG_OWC

theorem fail_LSDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S (L t)))) := by
  intro h
  have stop : ¬ H (S (D (S (L (⟨2, by decide⟩ : B))))) (D (S (L (⟨2, by decide⟩ : B)))) := beyondH (D (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDH_RE

theorem fail_LSDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S (L t)))) := by
  intro h
  have stop : ¬ H (S (D (S (L (⟨3, by decide⟩ : B))))) (D (S (L (⟨3, by decide⟩ : B)))) := beyondH (D (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSDH_RO

theorem fail_LSDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (S (L t)))) := by
  intro h
  have stop : ¬ H (S (D (S (L (⟨4, by decide⟩ : B))))) (D (S (L (⟨4, by decide⟩ : B)))) := beyondH (D (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSDH_EWC

theorem fail_LSDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (S (L t)))) := by
  intro h
  have stop : ¬ H (S (D (S (L (⟨9, by decide⟩ : B))))) (D (S (L (⟨9, by decide⟩ : B)))) := beyondH (D (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSDH_OWC

theorem fail_LSDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S (L t)))) := by
  intro h
  have stop : ¬ M (S (D (S (L (⟨2, by decide⟩ : B))))) (D (S (L (⟨2, by decide⟩ : B)))) := beyondM (D (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDM_RE

theorem fail_LSDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LSD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 122) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LSDM_GHXRO

theorem fail_LSDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LSD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 53542288802) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LSDM_GHXOWC

theorem fail_LSDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LSD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 288807105787202) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LSDM_GHMEWC

theorem fail_LSDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDX_GMRE

theorem fail_LSDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSDX_GHXRO

theorem fail_LSDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSDX_GHMEWC

theorem fail_LSDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSDX_GHXOWC

theorem fail_LSDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S (L t)))) := by
  intro h
  have stop : ¬ R (D (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDR_GMRE

theorem fail_LSDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S (L t)))) := by
  intro h
  have stop : ¬ R (D (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSDR_GHXRO

theorem fail_LSDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S (L t)))) := by
  intro h
  have stop : ¬ R (D (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSDR_GHMEWC

theorem fail_LSDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S (L t)))) := by
  intro h
  have stop : ¬ R (D (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSDR_GHXOWC

theorem fail_LSDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S (L t)))) := by
  intro h
  have stop : ¬ O (D (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDO_GMRE

theorem fail_LSDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S (L t)))) := by
  intro h
  have stop : ¬ O (D (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSDO_GHXRO

theorem fail_LSDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S (L t)))) := by
  intro h
  have stop : ¬ O (D (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSDO_GHMEWC

theorem fail_LSDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S (L t)))) := by
  intro h
  have stop : ¬ O (D (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSDO_GHXOWC

theorem fail_LSDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S (L t)))) := by
  intro h
  have stop : ¬ W (D (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSD_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSDW_GMRE

theorem fail_LSDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S (L t)))) := by
  intro h
  have stop : ¬ W (D (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSD_3]
    exact nonsquare (⟨14, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSDW_GHXRO

theorem fail_LSDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S (L t)))) := by
  intro h
  have stop : ¬ W (D (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSD_4]
    exact nonsquare (⟨26, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSDW_GHMEWC

theorem fail_LSDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S (L t)))) := by
  intro h
  have stop : ¬ W (D (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSD_9]
    exact nonsquare (⟨5042, by decide⟩ : B) 71 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSDW_GHXOWC

theorem fail_LSQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (L (⟨2, by decide⟩ : B))))) (Q (S (L (⟨2, by decide⟩ : B)))) := beyondG (Q (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSQG_RE

theorem fail_LSQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (L (⟨3, by decide⟩ : B))))) (Q (S (L (⟨3, by decide⟩ : B)))) := beyondG (Q (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSQG_RO

theorem fail_LSQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (S (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (L (⟨4, by decide⟩ : B))))) (Q (S (L (⟨4, by decide⟩ : B)))) := beyondG (Q (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSQG_EWC

theorem fail_LSQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (L (⟨9, by decide⟩ : B))))) (Q (S (L (⟨9, by decide⟩ : B)))) := beyondG (Q (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSQG_OWC

theorem fail_LSQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (L (⟨2, by decide⟩ : B))))) (Q (S (L (⟨2, by decide⟩ : B)))) := beyondH (Q (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSQH_RE

theorem fail_LSQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (L (⟨3, by decide⟩ : B))))) (Q (S (L (⟨3, by decide⟩ : B)))) := beyondH (Q (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSQH_RO

theorem fail_LSQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (S (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (L (⟨4, by decide⟩ : B))))) (Q (S (L (⟨4, by decide⟩ : B)))) := beyondH (Q (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSQH_EWC

theorem fail_LSQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (L (⟨9, by decide⟩ : B))))) (Q (S (L (⟨9, by decide⟩ : B)))) := beyondH (Q (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSQH_OWC

theorem fail_LSQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSQM_GMRE

theorem fail_LSQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 49) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSQM_GHXRO

theorem fail_LSQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 169) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSQM_GHMEWC

theorem fail_LSQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 6355441) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSQM_GHXOWC

theorem fail_LSQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (S (L t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (L (⟨2, by decide⟩ : B))))) (Q (S (L (⟨2, by decide⟩ : B)))) := beyondX (Q (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSQX_RE

theorem fail_LSQX_RO : ¬ (∀ n t : B, R t → O t → X n (Q (S (L t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (L (⟨3, by decide⟩ : B))))) (Q (S (L (⟨3, by decide⟩ : B)))) := beyondX (Q (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSQX_RO

theorem fail_LSQX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (Q (S (L t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (L (⟨4, by decide⟩ : B))))) (Q (S (L (⟨4, by decide⟩ : B)))) := beyondX (Q (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSQX_EWC

theorem fail_LSQX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (Q (S (L t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (L (⟨9, by decide⟩ : B))))) (Q (S (L (⟨9, by decide⟩ : B)))) := beyondX (Q (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSQX_OWC

theorem fail_LSQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S (L t)))) := by
  intro h
  have stop : ¬ R (Q (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSQ_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSQR_GMRE

theorem fail_LSQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S (L t)))) := by
  intro h
  have stop : ¬ R (Q (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSQ_3]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSQR_GHXRO

theorem fail_LSQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S (L t)))) := by
  intro h
  have stop : ¬ R (Q (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSQ_4]
    exact fun h => incompatible h ⟨13, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSQR_GHMEWC

theorem fail_LSQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S (L t)))) := by
  intro h
  have stop : ¬ R (Q (S (L (⟨49, by decide⟩ : B)))) := by
    rw [value_LSQ_49]
    exact fun h => incompatible h ⟨593, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨49, by decide⟩ : B) srcL_G_2_49 srcL_H_2_49 srcL_X_2_49 srcL_O_0_49 srcL_W_0_49 srcL_C_0_49)
#print axioms fail_LSQR_GHXOWC

theorem fail_LSQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (S (L t)))) := by
  intro h
  have stop : ¬ E (Q (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSQE_GMRE

theorem fail_LSQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (S (L t)))) := by
  intro h
  have stop : ¬ E (Q (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSQE_GHXRO

theorem fail_LSQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (S (L t)))) := by
  intro h
  have stop : ¬ E (Q (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSQE_GHMEWC

theorem fail_LSQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (S (L t)))) := by
  intro h
  have stop : ¬ E (Q (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSQE_GHXOWC

theorem fail_LSFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S (L t)))) := by
  intro h
  have stop : ¬ G (S (F (S (L (⟨2, by decide⟩ : B))))) (F (S (L (⟨2, by decide⟩ : B)))) := beyondG (F (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFG_RE

theorem fail_LSFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S (L t)))) := by
  intro h
  have stop : ¬ G (S (F (S (L (⟨3, by decide⟩ : B))))) (F (S (L (⟨3, by decide⟩ : B)))) := beyondG (F (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFG_RO

theorem fail_LSFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (S (L t)))) := by
  intro h
  have stop : ¬ G (S (F (S (L (⟨4, by decide⟩ : B))))) (F (S (L (⟨4, by decide⟩ : B)))) := beyondG (F (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFG_EWC

theorem fail_LSFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S (L t)))) := by
  intro h
  have stop : ¬ G (S (F (S (L (⟨9, by decide⟩ : B))))) (F (S (L (⟨9, by decide⟩ : B)))) := beyondG (F (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSFG_OWC

theorem fail_LSFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S (L t)))) := by
  intro h
  have stop : ¬ H (S (F (S (L (⟨2, by decide⟩ : B))))) (F (S (L (⟨2, by decide⟩ : B)))) := beyondH (F (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFH_RE

theorem fail_LSFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S (L t)))) := by
  intro h
  have stop : ¬ H (S (F (S (L (⟨3, by decide⟩ : B))))) (F (S (L (⟨3, by decide⟩ : B)))) := beyondH (F (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFH_RO

theorem fail_LSFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (S (L t)))) := by
  intro h
  have stop : ¬ H (S (F (S (L (⟨4, by decide⟩ : B))))) (F (S (L (⟨4, by decide⟩ : B)))) := beyondH (F (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFH_EWC

theorem fail_LSFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S (L t)))) := by
  intro h
  have stop : ¬ H (S (F (S (L (⟨9, by decide⟩ : B))))) (F (S (L (⟨9, by decide⟩ : B)))) := beyondH (F (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSFH_OWC

theorem fail_LSFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S (L t)))) := by
  intro h
  have stop : ¬ M (S (F (S (L (⟨2, by decide⟩ : B))))) (F (S (L (⟨2, by decide⟩ : B)))) := beyondM (F (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFM_RE

theorem fail_LSFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S (L t)))) := by
  intro h
  have stop : ¬ M (S (F (S (L (⟨3, by decide⟩ : B))))) (F (S (L (⟨3, by decide⟩ : B)))) := beyondM (F (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFM_RO

theorem fail_LSFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (S (L t)))) := by
  intro h
  have stop : ¬ M (S (F (S (L (⟨4, by decide⟩ : B))))) (F (S (L (⟨4, by decide⟩ : B)))) := beyondM (F (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFM_EWC

theorem fail_LSFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (S (L t)))) := by
  intro h
  have stop : ¬ M (S (F (S (L (⟨9, by decide⟩ : B))))) (F (S (L (⟨9, by decide⟩ : B)))) := beyondM (F (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSFM_OWC

theorem fail_LSFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFX_GMRE

theorem fail_LSFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFX_GHXRO

theorem fail_LSFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFX_GHMEWC

theorem fail_LSFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (S (L t)))) := by
  intro h
  have stop : ¬ X (S (F (S (L (⟨9, by decide⟩ : B))))) (F (S (L (⟨9, by decide⟩ : B)))) := beyondX (F (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSFX_OWC

theorem fail_LSFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S (L t)))) := by
  intro h
  have stop : ¬ R (F (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFR_GMRE

theorem fail_LSFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S (L t)))) := by
  intro h
  have stop : ¬ R (F (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFR_GHXRO

theorem fail_LSFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S (L t)))) := by
  intro h
  have stop : ¬ R (F (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFR_GHMEWC

theorem fail_LSFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S (L t)))) := by
  intro h
  have stop : ¬ O (F (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFO_GMRE

theorem fail_LSFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S (L t)))) := by
  intro h
  have stop : ¬ O (F (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFO_GHXRO

theorem fail_LSFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S (L t)))) := by
  intro h
  have stop : ¬ O (F (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFO_GHMEWC

theorem fail_LSFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S (L t)))) := by
  intro h
  have stop : ¬ W (F (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSF_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSFW_GMRE

theorem fail_LSFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S (L t)))) := by
  intro h
  have stop : ¬ W (F (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSF_3]
    exact nonsquare (⟨5040, by decide⟩ : B) 70 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSFW_GHXRO

theorem fail_LSFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S (L t)))) := by
  intro h
  have stop : ¬ W (F (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSF_4]
    exact nonsquare (⟨6227020800, by decide⟩ : B) 78911 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSFW_GHMEWC

theorem fail_LSLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S (L t)))) := by
  intro h
  have stop : ¬ G (S (L (S (L (⟨2, by decide⟩ : B))))) (L (S (L (⟨2, by decide⟩ : B)))) := beyondG (L (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLG_RE

theorem fail_LSLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S (L t)))) := by
  intro h
  have stop : ¬ G (S (L (S (L (⟨3, by decide⟩ : B))))) (L (S (L (⟨3, by decide⟩ : B)))) := beyondG (L (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLG_RO

theorem fail_LSLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (S (L t)))) := by
  intro h
  have stop : ¬ G (S (L (S (L (⟨4, by decide⟩ : B))))) (L (S (L (⟨4, by decide⟩ : B)))) := beyondG (L (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLG_EWC

theorem fail_LSLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S (L t)))) := by
  intro h
  have stop : ¬ G (S (L (S (L (⟨9, by decide⟩ : B))))) (L (S (L (⟨9, by decide⟩ : B)))) := beyondG (L (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSLG_OWC

theorem fail_LSLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S (L t)))) := by
  intro h
  have stop : ¬ H (S (L (S (L (⟨2, by decide⟩ : B))))) (L (S (L (⟨2, by decide⟩ : B)))) := beyondH (L (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLH_RE

theorem fail_LSLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S (L t)))) := by
  intro h
  have stop : ¬ H (S (L (S (L (⟨3, by decide⟩ : B))))) (L (S (L (⟨3, by decide⟩ : B)))) := beyondH (L (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLH_RO

theorem fail_LSLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (S (L t)))) := by
  intro h
  have stop : ¬ H (S (L (S (L (⟨4, by decide⟩ : B))))) (L (S (L (⟨4, by decide⟩ : B)))) := beyondH (L (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLH_EWC

theorem fail_LSLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S (L t)))) := by
  intro h
  have stop : ¬ H (S (L (S (L (⟨9, by decide⟩ : B))))) (L (S (L (⟨9, by decide⟩ : B)))) := beyondH (L (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSLH_OWC

theorem fail_LSLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S (L t)))) := by
  intro h
  have stop : ¬ M (S (L (S (L (⟨2, by decide⟩ : B))))) (L (S (L (⟨2, by decide⟩ : B)))) := beyondM (L (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLM_RE

theorem fail_LSLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S (L t)))) := by
  intro h
  have stop : ¬ M (S (L (S (L (⟨3, by decide⟩ : B))))) (L (S (L (⟨3, by decide⟩ : B)))) := beyondM (L (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLM_RO

theorem fail_LSLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (S (L t)))) := by
  intro h
  have stop : ¬ M (S (L (S (L (⟨4, by decide⟩ : B))))) (L (S (L (⟨4, by decide⟩ : B)))) := beyondM (L (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLM_EWC

theorem fail_LSLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (S (L t)))) := by
  intro h
  have stop : ¬ M (S (L (S (L (⟨9, by decide⟩ : B))))) (L (S (L (⟨9, by decide⟩ : B)))) := beyondM (L (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSLM_OWC

theorem fail_LSLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLX_GMRE

theorem fail_LSLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLX_GHXRO

theorem fail_LSLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLX_GHMEWC

theorem fail_LSLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (S (L t)))) := by
  intro h
  have stop : ¬ X (S (L (S (L (⟨9, by decide⟩ : B))))) (L (S (L (⟨9, by decide⟩ : B)))) := beyondX (L (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSLX_OWC

theorem fail_LSLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S (L t)))) := by
  intro h
  have stop : ¬ R (L (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLR_GMRE

theorem fail_LSLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S (L t)))) := by
  intro h
  have stop : ¬ R (L (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLR_GHXRO

theorem fail_LSLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S (L t)))) := by
  intro h
  have stop : ¬ R (L (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLR_GHMEWC

theorem fail_LSLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S (L t)))) := by
  intro h
  have stop : ¬ O (L (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLO_GMRE

theorem fail_LSLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S (L t)))) := by
  intro h
  have stop : ¬ O (L (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLO_GHXRO

theorem fail_LSLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S (L t)))) := by
  intro h
  have stop : ¬ O (L (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLO_GHMEWC

theorem fail_LSLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S (L t)))) := by
  intro h
  have stop : ¬ W (L (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSL_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSLW_GMRE

theorem fail_LSLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S (L t)))) := by
  intro h
  have stop : ¬ W (L (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSL_3]
    exact nonsquare (⟨420, by decide⟩ : B) 20 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSLW_GHXRO

theorem fail_LSLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S (L t)))) := by
  intro h
  have stop : ¬ W (L (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSL_4]
    exact nonsquare (⟨360360, by decide⟩ : B) 600 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSLW_GHMEWC

theorem fail_LSPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S (L t)))) := by
  intro h
  have stop : ¬ G (S (P (S (L (⟨2, by decide⟩ : B))))) (P (S (L (⟨2, by decide⟩ : B)))) := beyondG (P (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPG_RE

theorem fail_LSPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (S (L t)))) := by
  intro h
  have stop : ¬ G (S (P (S (L (⟨3, by decide⟩ : B))))) (P (S (L (⟨3, by decide⟩ : B)))) := beyondG (P (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPG_RO

theorem fail_LSPG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (P (S (L t)))) := by
  intro h
  have stop : ¬ G (S (P (S (L (⟨4, by decide⟩ : B))))) (P (S (L (⟨4, by decide⟩ : B)))) := beyondG (P (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPG_EWC

theorem fail_LSPG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (P (S (L t)))) := by
  intro h
  have stop : ¬ G (S (P (S (L (⟨9, by decide⟩ : B))))) (P (S (L (⟨9, by decide⟩ : B)))) := beyondG (P (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPG_OWC

theorem fail_LSPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (S (L t)))) := by
  intro h
  have stop : ¬ H (S (P (S (L (⟨2, by decide⟩ : B))))) (P (S (L (⟨2, by decide⟩ : B)))) := beyondH (P (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPH_RE

theorem fail_LSPH_RO : ¬ (∀ n t : B, R t → O t → H n (P (S (L t)))) := by
  intro h
  have stop : ¬ H (S (P (S (L (⟨3, by decide⟩ : B))))) (P (S (L (⟨3, by decide⟩ : B)))) := beyondH (P (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPH_RO

theorem fail_LSPH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (P (S (L t)))) := by
  intro h
  have stop : ¬ H (S (P (S (L (⟨4, by decide⟩ : B))))) (P (S (L (⟨4, by decide⟩ : B)))) := beyondH (P (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPH_EWC

theorem fail_LSPH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (P (S (L t)))) := by
  intro h
  have stop : ¬ H (S (P (S (L (⟨9, by decide⟩ : B))))) (P (S (L (⟨9, by decide⟩ : B)))) := beyondH (P (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPH_OWC

theorem fail_LSPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPM_GMRE

theorem fail_LSPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPM_GHXRO

theorem fail_LSPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPM_GHMEWC

theorem fail_LSPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 2521) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPM_GHXOWC

theorem fail_LSPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (S (L t)))) := by
  intro h
  have stop : ¬ X (S (P (S (L (⟨2, by decide⟩ : B))))) (P (S (L (⟨2, by decide⟩ : B)))) := beyondX (P (S (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPX_RE

theorem fail_LSPX_RO : ¬ (∀ n t : B, R t → O t → X n (P (S (L t)))) := by
  intro h
  have stop : ¬ X (S (P (S (L (⟨3, by decide⟩ : B))))) (P (S (L (⟨3, by decide⟩ : B)))) := beyondX (P (S (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPX_RO

theorem fail_LSPX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (P (S (L t)))) := by
  intro h
  have stop : ¬ X (S (P (S (L (⟨4, by decide⟩ : B))))) (P (S (L (⟨4, by decide⟩ : B)))) := beyondX (P (S (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPX_EWC

theorem fail_LSPX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (P (S (L t)))) := by
  intro h
  have stop : ¬ X (S (P (S (L (⟨9, by decide⟩ : B))))) (P (S (L (⟨9, by decide⟩ : B)))) := beyondX (P (S (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPX_OWC

theorem fail_LSPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (S (L t)))) := by
  intro h
  have stop : ¬ E (P (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPE_GMRE

theorem fail_LSPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (S (L t)))) := by
  intro h
  have stop : ¬ E (P (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPE_GHXRO

theorem fail_LSPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (S (L t)))) := by
  intro h
  have stop : ¬ E (P (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPE_GHMEWC

theorem fail_LSPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (S (L t)))) := by
  intro h
  have stop : ¬ E (P (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPE_GHXOWC

theorem fail_LSPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S (L t)))) := by
  intro h
  have stop : ¬ W (P (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSP_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPW_GMRE

theorem fail_LSPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S (L t)))) := by
  intro h
  have stop : ¬ W (P (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSP_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPW_GHXRO

theorem fail_LSPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S (L t)))) := by
  intro h
  have stop : ¬ W (P (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSP_4]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPW_GHMEWC

theorem fail_LSPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S (L t)))) := by
  intro h
  have stop : ¬ W (P (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSP_9]
    exact nonsquare (⟨2521, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPW_GHXOWC

theorem fail_LSPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S (L t)))) := by
  intro h
  have stop : ¬ C (P (S (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LSP_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LSPC_GMRE

theorem fail_LSPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S (L t)))) := by
  intro h
  have stop : ¬ C (P (S (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LSP_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LSPC_GHXRO

theorem fail_LSPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S (L t)))) := by
  intro h
  have stop : ¬ C (P (S (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LSP_4]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LSPC_GHMEWC

theorem fail_LSPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S (L t)))) := by
  intro h
  have stop : ¬ C (P (S (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LSP_9]
    exact fun h => incompatible (show R (⟨2521, by decide⟩ : B) from primeCert 2521 49 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LSPC_GHXOWC

theorem fail_LDSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D (L t)))) := by
  intro h
  have stop : ¬ G (S (S (D (L (⟨2, by decide⟩ : B))))) (S (D (L (⟨2, by decide⟩ : B)))) := beyondG (S (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSG_RE

theorem fail_LDSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D (L t)))) := by
  intro h
  have stop : ¬ G (S (S (D (L (⟨3, by decide⟩ : B))))) (S (D (L (⟨3, by decide⟩ : B)))) := beyondG (S (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSG_RO

theorem fail_LDSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (D (L t)))) := by
  intro h
  have stop : ¬ G (S (S (D (L (⟨4, by decide⟩ : B))))) (S (D (L (⟨4, by decide⟩ : B)))) := beyondG (S (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDSG_EWC

theorem fail_LDSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (D (L t)))) := by
  intro h
  have stop : ¬ G (S (S (D (L (⟨9, by decide⟩ : B))))) (S (D (L (⟨9, by decide⟩ : B)))) := beyondG (S (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDSG_OWC

theorem fail_LDSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D (L t)))) := by
  intro h
  have stop : ¬ H (S (S (D (L (⟨2, by decide⟩ : B))))) (S (D (L (⟨2, by decide⟩ : B)))) := beyondH (S (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSH_RE

theorem fail_LDSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D (L t)))) := by
  intro h
  have stop : ¬ H (S (S (D (L (⟨3, by decide⟩ : B))))) (S (D (L (⟨3, by decide⟩ : B)))) := beyondH (S (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSH_RO

theorem fail_LDSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (D (L t)))) := by
  intro h
  have stop : ¬ H (S (S (D (L (⟨4, by decide⟩ : B))))) (S (D (L (⟨4, by decide⟩ : B)))) := beyondH (S (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDSH_EWC

theorem fail_LDSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (D (L t)))) := by
  intro h
  have stop : ¬ H (S (S (D (L (⟨9, by decide⟩ : B))))) (S (D (L (⟨9, by decide⟩ : B)))) := beyondH (S (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDSH_OWC

theorem fail_LDSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSM_GMRE

theorem fail_LDSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSM_GHXRO

theorem fail_LDSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDSM_GHMEWC

theorem fail_LDSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5041) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDSM_GHXOWC

theorem fail_LDSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D (L t)))) := by
  intro h
  have stop : ¬ X (S (S (D (L (⟨2, by decide⟩ : B))))) (S (D (L (⟨2, by decide⟩ : B)))) := beyondX (S (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSX_RE

theorem fail_LDSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (D (L t)))) := by
  intro h
  have stop : ¬ X (S (S (D (L (⟨3, by decide⟩ : B))))) (S (D (L (⟨3, by decide⟩ : B)))) := beyondX (S (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSX_RO

theorem fail_LDSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (D (L t)))) := by
  intro h
  have stop : ¬ X (S (S (D (L (⟨4, by decide⟩ : B))))) (S (D (L (⟨4, by decide⟩ : B)))) := beyondX (S (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDSX_EWC

theorem fail_LDSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (D (L t)))) := by
  intro h
  have stop : ¬ X (S (S (D (L (⟨9, by decide⟩ : B))))) (S (D (L (⟨9, by decide⟩ : B)))) := beyondX (S (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDSX_OWC

theorem fail_LDSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (D (L t)))) := by
  intro h
  have stop : ¬ R (S (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDS_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDSR_GHMEWC

theorem fail_LDSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D (L t)))) := by
  intro h
  have stop : ¬ R (S (D (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LDS_5]
    exact fun h => incompatible h ⟨11, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_2_5 srcL_H_2_5 srcL_X_2_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LDSR_GHXRO

theorem fail_LDSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D (L t)))) := by
  intro h
  have stop : ¬ R (S (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDS_9]
    exact fun h => incompatible h ⟨71, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDSR_GHXOWC

theorem fail_LDSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D (L t)))) := by
  intro h
  have stop : ¬ E (S (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSE_GMRE

theorem fail_LDSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D (L t)))) := by
  intro h
  have stop : ¬ E (S (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSE_GHXRO

theorem fail_LDSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D (L t)))) := by
  intro h
  have stop : ¬ E (S (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDSE_GHMEWC

theorem fail_LDSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D (L t)))) := by
  intro h
  have stop : ¬ E (S (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDSE_GHXOWC

theorem fail_LDSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (D (L t)))) := by
  intro h
  have stop : ¬ W (S (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSW_GMRE

theorem fail_LDSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D (L t)))) := by
  intro h
  have stop : ¬ W (S (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDS_3]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSW_GHXRO

theorem fail_LDSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D (L t)))) := by
  intro h
  have stop : ¬ W (S (D (L (⟨16, by decide⟩ : B)))) := by
    rw [value_LDS_16]
    exact nonsquare (⟨1441441, by decide⟩ : B) 1200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcL_G_2_16 srcL_H_2_16 srcL_M_2_16 srcL_E_0_16 srcL_W_0_16 srcL_C_0_16)
#print axioms fail_LDSW_GHMEWC

theorem fail_LDSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D (L t)))) := by
  intro h
  have stop : ¬ W (S (D (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LDS_25]
    exact nonsquare (⟨53542288801, by decide⟩ : B) 231392 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_2_25 srcL_H_2_25 srcL_X_2_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LDSW_GHXOWC

theorem fail_LDSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (D (L t)))) := by
  intro h
  have stop : ¬ C (S (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDSC_GMRE

theorem fail_LDSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D (L t)))) := by
  intro h
  have stop : ¬ C (S (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDS_3]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDSC_GHXRO

theorem fail_LDSC_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → C (S (D (L t)))) := by
  intro h
  have stop : ¬ C (S (D (L (⟨12, by decide⟩ : B)))) := by
    rw [value_LDS_12]
    exact fun h => incompatible (show R (⟨55441, by decide⟩ : B) from primeCert 55441 234 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨12, by decide⟩ : B) srcL_G_2_12 srcL_H_2_12 srcL_M_2_12 srcL_E_0_12 srcL_C_0_12)
#print axioms fail_LDSC_GHMEC

theorem fail_LDDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D (L t)))) := by
  intro h
  have stop : ¬ G (S (D (D (L (⟨2, by decide⟩ : B))))) (D (D (L (⟨2, by decide⟩ : B)))) := beyondG (D (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDG_RE

theorem fail_LDDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D (L t)))) := by
  intro h
  have stop : ¬ G (S (D (D (L (⟨3, by decide⟩ : B))))) (D (D (L (⟨3, by decide⟩ : B)))) := beyondG (D (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDG_RO

theorem fail_LDDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (D (L t)))) := by
  intro h
  have stop : ¬ G (S (D (D (L (⟨4, by decide⟩ : B))))) (D (D (L (⟨4, by decide⟩ : B)))) := beyondG (D (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDG_EWC

theorem fail_LDDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D (L t)))) := by
  intro h
  have stop : ¬ G (S (D (D (L (⟨9, by decide⟩ : B))))) (D (D (L (⟨9, by decide⟩ : B)))) := beyondG (D (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDG_OWC

theorem fail_LDDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D (L t)))) := by
  intro h
  have stop : ¬ H (S (D (D (L (⟨2, by decide⟩ : B))))) (D (D (L (⟨2, by decide⟩ : B)))) := beyondH (D (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDH_RE

theorem fail_LDDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D (L t)))) := by
  intro h
  have stop : ¬ H (S (D (D (L (⟨3, by decide⟩ : B))))) (D (D (L (⟨3, by decide⟩ : B)))) := beyondH (D (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDH_RO

theorem fail_LDDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (D (L t)))) := by
  intro h
  have stop : ¬ H (S (D (D (L (⟨4, by decide⟩ : B))))) (D (D (L (⟨4, by decide⟩ : B)))) := beyondH (D (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDH_EWC

theorem fail_LDDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D (L t)))) := by
  intro h
  have stop : ¬ H (S (D (D (L (⟨9, by decide⟩ : B))))) (D (D (L (⟨9, by decide⟩ : B)))) := beyondH (D (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDH_OWC

theorem fail_LDDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D (L t)))) := by
  intro h
  have stop : ¬ M (S (D (D (L (⟨2, by decide⟩ : B))))) (D (D (L (⟨2, by decide⟩ : B)))) := beyondM (D (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDM_RE

theorem fail_LDDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (D (L t)))) := by
  intro h
  have stop : ¬ M (S (D (D (L (⟨3, by decide⟩ : B))))) (D (D (L (⟨3, by decide⟩ : B)))) := beyondM (D (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDM_RO

theorem fail_LDDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (D (L t)))) := by
  intro h
  have stop : ¬ M (S (D (D (L (⟨4, by decide⟩ : B))))) (D (D (L (⟨4, by decide⟩ : B)))) := beyondM (D (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDM_EWC

theorem fail_LDDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (D (L t)))) := by
  intro h
  have stop : ¬ M (S (D (D (L (⟨9, by decide⟩ : B))))) (D (D (L (⟨9, by decide⟩ : B)))) := beyondM (D (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDM_OWC

theorem fail_LDDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDX_GMRE

theorem fail_LDDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDX_GHXRO

theorem fail_LDDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDX_GHMEWC

theorem fail_LDDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDX_GHXOWC

theorem fail_LDDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D (L t)))) := by
  intro h
  have stop : ¬ R (D (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDR_GMRE

theorem fail_LDDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D (L t)))) := by
  intro h
  have stop : ¬ R (D (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDR_GHXRO

theorem fail_LDDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D (L t)))) := by
  intro h
  have stop : ¬ R (D (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDR_GHMEWC

theorem fail_LDDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D (L t)))) := by
  intro h
  have stop : ¬ R (D (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDR_GHXOWC

theorem fail_LDDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D (L t)))) := by
  intro h
  have stop : ¬ O (D (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDO_GMRE

theorem fail_LDDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D (L t)))) := by
  intro h
  have stop : ¬ O (D (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDO_GHXRO

theorem fail_LDDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D (L t)))) := by
  intro h
  have stop : ¬ O (D (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDO_GHMEWC

theorem fail_LDDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D (L t)))) := by
  intro h
  have stop : ¬ O (D (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDO_GHXOWC

theorem fail_LDDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (D (L t)))) := by
  intro h
  have stop : ¬ W (D (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDDW_GMRE

theorem fail_LDDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (D (L t)))) := by
  intro h
  have stop : ¬ W (D (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDD_3]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDDW_GHXRO

theorem fail_LDDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (D (L t)))) := by
  intro h
  have stop : ¬ W (D (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDD_4]
    exact nonsquare (⟨48, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDDW_GHMEWC

theorem fail_LDDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (D (L t)))) := by
  intro h
  have stop : ¬ W (D (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDD_9]
    exact nonsquare (⟨10080, by decide⟩ : B) 100 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDDW_GHXOWC

theorem fail_LDQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (L (⟨2, by decide⟩ : B))))) (Q (D (L (⟨2, by decide⟩ : B)))) := beyondG (Q (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDQG_RE

theorem fail_LDQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (L (⟨3, by decide⟩ : B))))) (Q (D (L (⟨3, by decide⟩ : B)))) := beyondG (Q (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDQG_RO

theorem fail_LDQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (L (⟨4, by decide⟩ : B))))) (Q (D (L (⟨4, by decide⟩ : B)))) := beyondG (Q (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDQG_EWC

theorem fail_LDQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (L (⟨9, by decide⟩ : B))))) (Q (D (L (⟨9, by decide⟩ : B)))) := beyondG (Q (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDQG_OWC

theorem fail_LDQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (L (⟨2, by decide⟩ : B))))) (Q (D (L (⟨2, by decide⟩ : B)))) := beyondH (Q (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDQH_RE

theorem fail_LDQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (L (⟨3, by decide⟩ : B))))) (Q (D (L (⟨3, by decide⟩ : B)))) := beyondH (Q (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDQH_RO

theorem fail_LDQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (L (⟨4, by decide⟩ : B))))) (Q (D (L (⟨4, by decide⟩ : B)))) := beyondH (Q (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDQH_EWC

theorem fail_LDQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (L (⟨9, by decide⟩ : B))))) (Q (D (L (⟨9, by decide⟩ : B)))) := beyondH (Q (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDQH_OWC

theorem fail_LDQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (L (⟨2, by decide⟩ : B))))) (Q (D (L (⟨2, by decide⟩ : B)))) := beyondM (Q (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDQM_RE

theorem fail_LDQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (D (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (L (⟨3, by decide⟩ : B))))) (Q (D (L (⟨3, by decide⟩ : B)))) := beyondM (Q (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDQM_RO

theorem fail_LDQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (D (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (L (⟨4, by decide⟩ : B))))) (Q (D (L (⟨4, by decide⟩ : B)))) := beyondM (Q (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDQM_EWC

theorem fail_LDQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (D (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (L (⟨9, by decide⟩ : B))))) (Q (D (L (⟨9, by decide⟩ : B)))) := beyondM (Q (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDQM_OWC

theorem fail_LDQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDQX_GMRE

theorem fail_LDQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDQX_GHXRO

theorem fail_LDQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDQX_GHMEWC

theorem fail_LDQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDQX_GHXOWC

theorem fail_LDQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D (L t)))) := by
  intro h
  have stop : ¬ R (Q (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDQR_GMRE

theorem fail_LDQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D (L t)))) := by
  intro h
  have stop : ¬ R (Q (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDQR_GHXRO

theorem fail_LDQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D (L t)))) := by
  intro h
  have stop : ¬ R (Q (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDQR_GHMEWC

theorem fail_LDQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D (L t)))) := by
  intro h
  have stop : ¬ R (Q (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDQR_GHXOWC

theorem fail_LDQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D (L t)))) := by
  intro h
  have stop : ¬ O (Q (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDQO_GMRE

theorem fail_LDQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D (L t)))) := by
  intro h
  have stop : ¬ O (Q (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDQO_GHXRO

theorem fail_LDQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D (L t)))) := by
  intro h
  have stop : ¬ O (Q (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDQO_GHMEWC

theorem fail_LDQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D (L t)))) := by
  intro h
  have stop : ¬ O (Q (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDQO_GHXOWC

theorem fail_LDFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D (L t)))) := by
  intro h
  have stop : ¬ G (S (F (D (L (⟨2, by decide⟩ : B))))) (F (D (L (⟨2, by decide⟩ : B)))) := beyondG (F (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFG_RE

theorem fail_LDFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D (L t)))) := by
  intro h
  have stop : ¬ G (S (F (D (L (⟨3, by decide⟩ : B))))) (F (D (L (⟨3, by decide⟩ : B)))) := beyondG (F (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFG_RO

theorem fail_LDFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D (L t)))) := by
  intro h
  have stop : ¬ G (S (F (D (L (⟨4, by decide⟩ : B))))) (F (D (L (⟨4, by decide⟩ : B)))) := beyondG (F (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFG_EWC

theorem fail_LDFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D (L t)))) := by
  intro h
  have stop : ¬ G (S (F (D (L (⟨9, by decide⟩ : B))))) (F (D (L (⟨9, by decide⟩ : B)))) := beyondG (F (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDFG_OWC

theorem fail_LDFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D (L t)))) := by
  intro h
  have stop : ¬ H (S (F (D (L (⟨2, by decide⟩ : B))))) (F (D (L (⟨2, by decide⟩ : B)))) := beyondH (F (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFH_RE

theorem fail_LDFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D (L t)))) := by
  intro h
  have stop : ¬ H (S (F (D (L (⟨3, by decide⟩ : B))))) (F (D (L (⟨3, by decide⟩ : B)))) := beyondH (F (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFH_RO

theorem fail_LDFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D (L t)))) := by
  intro h
  have stop : ¬ H (S (F (D (L (⟨4, by decide⟩ : B))))) (F (D (L (⟨4, by decide⟩ : B)))) := beyondH (F (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFH_EWC

theorem fail_LDFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D (L t)))) := by
  intro h
  have stop : ¬ H (S (F (D (L (⟨9, by decide⟩ : B))))) (F (D (L (⟨9, by decide⟩ : B)))) := beyondH (F (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDFH_OWC

theorem fail_LDFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D (L t)))) := by
  intro h
  have stop : ¬ M (S (F (D (L (⟨2, by decide⟩ : B))))) (F (D (L (⟨2, by decide⟩ : B)))) := beyondM (F (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFM_RE

theorem fail_LDFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D (L t)))) := by
  intro h
  have stop : ¬ M (S (F (D (L (⟨3, by decide⟩ : B))))) (F (D (L (⟨3, by decide⟩ : B)))) := beyondM (F (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFM_RO

theorem fail_LDFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (D (L t)))) := by
  intro h
  have stop : ¬ M (S (F (D (L (⟨4, by decide⟩ : B))))) (F (D (L (⟨4, by decide⟩ : B)))) := beyondM (F (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFM_EWC

theorem fail_LDFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (D (L t)))) := by
  intro h
  have stop : ¬ M (S (F (D (L (⟨9, by decide⟩ : B))))) (F (D (L (⟨9, by decide⟩ : B)))) := beyondM (F (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDFM_OWC

theorem fail_LDFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFX_GMRE

theorem fail_LDFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFX_GHXRO

theorem fail_LDFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFX_GHMEWC

theorem fail_LDFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (D (L t)))) := by
  intro h
  have stop : ¬ X (S (F (D (L (⟨9, by decide⟩ : B))))) (F (D (L (⟨9, by decide⟩ : B)))) := beyondX (F (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDFX_OWC

theorem fail_LDFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D (L t)))) := by
  intro h
  have stop : ¬ R (F (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFR_GMRE

theorem fail_LDFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D (L t)))) := by
  intro h
  have stop : ¬ R (F (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFR_GHXRO

theorem fail_LDFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D (L t)))) := by
  intro h
  have stop : ¬ R (F (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFR_GHMEWC

theorem fail_LDFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D (L t)))) := by
  intro h
  have stop : ¬ O (F (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFO_GMRE

theorem fail_LDFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D (L t)))) := by
  intro h
  have stop : ¬ O (F (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFO_GHXRO

theorem fail_LDFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D (L t)))) := by
  intro h
  have stop : ¬ O (F (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFO_GHMEWC

theorem fail_LDFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D (L t)))) := by
  intro h
  have stop : ¬ W (F (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDFW_GMRE

theorem fail_LDFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D (L t)))) := by
  intro h
  have stop : ¬ W (F (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDF_3]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDFW_GHXRO

theorem fail_LDFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D (L t)))) := by
  intro h
  have stop : ¬ W (F (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDF_4]
    exact nonsquare (⟨620448401733239439360000, by decide⟩ : B) 787685471322 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDFW_GHMEWC

theorem fail_LDLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D (L t)))) := by
  intro h
  have stop : ¬ G (S (L (D (L (⟨2, by decide⟩ : B))))) (L (D (L (⟨2, by decide⟩ : B)))) := beyondG (L (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLG_RE

theorem fail_LDLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D (L t)))) := by
  intro h
  have stop : ¬ G (S (L (D (L (⟨3, by decide⟩ : B))))) (L (D (L (⟨3, by decide⟩ : B)))) := beyondG (L (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLG_RO

theorem fail_LDLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D (L t)))) := by
  intro h
  have stop : ¬ G (S (L (D (L (⟨4, by decide⟩ : B))))) (L (D (L (⟨4, by decide⟩ : B)))) := beyondG (L (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLG_EWC

theorem fail_LDLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D (L t)))) := by
  intro h
  have stop : ¬ G (S (L (D (L (⟨9, by decide⟩ : B))))) (L (D (L (⟨9, by decide⟩ : B)))) := beyondG (L (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDLG_OWC

theorem fail_LDLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D (L t)))) := by
  intro h
  have stop : ¬ H (S (L (D (L (⟨2, by decide⟩ : B))))) (L (D (L (⟨2, by decide⟩ : B)))) := beyondH (L (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLH_RE

theorem fail_LDLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D (L t)))) := by
  intro h
  have stop : ¬ H (S (L (D (L (⟨3, by decide⟩ : B))))) (L (D (L (⟨3, by decide⟩ : B)))) := beyondH (L (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLH_RO

theorem fail_LDLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D (L t)))) := by
  intro h
  have stop : ¬ H (S (L (D (L (⟨4, by decide⟩ : B))))) (L (D (L (⟨4, by decide⟩ : B)))) := beyondH (L (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLH_EWC

theorem fail_LDLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D (L t)))) := by
  intro h
  have stop : ¬ H (S (L (D (L (⟨9, by decide⟩ : B))))) (L (D (L (⟨9, by decide⟩ : B)))) := beyondH (L (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDLH_OWC

theorem fail_LDLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D (L t)))) := by
  intro h
  have stop : ¬ M (S (L (D (L (⟨2, by decide⟩ : B))))) (L (D (L (⟨2, by decide⟩ : B)))) := beyondM (L (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLM_RE

theorem fail_LDLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D (L t)))) := by
  intro h
  have stop : ¬ M (S (L (D (L (⟨3, by decide⟩ : B))))) (L (D (L (⟨3, by decide⟩ : B)))) := beyondM (L (D (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLM_RO

theorem fail_LDLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (D (L t)))) := by
  intro h
  have stop : ¬ M (S (L (D (L (⟨4, by decide⟩ : B))))) (L (D (L (⟨4, by decide⟩ : B)))) := beyondM (L (D (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLM_EWC

theorem fail_LDLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (D (L t)))) := by
  intro h
  have stop : ¬ M (S (L (D (L (⟨9, by decide⟩ : B))))) (L (D (L (⟨9, by decide⟩ : B)))) := beyondM (L (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDLM_OWC

theorem fail_LDLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLX_GMRE

theorem fail_LDLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLX_GHXRO

theorem fail_LDLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLX_GHMEWC

theorem fail_LDLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (D (L t)))) := by
  intro h
  have stop : ¬ X (S (L (D (L (⟨9, by decide⟩ : B))))) (L (D (L (⟨9, by decide⟩ : B)))) := beyondX (L (D (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDLX_OWC

theorem fail_LDLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D (L t)))) := by
  intro h
  have stop : ¬ R (L (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLR_GMRE

theorem fail_LDLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D (L t)))) := by
  intro h
  have stop : ¬ R (L (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLR_GHXRO

theorem fail_LDLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D (L t)))) := by
  intro h
  have stop : ¬ R (L (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLR_GHMEWC

theorem fail_LDLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D (L t)))) := by
  intro h
  have stop : ¬ O (L (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLO_GMRE

theorem fail_LDLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D (L t)))) := by
  intro h
  have stop : ¬ O (L (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLO_GHXRO

theorem fail_LDLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D (L t)))) := by
  intro h
  have stop : ¬ O (L (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLO_GHMEWC

theorem fail_LDLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D (L t)))) := by
  intro h
  have stop : ¬ W (L (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDLW_GMRE

theorem fail_LDLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D (L t)))) := by
  intro h
  have stop : ¬ W (L (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDL_3]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDLW_GHXRO

theorem fail_LDLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D (L t)))) := by
  intro h
  have stop : ¬ W (L (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDL_4]
    exact nonsquare (⟨5354228880, by decide⟩ : B) 73172 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDLW_GHMEWC

theorem fail_LDPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D (L t)))) := by
  intro h
  have stop : ¬ G (S (P (D (L (⟨2, by decide⟩ : B))))) (P (D (L (⟨2, by decide⟩ : B)))) := beyondG (P (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPG_RE

theorem fail_LDPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LDP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LDPG_GHXRO

theorem fail_LDPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LDP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LDPG_GHXOWC

theorem fail_LDPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LDP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LDPG_GHMEWC

theorem fail_LDPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPH_GMRE

theorem fail_LDPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDPH_GHXRO

theorem fail_LDPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDPH_GHMEWC

theorem fail_LDPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDPH_GHXOWC

theorem fail_LDPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D (L t)))) := by
  intro h
  have stop : ¬ M (S (P (D (L (⟨2, by decide⟩ : B))))) (P (D (L (⟨2, by decide⟩ : B)))) := beyondM (P (D (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPM_RE

theorem fail_LDPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LDP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LDPM_GHXRO

theorem fail_LDPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LDP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LDPM_GHXOWC

theorem fail_LDPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LDP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LDPM_GHMEWC

theorem fail_LDPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPX_GMRE

theorem fail_LDPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDPX_GHXRO

theorem fail_LDPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDPX_GHMEWC

theorem fail_LDPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDPX_GHXOWC

theorem fail_LDPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D (L t)))) := by
  intro h
  have stop : ¬ O (P (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPO_GMRE

theorem fail_LDPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D (L t)))) := by
  intro h
  have stop : ¬ O (P (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDPO_GHXRO

theorem fail_LDPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D (L t)))) := by
  intro h
  have stop : ¬ O (P (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDPO_GHMEWC

theorem fail_LDPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D (L t)))) := by
  intro h
  have stop : ¬ O (P (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDPO_GHXOWC

theorem fail_LDPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D (L t)))) := by
  intro h
  have stop : ¬ W (P (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPW_GMRE

theorem fail_LDPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D (L t)))) := by
  intro h
  have stop : ¬ W (P (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDPW_GHXRO

theorem fail_LDPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D (L t)))) := by
  intro h
  have stop : ¬ W (P (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDPW_GHMEWC

theorem fail_LDPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D (L t)))) := by
  intro h
  have stop : ¬ W (P (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDPW_GHXOWC

theorem fail_LDPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D (L t)))) := by
  intro h
  have stop : ¬ C (P (D (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LDP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LDPC_GMRE

theorem fail_LDPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D (L t)))) := by
  intro h
  have stop : ¬ C (P (D (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LDP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LDPC_GHXRO

theorem fail_LDPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D (L t)))) := by
  intro h
  have stop : ¬ C (P (D (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LDP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LDPC_GHMEWC

theorem fail_LDPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D (L t)))) := by
  intro h
  have stop : ¬ C (P (D (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LDP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LDPC_GHXOWC

theorem fail_LQSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (L (⟨2, by decide⟩ : B))))) (S (Q (L (⟨2, by decide⟩ : B)))) := beyondG (S (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSG_RE

theorem fail_LQSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (L (⟨3, by decide⟩ : B))))) (S (Q (L (⟨3, by decide⟩ : B)))) := beyondG (S (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSG_RO

theorem fail_LQSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (L (⟨4, by decide⟩ : B))))) (S (Q (L (⟨4, by decide⟩ : B)))) := beyondG (S (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSG_EWC

theorem fail_LQSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (L (⟨9, by decide⟩ : B))))) (S (Q (L (⟨9, by decide⟩ : B)))) := beyondG (S (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSG_OWC

theorem fail_LQSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (L (⟨2, by decide⟩ : B))))) (S (Q (L (⟨2, by decide⟩ : B)))) := beyondH (S (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSH_RE

theorem fail_LQSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (L (⟨3, by decide⟩ : B))))) (S (Q (L (⟨3, by decide⟩ : B)))) := beyondH (S (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSH_RO

theorem fail_LQSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (L (⟨4, by decide⟩ : B))))) (S (Q (L (⟨4, by decide⟩ : B)))) := beyondH (S (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSH_EWC

theorem fail_LQSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (L (⟨9, by decide⟩ : B))))) (S (Q (L (⟨9, by decide⟩ : B)))) := beyondH (S (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSH_OWC

theorem fail_LQSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSM_GMRE

theorem fail_LQSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 37) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSM_GHXRO

theorem fail_LQSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 145) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSM_GHMEWC

theorem fail_LQSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 6350401) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSM_GHXOWC

theorem fail_LQSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (L (⟨2, by decide⟩ : B))))) (S (Q (L (⟨2, by decide⟩ : B)))) := beyondX (S (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSX_RE

theorem fail_LQSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (L (⟨3, by decide⟩ : B))))) (S (Q (L (⟨3, by decide⟩ : B)))) := beyondX (S (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSX_RO

theorem fail_LQSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (L (⟨4, by decide⟩ : B))))) (S (Q (L (⟨4, by decide⟩ : B)))) := beyondX (S (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSX_EWC

theorem fail_LQSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (L (⟨9, by decide⟩ : B))))) (S (Q (L (⟨9, by decide⟩ : B)))) := beyondX (S (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSX_OWC

theorem fail_LQSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (Q (L t)))) := by
  intro h
  have stop : ¬ R (S (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQS_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSR_GHMEWC

theorem fail_LQSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q (L t)))) := by
  intro h
  have stop : ¬ R (S (Q (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LQS_5]
    exact fun h => incompatible h ⟨13, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_2_5 srcL_H_2_5 srcL_X_2_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LQSR_GHXRO

theorem fail_LQSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q (L t)))) := by
  intro h
  have stop : ¬ R (S (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQS_9]
    exact fun h => incompatible h ⟨17, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSR_GHXOWC

theorem fail_LQSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (Q (L t)))) := by
  intro h
  have stop : ¬ E (S (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSE_GMRE

theorem fail_LQSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (Q (L t)))) := by
  intro h
  have stop : ¬ E (S (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSE_GHXRO

theorem fail_LQSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (Q (L t)))) := by
  intro h
  have stop : ¬ E (S (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSE_GHMEWC

theorem fail_LQSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (Q (L t)))) := by
  intro h
  have stop : ¬ E (S (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSE_GHXOWC

theorem fail_LQSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q (L t)))) := by
  intro h
  have stop : ¬ W (S (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSW_GMRE

theorem fail_LQSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q (L t)))) := by
  intro h
  have stop : ¬ W (S (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQS_3]
    exact nonsquare (⟨37, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSW_GHXRO

theorem fail_LQSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q (L t)))) := by
  intro h
  have stop : ¬ W (S (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQS_4]
    exact nonsquare (⟨145, by decide⟩ : B) 12 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQSW_GHMEWC

theorem fail_LQSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q (L t)))) := by
  intro h
  have stop : ¬ W (S (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQS_9]
    exact nonsquare (⟨6350401, by decide⟩ : B) 2520 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQSW_GHXOWC

theorem fail_LQSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (Q (L t)))) := by
  intro h
  have stop : ¬ C (S (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQSC_GMRE

theorem fail_LQSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (Q (L t)))) := by
  intro h
  have stop : ¬ C (S (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQS_3]
    exact fun h => incompatible (show R (⟨37, by decide⟩ : B) from primeCert 37 5 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQSC_GHXRO

theorem fail_LQDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (L (⟨2, by decide⟩ : B))))) (D (Q (L (⟨2, by decide⟩ : B)))) := beyondG (D (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDG_RE

theorem fail_LQDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (L (⟨3, by decide⟩ : B))))) (D (Q (L (⟨3, by decide⟩ : B)))) := beyondG (D (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDG_RO

theorem fail_LQDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (L (⟨4, by decide⟩ : B))))) (D (Q (L (⟨4, by decide⟩ : B)))) := beyondG (D (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDG_EWC

theorem fail_LQDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (L (⟨9, by decide⟩ : B))))) (D (Q (L (⟨9, by decide⟩ : B)))) := beyondG (D (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDG_OWC

theorem fail_LQDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (L (⟨2, by decide⟩ : B))))) (D (Q (L (⟨2, by decide⟩ : B)))) := beyondH (D (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDH_RE

theorem fail_LQDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (L (⟨3, by decide⟩ : B))))) (D (Q (L (⟨3, by decide⟩ : B)))) := beyondH (D (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDH_RO

theorem fail_LQDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (L (⟨4, by decide⟩ : B))))) (D (Q (L (⟨4, by decide⟩ : B)))) := beyondH (D (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDH_EWC

theorem fail_LQDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (L (⟨9, by decide⟩ : B))))) (D (Q (L (⟨9, by decide⟩ : B)))) := beyondH (D (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDH_OWC

theorem fail_LQDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (L (⟨2, by decide⟩ : B))))) (D (Q (L (⟨2, by decide⟩ : B)))) := beyondM (D (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDM_RE

theorem fail_LQDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (L (⟨3, by decide⟩ : B))))) (D (Q (L (⟨3, by decide⟩ : B)))) := beyondM (D (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDM_RO

theorem fail_LQDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (L (⟨4, by decide⟩ : B))))) (D (Q (L (⟨4, by decide⟩ : B)))) := beyondM (D (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDM_EWC

theorem fail_LQDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (L (⟨9, by decide⟩ : B))))) (D (Q (L (⟨9, by decide⟩ : B)))) := beyondM (D (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDM_OWC

theorem fail_LQDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDX_GMRE

theorem fail_LQDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDX_GHXRO

theorem fail_LQDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDX_GHMEWC

theorem fail_LQDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDX_GHXOWC

theorem fail_LQDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q (L t)))) := by
  intro h
  have stop : ¬ R (D (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDR_GMRE

theorem fail_LQDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q (L t)))) := by
  intro h
  have stop : ¬ R (D (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDR_GHXRO

theorem fail_LQDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q (L t)))) := by
  intro h
  have stop : ¬ R (D (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDR_GHMEWC

theorem fail_LQDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q (L t)))) := by
  intro h
  have stop : ¬ R (D (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDR_GHXOWC

theorem fail_LQDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q (L t)))) := by
  intro h
  have stop : ¬ O (D (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDO_GMRE

theorem fail_LQDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q (L t)))) := by
  intro h
  have stop : ¬ O (D (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDO_GHXRO

theorem fail_LQDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q (L t)))) := by
  intro h
  have stop : ¬ O (D (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDO_GHMEWC

theorem fail_LQDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q (L t)))) := by
  intro h
  have stop : ¬ O (D (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDO_GHXOWC

theorem fail_LQDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q (L t)))) := by
  intro h
  have stop : ¬ W (D (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQDW_GMRE

theorem fail_LQDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q (L t)))) := by
  intro h
  have stop : ¬ W (D (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQD_3]
    exact nonsquare (⟨72, by decide⟩ : B) 8 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQDW_GHXRO

theorem fail_LQDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q (L t)))) := by
  intro h
  have stop : ¬ W (D (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQD_4]
    exact nonsquare (⟨288, by decide⟩ : B) 16 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQDW_GHMEWC

theorem fail_LQDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q (L t)))) := by
  intro h
  have stop : ¬ W (D (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQD_9]
    exact nonsquare (⟨12700800, by decide⟩ : B) 3563 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQDW_GHXOWC

theorem fail_LQQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (L (⟨2, by decide⟩ : B))))) (Q (Q (L (⟨2, by decide⟩ : B)))) := beyondG (Q (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQQG_RE

theorem fail_LQQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (L (⟨3, by decide⟩ : B))))) (Q (Q (L (⟨3, by decide⟩ : B)))) := beyondG (Q (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQQG_RO

theorem fail_LQQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (L (⟨4, by decide⟩ : B))))) (Q (Q (L (⟨4, by decide⟩ : B)))) := beyondG (Q (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQQG_EWC

theorem fail_LQQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (L (⟨9, by decide⟩ : B))))) (Q (Q (L (⟨9, by decide⟩ : B)))) := beyondG (Q (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQQG_OWC

theorem fail_LQQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (L (⟨2, by decide⟩ : B))))) (Q (Q (L (⟨2, by decide⟩ : B)))) := beyondH (Q (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQQH_RE

theorem fail_LQQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (L (⟨3, by decide⟩ : B))))) (Q (Q (L (⟨3, by decide⟩ : B)))) := beyondH (Q (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQQH_RO

theorem fail_LQQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (L (⟨4, by decide⟩ : B))))) (Q (Q (L (⟨4, by decide⟩ : B)))) := beyondH (Q (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQQH_EWC

theorem fail_LQQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (L (⟨9, by decide⟩ : B))))) (Q (Q (L (⟨9, by decide⟩ : B)))) := beyondH (Q (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQQH_OWC

theorem fail_LQQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (L (⟨2, by decide⟩ : B))))) (Q (Q (L (⟨2, by decide⟩ : B)))) := beyondM (Q (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQQM_RE

theorem fail_LQQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (L (⟨3, by decide⟩ : B))))) (Q (Q (L (⟨3, by decide⟩ : B)))) := beyondM (Q (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQQM_RO

theorem fail_LQQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (L (⟨4, by decide⟩ : B))))) (Q (Q (L (⟨4, by decide⟩ : B)))) := beyondM (Q (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQQM_EWC

theorem fail_LQQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (L (⟨9, by decide⟩ : B))))) (Q (Q (L (⟨9, by decide⟩ : B)))) := beyondM (Q (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQQM_OWC

theorem fail_LQQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQQX_GMRE

theorem fail_LQQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQQX_GHXRO

theorem fail_LQQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQQX_GHMEWC

theorem fail_LQQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQQX_GHXOWC

theorem fail_LQQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q (L t)))) := by
  intro h
  have stop : ¬ R (Q (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQQR_GMRE

theorem fail_LQQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q (L t)))) := by
  intro h
  have stop : ¬ R (Q (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQQR_GHXRO

theorem fail_LQQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q (L t)))) := by
  intro h
  have stop : ¬ R (Q (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQQR_GHMEWC

theorem fail_LQQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q (L t)))) := by
  intro h
  have stop : ¬ R (Q (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQQR_GHXOWC

theorem fail_LQQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (Q (L t)))) := by
  intro h
  have stop : ¬ O (Q (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQQO_GMRE

theorem fail_LQQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (Q (L t)))) := by
  intro h
  have stop : ¬ O (Q (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQQO_GHXRO

theorem fail_LQQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (Q (L t)))) := by
  intro h
  have stop : ¬ O (Q (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQQO_GHMEWC

theorem fail_LQQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (Q (L t)))) := by
  intro h
  have stop : ¬ O (Q (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQQO_GHXOWC

theorem fail_LQFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (L (⟨2, by decide⟩ : B))))) (F (Q (L (⟨2, by decide⟩ : B)))) := beyondG (F (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFG_RE

theorem fail_LQFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (L (⟨3, by decide⟩ : B))))) (F (Q (L (⟨3, by decide⟩ : B)))) := beyondG (F (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFG_RO

theorem fail_LQFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (L (⟨4, by decide⟩ : B))))) (F (Q (L (⟨4, by decide⟩ : B)))) := beyondG (F (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQFG_EWC

theorem fail_LQFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (L (⟨9, by decide⟩ : B))))) (F (Q (L (⟨9, by decide⟩ : B)))) := beyondG (F (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQFG_OWC

theorem fail_LQFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (L (⟨2, by decide⟩ : B))))) (F (Q (L (⟨2, by decide⟩ : B)))) := beyondH (F (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFH_RE

theorem fail_LQFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (L (⟨3, by decide⟩ : B))))) (F (Q (L (⟨3, by decide⟩ : B)))) := beyondH (F (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFH_RO

theorem fail_LQFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (L (⟨4, by decide⟩ : B))))) (F (Q (L (⟨4, by decide⟩ : B)))) := beyondH (F (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQFH_EWC

theorem fail_LQFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (L (⟨9, by decide⟩ : B))))) (F (Q (L (⟨9, by decide⟩ : B)))) := beyondH (F (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQFH_OWC

theorem fail_LQFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (L (⟨2, by decide⟩ : B))))) (F (Q (L (⟨2, by decide⟩ : B)))) := beyondM (F (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFM_RE

theorem fail_LQFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (L (⟨3, by decide⟩ : B))))) (F (Q (L (⟨3, by decide⟩ : B)))) := beyondM (F (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFM_RO

theorem fail_LQFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (L (⟨4, by decide⟩ : B))))) (F (Q (L (⟨4, by decide⟩ : B)))) := beyondM (F (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQFM_EWC

theorem fail_LQFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (L (⟨9, by decide⟩ : B))))) (F (Q (L (⟨9, by decide⟩ : B)))) := beyondM (F (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQFM_OWC

theorem fail_LQFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFX_GMRE

theorem fail_LQFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFX_GHXRO

theorem fail_LQFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (L (⟨4, by decide⟩ : B))))) (F (Q (L (⟨4, by decide⟩ : B)))) := beyondX (F (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQFX_EWC

theorem fail_LQFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (L (⟨9, by decide⟩ : B))))) (F (Q (L (⟨9, by decide⟩ : B)))) := beyondX (F (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQFX_OWC

theorem fail_LQFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q (L t)))) := by
  intro h
  have stop : ¬ R (F (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFR_GMRE

theorem fail_LQFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q (L t)))) := by
  intro h
  have stop : ¬ R (F (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFR_GHXRO

theorem fail_LQFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q (L t)))) := by
  intro h
  have stop : ¬ O (F (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFO_GMRE

theorem fail_LQFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q (L t)))) := by
  intro h
  have stop : ¬ O (F (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFO_GHXRO

theorem fail_LQFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q (L t)))) := by
  intro h
  have stop : ¬ W (F (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQFW_GMRE

theorem fail_LQFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q (L t)))) := by
  intro h
  have stop : ¬ W (F (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQF_3]
    exact nonsquare (⟨371993326789901217467999448150835200000000, by decide⟩ : B) 609912556675054213027 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQFW_GHXRO

theorem fail_LQLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (L (⟨2, by decide⟩ : B))))) (L (Q (L (⟨2, by decide⟩ : B)))) := beyondG (L (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLG_RE

theorem fail_LQLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (L (⟨3, by decide⟩ : B))))) (L (Q (L (⟨3, by decide⟩ : B)))) := beyondG (L (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLG_RO

theorem fail_LQLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (L (⟨4, by decide⟩ : B))))) (L (Q (L (⟨4, by decide⟩ : B)))) := beyondG (L (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQLG_EWC

theorem fail_LQLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (L (⟨9, by decide⟩ : B))))) (L (Q (L (⟨9, by decide⟩ : B)))) := beyondG (L (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQLG_OWC

theorem fail_LQLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (L (⟨2, by decide⟩ : B))))) (L (Q (L (⟨2, by decide⟩ : B)))) := beyondH (L (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLH_RE

theorem fail_LQLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (L (⟨3, by decide⟩ : B))))) (L (Q (L (⟨3, by decide⟩ : B)))) := beyondH (L (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLH_RO

theorem fail_LQLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (L (⟨4, by decide⟩ : B))))) (L (Q (L (⟨4, by decide⟩ : B)))) := beyondH (L (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQLH_EWC

theorem fail_LQLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q (L t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (L (⟨9, by decide⟩ : B))))) (L (Q (L (⟨9, by decide⟩ : B)))) := beyondH (L (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQLH_OWC

theorem fail_LQLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (L (⟨2, by decide⟩ : B))))) (L (Q (L (⟨2, by decide⟩ : B)))) := beyondM (L (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLM_RE

theorem fail_LQLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (L (⟨3, by decide⟩ : B))))) (L (Q (L (⟨3, by decide⟩ : B)))) := beyondM (L (Q (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLM_RO

theorem fail_LQLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (L (⟨4, by decide⟩ : B))))) (L (Q (L (⟨4, by decide⟩ : B)))) := beyondM (L (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQLM_EWC

theorem fail_LQLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (L (⟨9, by decide⟩ : B))))) (L (Q (L (⟨9, by decide⟩ : B)))) := beyondM (L (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQLM_OWC

theorem fail_LQLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLX_GMRE

theorem fail_LQLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLX_GHXRO

theorem fail_LQLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (L (⟨4, by decide⟩ : B))))) (L (Q (L (⟨4, by decide⟩ : B)))) := beyondX (L (Q (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQLX_EWC

theorem fail_LQLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (Q (L t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (L (⟨9, by decide⟩ : B))))) (L (Q (L (⟨9, by decide⟩ : B)))) := beyondX (L (Q (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQLX_OWC

theorem fail_LQLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q (L t)))) := by
  intro h
  have stop : ¬ R (L (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLR_GMRE

theorem fail_LQLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q (L t)))) := by
  intro h
  have stop : ¬ R (L (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLR_GHXRO

theorem fail_LQLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q (L t)))) := by
  intro h
  have stop : ¬ O (L (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLO_GMRE

theorem fail_LQLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q (L t)))) := by
  intro h
  have stop : ¬ O (L (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLO_GHXRO

theorem fail_LQLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q (L t)))) := by
  intro h
  have stop : ¬ W (L (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQLW_GMRE

theorem fail_LQLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q (L t)))) := by
  intro h
  have stop : ¬ W (L (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQL_3]
    exact nonsquare (⟨144403552893600, by decide⟩ : B) 12016802 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQLW_GHXRO

theorem fail_LQPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q (L t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (L (⟨2, by decide⟩ : B))))) (P (Q (L (⟨2, by decide⟩ : B)))) := beyondG (P (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPG_RE

theorem fail_LQPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (Q (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LQP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LQPG_GHXRO

theorem fail_LQPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (Q (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LQP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LQPG_GHXOWC

theorem fail_LQPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (Q (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LQP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LQPG_GHMEWC

theorem fail_LQPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (Q (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPH_GMRE

theorem fail_LQPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (Q (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQPH_GHXRO

theorem fail_LQPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (Q (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQPH_GHMEWC

theorem fail_LQPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (Q (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQPH_GHXOWC

theorem fail_LQPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (Q (L t)))) := by
  intro h
  have stop : ¬ M (S (P (Q (L (⟨2, by decide⟩ : B))))) (P (Q (L (⟨2, by decide⟩ : B)))) := beyondM (P (Q (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPM_RE

theorem fail_LQPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LQP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LQPM_GHXRO

theorem fail_LQPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LQP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LQPM_GHXOWC

theorem fail_LQPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LQP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LQPM_GHMEWC

theorem fail_LQPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPX_GMRE

theorem fail_LQPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQPX_GHXRO

theorem fail_LQPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQPX_GHMEWC

theorem fail_LQPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (Q (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQPX_GHXOWC

theorem fail_LQPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (Q (L t)))) := by
  intro h
  have stop : ¬ O (P (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPO_GMRE

theorem fail_LQPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (Q (L t)))) := by
  intro h
  have stop : ¬ O (P (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQPO_GHXRO

theorem fail_LQPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (Q (L t)))) := by
  intro h
  have stop : ¬ O (P (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQPO_GHMEWC

theorem fail_LQPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (Q (L t)))) := by
  intro h
  have stop : ¬ O (P (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQPO_GHXOWC

theorem fail_LQPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q (L t)))) := by
  intro h
  have stop : ¬ W (P (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPW_GMRE

theorem fail_LQPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q (L t)))) := by
  intro h
  have stop : ¬ W (P (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQPW_GHXRO

theorem fail_LQPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q (L t)))) := by
  intro h
  have stop : ¬ W (P (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQPW_GHMEWC

theorem fail_LQPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q (L t)))) := by
  intro h
  have stop : ¬ W (P (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQPW_GHXOWC

theorem fail_LQPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q (L t)))) := by
  intro h
  have stop : ¬ C (P (Q (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LQP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LQPC_GMRE

theorem fail_LQPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q (L t)))) := by
  intro h
  have stop : ¬ C (P (Q (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LQP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LQPC_GHXRO

theorem fail_LQPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q (L t)))) := by
  intro h
  have stop : ¬ C (P (Q (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LQP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LQPC_GHMEWC

theorem fail_LQPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q (L t)))) := by
  intro h
  have stop : ¬ C (P (Q (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LQP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LQPC_GHXOWC

theorem fail_LFSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F (L t)))) := by
  intro h
  have stop : ¬ G (S (S (F (L (⟨2, by decide⟩ : B))))) (S (F (L (⟨2, by decide⟩ : B)))) := beyondG (S (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSG_RE

theorem fail_LFSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F (L t)))) := by
  intro h
  have stop : ¬ G (S (S (F (L (⟨3, by decide⟩ : B))))) (S (F (L (⟨3, by decide⟩ : B)))) := beyondG (S (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSG_RO

theorem fail_LFSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (F (L t)))) := by
  intro h
  have stop : ¬ G (S (S (F (L (⟨4, by decide⟩ : B))))) (S (F (L (⟨4, by decide⟩ : B)))) := beyondG (S (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSG_EWC

theorem fail_LFSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (F (L t)))) := by
  intro h
  have stop : ¬ G (S (S (F (L (⟨9, by decide⟩ : B))))) (S (F (L (⟨9, by decide⟩ : B)))) := beyondG (S (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFSG_OWC

theorem fail_LFSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F (L t)))) := by
  intro h
  have stop : ¬ H (S (S (F (L (⟨2, by decide⟩ : B))))) (S (F (L (⟨2, by decide⟩ : B)))) := beyondH (S (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSH_RE

theorem fail_LFSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F (L t)))) := by
  intro h
  have stop : ¬ H (S (S (F (L (⟨3, by decide⟩ : B))))) (S (F (L (⟨3, by decide⟩ : B)))) := beyondH (S (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSH_RO

theorem fail_LFSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (F (L t)))) := by
  intro h
  have stop : ¬ H (S (S (F (L (⟨4, by decide⟩ : B))))) (S (F (L (⟨4, by decide⟩ : B)))) := beyondH (S (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSH_EWC

theorem fail_LFSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (F (L t)))) := by
  intro h
  have stop : ¬ H (S (S (F (L (⟨9, by decide⟩ : B))))) (S (F (L (⟨9, by decide⟩ : B)))) := beyondH (S (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFSH_OWC

theorem fail_LFSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSM_GMRE

theorem fail_LFSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 721) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSM_GHXRO

theorem fail_LFSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 479001601) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSM_GHMEWC

theorem fail_LFSM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (S (F (L t)))) := by
  intro h
  have stop : ¬ M (S (S (F (L (⟨9, by decide⟩ : B))))) (S (F (L (⟨9, by decide⟩ : B)))) := beyondM (S (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFSM_OWC

theorem fail_LFSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F (L t)))) := by
  intro h
  have stop : ¬ X (S (S (F (L (⟨2, by decide⟩ : B))))) (S (F (L (⟨2, by decide⟩ : B)))) := beyondX (S (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSX_RE

theorem fail_LFSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F (L t)))) := by
  intro h
  have stop : ¬ X (S (S (F (L (⟨3, by decide⟩ : B))))) (S (F (L (⟨3, by decide⟩ : B)))) := beyondX (S (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSX_RO

theorem fail_LFSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (F (L t)))) := by
  intro h
  have stop : ¬ X (S (S (F (L (⟨4, by decide⟩ : B))))) (S (F (L (⟨4, by decide⟩ : B)))) := beyondX (S (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSX_EWC

theorem fail_LFSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (F (L t)))) := by
  intro h
  have stop : ¬ X (S (S (F (L (⟨9, by decide⟩ : B))))) (S (F (L (⟨9, by decide⟩ : B)))) := beyondX (S (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFSX_OWC

theorem fail_LFSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F (L t)))) := by
  intro h
  have stop : ¬ R (S (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFS_3]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSR_GHXRO

theorem fail_LFSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (F (L t)))) := by
  intro h
  have stop : ¬ R (S (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFS_4]
    exact fun h => incompatible h ⟨13, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSR_GHMEWC

theorem fail_LFSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F (L t)))) := by
  intro h
  have stop : ¬ E (S (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSE_GMRE

theorem fail_LFSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F (L t)))) := by
  intro h
  have stop : ¬ E (S (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSE_GHXRO

theorem fail_LFSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F (L t)))) := by
  intro h
  have stop : ¬ E (S (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSE_GHMEWC

theorem fail_LFSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (F (L t)))) := by
  intro h
  have stop : ¬ W (S (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSW_GMRE

theorem fail_LFSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F (L t)))) := by
  intro h
  have stop : ¬ W (S (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFS_3]
    exact nonsquare (⟨721, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFSW_GHXRO

theorem fail_LFSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F (L t)))) := by
  intro h
  have stop : ¬ W (S (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFS_4]
    exact nonsquare (⟨479001601, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFSW_GHMEWC

theorem fail_LFSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (F (L t)))) := by
  intro h
  have stop : ¬ C (S (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFSC_GMRE

theorem fail_LFDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F (L t)))) := by
  intro h
  have stop : ¬ G (S (D (F (L (⟨2, by decide⟩ : B))))) (D (F (L (⟨2, by decide⟩ : B)))) := beyondG (D (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFDG_RE

theorem fail_LFDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F (L t)))) := by
  intro h
  have stop : ¬ G (S (D (F (L (⟨3, by decide⟩ : B))))) (D (F (L (⟨3, by decide⟩ : B)))) := beyondG (D (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDG_RO

theorem fail_LFDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (F (L t)))) := by
  intro h
  have stop : ¬ G (S (D (F (L (⟨4, by decide⟩ : B))))) (D (F (L (⟨4, by decide⟩ : B)))) := beyondG (D (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDG_EWC

theorem fail_LFDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F (L t)))) := by
  intro h
  have stop : ¬ G (S (D (F (L (⟨9, by decide⟩ : B))))) (D (F (L (⟨9, by decide⟩ : B)))) := beyondG (D (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFDG_OWC

theorem fail_LFDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F (L t)))) := by
  intro h
  have stop : ¬ H (S (D (F (L (⟨2, by decide⟩ : B))))) (D (F (L (⟨2, by decide⟩ : B)))) := beyondH (D (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFDH_RE

theorem fail_LFDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F (L t)))) := by
  intro h
  have stop : ¬ H (S (D (F (L (⟨3, by decide⟩ : B))))) (D (F (L (⟨3, by decide⟩ : B)))) := beyondH (D (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDH_RO

theorem fail_LFDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (F (L t)))) := by
  intro h
  have stop : ¬ H (S (D (F (L (⟨4, by decide⟩ : B))))) (D (F (L (⟨4, by decide⟩ : B)))) := beyondH (D (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDH_EWC

theorem fail_LFDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F (L t)))) := by
  intro h
  have stop : ¬ H (S (D (F (L (⟨9, by decide⟩ : B))))) (D (F (L (⟨9, by decide⟩ : B)))) := beyondH (D (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFDH_OWC

theorem fail_LFDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F (L t)))) := by
  intro h
  have stop : ¬ M (S (D (F (L (⟨2, by decide⟩ : B))))) (D (F (L (⟨2, by decide⟩ : B)))) := beyondM (D (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFDM_RE

theorem fail_LFDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F (L t)))) := by
  intro h
  have stop : ¬ M (S (D (F (L (⟨3, by decide⟩ : B))))) (D (F (L (⟨3, by decide⟩ : B)))) := beyondM (D (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDM_RO

theorem fail_LFDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (F (L t)))) := by
  intro h
  have stop : ¬ M (S (D (F (L (⟨4, by decide⟩ : B))))) (D (F (L (⟨4, by decide⟩ : B)))) := beyondM (D (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDM_EWC

theorem fail_LFDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (F (L t)))) := by
  intro h
  have stop : ¬ M (S (D (F (L (⟨9, by decide⟩ : B))))) (D (F (L (⟨9, by decide⟩ : B)))) := beyondM (D (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFDM_OWC

theorem fail_LFDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFDX_GMRE

theorem fail_LFDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDX_GHXRO

theorem fail_LFDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDX_GHMEWC

theorem fail_LFDX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (D (F (L t)))) := by
  intro h
  have stop : ¬ X (S (D (F (L (⟨9, by decide⟩ : B))))) (D (F (L (⟨9, by decide⟩ : B)))) := beyondX (D (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFDX_OWC

theorem fail_LFDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F (L t)))) := by
  intro h
  have stop : ¬ R (D (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFDR_GMRE

theorem fail_LFDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F (L t)))) := by
  intro h
  have stop : ¬ R (D (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDR_GHXRO

theorem fail_LFDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F (L t)))) := by
  intro h
  have stop : ¬ R (D (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDR_GHMEWC

theorem fail_LFDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F (L t)))) := by
  intro h
  have stop : ¬ O (D (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFDO_GMRE

theorem fail_LFDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F (L t)))) := by
  intro h
  have stop : ¬ O (D (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDO_GHXRO

theorem fail_LFDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F (L t)))) := by
  intro h
  have stop : ¬ O (D (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDO_GHMEWC

theorem fail_LFDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F (L t)))) := by
  intro h
  have stop : ¬ W (D (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFD_3]
    exact nonsquare (⟨1440, by decide⟩ : B) 37 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFDW_GHXRO

theorem fail_LFDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (F (L t)))) := by
  intro h
  have stop : ¬ W (D (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFD_4]
    exact nonsquare (⟨958003200, by decide⟩ : B) 30951 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFDW_GHMEWC

theorem fail_LFQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (L (⟨2, by decide⟩ : B))))) (Q (F (L (⟨2, by decide⟩ : B)))) := beyondG (Q (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFQG_RE

theorem fail_LFQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (L (⟨3, by decide⟩ : B))))) (Q (F (L (⟨3, by decide⟩ : B)))) := beyondG (Q (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFQG_RO

theorem fail_LFQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (F (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (L (⟨4, by decide⟩ : B))))) (Q (F (L (⟨4, by decide⟩ : B)))) := beyondG (Q (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFQG_EWC

theorem fail_LFQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (L (⟨9, by decide⟩ : B))))) (Q (F (L (⟨9, by decide⟩ : B)))) := beyondG (Q (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFQG_OWC

theorem fail_LFQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (L (⟨2, by decide⟩ : B))))) (Q (F (L (⟨2, by decide⟩ : B)))) := beyondH (Q (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFQH_RE

theorem fail_LFQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (L (⟨3, by decide⟩ : B))))) (Q (F (L (⟨3, by decide⟩ : B)))) := beyondH (Q (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFQH_RO

theorem fail_LFQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (F (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (L (⟨4, by decide⟩ : B))))) (Q (F (L (⟨4, by decide⟩ : B)))) := beyondH (Q (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFQH_EWC

theorem fail_LFQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (L (⟨9, by decide⟩ : B))))) (Q (F (L (⟨9, by decide⟩ : B)))) := beyondH (Q (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFQH_OWC

theorem fail_LFQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (L (⟨2, by decide⟩ : B))))) (Q (F (L (⟨2, by decide⟩ : B)))) := beyondM (Q (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFQM_RE

theorem fail_LFQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (L (⟨3, by decide⟩ : B))))) (Q (F (L (⟨3, by decide⟩ : B)))) := beyondM (Q (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFQM_RO

theorem fail_LFQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (F (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (L (⟨4, by decide⟩ : B))))) (Q (F (L (⟨4, by decide⟩ : B)))) := beyondM (Q (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFQM_EWC

theorem fail_LFQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (F (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (L (⟨9, by decide⟩ : B))))) (Q (F (L (⟨9, by decide⟩ : B)))) := beyondM (Q (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFQM_OWC

theorem fail_LFQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFQX_GMRE

theorem fail_LFQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFQX_GHXRO

theorem fail_LFQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFQX_GHMEWC

theorem fail_LFQX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (Q (F (L t)))) := by
  intro h
  have stop : ¬ X (S (Q (F (L (⟨9, by decide⟩ : B))))) (Q (F (L (⟨9, by decide⟩ : B)))) := beyondX (Q (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFQX_OWC

theorem fail_LFQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F (L t)))) := by
  intro h
  have stop : ¬ R (Q (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFQR_GMRE

theorem fail_LFQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F (L t)))) := by
  intro h
  have stop : ¬ R (Q (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFQR_GHXRO

theorem fail_LFQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F (L t)))) := by
  intro h
  have stop : ¬ R (Q (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFQR_GHMEWC

theorem fail_LFQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F (L t)))) := by
  intro h
  have stop : ¬ O (Q (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFQO_GMRE

theorem fail_LFQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F (L t)))) := by
  intro h
  have stop : ¬ O (Q (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFQO_GHXRO

theorem fail_LFQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F (L t)))) := by
  intro h
  have stop : ¬ O (Q (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFQO_GHMEWC

theorem fail_LFFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F (L t)))) := by
  intro h
  have stop : ¬ G (S (F (F (L (⟨2, by decide⟩ : B))))) (F (F (L (⟨2, by decide⟩ : B)))) := beyondG (F (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFG_RE

theorem fail_LFFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F (L t)))) := by
  intro h
  have stop : ¬ G (S (F (F (L (⟨3, by decide⟩ : B))))) (F (F (L (⟨3, by decide⟩ : B)))) := beyondG (F (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFFG_RO

theorem fail_LFFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (F (L t)))) := by
  intro h
  have stop : ¬ G (S (F (F (L (⟨4, by decide⟩ : B))))) (F (F (L (⟨4, by decide⟩ : B)))) := beyondG (F (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFFG_EWC

theorem fail_LFFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F (L t)))) := by
  intro h
  have stop : ¬ G (S (F (F (L (⟨9, by decide⟩ : B))))) (F (F (L (⟨9, by decide⟩ : B)))) := beyondG (F (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFFG_OWC

theorem fail_LFFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (F (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFH_GMRE

theorem fail_LFFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F (L t)))) := by
  intro h
  have stop : ¬ H (S (F (F (L (⟨3, by decide⟩ : B))))) (F (F (L (⟨3, by decide⟩ : B)))) := beyondH (F (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFFH_RO

theorem fail_LFFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (F (L t)))) := by
  intro h
  have stop : ¬ H (S (F (F (L (⟨4, by decide⟩ : B))))) (F (F (L (⟨4, by decide⟩ : B)))) := beyondH (F (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFFH_EWC

theorem fail_LFFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F (L t)))) := by
  intro h
  have stop : ¬ H (S (F (F (L (⟨9, by decide⟩ : B))))) (F (F (L (⟨9, by decide⟩ : B)))) := beyondH (F (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFFH_OWC

theorem fail_LFFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F (L t)))) := by
  intro h
  have stop : ¬ M (S (F (F (L (⟨2, by decide⟩ : B))))) (F (F (L (⟨2, by decide⟩ : B)))) := beyondM (F (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFM_RE

theorem fail_LFFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F (L t)))) := by
  intro h
  have stop : ¬ M (S (F (F (L (⟨3, by decide⟩ : B))))) (F (F (L (⟨3, by decide⟩ : B)))) := beyondM (F (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFFM_RO

theorem fail_LFFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (F (L t)))) := by
  intro h
  have stop : ¬ M (S (F (F (L (⟨4, by decide⟩ : B))))) (F (F (L (⟨4, by decide⟩ : B)))) := beyondM (F (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFFM_EWC

theorem fail_LFFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (F (L t)))) := by
  intro h
  have stop : ¬ M (S (F (F (L (⟨9, by decide⟩ : B))))) (F (F (L (⟨9, by decide⟩ : B)))) := beyondM (F (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFFM_OWC

theorem fail_LFFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFX_GMRE

theorem fail_LFFX_RO : ¬ (∀ n t : B, R t → O t → X n (F (F (L t)))) := by
  intro h
  have stop : ¬ X (S (F (F (L (⟨3, by decide⟩ : B))))) (F (F (L (⟨3, by decide⟩ : B)))) := beyondX (F (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFFX_RO

theorem fail_LFFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (F (L t)))) := by
  intro h
  have stop : ¬ X (S (F (F (L (⟨4, by decide⟩ : B))))) (F (F (L (⟨4, by decide⟩ : B)))) := beyondX (F (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFFX_EWC

theorem fail_LFFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (F (L t)))) := by
  intro h
  have stop : ¬ X (S (F (F (L (⟨9, by decide⟩ : B))))) (F (F (L (⟨9, by decide⟩ : B)))) := beyondX (F (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFFX_OWC

theorem fail_LFFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F (L t)))) := by
  intro h
  have stop : ¬ O (F (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFO_GMRE

theorem fail_LFFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F (L t)))) := by
  intro h
  have stop : ¬ W (F (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFW_GMRE

theorem fail_LFFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (F (L t)))) := by
  intro h
  have stop : ¬ C (F (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFFC_GMRE

theorem fail_LFLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F (L t)))) := by
  intro h
  have stop : ¬ G (S (L (F (L (⟨2, by decide⟩ : B))))) (L (F (L (⟨2, by decide⟩ : B)))) := beyondG (L (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLG_RE

theorem fail_LFLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F (L t)))) := by
  intro h
  have stop : ¬ G (S (L (F (L (⟨3, by decide⟩ : B))))) (L (F (L (⟨3, by decide⟩ : B)))) := beyondG (L (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFLG_RO

theorem fail_LFLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (F (L t)))) := by
  intro h
  have stop : ¬ G (S (L (F (L (⟨4, by decide⟩ : B))))) (L (F (L (⟨4, by decide⟩ : B)))) := beyondG (L (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFLG_EWC

theorem fail_LFLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F (L t)))) := by
  intro h
  have stop : ¬ G (S (L (F (L (⟨9, by decide⟩ : B))))) (L (F (L (⟨9, by decide⟩ : B)))) := beyondG (L (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFLG_OWC

theorem fail_LFLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (F (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLH_GMRE

theorem fail_LFLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F (L t)))) := by
  intro h
  have stop : ¬ H (S (L (F (L (⟨3, by decide⟩ : B))))) (L (F (L (⟨3, by decide⟩ : B)))) := beyondH (L (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFLH_RO

theorem fail_LFLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (F (L t)))) := by
  intro h
  have stop : ¬ H (S (L (F (L (⟨4, by decide⟩ : B))))) (L (F (L (⟨4, by decide⟩ : B)))) := beyondH (L (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFLH_EWC

theorem fail_LFLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F (L t)))) := by
  intro h
  have stop : ¬ H (S (L (F (L (⟨9, by decide⟩ : B))))) (L (F (L (⟨9, by decide⟩ : B)))) := beyondH (L (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFLH_OWC

theorem fail_LFLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F (L t)))) := by
  intro h
  have stop : ¬ M (S (L (F (L (⟨2, by decide⟩ : B))))) (L (F (L (⟨2, by decide⟩ : B)))) := beyondM (L (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLM_RE

theorem fail_LFLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F (L t)))) := by
  intro h
  have stop : ¬ M (S (L (F (L (⟨3, by decide⟩ : B))))) (L (F (L (⟨3, by decide⟩ : B)))) := beyondM (L (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFLM_RO

theorem fail_LFLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (F (L t)))) := by
  intro h
  have stop : ¬ M (S (L (F (L (⟨4, by decide⟩ : B))))) (L (F (L (⟨4, by decide⟩ : B)))) := beyondM (L (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFLM_EWC

theorem fail_LFLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (F (L t)))) := by
  intro h
  have stop : ¬ M (S (L (F (L (⟨9, by decide⟩ : B))))) (L (F (L (⟨9, by decide⟩ : B)))) := beyondM (L (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFLM_OWC

theorem fail_LFLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLX_GMRE

theorem fail_LFLX_RO : ¬ (∀ n t : B, R t → O t → X n (L (F (L t)))) := by
  intro h
  have stop : ¬ X (S (L (F (L (⟨3, by decide⟩ : B))))) (L (F (L (⟨3, by decide⟩ : B)))) := beyondX (L (F (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFLX_RO

theorem fail_LFLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (F (L t)))) := by
  intro h
  have stop : ¬ X (S (L (F (L (⟨4, by decide⟩ : B))))) (L (F (L (⟨4, by decide⟩ : B)))) := beyondX (L (F (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFLX_EWC

theorem fail_LFLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (F (L t)))) := by
  intro h
  have stop : ¬ X (S (L (F (L (⟨9, by decide⟩ : B))))) (L (F (L (⟨9, by decide⟩ : B)))) := beyondX (L (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFLX_OWC

theorem fail_LFLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F (L t)))) := by
  intro h
  have stop : ¬ O (L (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLO_GMRE

theorem fail_LFLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F (L t)))) := by
  intro h
  have stop : ¬ W (L (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLW_GMRE

theorem fail_LFLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (F (L t)))) := by
  intro h
  have stop : ¬ C (L (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFLC_GMRE

theorem fail_LFPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F (L t)))) := by
  intro h
  have stop : ¬ G (S (P (F (L (⟨2, by decide⟩ : B))))) (P (F (L (⟨2, by decide⟩ : B)))) := beyondG (P (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPG_RE

theorem fail_LFPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (F (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_3_4 srcL_H_3_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPG_GHEWC

theorem fail_LFPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LFP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LFPG_GHXRO

theorem fail_LFPG_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → G n (P (F (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (L (⟨6, by decide⟩ : B)))) := by
    rw [value_LFP_6]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcL_G_3_6 srcL_H_3_6 srcL_M_3_6 srcL_E_0_6 srcL_C_0_6)
#print axioms fail_LFPG_GHMEC

theorem fail_LFPG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (P (F (L t)))) := by
  intro h
  have stop : ¬ G (S (P (F (L (⟨9, by decide⟩ : B))))) (P (F (L (⟨9, by decide⟩ : B)))) := beyondG (P (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFPG_OWC

theorem fail_LFPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPH_GMRE

theorem fail_LFPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFPH_GHXRO

theorem fail_LFPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPH_GHMEWC

theorem fail_LFPH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (P (F (L t)))) := by
  intro h
  have stop : ¬ H (S (P (F (L (⟨9, by decide⟩ : B))))) (P (F (L (⟨9, by decide⟩ : B)))) := beyondH (P (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFPH_OWC

theorem fail_LFPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F (L t)))) := by
  intro h
  have stop : ¬ M (S (P (F (L (⟨2, by decide⟩ : B))))) (P (F (L (⟨2, by decide⟩ : B)))) := beyondM (P (F (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPM_RE

theorem fail_LFPM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (P (F (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_3_4 srcL_H_3_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPM_GHEWC

theorem fail_LFPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LFP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LFPM_GHXRO

theorem fail_LFPM_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → M n (P (F (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (L (⟨6, by decide⟩ : B)))) := by
    rw [value_LFP_6]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcL_G_3_6 srcL_H_3_6 srcL_M_3_6 srcL_E_0_6 srcL_C_0_6)
#print axioms fail_LFPM_GHMEC

theorem fail_LFPM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (P (F (L t)))) := by
  intro h
  have stop : ¬ M (S (P (F (L (⟨9, by decide⟩ : B))))) (P (F (L (⟨9, by decide⟩ : B)))) := beyondM (P (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFPM_OWC

theorem fail_LFPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPX_GMRE

theorem fail_LFPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFPX_GHXRO

theorem fail_LFPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPX_GHMEWC

theorem fail_LFPX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (P (F (L t)))) := by
  intro h
  have stop : ¬ X (S (P (F (L (⟨9, by decide⟩ : B))))) (P (F (L (⟨9, by decide⟩ : B)))) := beyondX (P (F (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LFPX_OWC

theorem fail_LFPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F (L t)))) := by
  intro h
  have stop : ¬ O (P (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPO_GMRE

theorem fail_LFPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F (L t)))) := by
  intro h
  have stop : ¬ O (P (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFPO_GHXRO

theorem fail_LFPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F (L t)))) := by
  intro h
  have stop : ¬ O (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPO_GHMEWC

theorem fail_LFPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F (L t)))) := by
  intro h
  have stop : ¬ W (P (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPW_GMRE

theorem fail_LFPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F (L t)))) := by
  intro h
  have stop : ¬ W (P (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFPW_GHXRO

theorem fail_LFPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F (L t)))) := by
  intro h
  have stop : ¬ W (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPW_GHMEWC

theorem fail_LFPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F (L t)))) := by
  intro h
  have stop : ¬ C (P (F (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LFP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LFPC_GMRE

theorem fail_LFPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F (L t)))) := by
  intro h
  have stop : ¬ C (P (F (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LFP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LFPC_GHXRO

theorem fail_LFPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F (L t)))) := by
  intro h
  have stop : ¬ C (P (F (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LFP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LFPC_GHMEWC

theorem fail_LLSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L (L t)))) := by
  intro h
  have stop : ¬ G (S (S (L (L (⟨2, by decide⟩ : B))))) (S (L (L (⟨2, by decide⟩ : B)))) := beyondG (S (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSG_RE

theorem fail_LLSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L (L t)))) := by
  intro h
  have stop : ¬ G (S (S (L (L (⟨3, by decide⟩ : B))))) (S (L (L (⟨3, by decide⟩ : B)))) := beyondG (S (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSG_RO

theorem fail_LLSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (L (L t)))) := by
  intro h
  have stop : ¬ G (S (S (L (L (⟨4, by decide⟩ : B))))) (S (L (L (⟨4, by decide⟩ : B)))) := beyondG (S (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSG_EWC

theorem fail_LLSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (L (L t)))) := by
  intro h
  have stop : ¬ G (S (S (L (L (⟨9, by decide⟩ : B))))) (S (L (L (⟨9, by decide⟩ : B)))) := beyondG (S (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLSG_OWC

theorem fail_LLSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L (L t)))) := by
  intro h
  have stop : ¬ H (S (S (L (L (⟨2, by decide⟩ : B))))) (S (L (L (⟨2, by decide⟩ : B)))) := beyondH (S (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSH_RE

theorem fail_LLSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L (L t)))) := by
  intro h
  have stop : ¬ H (S (S (L (L (⟨3, by decide⟩ : B))))) (S (L (L (⟨3, by decide⟩ : B)))) := beyondH (S (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSH_RO

theorem fail_LLSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (L (L t)))) := by
  intro h
  have stop : ¬ H (S (S (L (L (⟨4, by decide⟩ : B))))) (S (L (L (⟨4, by decide⟩ : B)))) := beyondH (S (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSH_EWC

theorem fail_LLSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (L (L t)))) := by
  intro h
  have stop : ¬ H (S (S (L (L (⟨9, by decide⟩ : B))))) (S (L (L (⟨9, by decide⟩ : B)))) := beyondH (S (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLSH_OWC

theorem fail_LLSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSM_GMRE

theorem fail_LLSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 61) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSM_GHXRO

theorem fail_LLSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 27721) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSM_GHMEWC

theorem fail_LLSM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (S (L (L t)))) := by
  intro h
  have stop : ¬ M (S (S (L (L (⟨9, by decide⟩ : B))))) (S (L (L (⟨9, by decide⟩ : B)))) := beyondM (S (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLSM_OWC

theorem fail_LLSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L (L t)))) := by
  intro h
  have stop : ¬ X (S (S (L (L (⟨2, by decide⟩ : B))))) (S (L (L (⟨2, by decide⟩ : B)))) := beyondX (S (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSX_RE

theorem fail_LLSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L (L t)))) := by
  intro h
  have stop : ¬ X (S (S (L (L (⟨3, by decide⟩ : B))))) (S (L (L (⟨3, by decide⟩ : B)))) := beyondX (S (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSX_RO

theorem fail_LLSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (L (L t)))) := by
  intro h
  have stop : ¬ X (S (S (L (L (⟨4, by decide⟩ : B))))) (S (L (L (⟨4, by decide⟩ : B)))) := beyondX (S (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSX_EWC

theorem fail_LLSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (L (L t)))) := by
  intro h
  have stop : ¬ X (S (S (L (L (⟨9, by decide⟩ : B))))) (S (L (L (⟨9, by decide⟩ : B)))) := beyondX (S (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLSX_OWC

theorem fail_LLSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (L (L t)))) := by
  intro h
  have stop : ¬ R (S (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLS_4]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSR_GHMEWC

theorem fail_LLSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L (L t)))) := by
  intro h
  have stop : ¬ R (S (L (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LLS_5]
    exact fun h => incompatible h ⟨239, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_2_5 srcL_H_2_5 srcL_X_2_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LLSR_GHXRO

theorem fail_LLSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L (L t)))) := by
  intro h
  have stop : ¬ E (S (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSE_GMRE

theorem fail_LLSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L (L t)))) := by
  intro h
  have stop : ¬ E (S (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSE_GHXRO

theorem fail_LLSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L (L t)))) := by
  intro h
  have stop : ¬ E (S (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSE_GHMEWC

theorem fail_LLSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L (L t)))) := by
  intro h
  have stop : ¬ W (S (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSW_GMRE

theorem fail_LLSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L (L t)))) := by
  intro h
  have stop : ¬ W (S (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLS_3]
    exact nonsquare (⟨61, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSW_GHXRO

theorem fail_LLSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L (L t)))) := by
  intro h
  have stop : ¬ W (S (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLS_4]
    exact nonsquare (⟨27721, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLSW_GHMEWC

theorem fail_LLSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L (L t)))) := by
  intro h
  have stop : ¬ C (S (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLSC_GMRE

theorem fail_LLSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L (L t)))) := by
  intro h
  have stop : ¬ C (S (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLS_3]
    exact fun h => incompatible (show R (⟨61, by decide⟩ : B) from primeCert 61 6 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLSC_GHXRO

theorem fail_LLDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L (L t)))) := by
  intro h
  have stop : ¬ G (S (D (L (L (⟨2, by decide⟩ : B))))) (D (L (L (⟨2, by decide⟩ : B)))) := beyondG (D (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLDG_RE

theorem fail_LLDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L (L t)))) := by
  intro h
  have stop : ¬ G (S (D (L (L (⟨3, by decide⟩ : B))))) (D (L (L (⟨3, by decide⟩ : B)))) := beyondG (D (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDG_RO

theorem fail_LLDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (L (L t)))) := by
  intro h
  have stop : ¬ G (S (D (L (L (⟨4, by decide⟩ : B))))) (D (L (L (⟨4, by decide⟩ : B)))) := beyondG (D (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDG_EWC

theorem fail_LLDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L (L t)))) := by
  intro h
  have stop : ¬ G (S (D (L (L (⟨9, by decide⟩ : B))))) (D (L (L (⟨9, by decide⟩ : B)))) := beyondG (D (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLDG_OWC

theorem fail_LLDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L (L t)))) := by
  intro h
  have stop : ¬ H (S (D (L (L (⟨2, by decide⟩ : B))))) (D (L (L (⟨2, by decide⟩ : B)))) := beyondH (D (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLDH_RE

theorem fail_LLDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L (L t)))) := by
  intro h
  have stop : ¬ H (S (D (L (L (⟨3, by decide⟩ : B))))) (D (L (L (⟨3, by decide⟩ : B)))) := beyondH (D (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDH_RO

theorem fail_LLDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (L (L t)))) := by
  intro h
  have stop : ¬ H (S (D (L (L (⟨4, by decide⟩ : B))))) (D (L (L (⟨4, by decide⟩ : B)))) := beyondH (D (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDH_EWC

theorem fail_LLDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L (L t)))) := by
  intro h
  have stop : ¬ H (S (D (L (L (⟨9, by decide⟩ : B))))) (D (L (L (⟨9, by decide⟩ : B)))) := beyondH (D (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLDH_OWC

theorem fail_LLDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L (L t)))) := by
  intro h
  have stop : ¬ M (S (D (L (L (⟨2, by decide⟩ : B))))) (D (L (L (⟨2, by decide⟩ : B)))) := beyondM (D (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLDM_RE

theorem fail_LLDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L (L t)))) := by
  intro h
  have stop : ¬ M (S (D (L (L (⟨3, by decide⟩ : B))))) (D (L (L (⟨3, by decide⟩ : B)))) := beyondM (D (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDM_RO

theorem fail_LLDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (L (L t)))) := by
  intro h
  have stop : ¬ M (S (D (L (L (⟨4, by decide⟩ : B))))) (D (L (L (⟨4, by decide⟩ : B)))) := beyondM (D (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDM_EWC

theorem fail_LLDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (L (L t)))) := by
  intro h
  have stop : ¬ M (S (D (L (L (⟨9, by decide⟩ : B))))) (D (L (L (⟨9, by decide⟩ : B)))) := beyondM (D (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLDM_OWC

theorem fail_LLDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLDX_GMRE

theorem fail_LLDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDX_GHXRO

theorem fail_LLDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDX_GHMEWC

theorem fail_LLDX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (D (L (L t)))) := by
  intro h
  have stop : ¬ X (S (D (L (L (⟨9, by decide⟩ : B))))) (D (L (L (⟨9, by decide⟩ : B)))) := beyondX (D (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLDX_OWC

theorem fail_LLDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L (L t)))) := by
  intro h
  have stop : ¬ R (D (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLDR_GMRE

theorem fail_LLDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L (L t)))) := by
  intro h
  have stop : ¬ R (D (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDR_GHXRO

theorem fail_LLDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L (L t)))) := by
  intro h
  have stop : ¬ R (D (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDR_GHMEWC

theorem fail_LLDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L (L t)))) := by
  intro h
  have stop : ¬ O (D (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLDO_GMRE

theorem fail_LLDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L (L t)))) := by
  intro h
  have stop : ¬ O (D (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDO_GHXRO

theorem fail_LLDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L (L t)))) := by
  intro h
  have stop : ¬ O (D (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDO_GHMEWC

theorem fail_LLDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L (L t)))) := by
  intro h
  have stop : ¬ W (D (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLD_3]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLDW_GHXRO

theorem fail_LLDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (L (L t)))) := by
  intro h
  have stop : ¬ W (D (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLD_4]
    exact nonsquare (⟨55440, by decide⟩ : B) 235 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLDW_GHMEWC

theorem fail_LLQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (L (⟨2, by decide⟩ : B))))) (Q (L (L (⟨2, by decide⟩ : B)))) := beyondG (Q (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLQG_RE

theorem fail_LLQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (L (⟨3, by decide⟩ : B))))) (Q (L (L (⟨3, by decide⟩ : B)))) := beyondG (Q (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLQG_RO

theorem fail_LLQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (L (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (L (⟨4, by decide⟩ : B))))) (Q (L (L (⟨4, by decide⟩ : B)))) := beyondG (Q (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLQG_EWC

theorem fail_LLQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (L (⟨9, by decide⟩ : B))))) (Q (L (L (⟨9, by decide⟩ : B)))) := beyondG (Q (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLQG_OWC

theorem fail_LLQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (L (⟨2, by decide⟩ : B))))) (Q (L (L (⟨2, by decide⟩ : B)))) := beyondH (Q (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLQH_RE

theorem fail_LLQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (L (⟨3, by decide⟩ : B))))) (Q (L (L (⟨3, by decide⟩ : B)))) := beyondH (Q (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLQH_RO

theorem fail_LLQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (L (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (L (⟨4, by decide⟩ : B))))) (Q (L (L (⟨4, by decide⟩ : B)))) := beyondH (Q (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLQH_EWC

theorem fail_LLQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (L (⟨9, by decide⟩ : B))))) (Q (L (L (⟨9, by decide⟩ : B)))) := beyondH (Q (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLQH_OWC

theorem fail_LLQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (L (⟨2, by decide⟩ : B))))) (Q (L (L (⟨2, by decide⟩ : B)))) := beyondM (Q (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLQM_RE

theorem fail_LLQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (L (⟨3, by decide⟩ : B))))) (Q (L (L (⟨3, by decide⟩ : B)))) := beyondM (Q (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLQM_RO

theorem fail_LLQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (L (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (L (⟨4, by decide⟩ : B))))) (Q (L (L (⟨4, by decide⟩ : B)))) := beyondM (Q (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLQM_EWC

theorem fail_LLQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (L (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (L (⟨9, by decide⟩ : B))))) (Q (L (L (⟨9, by decide⟩ : B)))) := beyondM (Q (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLQM_OWC

theorem fail_LLQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLQX_GMRE

theorem fail_LLQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLQX_GHXRO

theorem fail_LLQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLQX_GHMEWC

theorem fail_LLQX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (Q (L (L t)))) := by
  intro h
  have stop : ¬ X (S (Q (L (L (⟨9, by decide⟩ : B))))) (Q (L (L (⟨9, by decide⟩ : B)))) := beyondX (Q (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLQX_OWC

theorem fail_LLQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L (L t)))) := by
  intro h
  have stop : ¬ R (Q (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLQR_GMRE

theorem fail_LLQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L (L t)))) := by
  intro h
  have stop : ¬ R (Q (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLQR_GHXRO

theorem fail_LLQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L (L t)))) := by
  intro h
  have stop : ¬ R (Q (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLQR_GHMEWC

theorem fail_LLQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L (L t)))) := by
  intro h
  have stop : ¬ O (Q (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLQO_GMRE

theorem fail_LLQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L (L t)))) := by
  intro h
  have stop : ¬ O (Q (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLQO_GHXRO

theorem fail_LLQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L (L t)))) := by
  intro h
  have stop : ¬ O (Q (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLQO_GHMEWC

theorem fail_LLFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L (L t)))) := by
  intro h
  have stop : ¬ G (S (F (L (L (⟨2, by decide⟩ : B))))) (F (L (L (⟨2, by decide⟩ : B)))) := beyondG (F (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFG_RE

theorem fail_LLFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L (L t)))) := by
  intro h
  have stop : ¬ G (S (F (L (L (⟨3, by decide⟩ : B))))) (F (L (L (⟨3, by decide⟩ : B)))) := beyondG (F (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFG_RO

theorem fail_LLFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (L (L t)))) := by
  intro h
  have stop : ¬ G (S (F (L (L (⟨4, by decide⟩ : B))))) (F (L (L (⟨4, by decide⟩ : B)))) := beyondG (F (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLFG_EWC

theorem fail_LLFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L (L t)))) := by
  intro h
  have stop : ¬ G (S (F (L (L (⟨9, by decide⟩ : B))))) (F (L (L (⟨9, by decide⟩ : B)))) := beyondG (F (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLFG_OWC

theorem fail_LLFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (L (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFH_GMRE

theorem fail_LLFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L (L t)))) := by
  intro h
  have stop : ¬ H (S (F (L (L (⟨3, by decide⟩ : B))))) (F (L (L (⟨3, by decide⟩ : B)))) := beyondH (F (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFH_RO

theorem fail_LLFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (L (L t)))) := by
  intro h
  have stop : ¬ H (S (F (L (L (⟨4, by decide⟩ : B))))) (F (L (L (⟨4, by decide⟩ : B)))) := beyondH (F (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLFH_EWC

theorem fail_LLFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L (L t)))) := by
  intro h
  have stop : ¬ H (S (F (L (L (⟨9, by decide⟩ : B))))) (F (L (L (⟨9, by decide⟩ : B)))) := beyondH (F (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLFH_OWC

theorem fail_LLFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L (L t)))) := by
  intro h
  have stop : ¬ M (S (F (L (L (⟨2, by decide⟩ : B))))) (F (L (L (⟨2, by decide⟩ : B)))) := beyondM (F (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFM_RE

theorem fail_LLFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L (L t)))) := by
  intro h
  have stop : ¬ M (S (F (L (L (⟨3, by decide⟩ : B))))) (F (L (L (⟨3, by decide⟩ : B)))) := beyondM (F (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFM_RO

theorem fail_LLFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (L (L t)))) := by
  intro h
  have stop : ¬ M (S (F (L (L (⟨4, by decide⟩ : B))))) (F (L (L (⟨4, by decide⟩ : B)))) := beyondM (F (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLFM_EWC

theorem fail_LLFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (L (L t)))) := by
  intro h
  have stop : ¬ M (S (F (L (L (⟨9, by decide⟩ : B))))) (F (L (L (⟨9, by decide⟩ : B)))) := beyondM (F (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLFM_OWC

theorem fail_LLFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFX_GMRE

theorem fail_LLFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFX_GHXRO

theorem fail_LLFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (L (L t)))) := by
  intro h
  have stop : ¬ X (S (F (L (L (⟨4, by decide⟩ : B))))) (F (L (L (⟨4, by decide⟩ : B)))) := beyondX (F (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLFX_EWC

theorem fail_LLFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (L (L t)))) := by
  intro h
  have stop : ¬ X (S (F (L (L (⟨9, by decide⟩ : B))))) (F (L (L (⟨9, by decide⟩ : B)))) := beyondX (F (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLFX_OWC

theorem fail_LLFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L (L t)))) := by
  intro h
  have stop : ¬ R (F (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFR_GHXRO

theorem fail_LLFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L (L t)))) := by
  intro h
  have stop : ¬ O (F (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFO_GMRE

theorem fail_LLFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L (L t)))) := by
  intro h
  have stop : ¬ O (F (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFO_GHXRO

theorem fail_LLFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L (L t)))) := by
  intro h
  have stop : ¬ W (F (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFW_GMRE

theorem fail_LLFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L (L t)))) := by
  intro h
  have stop : ¬ W (F (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLF_3]
    exact nonsquare (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) 91219444817107882594696857529818207676198 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLFW_GHXRO

theorem fail_LLFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (L (L t)))) := by
  intro h
  have stop : ¬ C (F (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLFC_GMRE

theorem fail_LLLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L (L t)))) := by
  intro h
  have stop : ¬ G (S (L (L (L (⟨2, by decide⟩ : B))))) (L (L (L (⟨2, by decide⟩ : B)))) := beyondG (L (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLG_RE

theorem fail_LLLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L (L t)))) := by
  intro h
  have stop : ¬ G (S (L (L (L (⟨3, by decide⟩ : B))))) (L (L (L (⟨3, by decide⟩ : B)))) := beyondG (L (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLG_RO

theorem fail_LLLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (L (L t)))) := by
  intro h
  have stop : ¬ G (S (L (L (L (⟨4, by decide⟩ : B))))) (L (L (L (⟨4, by decide⟩ : B)))) := beyondG (L (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLLG_EWC

theorem fail_LLLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L (L t)))) := by
  intro h
  have stop : ¬ G (S (L (L (L (⟨9, by decide⟩ : B))))) (L (L (L (⟨9, by decide⟩ : B)))) := beyondG (L (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLLG_OWC

theorem fail_LLLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (L (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLH_GMRE

theorem fail_LLLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L (L t)))) := by
  intro h
  have stop : ¬ H (S (L (L (L (⟨3, by decide⟩ : B))))) (L (L (L (⟨3, by decide⟩ : B)))) := beyondH (L (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLH_RO

theorem fail_LLLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (L (L t)))) := by
  intro h
  have stop : ¬ H (S (L (L (L (⟨4, by decide⟩ : B))))) (L (L (L (⟨4, by decide⟩ : B)))) := beyondH (L (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLLH_EWC

theorem fail_LLLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L (L t)))) := by
  intro h
  have stop : ¬ H (S (L (L (L (⟨9, by decide⟩ : B))))) (L (L (L (⟨9, by decide⟩ : B)))) := beyondH (L (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLLH_OWC

theorem fail_LLLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L (L t)))) := by
  intro h
  have stop : ¬ M (S (L (L (L (⟨2, by decide⟩ : B))))) (L (L (L (⟨2, by decide⟩ : B)))) := beyondM (L (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLM_RE

theorem fail_LLLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L (L t)))) := by
  intro h
  have stop : ¬ M (S (L (L (L (⟨3, by decide⟩ : B))))) (L (L (L (⟨3, by decide⟩ : B)))) := beyondM (L (L (L (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLM_RO

theorem fail_LLLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (L (L t)))) := by
  intro h
  have stop : ¬ M (S (L (L (L (⟨4, by decide⟩ : B))))) (L (L (L (⟨4, by decide⟩ : B)))) := beyondM (L (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLLM_EWC

theorem fail_LLLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (L (L t)))) := by
  intro h
  have stop : ¬ M (S (L (L (L (⟨9, by decide⟩ : B))))) (L (L (L (⟨9, by decide⟩ : B)))) := beyondM (L (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLLM_OWC

theorem fail_LLLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLX_GMRE

theorem fail_LLLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLX_GHXRO

theorem fail_LLLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (L (L t)))) := by
  intro h
  have stop : ¬ X (S (L (L (L (⟨4, by decide⟩ : B))))) (L (L (L (⟨4, by decide⟩ : B)))) := beyondX (L (L (L (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLLX_EWC

theorem fail_LLLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (L (L t)))) := by
  intro h
  have stop : ¬ X (S (L (L (L (⟨9, by decide⟩ : B))))) (L (L (L (⟨9, by decide⟩ : B)))) := beyondX (L (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLLX_OWC

theorem fail_LLLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L (L t)))) := by
  intro h
  have stop : ¬ R (L (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLR_GHXRO

theorem fail_LLLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L (L t)))) := by
  intro h
  have stop : ¬ O (L (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLO_GMRE

theorem fail_LLLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L (L t)))) := by
  intro h
  have stop : ¬ O (L (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLO_GHXRO

theorem fail_LLLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L (L t)))) := by
  intro h
  have stop : ¬ W (L (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLW_GMRE

theorem fail_LLLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L (L t)))) := by
  intro h
  have stop : ¬ W (L (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLL_3]
    exact nonsquare (⟨9690712164777231700912800, by decide⟩ : B) 3112990871296 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLLW_GHXRO

theorem fail_LLLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (L (L t)))) := by
  intro h
  have stop : ¬ C (L (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLLC_GMRE

theorem fail_LLPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L (L t)))) := by
  intro h
  have stop : ¬ G (S (P (L (L (⟨2, by decide⟩ : B))))) (P (L (L (⟨2, by decide⟩ : B)))) := beyondG (P (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPG_RE

theorem fail_LLPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (L (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_3_4 srcL_H_3_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPG_GHEWC

theorem fail_LLPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LLP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LLPG_GHXRO

theorem fail_LLPG_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → G n (P (L (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (L (⟨6, by decide⟩ : B)))) := by
    rw [value_LLP_6]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcL_G_3_6 srcL_H_3_6 srcL_M_3_6 srcL_E_0_6 srcL_C_0_6)
#print axioms fail_LLPG_GHMEC

theorem fail_LLPG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (P (L (L t)))) := by
  intro h
  have stop : ¬ G (S (P (L (L (⟨9, by decide⟩ : B))))) (P (L (L (⟨9, by decide⟩ : B)))) := beyondG (P (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLPG_OWC

theorem fail_LLPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPH_GMRE

theorem fail_LLPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLPH_GHXRO

theorem fail_LLPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPH_GHMEWC

theorem fail_LLPH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (P (L (L t)))) := by
  intro h
  have stop : ¬ H (S (P (L (L (⟨9, by decide⟩ : B))))) (P (L (L (⟨9, by decide⟩ : B)))) := beyondH (P (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLPH_OWC

theorem fail_LLPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L (L t)))) := by
  intro h
  have stop : ¬ M (S (P (L (L (⟨2, by decide⟩ : B))))) (P (L (L (⟨2, by decide⟩ : B)))) := beyondM (P (L (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPM_RE

theorem fail_LLPM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (P (L (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_3_4 srcL_H_3_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPM_GHEWC

theorem fail_LLPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LLP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LLPM_GHXRO

theorem fail_LLPM_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → M n (P (L (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (L (⟨6, by decide⟩ : B)))) := by
    rw [value_LLP_6]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcL_G_3_6 srcL_H_3_6 srcL_M_3_6 srcL_E_0_6 srcL_C_0_6)
#print axioms fail_LLPM_GHMEC

theorem fail_LLPM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (P (L (L t)))) := by
  intro h
  have stop : ¬ M (S (P (L (L (⟨9, by decide⟩ : B))))) (P (L (L (⟨9, by decide⟩ : B)))) := beyondM (P (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLPM_OWC

theorem fail_LLPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPX_GMRE

theorem fail_LLPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLPX_GHXRO

theorem fail_LLPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPX_GHMEWC

theorem fail_LLPX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (P (L (L t)))) := by
  intro h
  have stop : ¬ X (S (P (L (L (⟨9, by decide⟩ : B))))) (P (L (L (⟨9, by decide⟩ : B)))) := beyondX (P (L (L (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (L (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LLPX_OWC

theorem fail_LLPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L (L t)))) := by
  intro h
  have stop : ¬ O (P (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPO_GMRE

theorem fail_LLPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L (L t)))) := by
  intro h
  have stop : ¬ O (P (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLPO_GHXRO

theorem fail_LLPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L (L t)))) := by
  intro h
  have stop : ¬ O (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPO_GHMEWC

theorem fail_LLPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L (L t)))) := by
  intro h
  have stop : ¬ W (P (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPW_GMRE

theorem fail_LLPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L (L t)))) := by
  intro h
  have stop : ¬ W (P (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLPW_GHXRO

theorem fail_LLPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L (L t)))) := by
  intro h
  have stop : ¬ W (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPW_GHMEWC

theorem fail_LLPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L (L t)))) := by
  intro h
  have stop : ¬ C (P (L (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LLP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LLPC_GMRE

theorem fail_LLPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L (L t)))) := by
  intro h
  have stop : ¬ C (P (L (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LLP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LLPC_GHXRO

theorem fail_LLPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L (L t)))) := by
  intro h
  have stop : ¬ C (P (L (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LLP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LLPC_GHMEWC

theorem fail_LPSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P (L t)))) := by
  intro h
  have stop : ¬ G (S (S (P (L (⟨2, by decide⟩ : B))))) (S (P (L (⟨2, by decide⟩ : B)))) := beyondG (S (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSG_RE

theorem fail_LPSG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (S (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPS_5]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_4_5 srcL_H_4_5 srcL_X_4_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPSG_GHXRO

theorem fail_LPSG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (S (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPS_25]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_4_25 srcL_H_4_25 srcL_X_4_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPSG_GHXOWC

theorem fail_LPSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_4_36 srcL_H_4_36 srcL_M_4_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPSG_GHMEWC

theorem fail_LPSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P (L t)))) := by
  intro h
  have stop : ¬ H (S (S (P (L (⟨2, by decide⟩ : B))))) (S (P (L (⟨2, by decide⟩ : B)))) := beyondH (S (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSH_RE

theorem fail_LPSH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (S (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPS_5]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPSH_GHXRO

theorem fail_LPSH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (S (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPS_25]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPSH_GHXOWC

theorem fail_LPSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPSH_GHMEWC

theorem fail_LPSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSM_GMRE

theorem fail_LPSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPSM_GHXRO

theorem fail_LPSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPSM_GHMEWC

theorem fail_LPSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPSM_GHXOWC

theorem fail_LPSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (P (L t)))) := by
  intro h
  have stop : ¬ X (S (S (P (L (⟨2, by decide⟩ : B))))) (S (P (L (⟨2, by decide⟩ : B)))) := beyondX (S (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSX_RE

theorem fail_LPSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPSX_GHXRO

theorem fail_LPSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPSX_GHXOWC

theorem fail_LPSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPSX_GHMEWC

theorem fail_LPSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (P (L t)))) := by
  intro h
  have stop : ¬ E (S (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSE_GMRE

theorem fail_LPSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (P (L t)))) := by
  intro h
  have stop : ¬ E (S (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPSE_GHXRO

theorem fail_LPSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (P (L t)))) := by
  intro h
  have stop : ¬ E (S (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPSE_GHMEWC

theorem fail_LPSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (P (L t)))) := by
  intro h
  have stop : ¬ E (S (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPSE_GHXOWC

theorem fail_LPSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (P (L t)))) := by
  intro h
  have stop : ¬ W (S (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSW_GMRE

theorem fail_LPSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P (L t)))) := by
  intro h
  have stop : ¬ W (S (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPS_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPSW_GHXRO

theorem fail_LPSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P (L t)))) := by
  intro h
  have stop : ¬ W (S (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPSW_GHMEWC

theorem fail_LPSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P (L t)))) := by
  intro h
  have stop : ¬ W (S (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPS_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPSW_GHXOWC

theorem fail_LPSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (P (L t)))) := by
  intro h
  have stop : ¬ C (S (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPSC_GMRE

theorem fail_LPSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (P (L t)))) := by
  intro h
  have stop : ¬ C (S (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPS_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPSC_GHXRO

theorem fail_LPSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (P (L t)))) := by
  intro h
  have stop : ¬ C (S (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPSC_GHMEWC

theorem fail_LPSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (P (L t)))) := by
  intro h
  have stop : ¬ C (S (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPS_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPSC_GHXOWC

theorem fail_LPDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P (L t)))) := by
  intro h
  have stop : ¬ G (S (D (P (L (⟨2, by decide⟩ : B))))) (D (P (L (⟨2, by decide⟩ : B)))) := beyondG (D (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPDG_RE

theorem fail_LPDG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (D (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (L (⟨7, by decide⟩ : B)))) := by
    rw [value_LPD_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcL_G_5_7 srcL_H_5_7 srcL_X_5_7 srcL_R_0_7 srcL_O_0_7)
#print axioms fail_LPDG_GHXRO

theorem fail_LPDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (L (⟨16, by decide⟩ : B)))) := by
    rw [value_LPD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcL_G_5_16 srcL_H_5_16 srcL_E_0_16 srcL_W_0_16 srcL_C_0_16)
#print axioms fail_LPDG_GHEWC

theorem fail_LPDG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (D (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (L (⟨49, by decide⟩ : B)))) := by
    rw [value_LPD_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcL_G_5_49 srcL_H_5_49 srcL_X_5_49 srcL_O_0_49 srcL_W_0_49 srcL_C_0_49)
#print axioms fail_LPDG_GHXOWC

theorem fail_LPDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P (L t)))) := by
  intro h
  have stop : ¬ H (S (D (P (L (⟨2, by decide⟩ : B))))) (D (P (L (⟨2, by decide⟩ : B)))) := beyondH (D (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPDH_RE

theorem fail_LPDH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (D (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPD_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_4_5 srcL_H_4_5 srcL_X_4_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPDH_GHXRO

theorem fail_LPDH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (D (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPD_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_4_25 srcL_H_4_25 srcL_X_4_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPDH_GHXOWC

theorem fail_LPDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_4_36 srcL_H_4_36 srcL_M_4_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPDH_GHMEWC

theorem fail_LPDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P (L t)))) := by
  intro h
  have stop : ¬ M (S (D (P (L (⟨2, by decide⟩ : B))))) (D (P (L (⟨2, by decide⟩ : B)))) := beyondM (D (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPDM_RE

theorem fail_LPDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPDM_GHXRO

theorem fail_LPDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPDM_GHXOWC

theorem fail_LPDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPDM_GHMEWC

theorem fail_LPDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPDX_GMRE

theorem fail_LPDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPDX_GHXRO

theorem fail_LPDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPDX_GHMEWC

theorem fail_LPDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPDX_GHXOWC

theorem fail_LPDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P (L t)))) := by
  intro h
  have stop : ¬ R (D (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPDR_GMRE

theorem fail_LPDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P (L t)))) := by
  intro h
  have stop : ¬ R (D (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPDR_GHXRO

theorem fail_LPDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P (L t)))) := by
  intro h
  have stop : ¬ R (D (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPDR_GHMEWC

theorem fail_LPDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P (L t)))) := by
  intro h
  have stop : ¬ R (D (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPDR_GHXOWC

theorem fail_LPDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P (L t)))) := by
  intro h
  have stop : ¬ O (D (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPDO_GMRE

theorem fail_LPDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P (L t)))) := by
  intro h
  have stop : ¬ O (D (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPDO_GHXRO

theorem fail_LPDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P (L t)))) := by
  intro h
  have stop : ¬ O (D (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPDO_GHMEWC

theorem fail_LPDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P (L t)))) := by
  intro h
  have stop : ¬ O (D (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPDO_GHXOWC

theorem fail_LPQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P (L t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (L (⟨2, by decide⟩ : B))))) (Q (P (L (⟨2, by decide⟩ : B)))) := beyondG (Q (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPQG_RE

theorem fail_LPQG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (Q (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (L (⟨7, by decide⟩ : B)))) := by
    rw [value_LPQ_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcL_G_5_7 srcL_H_5_7 srcL_X_5_7 srcL_R_0_7 srcL_O_0_7)
#print axioms fail_LPQG_GHXRO

theorem fail_LPQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (L (⟨16, by decide⟩ : B)))) := by
    rw [value_LPQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcL_G_5_16 srcL_H_5_16 srcL_E_0_16 srcL_W_0_16 srcL_C_0_16)
#print axioms fail_LPQG_GHEWC

theorem fail_LPQG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (Q (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (L (⟨49, by decide⟩ : B)))) := by
    rw [value_LPQ_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcL_G_5_49 srcL_H_5_49 srcL_X_5_49 srcL_O_0_49 srcL_W_0_49 srcL_C_0_49)
#print axioms fail_LPQG_GHXOWC

theorem fail_LPQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P (L t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (L (⟨2, by decide⟩ : B))))) (Q (P (L (⟨2, by decide⟩ : B)))) := beyondH (Q (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPQH_RE

theorem fail_LPQH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (Q (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPQ_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_4_5 srcL_H_4_5 srcL_X_4_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPQH_GHXRO

theorem fail_LPQH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (Q (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPQ_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_4_25 srcL_H_4_25 srcL_X_4_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPQH_GHXOWC

theorem fail_LPQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_4_36 srcL_H_4_36 srcL_M_4_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPQH_GHMEWC

theorem fail_LPQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (P (L t)))) := by
  intro h
  have stop : ¬ M (S (Q (P (L (⟨2, by decide⟩ : B))))) (Q (P (L (⟨2, by decide⟩ : B)))) := beyondM (Q (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPQM_RE

theorem fail_LPQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPQM_GHXRO

theorem fail_LPQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPQM_GHXOWC

theorem fail_LPQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPQM_GHMEWC

theorem fail_LPQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPQX_GMRE

theorem fail_LPQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPQX_GHXRO

theorem fail_LPQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPQX_GHMEWC

theorem fail_LPQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPQX_GHXOWC

theorem fail_LPQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P (L t)))) := by
  intro h
  have stop : ¬ R (Q (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPQR_GMRE

theorem fail_LPQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P (L t)))) := by
  intro h
  have stop : ¬ R (Q (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPQR_GHXRO

theorem fail_LPQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P (L t)))) := by
  intro h
  have stop : ¬ R (Q (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPQR_GHMEWC

theorem fail_LPQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P (L t)))) := by
  intro h
  have stop : ¬ R (Q (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPQR_GHXOWC

theorem fail_LPQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (P (L t)))) := by
  intro h
  have stop : ¬ O (Q (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPQO_GMRE

theorem fail_LPQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (P (L t)))) := by
  intro h
  have stop : ¬ O (Q (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPQO_GHXRO

theorem fail_LPQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (P (L t)))) := by
  intro h
  have stop : ¬ O (Q (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPQO_GHMEWC

theorem fail_LPQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (P (L t)))) := by
  intro h
  have stop : ¬ O (Q (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPQO_GHXOWC

theorem fail_LPFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P (L t)))) := by
  intro h
  have stop : ¬ G (S (F (P (L (⟨2, by decide⟩ : B))))) (F (P (L (⟨2, by decide⟩ : B)))) := beyondG (F (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFG_RE

theorem fail_LPFG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (F (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPF_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPFG_GHXRO

theorem fail_LPFG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (F (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPF_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPFG_GHXOWC

theorem fail_LPFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPFG_GHMEWC

theorem fail_LPFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFH_GMRE

theorem fail_LPFH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (F (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPF_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPFH_GHXRO

theorem fail_LPFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPFH_GHMEWC

theorem fail_LPFH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (F (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPF_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPFH_GHXOWC

theorem fail_LPFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P (L t)))) := by
  intro h
  have stop : ¬ M (S (F (P (L (⟨2, by decide⟩ : B))))) (F (P (L (⟨2, by decide⟩ : B)))) := beyondM (F (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFM_RE

theorem fail_LPFM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (F (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPF_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPFM_GHXRO

theorem fail_LPFM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (F (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPF_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPFM_GHXOWC

theorem fail_LPFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPFM_GHMEWC

theorem fail_LPFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFX_GMRE

theorem fail_LPFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPFX_GHXRO

theorem fail_LPFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPFX_GHMEWC

theorem fail_LPFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPFX_GHXOWC

theorem fail_LPFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P (L t)))) := by
  intro h
  have stop : ¬ O (F (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFO_GMRE

theorem fail_LPFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P (L t)))) := by
  intro h
  have stop : ¬ O (F (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPFO_GHXRO

theorem fail_LPFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P (L t)))) := by
  intro h
  have stop : ¬ O (F (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPFO_GHMEWC

theorem fail_LPFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P (L t)))) := by
  intro h
  have stop : ¬ O (F (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPFO_GHXOWC

theorem fail_LPFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P (L t)))) := by
  intro h
  have stop : ¬ W (F (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFW_GMRE

theorem fail_LPFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P (L t)))) := by
  intro h
  have stop : ¬ W (F (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPF_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPFW_GHXRO

theorem fail_LPFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P (L t)))) := by
  intro h
  have stop : ¬ W (F (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPFW_GHMEWC

theorem fail_LPFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P (L t)))) := by
  intro h
  have stop : ¬ W (F (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPF_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPFW_GHXOWC

theorem fail_LPFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (P (L t)))) := by
  intro h
  have stop : ¬ C (F (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPFC_GMRE

theorem fail_LPFC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (F (P (L t)))) := by
  intro h
  have stop : ¬ C (F (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPF_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPFC_GHXRO

theorem fail_LPFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (P (L t)))) := by
  intro h
  have stop : ¬ C (F (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPFC_GHMEWC

theorem fail_LPFC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (F (P (L t)))) := by
  intro h
  have stop : ¬ C (F (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPF_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPFC_GHXOWC

theorem fail_LPLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P (L t)))) := by
  intro h
  have stop : ¬ G (S (L (P (L (⟨2, by decide⟩ : B))))) (L (P (L (⟨2, by decide⟩ : B)))) := beyondG (L (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLG_RE

theorem fail_LPLG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (L (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPL_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPLG_GHXRO

theorem fail_LPLG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (L (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPL_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPLG_GHXOWC

theorem fail_LPLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPLG_GHMEWC

theorem fail_LPLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLH_GMRE

theorem fail_LPLH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (L (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPL_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPLH_GHXRO

theorem fail_LPLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPLH_GHMEWC

theorem fail_LPLH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (L (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPL_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPLH_GHXOWC

theorem fail_LPLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P (L t)))) := by
  intro h
  have stop : ¬ M (S (L (P (L (⟨2, by decide⟩ : B))))) (L (P (L (⟨2, by decide⟩ : B)))) := beyondM (L (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLM_RE

theorem fail_LPLM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (L (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPL_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPLM_GHXRO

theorem fail_LPLM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (L (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPL_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPLM_GHXOWC

theorem fail_LPLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPLM_GHMEWC

theorem fail_LPLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLX_GMRE

theorem fail_LPLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPLX_GHXRO

theorem fail_LPLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPLX_GHMEWC

theorem fail_LPLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPLX_GHXOWC

theorem fail_LPLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P (L t)))) := by
  intro h
  have stop : ¬ O (L (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLO_GMRE

theorem fail_LPLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P (L t)))) := by
  intro h
  have stop : ¬ O (L (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPLO_GHXRO

theorem fail_LPLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P (L t)))) := by
  intro h
  have stop : ¬ O (L (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPLO_GHMEWC

theorem fail_LPLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P (L t)))) := by
  intro h
  have stop : ¬ O (L (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPLO_GHXOWC

theorem fail_LPLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P (L t)))) := by
  intro h
  have stop : ¬ W (L (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLW_GMRE

theorem fail_LPLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P (L t)))) := by
  intro h
  have stop : ¬ W (L (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPL_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPLW_GHXRO

theorem fail_LPLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P (L t)))) := by
  intro h
  have stop : ¬ W (L (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPLW_GHMEWC

theorem fail_LPLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P (L t)))) := by
  intro h
  have stop : ¬ W (L (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPL_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPLW_GHXOWC

theorem fail_LPLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (P (L t)))) := by
  intro h
  have stop : ¬ C (L (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPLC_GMRE

theorem fail_LPLC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (L (P (L t)))) := by
  intro h
  have stop : ¬ C (L (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPL_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPLC_GHXRO

theorem fail_LPLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (P (L t)))) := by
  intro h
  have stop : ¬ C (L (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPLC_GHMEWC

theorem fail_LPLC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (L (P (L t)))) := by
  intro h
  have stop : ¬ C (L (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPL_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPLC_GHXOWC

theorem fail_LPPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P (L t)))) := by
  intro h
  have stop : ¬ G (S (P (P (L (⟨2, by decide⟩ : B))))) (P (P (L (⟨2, by decide⟩ : B)))) := beyondG (P (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPG_RE

theorem fail_LPPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPPG_GHXRO

theorem fail_LPPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPPG_GHXOWC

theorem fail_LPPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (P (L t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPPG_GHMEWC

theorem fail_LPPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPH_GMRE

theorem fail_LPPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPPH_GHXRO

theorem fail_LPPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPPH_GHMEWC

theorem fail_LPPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (P (L t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPPH_GHXOWC

theorem fail_LPPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (P (L t)))) := by
  intro h
  have stop : ¬ M (S (P (P (L (⟨2, by decide⟩ : B))))) (P (P (L (⟨2, by decide⟩ : B)))) := beyondM (P (P (L (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (L (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPM_RE

theorem fail_LPPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (L (⟨5, by decide⟩ : B)))) := by
    rw [value_LPP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcL_G_3_5 srcL_H_3_5 srcL_X_3_5 srcL_R_0_5 srcL_O_0_5)
#print axioms fail_LPPM_GHXRO

theorem fail_LPPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (L (⟨25, by decide⟩ : B)))) := by
    rw [value_LPP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcL_G_3_25 srcL_H_3_25 srcL_X_3_25 srcL_O_0_25 srcL_W_0_25 srcL_C_0_25)
#print axioms fail_LPPM_GHXOWC

theorem fail_LPPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P (L t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (L (⟨36, by decide⟩ : B)))) := by
    rw [value_LPP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcL_G_3_36 srcL_H_3_36 srcL_M_3_36 srcL_E_0_36 srcL_W_0_36 srcL_C_0_36)
#print axioms fail_LPPM_GHMEWC

theorem fail_LPPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPX_GMRE

theorem fail_LPPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPPX_GHXRO

theorem fail_LPPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPPX_GHMEWC

theorem fail_LPPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (P (L t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPPX_GHXOWC

theorem fail_LPPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (P (L t)))) := by
  intro h
  have stop : ¬ O (P (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPO_GMRE

theorem fail_LPPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (P (L t)))) := by
  intro h
  have stop : ¬ O (P (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPPO_GHXRO

theorem fail_LPPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (P (L t)))) := by
  intro h
  have stop : ¬ O (P (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPPO_GHMEWC

theorem fail_LPPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (P (L t)))) := by
  intro h
  have stop : ¬ O (P (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPPO_GHXOWC

theorem fail_LPPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P (L t)))) := by
  intro h
  have stop : ¬ W (P (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPW_GMRE

theorem fail_LPPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P (L t)))) := by
  intro h
  have stop : ¬ W (P (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPPW_GHXRO

theorem fail_LPPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P (L t)))) := by
  intro h
  have stop : ¬ W (P (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPPW_GHMEWC

theorem fail_LPPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P (L t)))) := by
  intro h
  have stop : ¬ W (P (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPPW_GHXOWC

theorem fail_LPPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P (L t)))) := by
  intro h
  have stop : ¬ C (P (P (L (⟨2, by decide⟩ : B)))) := by
    rw [value_LPP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcL_G_2_2 srcL_M_2_2 srcL_R_0_2 srcL_E_0_2)
#print axioms fail_LPPC_GMRE

theorem fail_LPPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P (L t)))) := by
  intro h
  have stop : ¬ C (P (P (L (⟨3, by decide⟩ : B)))) := by
    rw [value_LPP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcL_G_2_3 srcL_H_2_3 srcL_X_2_3 srcL_R_0_3 srcL_O_0_3)
#print axioms fail_LPPC_GHXRO

theorem fail_LPPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P (L t)))) := by
  intro h
  have stop : ¬ C (P (P (L (⟨4, by decide⟩ : B)))) := by
    rw [value_LPP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcL_G_2_4 srcL_H_2_4 srcL_M_2_4 srcL_E_0_4 srcL_W_0_4 srcL_C_0_4)
#print axioms fail_LPPC_GHMEWC

theorem fail_LPPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P (L t)))) := by
  intro h
  have stop : ¬ C (P (P (L (⟨9, by decide⟩ : B)))) := by
    rw [value_LPP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcL_G_2_9 srcL_H_2_9 srcL_X_2_9 srcL_O_0_9 srcL_W_0_9 srcL_C_0_9)
#print axioms fail_LPPC_GHXOWC

end ProofNodes
