import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem srcF_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)
theorem srcF_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide
theorem srcF_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)
theorem srcF_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide
theorem srcF_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide
theorem srcF_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩
theorem srcF_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcF_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide
theorem srcF_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩
theorem srcF_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcF_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcF_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)
theorem srcF_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide
theorem srcF_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcF_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide
theorem srcF_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩
theorem srcF_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩
theorem srcF_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcF_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcF_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide
theorem srcF_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩
theorem srcF_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcF_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide
theorem srcF_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcF_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_G_2_7 : G (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_2_7 : H (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_2_7 : X (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)
theorem srcF_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide
theorem srcF_G_2_16 : G (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_2_16 : H (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcF_M_2_16 : M (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide
theorem srcF_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩
theorem srcF_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcF_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcF_G_3_3 : G (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcF_G_3_4 : G (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_3_4 : H (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcF_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcF_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcF_G_4_36 : G (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_4_36 : H (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcF_M_4_36 : M (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcF_G_5_7 : G (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_5_7 : H (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_5_7 : X (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcF_G_5_16 : G (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_5_16 : H (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcF_G_5_49 : G (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold G; decide
theorem srcF_H_5_49 : H (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by unfold H; decide
theorem srcF_X_5_49 : X (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 5 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases z with rfl | rfl | rfl | rfl <;> decide
theorem srcF_O_0_49 : O (⟨49, by decide⟩ : B) := by unfold O; decide
theorem srcF_W_0_49 : W (⟨49, by decide⟩ : B) := ⟨7, by decide⟩
theorem srcF_C_0_49 : C (⟨49, by decide⟩ : B) := ⟨7, by decide, by decide, by decide⟩
theorem value_FSS_5 : (S (S (F (⟨5, by decide⟩ : B)))) = (⟨122, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSS_25 : (S (S (F (⟨25, by decide⟩ : B)))) = (⟨15511210043330985984000002, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSS_36 : (S (S (F (⟨36, by decide⟩ : B)))) = (⟨371993326789901217467999448150835200000002, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSS_2 : (S (S (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSS_3 : (S (S (F (⟨3, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSS_4 : (S (S (F (⟨4, by decide⟩ : B)))) = (⟨26, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSS_9 : (S (S (F (⟨9, by decide⟩ : B)))) = (⟨362882, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_5 : (D (S (F (⟨5, by decide⟩ : B)))) = (⟨242, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_25 : (D (S (F (⟨25, by decide⟩ : B)))) = (⟨31022420086661971968000002, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_36 : (D (S (F (⟨36, by decide⟩ : B)))) = (⟨743986653579802434935998896301670400000002, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_2 : (D (S (F (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_3 : (D (S (F (⟨3, by decide⟩ : B)))) = (⟨14, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_4 : (D (S (F (⟨4, by decide⟩ : B)))) = (⟨50, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSD_9 : (D (S (F (⟨9, by decide⟩ : B)))) = (⟨725762, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSQ_2 : (Q (S (F (⟨2, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSQ_3 : (Q (S (F (⟨3, by decide⟩ : B)))) = (⟨49, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSQ_4 : (Q (S (F (⟨4, by decide⟩ : B)))) = (⟨625, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSQ_9 : (Q (S (F (⟨9, by decide⟩ : B)))) = (⟨131682620161, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSF_2 : (F (S (F (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSF_3 : (F (S (F (⟨3, by decide⟩ : B)))) = (⟨5040, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSF_4 : (F (S (F (⟨4, by decide⟩ : B)))) = (⟨15511210043330985984000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSL_2 : (L (S (F (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSL_3 : (L (S (F (⟨3, by decide⟩ : B)))) = (⟨420, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSL_4 : (L (S (F (⟨4, by decide⟩ : B)))) = (⟨26771144400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSP_2 : (P (S (F (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSP_3 : (P (S (F (⟨3, by decide⟩ : B)))) = (⟨7, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FSP_4 : (P (S (F (⟨4, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDS_2 : (S (D (F (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDS_3 : (S (D (F (⟨3, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDS_4 : (S (D (F (⟨4, by decide⟩ : B)))) = (⟨49, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDS_9 : (S (D (F (⟨9, by decide⟩ : B)))) = (⟨725761, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDS_7 : (S (D (F (⟨7, by decide⟩ : B)))) = (⟨10081, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDS_16 : (S (D (F (⟨16, by decide⟩ : B)))) = (⟨41845579776001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDD_2 : (D (D (F (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDD_3 : (D (D (F (⟨3, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDD_4 : (D (D (F (⟨4, by decide⟩ : B)))) = (⟨96, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDD_9 : (D (D (F (⟨9, by decide⟩ : B)))) = (⟨1451520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDQ_2 : (Q (D (F (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDQ_3 : (Q (D (F (⟨3, by decide⟩ : B)))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDQ_4 : (Q (D (F (⟨4, by decide⟩ : B)))) = (⟨2304, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDQ_9 : (Q (D (F (⟨9, by decide⟩ : B)))) = (⟨526727577600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDF_2 : (F (D (F (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDF_3 : (F (D (F (⟨3, by decide⟩ : B)))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDF_4 : (F (D (F (⟨4, by decide⟩ : B)))) = (⟨12413915592536072670862289047373375038521486354677760000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDL_2 : (L (D (F (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDL_3 : (L (D (F (⟨3, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDL_4 : (L (D (F (⟨4, by decide⟩ : B)))) = (⟨442720643463713815200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_5 : (P (D (F (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_25 : (P (D (F (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_36 : (P (D (F (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_2 : (P (D (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_3 : (P (D (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_4 : (P (D (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FDP_9 : (P (D (F (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_2 : (S (Q (F (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_3 : (S (Q (F (⟨3, by decide⟩ : B)))) = (⟨37, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_4 : (S (Q (F (⟨4, by decide⟩ : B)))) = (⟨577, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_9 : (S (Q (F (⟨9, by decide⟩ : B)))) = (⟨131681894401, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_7 : (S (Q (F (⟨7, by decide⟩ : B)))) = (⟨25401601, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_16 : (S (Q (F (⟨16, by decide⟩ : B)))) = (⟨437763136697395052544000001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQS_25 : (S (Q (F (⟨25, by decide⟩ : B)))) = (⟨240597637008332048087335626345604448256000000000001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQD_2 : (D (Q (F (⟨2, by decide⟩ : B)))) = (⟨8, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQD_3 : (D (Q (F (⟨3, by decide⟩ : B)))) = (⟨72, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQD_4 : (D (Q (F (⟨4, by decide⟩ : B)))) = (⟨1152, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQD_9 : (D (Q (F (⟨9, by decide⟩ : B)))) = (⟨263363788800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQQ_2 : (Q (Q (F (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQQ_3 : (Q (Q (F (⟨3, by decide⟩ : B)))) = (⟨1296, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQQ_4 : (Q (Q (F (⟨4, by decide⟩ : B)))) = (⟨331776, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQQ_9 : (Q (Q (F (⟨9, by decide⟩ : B)))) = (⟨17340121312772751360000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQF_2 : (F (Q (F (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQF_3 : (F (Q (F (⟨3, by decide⟩ : B)))) = (⟨371993326789901217467999448150835200000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQL_2 : (L (Q (F (⟨2, by decide⟩ : B)))) = (⟨12, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQL_3 : (L (Q (F (⟨3, by decide⟩ : B)))) = (⟨144403552893600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_5 : (P (Q (F (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_25 : (P (Q (F (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_36 : (P (Q (F (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_2 : (P (Q (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_3 : (P (Q (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_4 : (P (Q (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FQP_9 : (P (Q (F (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFS_2 : (S (F (F (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFS_3 : (S (F (F (⟨3, by decide⟩ : B)))) = (⟨721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFS_4 : (S (F (F (⟨4, by decide⟩ : B)))) = (⟨620448401733239439360001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFD_2 : (D (F (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFD_3 : (D (F (F (⟨3, by decide⟩ : B)))) = (⟨1440, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFD_4 : (D (F (F (⟨4, by decide⟩ : B)))) = (⟨1240896803466478878720000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFQ_2 : (Q (F (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFQ_3 : (Q (F (F (⟨3, by decide⟩ : B)))) = (⟨518400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFQ_4 : (Q (F (F (⟨4, by decide⟩ : B)))) = (⟨384956219213331276939737002152967117209600000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFF_2 : (F (F (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFL_2 : (L (F (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFP_3 : (P (F (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFP_4 : (P (F (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FFP_2 : (P (F (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLS_2 : (S (L (F (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLS_3 : (S (L (F (⟨3, by decide⟩ : B)))) = (⟨61, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLS_4 : (S (L (F (⟨4, by decide⟩ : B)))) = (⟨5354228881, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLD_2 : (D (L (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLD_3 : (D (L (F (⟨3, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLD_4 : (D (L (F (⟨4, by decide⟩ : B)))) = (⟨10708457760, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLQ_2 : (Q (L (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLQ_3 : (Q (L (F (⟨3, by decide⟩ : B)))) = (⟨3600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLQ_4 : (Q (L (F (⟨4, by decide⟩ : B)))) = (⟨28667766899426054400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLF_2 : (F (L (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLF_3 : (F (L (F (⟨3, by decide⟩ : B)))) = (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLL_2 : (L (L (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLL_3 : (L (L (F (⟨3, by decide⟩ : B)))) = (⟨9690712164777231700912800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLP_3 : (P (L (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLP_4 : (P (L (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FLP_2 : (P (L (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_5 : (S (P (F (⟨5, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_25 : (S (P (F (⟨25, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_36 : (S (P (F (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_2 : (S (P (F (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_3 : (S (P (F (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_4 : (S (P (F (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPS_9 : (S (P (F (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_7 : (D (P (F (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_16 : (D (P (F (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_49 : (D (P (F (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_5 : (D (P (F (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_25 : (D (P (F (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_36 : (D (P (F (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_2 : (D (P (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_3 : (D (P (F (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_4 : (D (P (F (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPD_9 : (D (P (F (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_7 : (Q (P (F (⟨7, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_16 : (Q (P (F (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_49 : (Q (P (F (⟨49, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_5 : (Q (P (F (⟨5, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_25 : (Q (P (F (⟨25, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_36 : (Q (P (F (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_2 : (Q (P (F (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_3 : (Q (P (F (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_4 : (Q (P (F (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPQ_9 : (Q (P (F (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_5 : (F (P (F (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_25 : (F (P (F (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_36 : (F (P (F (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_2 : (F (P (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_3 : (F (P (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_4 : (F (P (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPF_9 : (F (P (F (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_5 : (L (P (F (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_25 : (L (P (F (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_36 : (L (P (F (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_2 : (L (P (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_3 : (L (P (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_4 : (L (P (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPL_9 : (L (P (F (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_5 : (P (P (F (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_25 : (P (P (F (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_36 : (P (P (F (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_2 : (P (P (F (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_3 : (P (P (F (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_4 : (P (P (F (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_FPP_9 : (P (P (F (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem fail_FSSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S (F t)))) := by
  intro h
  have stop : ¬ G (S (S (S (F (⟨2, by decide⟩ : B))))) (S (S (F (⟨2, by decide⟩ : B)))) := beyondG (S (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSSG_RE

theorem fail_FSSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S (F t)))) := by
  intro h
  have stop : ¬ G (S (S (S (F (⟨3, by decide⟩ : B))))) (S (S (F (⟨3, by decide⟩ : B)))) := beyondG (S (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSSG_RO

theorem fail_FSSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (S (F t)))) := by
  intro h
  have stop : ¬ G (S (S (S (F (⟨4, by decide⟩ : B))))) (S (S (F (⟨4, by decide⟩ : B)))) := beyondG (S (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSSG_EWC

theorem fail_FSSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (S (F t)))) := by
  intro h
  have stop : ¬ G (S (S (S (F (⟨9, by decide⟩ : B))))) (S (S (F (⟨9, by decide⟩ : B)))) := beyondG (S (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSSG_OWC

theorem fail_FSSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S (F t)))) := by
  intro h
  have stop : ¬ H (S (S (S (F (⟨2, by decide⟩ : B))))) (S (S (F (⟨2, by decide⟩ : B)))) := beyondH (S (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSSH_RE

theorem fail_FSSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S (F t)))) := by
  intro h
  have stop : ¬ H (S (S (S (F (⟨3, by decide⟩ : B))))) (S (S (F (⟨3, by decide⟩ : B)))) := beyondH (S (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSSH_RO

theorem fail_FSSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (S (F t)))) := by
  intro h
  have stop : ¬ H (S (S (S (F (⟨4, by decide⟩ : B))))) (S (S (F (⟨4, by decide⟩ : B)))) := beyondH (S (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSSH_EWC

theorem fail_FSSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (S (F t)))) := by
  intro h
  have stop : ¬ H (S (S (S (F (⟨9, by decide⟩ : B))))) (S (S (F (⟨9, by decide⟩ : B)))) := beyondH (S (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSSH_OWC

theorem fail_FSSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (S (F t)))) := by
  intro h
  have stop : ¬ M (S (S (S (F (⟨2, by decide⟩ : B))))) (S (S (F (⟨2, by decide⟩ : B)))) := beyondM (S (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSSM_RE

theorem fail_FSSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FSS_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 122) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FSSM_GHXRO

theorem fail_FSSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FSS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 15511210043330985984000002) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FSSM_GHXOWC

theorem fail_FSSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FSS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 371993326789901217467999448150835200000002) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FSSM_GHMEWC

theorem fail_FSSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSSX_GMRE

theorem fail_FSSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSSX_GHXRO

theorem fail_FSSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSSX_GHMEWC

theorem fail_FSSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSSX_GHXOWC

theorem fail_FSSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (S (F t)))) := by
  intro h
  have stop : ¬ R (S (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSSR_GMRE

theorem fail_FSSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S (F t)))) := by
  intro h
  have stop : ¬ R (S (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSSR_GHXRO

theorem fail_FSSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S (F t)))) := by
  intro h
  have stop : ¬ R (S (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSSR_GHMEWC

theorem fail_FSSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S (F t)))) := by
  intro h
  have stop : ¬ R (S (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSSR_GHXOWC

theorem fail_FSSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (S (F t)))) := by
  intro h
  have stop : ¬ O (S (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSSO_GMRE

theorem fail_FSSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (S (F t)))) := by
  intro h
  have stop : ¬ O (S (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSSO_GHXRO

theorem fail_FSSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (S (F t)))) := by
  intro h
  have stop : ¬ O (S (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSSO_GHMEWC

theorem fail_FSSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (S (F t)))) := by
  intro h
  have stop : ¬ O (S (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSSO_GHXOWC

theorem fail_FSSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S (F t)))) := by
  intro h
  have stop : ¬ W (S (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSS_3]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSSW_GHXRO

theorem fail_FSSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (S (F t)))) := by
  intro h
  have stop : ¬ W (S (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSS_4]
    exact nonsquare (⟨26, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSSW_GHMEWC

theorem fail_FSSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S (F t)))) := by
  intro h
  have stop : ¬ W (S (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSS_9]
    exact nonsquare (⟨362882, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSSW_GHXOWC

theorem fail_FSDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S (F t)))) := by
  intro h
  have stop : ¬ G (S (D (S (F (⟨2, by decide⟩ : B))))) (D (S (F (⟨2, by decide⟩ : B)))) := beyondG (D (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDG_RE

theorem fail_FSDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S (F t)))) := by
  intro h
  have stop : ¬ G (S (D (S (F (⟨3, by decide⟩ : B))))) (D (S (F (⟨3, by decide⟩ : B)))) := beyondG (D (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSDG_RO

theorem fail_FSDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (S (F t)))) := by
  intro h
  have stop : ¬ G (S (D (S (F (⟨4, by decide⟩ : B))))) (D (S (F (⟨4, by decide⟩ : B)))) := beyondG (D (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSDG_EWC

theorem fail_FSDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (S (F t)))) := by
  intro h
  have stop : ¬ G (S (D (S (F (⟨9, by decide⟩ : B))))) (D (S (F (⟨9, by decide⟩ : B)))) := beyondG (D (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSDG_OWC

theorem fail_FSDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S (F t)))) := by
  intro h
  have stop : ¬ H (S (D (S (F (⟨2, by decide⟩ : B))))) (D (S (F (⟨2, by decide⟩ : B)))) := beyondH (D (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDH_RE

theorem fail_FSDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S (F t)))) := by
  intro h
  have stop : ¬ H (S (D (S (F (⟨3, by decide⟩ : B))))) (D (S (F (⟨3, by decide⟩ : B)))) := beyondH (D (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSDH_RO

theorem fail_FSDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (S (F t)))) := by
  intro h
  have stop : ¬ H (S (D (S (F (⟨4, by decide⟩ : B))))) (D (S (F (⟨4, by decide⟩ : B)))) := beyondH (D (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSDH_EWC

theorem fail_FSDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (S (F t)))) := by
  intro h
  have stop : ¬ H (S (D (S (F (⟨9, by decide⟩ : B))))) (D (S (F (⟨9, by decide⟩ : B)))) := beyondH (D (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSDH_OWC

theorem fail_FSDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S (F t)))) := by
  intro h
  have stop : ¬ M (S (D (S (F (⟨2, by decide⟩ : B))))) (D (S (F (⟨2, by decide⟩ : B)))) := beyondM (D (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDM_RE

theorem fail_FSDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FSD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 242) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FSDM_GHXRO

theorem fail_FSDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FSD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 31022420086661971968000002) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FSDM_GHXOWC

theorem fail_FSDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FSD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 743986653579802434935998896301670400000002) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FSDM_GHMEWC

theorem fail_FSDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDX_GMRE

theorem fail_FSDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSDX_GHXRO

theorem fail_FSDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSDX_GHMEWC

theorem fail_FSDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSDX_GHXOWC

theorem fail_FSDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S (F t)))) := by
  intro h
  have stop : ¬ R (D (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDR_GMRE

theorem fail_FSDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S (F t)))) := by
  intro h
  have stop : ¬ R (D (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSDR_GHXRO

theorem fail_FSDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S (F t)))) := by
  intro h
  have stop : ¬ R (D (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSDR_GHMEWC

theorem fail_FSDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S (F t)))) := by
  intro h
  have stop : ¬ R (D (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSDR_GHXOWC

theorem fail_FSDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S (F t)))) := by
  intro h
  have stop : ¬ O (D (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDO_GMRE

theorem fail_FSDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S (F t)))) := by
  intro h
  have stop : ¬ O (D (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSDO_GHXRO

theorem fail_FSDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S (F t)))) := by
  intro h
  have stop : ¬ O (D (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSDO_GHMEWC

theorem fail_FSDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S (F t)))) := by
  intro h
  have stop : ¬ O (D (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSDO_GHXOWC

theorem fail_FSDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S (F t)))) := by
  intro h
  have stop : ¬ W (D (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSD_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSDW_GMRE

theorem fail_FSDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S (F t)))) := by
  intro h
  have stop : ¬ W (D (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSD_3]
    exact nonsquare (⟨14, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSDW_GHXRO

theorem fail_FSDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S (F t)))) := by
  intro h
  have stop : ¬ W (D (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSD_4]
    exact nonsquare (⟨50, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSDW_GHMEWC

theorem fail_FSDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S (F t)))) := by
  intro h
  have stop : ¬ W (D (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSD_9]
    exact nonsquare (⟨725762, by decide⟩ : B) 851 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSDW_GHXOWC

theorem fail_FSQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (F (⟨2, by decide⟩ : B))))) (Q (S (F (⟨2, by decide⟩ : B)))) := beyondG (Q (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSQG_RE

theorem fail_FSQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (F (⟨3, by decide⟩ : B))))) (Q (S (F (⟨3, by decide⟩ : B)))) := beyondG (Q (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSQG_RO

theorem fail_FSQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (S (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (F (⟨4, by decide⟩ : B))))) (Q (S (F (⟨4, by decide⟩ : B)))) := beyondG (Q (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSQG_EWC

theorem fail_FSQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (F (⟨9, by decide⟩ : B))))) (Q (S (F (⟨9, by decide⟩ : B)))) := beyondG (Q (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSQG_OWC

theorem fail_FSQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (F (⟨2, by decide⟩ : B))))) (Q (S (F (⟨2, by decide⟩ : B)))) := beyondH (Q (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSQH_RE

theorem fail_FSQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (F (⟨3, by decide⟩ : B))))) (Q (S (F (⟨3, by decide⟩ : B)))) := beyondH (Q (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSQH_RO

theorem fail_FSQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (S (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (F (⟨4, by decide⟩ : B))))) (Q (S (F (⟨4, by decide⟩ : B)))) := beyondH (Q (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSQH_EWC

theorem fail_FSQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (F (⟨9, by decide⟩ : B))))) (Q (S (F (⟨9, by decide⟩ : B)))) := beyondH (Q (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSQH_OWC

theorem fail_FSQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSQM_GMRE

theorem fail_FSQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 49) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSQM_GHXRO

theorem fail_FSQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 625) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSQM_GHMEWC

theorem fail_FSQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 131682620161) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSQM_GHXOWC

theorem fail_FSQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (S (F t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (F (⟨2, by decide⟩ : B))))) (Q (S (F (⟨2, by decide⟩ : B)))) := beyondX (Q (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSQX_RE

theorem fail_FSQX_RO : ¬ (∀ n t : B, R t → O t → X n (Q (S (F t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (F (⟨3, by decide⟩ : B))))) (Q (S (F (⟨3, by decide⟩ : B)))) := beyondX (Q (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSQX_RO

theorem fail_FSQX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (Q (S (F t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (F (⟨4, by decide⟩ : B))))) (Q (S (F (⟨4, by decide⟩ : B)))) := beyondX (Q (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSQX_EWC

theorem fail_FSQX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (Q (S (F t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (F (⟨9, by decide⟩ : B))))) (Q (S (F (⟨9, by decide⟩ : B)))) := beyondX (Q (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSQX_OWC

theorem fail_FSQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S (F t)))) := by
  intro h
  have stop : ¬ R (Q (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSQ_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSQR_GMRE

theorem fail_FSQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S (F t)))) := by
  intro h
  have stop : ¬ R (Q (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSQ_3]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSQR_GHXRO

theorem fail_FSQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S (F t)))) := by
  intro h
  have stop : ¬ R (Q (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSQ_4]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSQR_GHMEWC

theorem fail_FSQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S (F t)))) := by
  intro h
  have stop : ¬ R (Q (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSQ_9]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSQR_GHXOWC

theorem fail_FSQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (S (F t)))) := by
  intro h
  have stop : ¬ E (Q (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSQE_GMRE

theorem fail_FSQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (S (F t)))) := by
  intro h
  have stop : ¬ E (Q (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSQE_GHXRO

theorem fail_FSQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (S (F t)))) := by
  intro h
  have stop : ¬ E (Q (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSQE_GHMEWC

theorem fail_FSQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (S (F t)))) := by
  intro h
  have stop : ¬ E (Q (S (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FSQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSQE_GHXOWC

theorem fail_FSFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S (F t)))) := by
  intro h
  have stop : ¬ G (S (F (S (F (⟨2, by decide⟩ : B))))) (F (S (F (⟨2, by decide⟩ : B)))) := beyondG (F (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFG_RE

theorem fail_FSFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S (F t)))) := by
  intro h
  have stop : ¬ G (S (F (S (F (⟨3, by decide⟩ : B))))) (F (S (F (⟨3, by decide⟩ : B)))) := beyondG (F (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFG_RO

theorem fail_FSFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (S (F t)))) := by
  intro h
  have stop : ¬ G (S (F (S (F (⟨4, by decide⟩ : B))))) (F (S (F (⟨4, by decide⟩ : B)))) := beyondG (F (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFG_EWC

theorem fail_FSFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S (F t)))) := by
  intro h
  have stop : ¬ G (S (F (S (F (⟨9, by decide⟩ : B))))) (F (S (F (⟨9, by decide⟩ : B)))) := beyondG (F (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSFG_OWC

theorem fail_FSFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S (F t)))) := by
  intro h
  have stop : ¬ H (S (F (S (F (⟨2, by decide⟩ : B))))) (F (S (F (⟨2, by decide⟩ : B)))) := beyondH (F (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFH_RE

theorem fail_FSFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S (F t)))) := by
  intro h
  have stop : ¬ H (S (F (S (F (⟨3, by decide⟩ : B))))) (F (S (F (⟨3, by decide⟩ : B)))) := beyondH (F (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFH_RO

theorem fail_FSFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (S (F t)))) := by
  intro h
  have stop : ¬ H (S (F (S (F (⟨4, by decide⟩ : B))))) (F (S (F (⟨4, by decide⟩ : B)))) := beyondH (F (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFH_EWC

theorem fail_FSFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S (F t)))) := by
  intro h
  have stop : ¬ H (S (F (S (F (⟨9, by decide⟩ : B))))) (F (S (F (⟨9, by decide⟩ : B)))) := beyondH (F (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSFH_OWC

theorem fail_FSFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S (F t)))) := by
  intro h
  have stop : ¬ M (S (F (S (F (⟨2, by decide⟩ : B))))) (F (S (F (⟨2, by decide⟩ : B)))) := beyondM (F (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFM_RE

theorem fail_FSFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S (F t)))) := by
  intro h
  have stop : ¬ M (S (F (S (F (⟨3, by decide⟩ : B))))) (F (S (F (⟨3, by decide⟩ : B)))) := beyondM (F (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFM_RO

theorem fail_FSFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (S (F t)))) := by
  intro h
  have stop : ¬ M (S (F (S (F (⟨4, by decide⟩ : B))))) (F (S (F (⟨4, by decide⟩ : B)))) := beyondM (F (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFM_EWC

theorem fail_FSFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (S (F t)))) := by
  intro h
  have stop : ¬ M (S (F (S (F (⟨9, by decide⟩ : B))))) (F (S (F (⟨9, by decide⟩ : B)))) := beyondM (F (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSFM_OWC

theorem fail_FSFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFX_GMRE

theorem fail_FSFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFX_GHXRO

theorem fail_FSFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFX_GHMEWC

theorem fail_FSFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (S (F t)))) := by
  intro h
  have stop : ¬ X (S (F (S (F (⟨9, by decide⟩ : B))))) (F (S (F (⟨9, by decide⟩ : B)))) := beyondX (F (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSFX_OWC

theorem fail_FSFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S (F t)))) := by
  intro h
  have stop : ¬ R (F (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFR_GMRE

theorem fail_FSFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S (F t)))) := by
  intro h
  have stop : ¬ R (F (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFR_GHXRO

theorem fail_FSFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S (F t)))) := by
  intro h
  have stop : ¬ R (F (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFR_GHMEWC

theorem fail_FSFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S (F t)))) := by
  intro h
  have stop : ¬ O (F (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFO_GMRE

theorem fail_FSFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S (F t)))) := by
  intro h
  have stop : ¬ O (F (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFO_GHXRO

theorem fail_FSFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S (F t)))) := by
  intro h
  have stop : ¬ O (F (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFO_GHMEWC

theorem fail_FSFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S (F t)))) := by
  intro h
  have stop : ¬ W (F (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSF_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSFW_GMRE

theorem fail_FSFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S (F t)))) := by
  intro h
  have stop : ¬ W (F (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSF_3]
    exact nonsquare (⟨5040, by decide⟩ : B) 70 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSFW_GHXRO

theorem fail_FSFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S (F t)))) := by
  intro h
  have stop : ¬ W (F (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSF_4]
    exact nonsquare (⟨15511210043330985984000000, by decide⟩ : B) 3938427356614 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSFW_GHMEWC

theorem fail_FSLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S (F t)))) := by
  intro h
  have stop : ¬ G (S (L (S (F (⟨2, by decide⟩ : B))))) (L (S (F (⟨2, by decide⟩ : B)))) := beyondG (L (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLG_RE

theorem fail_FSLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S (F t)))) := by
  intro h
  have stop : ¬ G (S (L (S (F (⟨3, by decide⟩ : B))))) (L (S (F (⟨3, by decide⟩ : B)))) := beyondG (L (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLG_RO

theorem fail_FSLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (S (F t)))) := by
  intro h
  have stop : ¬ G (S (L (S (F (⟨4, by decide⟩ : B))))) (L (S (F (⟨4, by decide⟩ : B)))) := beyondG (L (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLG_EWC

theorem fail_FSLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S (F t)))) := by
  intro h
  have stop : ¬ G (S (L (S (F (⟨9, by decide⟩ : B))))) (L (S (F (⟨9, by decide⟩ : B)))) := beyondG (L (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSLG_OWC

theorem fail_FSLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S (F t)))) := by
  intro h
  have stop : ¬ H (S (L (S (F (⟨2, by decide⟩ : B))))) (L (S (F (⟨2, by decide⟩ : B)))) := beyondH (L (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLH_RE

theorem fail_FSLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S (F t)))) := by
  intro h
  have stop : ¬ H (S (L (S (F (⟨3, by decide⟩ : B))))) (L (S (F (⟨3, by decide⟩ : B)))) := beyondH (L (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLH_RO

theorem fail_FSLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (S (F t)))) := by
  intro h
  have stop : ¬ H (S (L (S (F (⟨4, by decide⟩ : B))))) (L (S (F (⟨4, by decide⟩ : B)))) := beyondH (L (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLH_EWC

theorem fail_FSLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S (F t)))) := by
  intro h
  have stop : ¬ H (S (L (S (F (⟨9, by decide⟩ : B))))) (L (S (F (⟨9, by decide⟩ : B)))) := beyondH (L (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSLH_OWC

theorem fail_FSLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S (F t)))) := by
  intro h
  have stop : ¬ M (S (L (S (F (⟨2, by decide⟩ : B))))) (L (S (F (⟨2, by decide⟩ : B)))) := beyondM (L (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLM_RE

theorem fail_FSLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S (F t)))) := by
  intro h
  have stop : ¬ M (S (L (S (F (⟨3, by decide⟩ : B))))) (L (S (F (⟨3, by decide⟩ : B)))) := beyondM (L (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLM_RO

theorem fail_FSLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (S (F t)))) := by
  intro h
  have stop : ¬ M (S (L (S (F (⟨4, by decide⟩ : B))))) (L (S (F (⟨4, by decide⟩ : B)))) := beyondM (L (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLM_EWC

theorem fail_FSLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (S (F t)))) := by
  intro h
  have stop : ¬ M (S (L (S (F (⟨9, by decide⟩ : B))))) (L (S (F (⟨9, by decide⟩ : B)))) := beyondM (L (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSLM_OWC

theorem fail_FSLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLX_GMRE

theorem fail_FSLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLX_GHXRO

theorem fail_FSLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLX_GHMEWC

theorem fail_FSLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (S (F t)))) := by
  intro h
  have stop : ¬ X (S (L (S (F (⟨9, by decide⟩ : B))))) (L (S (F (⟨9, by decide⟩ : B)))) := beyondX (L (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSLX_OWC

theorem fail_FSLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S (F t)))) := by
  intro h
  have stop : ¬ R (L (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLR_GMRE

theorem fail_FSLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S (F t)))) := by
  intro h
  have stop : ¬ R (L (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLR_GHXRO

theorem fail_FSLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S (F t)))) := by
  intro h
  have stop : ¬ R (L (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLR_GHMEWC

theorem fail_FSLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S (F t)))) := by
  intro h
  have stop : ¬ O (L (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLO_GMRE

theorem fail_FSLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S (F t)))) := by
  intro h
  have stop : ¬ O (L (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLO_GHXRO

theorem fail_FSLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S (F t)))) := by
  intro h
  have stop : ¬ O (L (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLO_GHMEWC

theorem fail_FSLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S (F t)))) := by
  intro h
  have stop : ¬ W (L (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSL_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSLW_GMRE

theorem fail_FSLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S (F t)))) := by
  intro h
  have stop : ¬ W (L (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSL_3]
    exact nonsquare (⟨420, by decide⟩ : B) 20 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSLW_GHXRO

theorem fail_FSLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S (F t)))) := by
  intro h
  have stop : ¬ W (L (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSL_4]
    exact nonsquare (⟨26771144400, by decide⟩ : B) 163618 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSLW_GHMEWC

theorem fail_FSPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S (F t)))) := by
  intro h
  have stop : ¬ G (S (P (S (F (⟨2, by decide⟩ : B))))) (P (S (F (⟨2, by decide⟩ : B)))) := beyondG (P (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPG_RE

theorem fail_FSPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (S (F t)))) := by
  intro h
  have stop : ¬ G (S (P (S (F (⟨3, by decide⟩ : B))))) (P (S (F (⟨3, by decide⟩ : B)))) := beyondG (P (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPG_RO

theorem fail_FSPG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (P (S (F t)))) := by
  intro h
  have stop : ¬ G (S (P (S (F (⟨4, by decide⟩ : B))))) (P (S (F (⟨4, by decide⟩ : B)))) := beyondG (P (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPG_EWC

theorem fail_FSPG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (P (S (F t)))) := by
  intro h
  have stop : ¬ G (S (P (S (F (⟨9, by decide⟩ : B))))) (P (S (F (⟨9, by decide⟩ : B)))) := beyondG (P (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSPG_OWC

theorem fail_FSPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (S (F t)))) := by
  intro h
  have stop : ¬ H (S (P (S (F (⟨2, by decide⟩ : B))))) (P (S (F (⟨2, by decide⟩ : B)))) := beyondH (P (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPH_RE

theorem fail_FSPH_RO : ¬ (∀ n t : B, R t → O t → H n (P (S (F t)))) := by
  intro h
  have stop : ¬ H (S (P (S (F (⟨3, by decide⟩ : B))))) (P (S (F (⟨3, by decide⟩ : B)))) := beyondH (P (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPH_RO

theorem fail_FSPH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (P (S (F t)))) := by
  intro h
  have stop : ¬ H (S (P (S (F (⟨4, by decide⟩ : B))))) (P (S (F (⟨4, by decide⟩ : B)))) := beyondH (P (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPH_EWC

theorem fail_FSPH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (P (S (F t)))) := by
  intro h
  have stop : ¬ H (S (P (S (F (⟨9, by decide⟩ : B))))) (P (S (F (⟨9, by decide⟩ : B)))) := beyondH (P (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSPH_OWC

theorem fail_FSPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPM_GMRE

theorem fail_FSPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 7) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPM_GHXRO

theorem fail_FSPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPM_GHMEWC

theorem fail_FSPM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (P (S (F t)))) := by
  intro h
  have stop : ¬ M (S (P (S (F (⟨9, by decide⟩ : B))))) (P (S (F (⟨9, by decide⟩ : B)))) := beyondM (P (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSPM_OWC

theorem fail_FSPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (S (F t)))) := by
  intro h
  have stop : ¬ X (S (P (S (F (⟨2, by decide⟩ : B))))) (P (S (F (⟨2, by decide⟩ : B)))) := beyondX (P (S (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPX_RE

theorem fail_FSPX_RO : ¬ (∀ n t : B, R t → O t → X n (P (S (F t)))) := by
  intro h
  have stop : ¬ X (S (P (S (F (⟨3, by decide⟩ : B))))) (P (S (F (⟨3, by decide⟩ : B)))) := beyondX (P (S (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPX_RO

theorem fail_FSPX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (P (S (F t)))) := by
  intro h
  have stop : ¬ X (S (P (S (F (⟨4, by decide⟩ : B))))) (P (S (F (⟨4, by decide⟩ : B)))) := beyondX (P (S (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPX_EWC

theorem fail_FSPX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (P (S (F t)))) := by
  intro h
  have stop : ¬ X (S (P (S (F (⟨9, by decide⟩ : B))))) (P (S (F (⟨9, by decide⟩ : B)))) := beyondX (P (S (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (S (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FSPX_OWC

theorem fail_FSPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (S (F t)))) := by
  intro h
  have stop : ¬ E (P (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPE_GMRE

theorem fail_FSPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (S (F t)))) := by
  intro h
  have stop : ¬ E (P (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPE_GHXRO

theorem fail_FSPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (S (F t)))) := by
  intro h
  have stop : ¬ E (P (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPE_GHMEWC

theorem fail_FSPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S (F t)))) := by
  intro h
  have stop : ¬ W (P (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSP_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPW_GMRE

theorem fail_FSPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S (F t)))) := by
  intro h
  have stop : ¬ W (P (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSP_3]
    exact nonsquare (⟨7, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPW_GHXRO

theorem fail_FSPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S (F t)))) := by
  intro h
  have stop : ¬ W (P (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSP_4]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPW_GHMEWC

theorem fail_FSPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S (F t)))) := by
  intro h
  have stop : ¬ C (P (S (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FSP_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FSPC_GMRE

theorem fail_FSPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S (F t)))) := by
  intro h
  have stop : ¬ C (P (S (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FSP_3]
    exact fun h => incompatible (show R (⟨7, by decide⟩ : B) from primeCert 7 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FSPC_GHXRO

theorem fail_FSPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S (F t)))) := by
  intro h
  have stop : ¬ C (P (S (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FSP_4]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FSPC_GHMEWC

theorem fail_FDSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D (F t)))) := by
  intro h
  have stop : ¬ G (S (S (D (F (⟨2, by decide⟩ : B))))) (S (D (F (⟨2, by decide⟩ : B)))) := beyondG (S (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSG_RE

theorem fail_FDSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D (F t)))) := by
  intro h
  have stop : ¬ G (S (S (D (F (⟨3, by decide⟩ : B))))) (S (D (F (⟨3, by decide⟩ : B)))) := beyondG (S (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSG_RO

theorem fail_FDSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (D (F t)))) := by
  intro h
  have stop : ¬ G (S (S (D (F (⟨4, by decide⟩ : B))))) (S (D (F (⟨4, by decide⟩ : B)))) := beyondG (S (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDSG_EWC

theorem fail_FDSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (D (F t)))) := by
  intro h
  have stop : ¬ G (S (S (D (F (⟨9, by decide⟩ : B))))) (S (D (F (⟨9, by decide⟩ : B)))) := beyondG (S (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSG_OWC

theorem fail_FDSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D (F t)))) := by
  intro h
  have stop : ¬ H (S (S (D (F (⟨2, by decide⟩ : B))))) (S (D (F (⟨2, by decide⟩ : B)))) := beyondH (S (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSH_RE

theorem fail_FDSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D (F t)))) := by
  intro h
  have stop : ¬ H (S (S (D (F (⟨3, by decide⟩ : B))))) (S (D (F (⟨3, by decide⟩ : B)))) := beyondH (S (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSH_RO

theorem fail_FDSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (D (F t)))) := by
  intro h
  have stop : ¬ H (S (S (D (F (⟨4, by decide⟩ : B))))) (S (D (F (⟨4, by decide⟩ : B)))) := beyondH (S (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDSH_EWC

theorem fail_FDSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (D (F t)))) := by
  intro h
  have stop : ¬ H (S (S (D (F (⟨9, by decide⟩ : B))))) (S (D (F (⟨9, by decide⟩ : B)))) := beyondH (S (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSH_OWC

theorem fail_FDSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSM_GMRE

theorem fail_FDSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSM_GHXRO

theorem fail_FDSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 49) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDSM_GHMEWC

theorem fail_FDSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 725761) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSM_GHXOWC

theorem fail_FDSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D (F t)))) := by
  intro h
  have stop : ¬ X (S (S (D (F (⟨2, by decide⟩ : B))))) (S (D (F (⟨2, by decide⟩ : B)))) := beyondX (S (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSX_RE

theorem fail_FDSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (D (F t)))) := by
  intro h
  have stop : ¬ X (S (S (D (F (⟨3, by decide⟩ : B))))) (S (D (F (⟨3, by decide⟩ : B)))) := beyondX (S (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSX_RO

theorem fail_FDSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (D (F t)))) := by
  intro h
  have stop : ¬ X (S (S (D (F (⟨4, by decide⟩ : B))))) (S (D (F (⟨4, by decide⟩ : B)))) := beyondX (S (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDSX_EWC

theorem fail_FDSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (D (F t)))) := by
  intro h
  have stop : ¬ X (S (S (D (F (⟨9, by decide⟩ : B))))) (S (D (F (⟨9, by decide⟩ : B)))) := beyondX (S (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSX_OWC

theorem fail_FDSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (D (F t)))) := by
  intro h
  have stop : ¬ R (S (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDS_4]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDSR_GHMEWC

theorem fail_FDSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D (F t)))) := by
  intro h
  have stop : ¬ R (S (D (F (⟨7, by decide⟩ : B)))) := by
    rw [value_FDS_7]
    exact fun h => incompatible h ⟨17, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcF_G_2_7 srcF_H_2_7 srcF_X_2_7 srcF_R_0_7 srcF_O_0_7)
#print axioms fail_FDSR_GHXRO

theorem fail_FDSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D (F t)))) := by
  intro h
  have stop : ¬ R (S (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDS_9]
    exact fun h => incompatible h ⟨293, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSR_GHXOWC

theorem fail_FDSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D (F t)))) := by
  intro h
  have stop : ¬ E (S (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSE_GMRE

theorem fail_FDSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D (F t)))) := by
  intro h
  have stop : ¬ E (S (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSE_GHXRO

theorem fail_FDSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D (F t)))) := by
  intro h
  have stop : ¬ E (S (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDSE_GHMEWC

theorem fail_FDSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D (F t)))) := by
  intro h
  have stop : ¬ E (S (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSE_GHXOWC

theorem fail_FDSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (D (F t)))) := by
  intro h
  have stop : ¬ W (S (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSW_GMRE

theorem fail_FDSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D (F t)))) := by
  intro h
  have stop : ¬ W (S (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDS_3]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSW_GHXRO

theorem fail_FDSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D (F t)))) := by
  intro h
  have stop : ¬ W (S (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDS_9]
    exact nonsquare (⟨725761, by decide⟩ : B) 851 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDSW_GHXOWC

theorem fail_FDSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D (F t)))) := by
  intro h
  have stop : ¬ W (S (D (F (⟨16, by decide⟩ : B)))) := by
    rw [value_FDS_16]
    exact nonsquare (⟨41845579776001, by decide⟩ : B) 6468815 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcF_G_2_16 srcF_H_2_16 srcF_M_2_16 srcF_E_0_16 srcF_W_0_16 srcF_C_0_16)
#print axioms fail_FDSW_GHMEWC

theorem fail_FDSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (D (F t)))) := by
  intro h
  have stop : ¬ C (S (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDSC_GMRE

theorem fail_FDSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D (F t)))) := by
  intro h
  have stop : ¬ C (S (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDS_3]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDSC_GHXRO

theorem fail_FDDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D (F t)))) := by
  intro h
  have stop : ¬ G (S (D (D (F (⟨2, by decide⟩ : B))))) (D (D (F (⟨2, by decide⟩ : B)))) := beyondG (D (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDG_RE

theorem fail_FDDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D (F t)))) := by
  intro h
  have stop : ¬ G (S (D (D (F (⟨3, by decide⟩ : B))))) (D (D (F (⟨3, by decide⟩ : B)))) := beyondG (D (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDG_RO

theorem fail_FDDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (D (F t)))) := by
  intro h
  have stop : ¬ G (S (D (D (F (⟨4, by decide⟩ : B))))) (D (D (F (⟨4, by decide⟩ : B)))) := beyondG (D (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDG_EWC

theorem fail_FDDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D (F t)))) := by
  intro h
  have stop : ¬ G (S (D (D (F (⟨9, by decide⟩ : B))))) (D (D (F (⟨9, by decide⟩ : B)))) := beyondG (D (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDG_OWC

theorem fail_FDDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D (F t)))) := by
  intro h
  have stop : ¬ H (S (D (D (F (⟨2, by decide⟩ : B))))) (D (D (F (⟨2, by decide⟩ : B)))) := beyondH (D (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDH_RE

theorem fail_FDDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D (F t)))) := by
  intro h
  have stop : ¬ H (S (D (D (F (⟨3, by decide⟩ : B))))) (D (D (F (⟨3, by decide⟩ : B)))) := beyondH (D (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDH_RO

theorem fail_FDDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (D (F t)))) := by
  intro h
  have stop : ¬ H (S (D (D (F (⟨4, by decide⟩ : B))))) (D (D (F (⟨4, by decide⟩ : B)))) := beyondH (D (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDH_EWC

theorem fail_FDDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D (F t)))) := by
  intro h
  have stop : ¬ H (S (D (D (F (⟨9, by decide⟩ : B))))) (D (D (F (⟨9, by decide⟩ : B)))) := beyondH (D (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDH_OWC

theorem fail_FDDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D (F t)))) := by
  intro h
  have stop : ¬ M (S (D (D (F (⟨2, by decide⟩ : B))))) (D (D (F (⟨2, by decide⟩ : B)))) := beyondM (D (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDM_RE

theorem fail_FDDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (D (F t)))) := by
  intro h
  have stop : ¬ M (S (D (D (F (⟨3, by decide⟩ : B))))) (D (D (F (⟨3, by decide⟩ : B)))) := beyondM (D (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDM_RO

theorem fail_FDDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (D (F t)))) := by
  intro h
  have stop : ¬ M (S (D (D (F (⟨4, by decide⟩ : B))))) (D (D (F (⟨4, by decide⟩ : B)))) := beyondM (D (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDM_EWC

theorem fail_FDDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (D (F t)))) := by
  intro h
  have stop : ¬ M (S (D (D (F (⟨9, by decide⟩ : B))))) (D (D (F (⟨9, by decide⟩ : B)))) := beyondM (D (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDM_OWC

theorem fail_FDDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDX_GMRE

theorem fail_FDDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDX_GHXRO

theorem fail_FDDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDX_GHMEWC

theorem fail_FDDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDX_GHXOWC

theorem fail_FDDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D (F t)))) := by
  intro h
  have stop : ¬ R (D (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDR_GMRE

theorem fail_FDDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D (F t)))) := by
  intro h
  have stop : ¬ R (D (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDR_GHXRO

theorem fail_FDDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D (F t)))) := by
  intro h
  have stop : ¬ R (D (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDR_GHMEWC

theorem fail_FDDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D (F t)))) := by
  intro h
  have stop : ¬ R (D (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDR_GHXOWC

theorem fail_FDDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D (F t)))) := by
  intro h
  have stop : ¬ O (D (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDO_GMRE

theorem fail_FDDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D (F t)))) := by
  intro h
  have stop : ¬ O (D (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDO_GHXRO

theorem fail_FDDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D (F t)))) := by
  intro h
  have stop : ¬ O (D (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDO_GHMEWC

theorem fail_FDDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D (F t)))) := by
  intro h
  have stop : ¬ O (D (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDO_GHXOWC

theorem fail_FDDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (D (F t)))) := by
  intro h
  have stop : ¬ W (D (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDDW_GMRE

theorem fail_FDDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (D (F t)))) := by
  intro h
  have stop : ¬ W (D (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDD_3]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDDW_GHXRO

theorem fail_FDDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (D (F t)))) := by
  intro h
  have stop : ¬ W (D (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDD_4]
    exact nonsquare (⟨96, by decide⟩ : B) 9 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDDW_GHMEWC

theorem fail_FDDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (D (F t)))) := by
  intro h
  have stop : ¬ W (D (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDD_9]
    exact nonsquare (⟨1451520, by decide⟩ : B) 1204 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDDW_GHXOWC

theorem fail_FDQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (F (⟨2, by decide⟩ : B))))) (Q (D (F (⟨2, by decide⟩ : B)))) := beyondG (Q (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDQG_RE

theorem fail_FDQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (F (⟨3, by decide⟩ : B))))) (Q (D (F (⟨3, by decide⟩ : B)))) := beyondG (Q (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDQG_RO

theorem fail_FDQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (F (⟨4, by decide⟩ : B))))) (Q (D (F (⟨4, by decide⟩ : B)))) := beyondG (Q (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDQG_EWC

theorem fail_FDQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (F (⟨9, by decide⟩ : B))))) (Q (D (F (⟨9, by decide⟩ : B)))) := beyondG (Q (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDQG_OWC

theorem fail_FDQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (F (⟨2, by decide⟩ : B))))) (Q (D (F (⟨2, by decide⟩ : B)))) := beyondH (Q (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDQH_RE

theorem fail_FDQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (F (⟨3, by decide⟩ : B))))) (Q (D (F (⟨3, by decide⟩ : B)))) := beyondH (Q (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDQH_RO

theorem fail_FDQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (F (⟨4, by decide⟩ : B))))) (Q (D (F (⟨4, by decide⟩ : B)))) := beyondH (Q (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDQH_EWC

theorem fail_FDQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (F (⟨9, by decide⟩ : B))))) (Q (D (F (⟨9, by decide⟩ : B)))) := beyondH (Q (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDQH_OWC

theorem fail_FDQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (F (⟨2, by decide⟩ : B))))) (Q (D (F (⟨2, by decide⟩ : B)))) := beyondM (Q (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDQM_RE

theorem fail_FDQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (D (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (F (⟨3, by decide⟩ : B))))) (Q (D (F (⟨3, by decide⟩ : B)))) := beyondM (Q (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDQM_RO

theorem fail_FDQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (D (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (F (⟨4, by decide⟩ : B))))) (Q (D (F (⟨4, by decide⟩ : B)))) := beyondM (Q (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDQM_EWC

theorem fail_FDQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (D (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (F (⟨9, by decide⟩ : B))))) (Q (D (F (⟨9, by decide⟩ : B)))) := beyondM (Q (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDQM_OWC

theorem fail_FDQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDQX_GMRE

theorem fail_FDQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDQX_GHXRO

theorem fail_FDQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDQX_GHMEWC

theorem fail_FDQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDQX_GHXOWC

theorem fail_FDQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D (F t)))) := by
  intro h
  have stop : ¬ R (Q (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDQR_GMRE

theorem fail_FDQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D (F t)))) := by
  intro h
  have stop : ¬ R (Q (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDQR_GHXRO

theorem fail_FDQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D (F t)))) := by
  intro h
  have stop : ¬ R (Q (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDQR_GHMEWC

theorem fail_FDQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D (F t)))) := by
  intro h
  have stop : ¬ R (Q (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDQR_GHXOWC

theorem fail_FDQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D (F t)))) := by
  intro h
  have stop : ¬ O (Q (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDQO_GMRE

theorem fail_FDQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D (F t)))) := by
  intro h
  have stop : ¬ O (Q (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDQO_GHXRO

theorem fail_FDQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D (F t)))) := by
  intro h
  have stop : ¬ O (Q (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDQO_GHMEWC

theorem fail_FDQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D (F t)))) := by
  intro h
  have stop : ¬ O (Q (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDQO_GHXOWC

theorem fail_FDFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D (F t)))) := by
  intro h
  have stop : ¬ G (S (F (D (F (⟨2, by decide⟩ : B))))) (F (D (F (⟨2, by decide⟩ : B)))) := beyondG (F (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFG_RE

theorem fail_FDFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D (F t)))) := by
  intro h
  have stop : ¬ G (S (F (D (F (⟨3, by decide⟩ : B))))) (F (D (F (⟨3, by decide⟩ : B)))) := beyondG (F (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFG_RO

theorem fail_FDFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D (F t)))) := by
  intro h
  have stop : ¬ G (S (F (D (F (⟨4, by decide⟩ : B))))) (F (D (F (⟨4, by decide⟩ : B)))) := beyondG (F (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFG_EWC

theorem fail_FDFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D (F t)))) := by
  intro h
  have stop : ¬ G (S (F (D (F (⟨9, by decide⟩ : B))))) (F (D (F (⟨9, by decide⟩ : B)))) := beyondG (F (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDFG_OWC

theorem fail_FDFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D (F t)))) := by
  intro h
  have stop : ¬ H (S (F (D (F (⟨2, by decide⟩ : B))))) (F (D (F (⟨2, by decide⟩ : B)))) := beyondH (F (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFH_RE

theorem fail_FDFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D (F t)))) := by
  intro h
  have stop : ¬ H (S (F (D (F (⟨3, by decide⟩ : B))))) (F (D (F (⟨3, by decide⟩ : B)))) := beyondH (F (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFH_RO

theorem fail_FDFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D (F t)))) := by
  intro h
  have stop : ¬ H (S (F (D (F (⟨4, by decide⟩ : B))))) (F (D (F (⟨4, by decide⟩ : B)))) := beyondH (F (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFH_EWC

theorem fail_FDFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D (F t)))) := by
  intro h
  have stop : ¬ H (S (F (D (F (⟨9, by decide⟩ : B))))) (F (D (F (⟨9, by decide⟩ : B)))) := beyondH (F (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDFH_OWC

theorem fail_FDFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D (F t)))) := by
  intro h
  have stop : ¬ M (S (F (D (F (⟨2, by decide⟩ : B))))) (F (D (F (⟨2, by decide⟩ : B)))) := beyondM (F (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFM_RE

theorem fail_FDFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D (F t)))) := by
  intro h
  have stop : ¬ M (S (F (D (F (⟨3, by decide⟩ : B))))) (F (D (F (⟨3, by decide⟩ : B)))) := beyondM (F (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFM_RO

theorem fail_FDFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (D (F t)))) := by
  intro h
  have stop : ¬ M (S (F (D (F (⟨4, by decide⟩ : B))))) (F (D (F (⟨4, by decide⟩ : B)))) := beyondM (F (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFM_EWC

theorem fail_FDFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (D (F t)))) := by
  intro h
  have stop : ¬ M (S (F (D (F (⟨9, by decide⟩ : B))))) (F (D (F (⟨9, by decide⟩ : B)))) := beyondM (F (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDFM_OWC

theorem fail_FDFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFX_GMRE

theorem fail_FDFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFX_GHXRO

theorem fail_FDFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFX_GHMEWC

theorem fail_FDFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (D (F t)))) := by
  intro h
  have stop : ¬ X (S (F (D (F (⟨9, by decide⟩ : B))))) (F (D (F (⟨9, by decide⟩ : B)))) := beyondX (F (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDFX_OWC

theorem fail_FDFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D (F t)))) := by
  intro h
  have stop : ¬ R (F (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFR_GMRE

theorem fail_FDFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D (F t)))) := by
  intro h
  have stop : ¬ R (F (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFR_GHXRO

theorem fail_FDFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D (F t)))) := by
  intro h
  have stop : ¬ R (F (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFR_GHMEWC

theorem fail_FDFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D (F t)))) := by
  intro h
  have stop : ¬ O (F (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFO_GMRE

theorem fail_FDFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D (F t)))) := by
  intro h
  have stop : ¬ O (F (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFO_GHXRO

theorem fail_FDFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D (F t)))) := by
  intro h
  have stop : ¬ O (F (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFO_GHMEWC

theorem fail_FDFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D (F t)))) := by
  intro h
  have stop : ¬ W (F (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDFW_GMRE

theorem fail_FDFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D (F t)))) := by
  intro h
  have stop : ¬ W (F (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDF_3]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDFW_GHXRO

theorem fail_FDFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D (F t)))) := by
  intro h
  have stop : ¬ W (F (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDF_4]
    exact nonsquare (⟨12413915592536072670862289047373375038521486354677760000000000, by decide⟩ : B) 3523338699662022653505900576721 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDFW_GHMEWC

theorem fail_FDLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D (F t)))) := by
  intro h
  have stop : ¬ G (S (L (D (F (⟨2, by decide⟩ : B))))) (L (D (F (⟨2, by decide⟩ : B)))) := beyondG (L (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLG_RE

theorem fail_FDLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D (F t)))) := by
  intro h
  have stop : ¬ G (S (L (D (F (⟨3, by decide⟩ : B))))) (L (D (F (⟨3, by decide⟩ : B)))) := beyondG (L (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLG_RO

theorem fail_FDLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D (F t)))) := by
  intro h
  have stop : ¬ G (S (L (D (F (⟨4, by decide⟩ : B))))) (L (D (F (⟨4, by decide⟩ : B)))) := beyondG (L (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLG_EWC

theorem fail_FDLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D (F t)))) := by
  intro h
  have stop : ¬ G (S (L (D (F (⟨9, by decide⟩ : B))))) (L (D (F (⟨9, by decide⟩ : B)))) := beyondG (L (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDLG_OWC

theorem fail_FDLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D (F t)))) := by
  intro h
  have stop : ¬ H (S (L (D (F (⟨2, by decide⟩ : B))))) (L (D (F (⟨2, by decide⟩ : B)))) := beyondH (L (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLH_RE

theorem fail_FDLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D (F t)))) := by
  intro h
  have stop : ¬ H (S (L (D (F (⟨3, by decide⟩ : B))))) (L (D (F (⟨3, by decide⟩ : B)))) := beyondH (L (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLH_RO

theorem fail_FDLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D (F t)))) := by
  intro h
  have stop : ¬ H (S (L (D (F (⟨4, by decide⟩ : B))))) (L (D (F (⟨4, by decide⟩ : B)))) := beyondH (L (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLH_EWC

theorem fail_FDLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D (F t)))) := by
  intro h
  have stop : ¬ H (S (L (D (F (⟨9, by decide⟩ : B))))) (L (D (F (⟨9, by decide⟩ : B)))) := beyondH (L (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDLH_OWC

theorem fail_FDLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D (F t)))) := by
  intro h
  have stop : ¬ M (S (L (D (F (⟨2, by decide⟩ : B))))) (L (D (F (⟨2, by decide⟩ : B)))) := beyondM (L (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLM_RE

theorem fail_FDLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D (F t)))) := by
  intro h
  have stop : ¬ M (S (L (D (F (⟨3, by decide⟩ : B))))) (L (D (F (⟨3, by decide⟩ : B)))) := beyondM (L (D (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLM_RO

theorem fail_FDLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (D (F t)))) := by
  intro h
  have stop : ¬ M (S (L (D (F (⟨4, by decide⟩ : B))))) (L (D (F (⟨4, by decide⟩ : B)))) := beyondM (L (D (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLM_EWC

theorem fail_FDLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (D (F t)))) := by
  intro h
  have stop : ¬ M (S (L (D (F (⟨9, by decide⟩ : B))))) (L (D (F (⟨9, by decide⟩ : B)))) := beyondM (L (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDLM_OWC

theorem fail_FDLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLX_GMRE

theorem fail_FDLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLX_GHXRO

theorem fail_FDLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLX_GHMEWC

theorem fail_FDLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (D (F t)))) := by
  intro h
  have stop : ¬ X (S (L (D (F (⟨9, by decide⟩ : B))))) (L (D (F (⟨9, by decide⟩ : B)))) := beyondX (L (D (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDLX_OWC

theorem fail_FDLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D (F t)))) := by
  intro h
  have stop : ¬ R (L (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLR_GMRE

theorem fail_FDLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D (F t)))) := by
  intro h
  have stop : ¬ R (L (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLR_GHXRO

theorem fail_FDLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D (F t)))) := by
  intro h
  have stop : ¬ R (L (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLR_GHMEWC

theorem fail_FDLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D (F t)))) := by
  intro h
  have stop : ¬ O (L (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLO_GMRE

theorem fail_FDLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D (F t)))) := by
  intro h
  have stop : ¬ O (L (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLO_GHXRO

theorem fail_FDLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D (F t)))) := by
  intro h
  have stop : ¬ O (L (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLO_GHMEWC

theorem fail_FDLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D (F t)))) := by
  intro h
  have stop : ¬ W (L (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDLW_GMRE

theorem fail_FDLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D (F t)))) := by
  intro h
  have stop : ¬ W (L (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDL_3]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDLW_GHXRO

theorem fail_FDLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D (F t)))) := by
  intro h
  have stop : ¬ W (L (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDL_4]
    exact nonsquare (⟨442720643463713815200, by decide⟩ : B) 21040927818 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDLW_GHMEWC

theorem fail_FDPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D (F t)))) := by
  intro h
  have stop : ¬ G (S (P (D (F (⟨2, by decide⟩ : B))))) (P (D (F (⟨2, by decide⟩ : B)))) := beyondG (P (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPG_RE

theorem fail_FDPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FDP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FDPG_GHXRO

theorem fail_FDPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FDP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FDPG_GHXOWC

theorem fail_FDPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FDP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FDPG_GHMEWC

theorem fail_FDPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPH_GMRE

theorem fail_FDPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDPH_GHXRO

theorem fail_FDPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDPH_GHMEWC

theorem fail_FDPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDPH_GHXOWC

theorem fail_FDPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D (F t)))) := by
  intro h
  have stop : ¬ M (S (P (D (F (⟨2, by decide⟩ : B))))) (P (D (F (⟨2, by decide⟩ : B)))) := beyondM (P (D (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPM_RE

theorem fail_FDPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FDP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FDPM_GHXRO

theorem fail_FDPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FDP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FDPM_GHXOWC

theorem fail_FDPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FDP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FDPM_GHMEWC

theorem fail_FDPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPX_GMRE

theorem fail_FDPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDPX_GHXRO

theorem fail_FDPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDPX_GHMEWC

theorem fail_FDPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDPX_GHXOWC

theorem fail_FDPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D (F t)))) := by
  intro h
  have stop : ¬ O (P (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPO_GMRE

theorem fail_FDPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D (F t)))) := by
  intro h
  have stop : ¬ O (P (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDPO_GHXRO

theorem fail_FDPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D (F t)))) := by
  intro h
  have stop : ¬ O (P (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDPO_GHMEWC

theorem fail_FDPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D (F t)))) := by
  intro h
  have stop : ¬ O (P (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDPO_GHXOWC

theorem fail_FDPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D (F t)))) := by
  intro h
  have stop : ¬ W (P (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPW_GMRE

theorem fail_FDPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D (F t)))) := by
  intro h
  have stop : ¬ W (P (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDPW_GHXRO

theorem fail_FDPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D (F t)))) := by
  intro h
  have stop : ¬ W (P (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDPW_GHMEWC

theorem fail_FDPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D (F t)))) := by
  intro h
  have stop : ¬ W (P (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDPW_GHXOWC

theorem fail_FDPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D (F t)))) := by
  intro h
  have stop : ¬ C (P (D (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FDP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FDPC_GMRE

theorem fail_FDPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D (F t)))) := by
  intro h
  have stop : ¬ C (P (D (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FDP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FDPC_GHXRO

theorem fail_FDPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D (F t)))) := by
  intro h
  have stop : ¬ C (P (D (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FDP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FDPC_GHMEWC

theorem fail_FDPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D (F t)))) := by
  intro h
  have stop : ¬ C (P (D (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FDP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FDPC_GHXOWC

theorem fail_FQSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (F (⟨2, by decide⟩ : B))))) (S (Q (F (⟨2, by decide⟩ : B)))) := beyondG (S (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSG_RE

theorem fail_FQSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (F (⟨3, by decide⟩ : B))))) (S (Q (F (⟨3, by decide⟩ : B)))) := beyondG (S (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSG_RO

theorem fail_FQSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (F (⟨4, by decide⟩ : B))))) (S (Q (F (⟨4, by decide⟩ : B)))) := beyondG (S (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSG_EWC

theorem fail_FQSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (F (⟨9, by decide⟩ : B))))) (S (Q (F (⟨9, by decide⟩ : B)))) := beyondG (S (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQSG_OWC

theorem fail_FQSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (F (⟨2, by decide⟩ : B))))) (S (Q (F (⟨2, by decide⟩ : B)))) := beyondH (S (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSH_RE

theorem fail_FQSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (F (⟨3, by decide⟩ : B))))) (S (Q (F (⟨3, by decide⟩ : B)))) := beyondH (S (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSH_RO

theorem fail_FQSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (F (⟨4, by decide⟩ : B))))) (S (Q (F (⟨4, by decide⟩ : B)))) := beyondH (S (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSH_EWC

theorem fail_FQSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (F (⟨9, by decide⟩ : B))))) (S (Q (F (⟨9, by decide⟩ : B)))) := beyondH (S (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQSH_OWC

theorem fail_FQSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSM_GMRE

theorem fail_FQSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 37) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSM_GHXRO

theorem fail_FQSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 577) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSM_GHMEWC

theorem fail_FQSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 131681894401) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQSM_GHXOWC

theorem fail_FQSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (F (⟨2, by decide⟩ : B))))) (S (Q (F (⟨2, by decide⟩ : B)))) := beyondX (S (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSX_RE

theorem fail_FQSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (F (⟨3, by decide⟩ : B))))) (S (Q (F (⟨3, by decide⟩ : B)))) := beyondX (S (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSX_RO

theorem fail_FQSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (F (⟨4, by decide⟩ : B))))) (S (Q (F (⟨4, by decide⟩ : B)))) := beyondX (S (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSX_EWC

theorem fail_FQSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (F (⟨9, by decide⟩ : B))))) (S (Q (F (⟨9, by decide⟩ : B)))) := beyondX (S (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQSX_OWC

theorem fail_FQSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q (F t)))) := by
  intro h
  have stop : ¬ R (S (Q (F (⟨7, by decide⟩ : B)))) := by
    rw [value_FQS_7]
    exact fun h => incompatible h ⟨101, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcF_G_2_7 srcF_H_2_7 srcF_X_2_7 srcF_R_0_7 srcF_O_0_7)
#print axioms fail_FQSR_GHXRO

theorem fail_FQSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (Q (F t)))) := by
  intro h
  have stop : ¬ R (S (Q (F (⟨16, by decide⟩ : B)))) := by
    rw [value_FQS_16]
    exact fun h => incompatible h ⟨149, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨16, by decide⟩ : B) srcF_G_2_16 srcF_H_2_16 srcF_M_2_16 srcF_E_0_16 srcF_W_0_16 srcF_C_0_16)
#print axioms fail_FQSR_GHMEWC

theorem fail_FQSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q (F t)))) := by
  intro h
  have stop : ¬ R (S (Q (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FQS_25]
    exact fun h => incompatible h ⟨941, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_2_25 srcF_H_2_25 srcF_X_2_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FQSR_GHXOWC

theorem fail_FQSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (Q (F t)))) := by
  intro h
  have stop : ¬ E (S (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSE_GMRE

theorem fail_FQSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (Q (F t)))) := by
  intro h
  have stop : ¬ E (S (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSE_GHXRO

theorem fail_FQSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (Q (F t)))) := by
  intro h
  have stop : ¬ E (S (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSE_GHMEWC

theorem fail_FQSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (Q (F t)))) := by
  intro h
  have stop : ¬ E (S (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQSE_GHXOWC

theorem fail_FQSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q (F t)))) := by
  intro h
  have stop : ¬ W (S (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQS_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSW_GMRE

theorem fail_FQSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q (F t)))) := by
  intro h
  have stop : ¬ W (S (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQS_3]
    exact nonsquare (⟨37, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSW_GHXRO

theorem fail_FQSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q (F t)))) := by
  intro h
  have stop : ¬ W (S (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQS_4]
    exact nonsquare (⟨577, by decide⟩ : B) 24 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSW_GHMEWC

theorem fail_FQSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q (F t)))) := by
  intro h
  have stop : ¬ W (S (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQS_9]
    exact nonsquare (⟨131681894401, by decide⟩ : B) 362880 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQSW_GHXOWC

theorem fail_FQSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (Q (F t)))) := by
  intro h
  have stop : ¬ C (S (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQS_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQSC_GMRE

theorem fail_FQSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (Q (F t)))) := by
  intro h
  have stop : ¬ C (S (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQS_3]
    exact fun h => incompatible (show R (⟨37, by decide⟩ : B) from primeCert 37 5 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQSC_GHXRO

theorem fail_FQSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (Q (F t)))) := by
  intro h
  have stop : ¬ C (S (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQS_4]
    exact fun h => incompatible (show R (⟨577, by decide⟩ : B) from primeCert 577 23 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQSC_GHMEWC

theorem fail_FQDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (F (⟨2, by decide⟩ : B))))) (D (Q (F (⟨2, by decide⟩ : B)))) := beyondG (D (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDG_RE

theorem fail_FQDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (F (⟨3, by decide⟩ : B))))) (D (Q (F (⟨3, by decide⟩ : B)))) := beyondG (D (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDG_RO

theorem fail_FQDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (F (⟨4, by decide⟩ : B))))) (D (Q (F (⟨4, by decide⟩ : B)))) := beyondG (D (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDG_EWC

theorem fail_FQDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (F (⟨9, by decide⟩ : B))))) (D (Q (F (⟨9, by decide⟩ : B)))) := beyondG (D (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDG_OWC

theorem fail_FQDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (F (⟨2, by decide⟩ : B))))) (D (Q (F (⟨2, by decide⟩ : B)))) := beyondH (D (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDH_RE

theorem fail_FQDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (F (⟨3, by decide⟩ : B))))) (D (Q (F (⟨3, by decide⟩ : B)))) := beyondH (D (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDH_RO

theorem fail_FQDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (F (⟨4, by decide⟩ : B))))) (D (Q (F (⟨4, by decide⟩ : B)))) := beyondH (D (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDH_EWC

theorem fail_FQDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (F (⟨9, by decide⟩ : B))))) (D (Q (F (⟨9, by decide⟩ : B)))) := beyondH (D (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDH_OWC

theorem fail_FQDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (F (⟨2, by decide⟩ : B))))) (D (Q (F (⟨2, by decide⟩ : B)))) := beyondM (D (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDM_RE

theorem fail_FQDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (F (⟨3, by decide⟩ : B))))) (D (Q (F (⟨3, by decide⟩ : B)))) := beyondM (D (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDM_RO

theorem fail_FQDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (F (⟨4, by decide⟩ : B))))) (D (Q (F (⟨4, by decide⟩ : B)))) := beyondM (D (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDM_EWC

theorem fail_FQDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (F (⟨9, by decide⟩ : B))))) (D (Q (F (⟨9, by decide⟩ : B)))) := beyondM (D (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDM_OWC

theorem fail_FQDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDX_GMRE

theorem fail_FQDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDX_GHXRO

theorem fail_FQDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDX_GHMEWC

theorem fail_FQDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDX_GHXOWC

theorem fail_FQDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q (F t)))) := by
  intro h
  have stop : ¬ R (D (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDR_GMRE

theorem fail_FQDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q (F t)))) := by
  intro h
  have stop : ¬ R (D (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDR_GHXRO

theorem fail_FQDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q (F t)))) := by
  intro h
  have stop : ¬ R (D (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDR_GHMEWC

theorem fail_FQDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q (F t)))) := by
  intro h
  have stop : ¬ R (D (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDR_GHXOWC

theorem fail_FQDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q (F t)))) := by
  intro h
  have stop : ¬ O (D (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDO_GMRE

theorem fail_FQDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q (F t)))) := by
  intro h
  have stop : ¬ O (D (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDO_GHXRO

theorem fail_FQDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q (F t)))) := by
  intro h
  have stop : ¬ O (D (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDO_GHMEWC

theorem fail_FQDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q (F t)))) := by
  intro h
  have stop : ¬ O (D (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDO_GHXOWC

theorem fail_FQDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q (F t)))) := by
  intro h
  have stop : ¬ W (D (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQD_2]
    exact nonsquare (⟨8, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQDW_GMRE

theorem fail_FQDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q (F t)))) := by
  intro h
  have stop : ¬ W (D (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQD_3]
    exact nonsquare (⟨72, by decide⟩ : B) 8 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQDW_GHXRO

theorem fail_FQDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q (F t)))) := by
  intro h
  have stop : ¬ W (D (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQD_4]
    exact nonsquare (⟨1152, by decide⟩ : B) 33 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQDW_GHMEWC

theorem fail_FQDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q (F t)))) := by
  intro h
  have stop : ¬ W (D (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQD_9]
    exact nonsquare (⟨263363788800, by decide⟩ : B) 513189 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQDW_GHXOWC

theorem fail_FQQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (F (⟨2, by decide⟩ : B))))) (Q (Q (F (⟨2, by decide⟩ : B)))) := beyondG (Q (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQQG_RE

theorem fail_FQQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (F (⟨3, by decide⟩ : B))))) (Q (Q (F (⟨3, by decide⟩ : B)))) := beyondG (Q (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQQG_RO

theorem fail_FQQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (F (⟨4, by decide⟩ : B))))) (Q (Q (F (⟨4, by decide⟩ : B)))) := beyondG (Q (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQQG_EWC

theorem fail_FQQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (F (⟨9, by decide⟩ : B))))) (Q (Q (F (⟨9, by decide⟩ : B)))) := beyondG (Q (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQQG_OWC

theorem fail_FQQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (F (⟨2, by decide⟩ : B))))) (Q (Q (F (⟨2, by decide⟩ : B)))) := beyondH (Q (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQQH_RE

theorem fail_FQQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (F (⟨3, by decide⟩ : B))))) (Q (Q (F (⟨3, by decide⟩ : B)))) := beyondH (Q (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQQH_RO

theorem fail_FQQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (F (⟨4, by decide⟩ : B))))) (Q (Q (F (⟨4, by decide⟩ : B)))) := beyondH (Q (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQQH_EWC

theorem fail_FQQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (F (⟨9, by decide⟩ : B))))) (Q (Q (F (⟨9, by decide⟩ : B)))) := beyondH (Q (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQQH_OWC

theorem fail_FQQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (F (⟨2, by decide⟩ : B))))) (Q (Q (F (⟨2, by decide⟩ : B)))) := beyondM (Q (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQQM_RE

theorem fail_FQQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (F (⟨3, by decide⟩ : B))))) (Q (Q (F (⟨3, by decide⟩ : B)))) := beyondM (Q (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQQM_RO

theorem fail_FQQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (F (⟨4, by decide⟩ : B))))) (Q (Q (F (⟨4, by decide⟩ : B)))) := beyondM (Q (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQQM_EWC

theorem fail_FQQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (F (⟨9, by decide⟩ : B))))) (Q (Q (F (⟨9, by decide⟩ : B)))) := beyondM (Q (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQQM_OWC

theorem fail_FQQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQQX_GMRE

theorem fail_FQQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQQX_GHXRO

theorem fail_FQQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQQX_GHMEWC

theorem fail_FQQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQQX_GHXOWC

theorem fail_FQQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q (F t)))) := by
  intro h
  have stop : ¬ R (Q (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQQR_GMRE

theorem fail_FQQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q (F t)))) := by
  intro h
  have stop : ¬ R (Q (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQQR_GHXRO

theorem fail_FQQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q (F t)))) := by
  intro h
  have stop : ¬ R (Q (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQQR_GHMEWC

theorem fail_FQQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q (F t)))) := by
  intro h
  have stop : ¬ R (Q (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQQR_GHXOWC

theorem fail_FQQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (Q (F t)))) := by
  intro h
  have stop : ¬ O (Q (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQQO_GMRE

theorem fail_FQQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (Q (F t)))) := by
  intro h
  have stop : ¬ O (Q (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQQO_GHXRO

theorem fail_FQQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (Q (F t)))) := by
  intro h
  have stop : ¬ O (Q (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQQO_GHMEWC

theorem fail_FQQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (Q (F t)))) := by
  intro h
  have stop : ¬ O (Q (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQQO_GHXOWC

theorem fail_FQFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (F (⟨2, by decide⟩ : B))))) (F (Q (F (⟨2, by decide⟩ : B)))) := beyondG (F (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFG_RE

theorem fail_FQFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (F (⟨3, by decide⟩ : B))))) (F (Q (F (⟨3, by decide⟩ : B)))) := beyondG (F (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFG_RO

theorem fail_FQFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (F (⟨4, by decide⟩ : B))))) (F (Q (F (⟨4, by decide⟩ : B)))) := beyondG (F (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQFG_EWC

theorem fail_FQFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (F (⟨9, by decide⟩ : B))))) (F (Q (F (⟨9, by decide⟩ : B)))) := beyondG (F (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQFG_OWC

theorem fail_FQFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (F (⟨2, by decide⟩ : B))))) (F (Q (F (⟨2, by decide⟩ : B)))) := beyondH (F (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFH_RE

theorem fail_FQFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (F (⟨3, by decide⟩ : B))))) (F (Q (F (⟨3, by decide⟩ : B)))) := beyondH (F (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFH_RO

theorem fail_FQFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (F (⟨4, by decide⟩ : B))))) (F (Q (F (⟨4, by decide⟩ : B)))) := beyondH (F (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQFH_EWC

theorem fail_FQFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (F (⟨9, by decide⟩ : B))))) (F (Q (F (⟨9, by decide⟩ : B)))) := beyondH (F (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQFH_OWC

theorem fail_FQFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (F (⟨2, by decide⟩ : B))))) (F (Q (F (⟨2, by decide⟩ : B)))) := beyondM (F (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFM_RE

theorem fail_FQFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (F (⟨3, by decide⟩ : B))))) (F (Q (F (⟨3, by decide⟩ : B)))) := beyondM (F (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFM_RO

theorem fail_FQFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (F (⟨4, by decide⟩ : B))))) (F (Q (F (⟨4, by decide⟩ : B)))) := beyondM (F (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQFM_EWC

theorem fail_FQFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (F (⟨9, by decide⟩ : B))))) (F (Q (F (⟨9, by decide⟩ : B)))) := beyondM (F (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQFM_OWC

theorem fail_FQFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFX_GMRE

theorem fail_FQFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFX_GHXRO

theorem fail_FQFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (F (⟨4, by decide⟩ : B))))) (F (Q (F (⟨4, by decide⟩ : B)))) := beyondX (F (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQFX_EWC

theorem fail_FQFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (F (⟨9, by decide⟩ : B))))) (F (Q (F (⟨9, by decide⟩ : B)))) := beyondX (F (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQFX_OWC

theorem fail_FQFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q (F t)))) := by
  intro h
  have stop : ¬ R (F (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFR_GMRE

theorem fail_FQFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q (F t)))) := by
  intro h
  have stop : ¬ R (F (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFR_GHXRO

theorem fail_FQFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q (F t)))) := by
  intro h
  have stop : ¬ O (F (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFO_GMRE

theorem fail_FQFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q (F t)))) := by
  intro h
  have stop : ¬ O (F (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFO_GHXRO

theorem fail_FQFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q (F t)))) := by
  intro h
  have stop : ¬ W (F (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQF_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQFW_GMRE

theorem fail_FQFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q (F t)))) := by
  intro h
  have stop : ¬ W (F (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQF_3]
    exact nonsquare (⟨371993326789901217467999448150835200000000, by decide⟩ : B) 609912556675054213027 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQFW_GHXRO

theorem fail_FQLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (F (⟨2, by decide⟩ : B))))) (L (Q (F (⟨2, by decide⟩ : B)))) := beyondG (L (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLG_RE

theorem fail_FQLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (F (⟨3, by decide⟩ : B))))) (L (Q (F (⟨3, by decide⟩ : B)))) := beyondG (L (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLG_RO

theorem fail_FQLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (F (⟨4, by decide⟩ : B))))) (L (Q (F (⟨4, by decide⟩ : B)))) := beyondG (L (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQLG_EWC

theorem fail_FQLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (F (⟨9, by decide⟩ : B))))) (L (Q (F (⟨9, by decide⟩ : B)))) := beyondG (L (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQLG_OWC

theorem fail_FQLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (F (⟨2, by decide⟩ : B))))) (L (Q (F (⟨2, by decide⟩ : B)))) := beyondH (L (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLH_RE

theorem fail_FQLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (F (⟨3, by decide⟩ : B))))) (L (Q (F (⟨3, by decide⟩ : B)))) := beyondH (L (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLH_RO

theorem fail_FQLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (F (⟨4, by decide⟩ : B))))) (L (Q (F (⟨4, by decide⟩ : B)))) := beyondH (L (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQLH_EWC

theorem fail_FQLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q (F t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (F (⟨9, by decide⟩ : B))))) (L (Q (F (⟨9, by decide⟩ : B)))) := beyondH (L (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQLH_OWC

theorem fail_FQLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (F (⟨2, by decide⟩ : B))))) (L (Q (F (⟨2, by decide⟩ : B)))) := beyondM (L (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLM_RE

theorem fail_FQLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (F (⟨3, by decide⟩ : B))))) (L (Q (F (⟨3, by decide⟩ : B)))) := beyondM (L (Q (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLM_RO

theorem fail_FQLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (F (⟨4, by decide⟩ : B))))) (L (Q (F (⟨4, by decide⟩ : B)))) := beyondM (L (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQLM_EWC

theorem fail_FQLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (F (⟨9, by decide⟩ : B))))) (L (Q (F (⟨9, by decide⟩ : B)))) := beyondM (L (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQLM_OWC

theorem fail_FQLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLX_GMRE

theorem fail_FQLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLX_GHXRO

theorem fail_FQLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (F (⟨4, by decide⟩ : B))))) (L (Q (F (⟨4, by decide⟩ : B)))) := beyondX (L (Q (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQLX_EWC

theorem fail_FQLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (Q (F t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (F (⟨9, by decide⟩ : B))))) (L (Q (F (⟨9, by decide⟩ : B)))) := beyondX (L (Q (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQLX_OWC

theorem fail_FQLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q (F t)))) := by
  intro h
  have stop : ¬ R (L (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLR_GMRE

theorem fail_FQLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q (F t)))) := by
  intro h
  have stop : ¬ R (L (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLR_GHXRO

theorem fail_FQLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q (F t)))) := by
  intro h
  have stop : ¬ O (L (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLO_GMRE

theorem fail_FQLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q (F t)))) := by
  intro h
  have stop : ¬ O (L (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLO_GHXRO

theorem fail_FQLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q (F t)))) := by
  intro h
  have stop : ¬ W (L (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQL_2]
    exact nonsquare (⟨12, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQLW_GMRE

theorem fail_FQLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q (F t)))) := by
  intro h
  have stop : ¬ W (L (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQL_3]
    exact nonsquare (⟨144403552893600, by decide⟩ : B) 12016802 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQLW_GHXRO

theorem fail_FQPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q (F t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (F (⟨2, by decide⟩ : B))))) (P (Q (F (⟨2, by decide⟩ : B)))) := beyondG (P (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPG_RE

theorem fail_FQPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (Q (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FQP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FQPG_GHXRO

theorem fail_FQPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (Q (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FQP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FQPG_GHXOWC

theorem fail_FQPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (Q (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FQP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FQPG_GHMEWC

theorem fail_FQPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (Q (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPH_GMRE

theorem fail_FQPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (Q (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQPH_GHXRO

theorem fail_FQPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (Q (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQPH_GHMEWC

theorem fail_FQPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (Q (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQPH_GHXOWC

theorem fail_FQPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (Q (F t)))) := by
  intro h
  have stop : ¬ M (S (P (Q (F (⟨2, by decide⟩ : B))))) (P (Q (F (⟨2, by decide⟩ : B)))) := beyondM (P (Q (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPM_RE

theorem fail_FQPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FQP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FQPM_GHXRO

theorem fail_FQPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FQP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FQPM_GHXOWC

theorem fail_FQPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FQP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FQPM_GHMEWC

theorem fail_FQPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPX_GMRE

theorem fail_FQPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQPX_GHXRO

theorem fail_FQPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQPX_GHMEWC

theorem fail_FQPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (Q (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQPX_GHXOWC

theorem fail_FQPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (Q (F t)))) := by
  intro h
  have stop : ¬ O (P (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPO_GMRE

theorem fail_FQPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (Q (F t)))) := by
  intro h
  have stop : ¬ O (P (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQPO_GHXRO

theorem fail_FQPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (Q (F t)))) := by
  intro h
  have stop : ¬ O (P (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQPO_GHMEWC

theorem fail_FQPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (Q (F t)))) := by
  intro h
  have stop : ¬ O (P (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQPO_GHXOWC

theorem fail_FQPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q (F t)))) := by
  intro h
  have stop : ¬ W (P (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPW_GMRE

theorem fail_FQPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q (F t)))) := by
  intro h
  have stop : ¬ W (P (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQPW_GHXRO

theorem fail_FQPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q (F t)))) := by
  intro h
  have stop : ¬ W (P (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQPW_GHMEWC

theorem fail_FQPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q (F t)))) := by
  intro h
  have stop : ¬ W (P (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQPW_GHXOWC

theorem fail_FQPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q (F t)))) := by
  intro h
  have stop : ¬ C (P (Q (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FQP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FQPC_GMRE

theorem fail_FQPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q (F t)))) := by
  intro h
  have stop : ¬ C (P (Q (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FQP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FQPC_GHXRO

theorem fail_FQPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q (F t)))) := by
  intro h
  have stop : ¬ C (P (Q (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FQP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FQPC_GHMEWC

theorem fail_FQPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q (F t)))) := by
  intro h
  have stop : ¬ C (P (Q (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FQP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FQPC_GHXOWC

theorem fail_FFSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F (F t)))) := by
  intro h
  have stop : ¬ G (S (S (F (F (⟨2, by decide⟩ : B))))) (S (F (F (⟨2, by decide⟩ : B)))) := beyondG (S (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSG_RE

theorem fail_FFSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F (F t)))) := by
  intro h
  have stop : ¬ G (S (S (F (F (⟨3, by decide⟩ : B))))) (S (F (F (⟨3, by decide⟩ : B)))) := beyondG (S (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSG_RO

theorem fail_FFSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (F (F t)))) := by
  intro h
  have stop : ¬ G (S (S (F (F (⟨4, by decide⟩ : B))))) (S (F (F (⟨4, by decide⟩ : B)))) := beyondG (S (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSG_EWC

theorem fail_FFSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (F (F t)))) := by
  intro h
  have stop : ¬ G (S (S (F (F (⟨9, by decide⟩ : B))))) (S (F (F (⟨9, by decide⟩ : B)))) := beyondG (S (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFSG_OWC

theorem fail_FFSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F (F t)))) := by
  intro h
  have stop : ¬ H (S (S (F (F (⟨2, by decide⟩ : B))))) (S (F (F (⟨2, by decide⟩ : B)))) := beyondH (S (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSH_RE

theorem fail_FFSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F (F t)))) := by
  intro h
  have stop : ¬ H (S (S (F (F (⟨3, by decide⟩ : B))))) (S (F (F (⟨3, by decide⟩ : B)))) := beyondH (S (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSH_RO

theorem fail_FFSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (F (F t)))) := by
  intro h
  have stop : ¬ H (S (S (F (F (⟨4, by decide⟩ : B))))) (S (F (F (⟨4, by decide⟩ : B)))) := beyondH (S (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSH_EWC

theorem fail_FFSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (F (F t)))) := by
  intro h
  have stop : ¬ H (S (S (F (F (⟨9, by decide⟩ : B))))) (S (F (F (⟨9, by decide⟩ : B)))) := beyondH (S (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFSH_OWC

theorem fail_FFSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSM_GMRE

theorem fail_FFSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 721) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSM_GHXRO

theorem fail_FFSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 620448401733239439360001) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSM_GHMEWC

theorem fail_FFSM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (S (F (F t)))) := by
  intro h
  have stop : ¬ M (S (S (F (F (⟨9, by decide⟩ : B))))) (S (F (F (⟨9, by decide⟩ : B)))) := beyondM (S (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFSM_OWC

theorem fail_FFSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F (F t)))) := by
  intro h
  have stop : ¬ X (S (S (F (F (⟨2, by decide⟩ : B))))) (S (F (F (⟨2, by decide⟩ : B)))) := beyondX (S (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSX_RE

theorem fail_FFSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F (F t)))) := by
  intro h
  have stop : ¬ X (S (S (F (F (⟨3, by decide⟩ : B))))) (S (F (F (⟨3, by decide⟩ : B)))) := beyondX (S (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSX_RO

theorem fail_FFSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (F (F t)))) := by
  intro h
  have stop : ¬ X (S (S (F (F (⟨4, by decide⟩ : B))))) (S (F (F (⟨4, by decide⟩ : B)))) := beyondX (S (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSX_EWC

theorem fail_FFSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (F (F t)))) := by
  intro h
  have stop : ¬ X (S (S (F (F (⟨9, by decide⟩ : B))))) (S (F (F (⟨9, by decide⟩ : B)))) := beyondX (S (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFSX_OWC

theorem fail_FFSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F (F t)))) := by
  intro h
  have stop : ¬ R (S (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFS_3]
    exact fun h => incompatible h ⟨7, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSR_GHXRO

theorem fail_FFSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (F (F t)))) := by
  intro h
  have stop : ¬ R (S (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFS_4]
    exact fun h => incompatible h ⟨811, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSR_GHMEWC

theorem fail_FFSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F (F t)))) := by
  intro h
  have stop : ¬ E (S (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSE_GMRE

theorem fail_FFSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F (F t)))) := by
  intro h
  have stop : ¬ E (S (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSE_GHXRO

theorem fail_FFSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F (F t)))) := by
  intro h
  have stop : ¬ E (S (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSE_GHMEWC

theorem fail_FFSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (F (F t)))) := by
  intro h
  have stop : ¬ W (S (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSW_GMRE

theorem fail_FFSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F (F t)))) := by
  intro h
  have stop : ¬ W (S (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFS_3]
    exact nonsquare (⟨721, by decide⟩ : B) 26 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFSW_GHXRO

theorem fail_FFSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F (F t)))) := by
  intro h
  have stop : ¬ W (S (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFS_4]
    exact nonsquare (⟨620448401733239439360001, by decide⟩ : B) 787685471322 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFSW_GHMEWC

theorem fail_FFSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (F (F t)))) := by
  intro h
  have stop : ¬ C (S (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFSC_GMRE

theorem fail_FFDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F (F t)))) := by
  intro h
  have stop : ¬ G (S (D (F (F (⟨2, by decide⟩ : B))))) (D (F (F (⟨2, by decide⟩ : B)))) := beyondG (D (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFDG_RE

theorem fail_FFDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F (F t)))) := by
  intro h
  have stop : ¬ G (S (D (F (F (⟨3, by decide⟩ : B))))) (D (F (F (⟨3, by decide⟩ : B)))) := beyondG (D (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDG_RO

theorem fail_FFDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (F (F t)))) := by
  intro h
  have stop : ¬ G (S (D (F (F (⟨4, by decide⟩ : B))))) (D (F (F (⟨4, by decide⟩ : B)))) := beyondG (D (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDG_EWC

theorem fail_FFDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F (F t)))) := by
  intro h
  have stop : ¬ G (S (D (F (F (⟨9, by decide⟩ : B))))) (D (F (F (⟨9, by decide⟩ : B)))) := beyondG (D (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFDG_OWC

theorem fail_FFDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F (F t)))) := by
  intro h
  have stop : ¬ H (S (D (F (F (⟨2, by decide⟩ : B))))) (D (F (F (⟨2, by decide⟩ : B)))) := beyondH (D (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFDH_RE

theorem fail_FFDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F (F t)))) := by
  intro h
  have stop : ¬ H (S (D (F (F (⟨3, by decide⟩ : B))))) (D (F (F (⟨3, by decide⟩ : B)))) := beyondH (D (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDH_RO

theorem fail_FFDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (F (F t)))) := by
  intro h
  have stop : ¬ H (S (D (F (F (⟨4, by decide⟩ : B))))) (D (F (F (⟨4, by decide⟩ : B)))) := beyondH (D (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDH_EWC

theorem fail_FFDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F (F t)))) := by
  intro h
  have stop : ¬ H (S (D (F (F (⟨9, by decide⟩ : B))))) (D (F (F (⟨9, by decide⟩ : B)))) := beyondH (D (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFDH_OWC

theorem fail_FFDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F (F t)))) := by
  intro h
  have stop : ¬ M (S (D (F (F (⟨2, by decide⟩ : B))))) (D (F (F (⟨2, by decide⟩ : B)))) := beyondM (D (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFDM_RE

theorem fail_FFDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F (F t)))) := by
  intro h
  have stop : ¬ M (S (D (F (F (⟨3, by decide⟩ : B))))) (D (F (F (⟨3, by decide⟩ : B)))) := beyondM (D (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDM_RO

theorem fail_FFDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (F (F t)))) := by
  intro h
  have stop : ¬ M (S (D (F (F (⟨4, by decide⟩ : B))))) (D (F (F (⟨4, by decide⟩ : B)))) := beyondM (D (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDM_EWC

theorem fail_FFDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (F (F t)))) := by
  intro h
  have stop : ¬ M (S (D (F (F (⟨9, by decide⟩ : B))))) (D (F (F (⟨9, by decide⟩ : B)))) := beyondM (D (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFDM_OWC

theorem fail_FFDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFDX_GMRE

theorem fail_FFDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDX_GHXRO

theorem fail_FFDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDX_GHMEWC

theorem fail_FFDX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (D (F (F t)))) := by
  intro h
  have stop : ¬ X (S (D (F (F (⟨9, by decide⟩ : B))))) (D (F (F (⟨9, by decide⟩ : B)))) := beyondX (D (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFDX_OWC

theorem fail_FFDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F (F t)))) := by
  intro h
  have stop : ¬ R (D (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFDR_GMRE

theorem fail_FFDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F (F t)))) := by
  intro h
  have stop : ¬ R (D (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDR_GHXRO

theorem fail_FFDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F (F t)))) := by
  intro h
  have stop : ¬ R (D (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDR_GHMEWC

theorem fail_FFDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F (F t)))) := by
  intro h
  have stop : ¬ O (D (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFDO_GMRE

theorem fail_FFDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F (F t)))) := by
  intro h
  have stop : ¬ O (D (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDO_GHXRO

theorem fail_FFDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F (F t)))) := by
  intro h
  have stop : ¬ O (D (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDO_GHMEWC

theorem fail_FFDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F (F t)))) := by
  intro h
  have stop : ¬ W (D (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFD_3]
    exact nonsquare (⟨1440, by decide⟩ : B) 37 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFDW_GHXRO

theorem fail_FFDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (F (F t)))) := by
  intro h
  have stop : ¬ W (D (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFD_4]
    exact nonsquare (⟨1240896803466478878720000, by decide⟩ : B) 1113955476429 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFDW_GHMEWC

theorem fail_FFQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (F (⟨2, by decide⟩ : B))))) (Q (F (F (⟨2, by decide⟩ : B)))) := beyondG (Q (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFQG_RE

theorem fail_FFQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (F (⟨3, by decide⟩ : B))))) (Q (F (F (⟨3, by decide⟩ : B)))) := beyondG (Q (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFQG_RO

theorem fail_FFQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (F (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (F (⟨4, by decide⟩ : B))))) (Q (F (F (⟨4, by decide⟩ : B)))) := beyondG (Q (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFQG_EWC

theorem fail_FFQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (F (⟨9, by decide⟩ : B))))) (Q (F (F (⟨9, by decide⟩ : B)))) := beyondG (Q (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFQG_OWC

theorem fail_FFQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (F (⟨2, by decide⟩ : B))))) (Q (F (F (⟨2, by decide⟩ : B)))) := beyondH (Q (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFQH_RE

theorem fail_FFQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (F (⟨3, by decide⟩ : B))))) (Q (F (F (⟨3, by decide⟩ : B)))) := beyondH (Q (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFQH_RO

theorem fail_FFQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (F (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (F (⟨4, by decide⟩ : B))))) (Q (F (F (⟨4, by decide⟩ : B)))) := beyondH (Q (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFQH_EWC

theorem fail_FFQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (F (⟨9, by decide⟩ : B))))) (Q (F (F (⟨9, by decide⟩ : B)))) := beyondH (Q (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFQH_OWC

theorem fail_FFQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (F (⟨2, by decide⟩ : B))))) (Q (F (F (⟨2, by decide⟩ : B)))) := beyondM (Q (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFQM_RE

theorem fail_FFQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (F (⟨3, by decide⟩ : B))))) (Q (F (F (⟨3, by decide⟩ : B)))) := beyondM (Q (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFQM_RO

theorem fail_FFQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (F (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (F (⟨4, by decide⟩ : B))))) (Q (F (F (⟨4, by decide⟩ : B)))) := beyondM (Q (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFQM_EWC

theorem fail_FFQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (F (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (F (⟨9, by decide⟩ : B))))) (Q (F (F (⟨9, by decide⟩ : B)))) := beyondM (Q (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFQM_OWC

theorem fail_FFQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFQX_GMRE

theorem fail_FFQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFQX_GHXRO

theorem fail_FFQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFQX_GHMEWC

theorem fail_FFQX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (Q (F (F t)))) := by
  intro h
  have stop : ¬ X (S (Q (F (F (⟨9, by decide⟩ : B))))) (Q (F (F (⟨9, by decide⟩ : B)))) := beyondX (Q (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFQX_OWC

theorem fail_FFQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F (F t)))) := by
  intro h
  have stop : ¬ R (Q (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFQR_GMRE

theorem fail_FFQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F (F t)))) := by
  intro h
  have stop : ¬ R (Q (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFQR_GHXRO

theorem fail_FFQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F (F t)))) := by
  intro h
  have stop : ¬ R (Q (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFQR_GHMEWC

theorem fail_FFQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F (F t)))) := by
  intro h
  have stop : ¬ O (Q (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFQO_GMRE

theorem fail_FFQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F (F t)))) := by
  intro h
  have stop : ¬ O (Q (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFQO_GHXRO

theorem fail_FFQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F (F t)))) := by
  intro h
  have stop : ¬ O (Q (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFQO_GHMEWC

theorem fail_FFFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F (F t)))) := by
  intro h
  have stop : ¬ G (S (F (F (F (⟨2, by decide⟩ : B))))) (F (F (F (⟨2, by decide⟩ : B)))) := beyondG (F (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFG_RE

theorem fail_FFFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F (F t)))) := by
  intro h
  have stop : ¬ G (S (F (F (F (⟨3, by decide⟩ : B))))) (F (F (F (⟨3, by decide⟩ : B)))) := beyondG (F (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFFG_RO

theorem fail_FFFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (F (F t)))) := by
  intro h
  have stop : ¬ G (S (F (F (F (⟨4, by decide⟩ : B))))) (F (F (F (⟨4, by decide⟩ : B)))) := beyondG (F (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFFG_EWC

theorem fail_FFFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F (F t)))) := by
  intro h
  have stop : ¬ G (S (F (F (F (⟨9, by decide⟩ : B))))) (F (F (F (⟨9, by decide⟩ : B)))) := beyondG (F (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFFG_OWC

theorem fail_FFFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (F (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFH_GMRE

theorem fail_FFFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F (F t)))) := by
  intro h
  have stop : ¬ H (S (F (F (F (⟨3, by decide⟩ : B))))) (F (F (F (⟨3, by decide⟩ : B)))) := beyondH (F (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFFH_RO

theorem fail_FFFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (F (F t)))) := by
  intro h
  have stop : ¬ H (S (F (F (F (⟨4, by decide⟩ : B))))) (F (F (F (⟨4, by decide⟩ : B)))) := beyondH (F (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFFH_EWC

theorem fail_FFFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F (F t)))) := by
  intro h
  have stop : ¬ H (S (F (F (F (⟨9, by decide⟩ : B))))) (F (F (F (⟨9, by decide⟩ : B)))) := beyondH (F (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFFH_OWC

theorem fail_FFFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F (F t)))) := by
  intro h
  have stop : ¬ M (S (F (F (F (⟨2, by decide⟩ : B))))) (F (F (F (⟨2, by decide⟩ : B)))) := beyondM (F (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFM_RE

theorem fail_FFFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F (F t)))) := by
  intro h
  have stop : ¬ M (S (F (F (F (⟨3, by decide⟩ : B))))) (F (F (F (⟨3, by decide⟩ : B)))) := beyondM (F (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFFM_RO

theorem fail_FFFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (F (F t)))) := by
  intro h
  have stop : ¬ M (S (F (F (F (⟨4, by decide⟩ : B))))) (F (F (F (⟨4, by decide⟩ : B)))) := beyondM (F (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFFM_EWC

theorem fail_FFFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (F (F t)))) := by
  intro h
  have stop : ¬ M (S (F (F (F (⟨9, by decide⟩ : B))))) (F (F (F (⟨9, by decide⟩ : B)))) := beyondM (F (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFFM_OWC

theorem fail_FFFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFX_GMRE

theorem fail_FFFX_RO : ¬ (∀ n t : B, R t → O t → X n (F (F (F t)))) := by
  intro h
  have stop : ¬ X (S (F (F (F (⟨3, by decide⟩ : B))))) (F (F (F (⟨3, by decide⟩ : B)))) := beyondX (F (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFFX_RO

theorem fail_FFFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (F (F t)))) := by
  intro h
  have stop : ¬ X (S (F (F (F (⟨4, by decide⟩ : B))))) (F (F (F (⟨4, by decide⟩ : B)))) := beyondX (F (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFFX_EWC

theorem fail_FFFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (F (F t)))) := by
  intro h
  have stop : ¬ X (S (F (F (F (⟨9, by decide⟩ : B))))) (F (F (F (⟨9, by decide⟩ : B)))) := beyondX (F (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFFX_OWC

theorem fail_FFFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F (F t)))) := by
  intro h
  have stop : ¬ O (F (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFO_GMRE

theorem fail_FFFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F (F t)))) := by
  intro h
  have stop : ¬ W (F (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFW_GMRE

theorem fail_FFFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (F (F t)))) := by
  intro h
  have stop : ¬ C (F (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFFC_GMRE

theorem fail_FFLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F (F t)))) := by
  intro h
  have stop : ¬ G (S (L (F (F (⟨2, by decide⟩ : B))))) (L (F (F (⟨2, by decide⟩ : B)))) := beyondG (L (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLG_RE

theorem fail_FFLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F (F t)))) := by
  intro h
  have stop : ¬ G (S (L (F (F (⟨3, by decide⟩ : B))))) (L (F (F (⟨3, by decide⟩ : B)))) := beyondG (L (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFLG_RO

theorem fail_FFLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (F (F t)))) := by
  intro h
  have stop : ¬ G (S (L (F (F (⟨4, by decide⟩ : B))))) (L (F (F (⟨4, by decide⟩ : B)))) := beyondG (L (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFLG_EWC

theorem fail_FFLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F (F t)))) := by
  intro h
  have stop : ¬ G (S (L (F (F (⟨9, by decide⟩ : B))))) (L (F (F (⟨9, by decide⟩ : B)))) := beyondG (L (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFLG_OWC

theorem fail_FFLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (F (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLH_GMRE

theorem fail_FFLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F (F t)))) := by
  intro h
  have stop : ¬ H (S (L (F (F (⟨3, by decide⟩ : B))))) (L (F (F (⟨3, by decide⟩ : B)))) := beyondH (L (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFLH_RO

theorem fail_FFLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (F (F t)))) := by
  intro h
  have stop : ¬ H (S (L (F (F (⟨4, by decide⟩ : B))))) (L (F (F (⟨4, by decide⟩ : B)))) := beyondH (L (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFLH_EWC

theorem fail_FFLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F (F t)))) := by
  intro h
  have stop : ¬ H (S (L (F (F (⟨9, by decide⟩ : B))))) (L (F (F (⟨9, by decide⟩ : B)))) := beyondH (L (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFLH_OWC

theorem fail_FFLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F (F t)))) := by
  intro h
  have stop : ¬ M (S (L (F (F (⟨2, by decide⟩ : B))))) (L (F (F (⟨2, by decide⟩ : B)))) := beyondM (L (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLM_RE

theorem fail_FFLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F (F t)))) := by
  intro h
  have stop : ¬ M (S (L (F (F (⟨3, by decide⟩ : B))))) (L (F (F (⟨3, by decide⟩ : B)))) := beyondM (L (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFLM_RO

theorem fail_FFLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (F (F t)))) := by
  intro h
  have stop : ¬ M (S (L (F (F (⟨4, by decide⟩ : B))))) (L (F (F (⟨4, by decide⟩ : B)))) := beyondM (L (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFLM_EWC

theorem fail_FFLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (F (F t)))) := by
  intro h
  have stop : ¬ M (S (L (F (F (⟨9, by decide⟩ : B))))) (L (F (F (⟨9, by decide⟩ : B)))) := beyondM (L (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFLM_OWC

theorem fail_FFLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLX_GMRE

theorem fail_FFLX_RO : ¬ (∀ n t : B, R t → O t → X n (L (F (F t)))) := by
  intro h
  have stop : ¬ X (S (L (F (F (⟨3, by decide⟩ : B))))) (L (F (F (⟨3, by decide⟩ : B)))) := beyondX (L (F (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFLX_RO

theorem fail_FFLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (F (F t)))) := by
  intro h
  have stop : ¬ X (S (L (F (F (⟨4, by decide⟩ : B))))) (L (F (F (⟨4, by decide⟩ : B)))) := beyondX (L (F (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFLX_EWC

theorem fail_FFLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (F (F t)))) := by
  intro h
  have stop : ¬ X (S (L (F (F (⟨9, by decide⟩ : B))))) (L (F (F (⟨9, by decide⟩ : B)))) := beyondX (L (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFLX_OWC

theorem fail_FFLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F (F t)))) := by
  intro h
  have stop : ¬ O (L (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLO_GMRE

theorem fail_FFLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F (F t)))) := by
  intro h
  have stop : ¬ W (L (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLW_GMRE

theorem fail_FFLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (F (F t)))) := by
  intro h
  have stop : ¬ C (L (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFLC_GMRE

theorem fail_FFPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F (F t)))) := by
  intro h
  have stop : ¬ G (S (P (F (F (⟨2, by decide⟩ : B))))) (P (F (F (⟨2, by decide⟩ : B)))) := beyondG (P (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPG_RE

theorem fail_FFPG_GRO : ¬ (∀ n t : B, G n t → R t → O t → G n (P (F (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_3_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPG_GRO

theorem fail_FFPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (F (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_3_4 srcF_H_3_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPG_GHEWC

theorem fail_FFPG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (P (F (F t)))) := by
  intro h
  have stop : ¬ G (S (P (F (F (⟨9, by decide⟩ : B))))) (P (F (F (⟨9, by decide⟩ : B)))) := beyondG (P (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFPG_OWC

theorem fail_FFPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPH_GMRE

theorem fail_FFPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPH_GHXRO

theorem fail_FFPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPH_GHMEWC

theorem fail_FFPH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (P (F (F t)))) := by
  intro h
  have stop : ¬ H (S (P (F (F (⟨9, by decide⟩ : B))))) (P (F (F (⟨9, by decide⟩ : B)))) := beyondH (P (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFPH_OWC

theorem fail_FFPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F (F t)))) := by
  intro h
  have stop : ¬ M (S (P (F (F (⟨2, by decide⟩ : B))))) (P (F (F (⟨2, by decide⟩ : B)))) := beyondM (P (F (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPM_RE

theorem fail_FFPM_GRO : ¬ (∀ n t : B, G n t → R t → O t → M n (P (F (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_3_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPM_GRO

theorem fail_FFPM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (P (F (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_3_4 srcF_H_3_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPM_GHEWC

theorem fail_FFPM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (P (F (F t)))) := by
  intro h
  have stop : ¬ M (S (P (F (F (⟨9, by decide⟩ : B))))) (P (F (F (⟨9, by decide⟩ : B)))) := beyondM (P (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFPM_OWC

theorem fail_FFPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPX_GMRE

theorem fail_FFPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPX_GHXRO

theorem fail_FFPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPX_GHMEWC

theorem fail_FFPX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (P (F (F t)))) := by
  intro h
  have stop : ¬ X (S (P (F (F (⟨9, by decide⟩ : B))))) (P (F (F (⟨9, by decide⟩ : B)))) := beyondX (P (F (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (F (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FFPX_OWC

theorem fail_FFPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F (F t)))) := by
  intro h
  have stop : ¬ O (P (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPO_GMRE

theorem fail_FFPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F (F t)))) := by
  intro h
  have stop : ¬ O (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPO_GHXRO

theorem fail_FFPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F (F t)))) := by
  intro h
  have stop : ¬ O (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPO_GHMEWC

theorem fail_FFPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F (F t)))) := by
  intro h
  have stop : ¬ W (P (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPW_GMRE

theorem fail_FFPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F (F t)))) := by
  intro h
  have stop : ¬ W (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPW_GHXRO

theorem fail_FFPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F (F t)))) := by
  intro h
  have stop : ¬ W (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPW_GHMEWC

theorem fail_FFPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F (F t)))) := by
  intro h
  have stop : ¬ C (P (F (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FFP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FFPC_GMRE

theorem fail_FFPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F (F t)))) := by
  intro h
  have stop : ¬ C (P (F (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FFP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FFPC_GHXRO

theorem fail_FFPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F (F t)))) := by
  intro h
  have stop : ¬ C (P (F (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FFP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FFPC_GHMEWC

theorem fail_FLSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L (F t)))) := by
  intro h
  have stop : ¬ G (S (S (L (F (⟨2, by decide⟩ : B))))) (S (L (F (⟨2, by decide⟩ : B)))) := beyondG (S (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSG_RE

theorem fail_FLSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L (F t)))) := by
  intro h
  have stop : ¬ G (S (S (L (F (⟨3, by decide⟩ : B))))) (S (L (F (⟨3, by decide⟩ : B)))) := beyondG (S (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSG_RO

theorem fail_FLSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (L (F t)))) := by
  intro h
  have stop : ¬ G (S (S (L (F (⟨4, by decide⟩ : B))))) (S (L (F (⟨4, by decide⟩ : B)))) := beyondG (S (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLSG_EWC

theorem fail_FLSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (L (F t)))) := by
  intro h
  have stop : ¬ G (S (S (L (F (⟨9, by decide⟩ : B))))) (S (L (F (⟨9, by decide⟩ : B)))) := beyondG (S (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLSG_OWC

theorem fail_FLSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L (F t)))) := by
  intro h
  have stop : ¬ H (S (S (L (F (⟨2, by decide⟩ : B))))) (S (L (F (⟨2, by decide⟩ : B)))) := beyondH (S (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSH_RE

theorem fail_FLSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L (F t)))) := by
  intro h
  have stop : ¬ H (S (S (L (F (⟨3, by decide⟩ : B))))) (S (L (F (⟨3, by decide⟩ : B)))) := beyondH (S (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSH_RO

theorem fail_FLSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (L (F t)))) := by
  intro h
  have stop : ¬ H (S (S (L (F (⟨4, by decide⟩ : B))))) (S (L (F (⟨4, by decide⟩ : B)))) := beyondH (S (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLSH_EWC

theorem fail_FLSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (L (F t)))) := by
  intro h
  have stop : ¬ H (S (S (L (F (⟨9, by decide⟩ : B))))) (S (L (F (⟨9, by decide⟩ : B)))) := beyondH (S (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLSH_OWC

theorem fail_FLSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSM_GMRE

theorem fail_FLSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 61) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSM_GHXRO

theorem fail_FLSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5354228881) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLSM_GHMEWC

theorem fail_FLSM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (S (L (F t)))) := by
  intro h
  have stop : ¬ M (S (S (L (F (⟨9, by decide⟩ : B))))) (S (L (F (⟨9, by decide⟩ : B)))) := beyondM (S (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLSM_OWC

theorem fail_FLSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L (F t)))) := by
  intro h
  have stop : ¬ X (S (S (L (F (⟨2, by decide⟩ : B))))) (S (L (F (⟨2, by decide⟩ : B)))) := beyondX (S (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSX_RE

theorem fail_FLSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L (F t)))) := by
  intro h
  have stop : ¬ X (S (S (L (F (⟨3, by decide⟩ : B))))) (S (L (F (⟨3, by decide⟩ : B)))) := beyondX (S (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSX_RO

theorem fail_FLSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (L (F t)))) := by
  intro h
  have stop : ¬ X (S (S (L (F (⟨4, by decide⟩ : B))))) (S (L (F (⟨4, by decide⟩ : B)))) := beyondX (S (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLSX_EWC

theorem fail_FLSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (L (F t)))) := by
  intro h
  have stop : ¬ X (S (S (L (F (⟨9, by decide⟩ : B))))) (S (L (F (⟨9, by decide⟩ : B)))) := beyondX (S (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLSX_OWC

theorem fail_FLSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L (F t)))) := by
  intro h
  have stop : ¬ E (S (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSE_GMRE

theorem fail_FLSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L (F t)))) := by
  intro h
  have stop : ¬ E (S (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSE_GHXRO

theorem fail_FLSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L (F t)))) := by
  intro h
  have stop : ¬ E (S (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLSE_GHMEWC

theorem fail_FLSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L (F t)))) := by
  intro h
  have stop : ¬ W (S (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSW_GMRE

theorem fail_FLSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L (F t)))) := by
  intro h
  have stop : ¬ W (S (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLS_3]
    exact nonsquare (⟨61, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSW_GHXRO

theorem fail_FLSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L (F t)))) := by
  intro h
  have stop : ¬ W (S (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLS_4]
    exact nonsquare (⟨5354228881, by decide⟩ : B) 73172 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLSW_GHMEWC

theorem fail_FLSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L (F t)))) := by
  intro h
  have stop : ¬ C (S (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLSC_GMRE

theorem fail_FLSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L (F t)))) := by
  intro h
  have stop : ¬ C (S (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLS_3]
    exact fun h => incompatible (show R (⟨61, by decide⟩ : B) from primeCert 61 6 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLSC_GHXRO

theorem fail_FLDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L (F t)))) := by
  intro h
  have stop : ¬ G (S (D (L (F (⟨2, by decide⟩ : B))))) (D (L (F (⟨2, by decide⟩ : B)))) := beyondG (D (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLDG_RE

theorem fail_FLDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L (F t)))) := by
  intro h
  have stop : ¬ G (S (D (L (F (⟨3, by decide⟩ : B))))) (D (L (F (⟨3, by decide⟩ : B)))) := beyondG (D (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDG_RO

theorem fail_FLDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (L (F t)))) := by
  intro h
  have stop : ¬ G (S (D (L (F (⟨4, by decide⟩ : B))))) (D (L (F (⟨4, by decide⟩ : B)))) := beyondG (D (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDG_EWC

theorem fail_FLDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L (F t)))) := by
  intro h
  have stop : ¬ G (S (D (L (F (⟨9, by decide⟩ : B))))) (D (L (F (⟨9, by decide⟩ : B)))) := beyondG (D (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLDG_OWC

theorem fail_FLDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L (F t)))) := by
  intro h
  have stop : ¬ H (S (D (L (F (⟨2, by decide⟩ : B))))) (D (L (F (⟨2, by decide⟩ : B)))) := beyondH (D (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLDH_RE

theorem fail_FLDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L (F t)))) := by
  intro h
  have stop : ¬ H (S (D (L (F (⟨3, by decide⟩ : B))))) (D (L (F (⟨3, by decide⟩ : B)))) := beyondH (D (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDH_RO

theorem fail_FLDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (L (F t)))) := by
  intro h
  have stop : ¬ H (S (D (L (F (⟨4, by decide⟩ : B))))) (D (L (F (⟨4, by decide⟩ : B)))) := beyondH (D (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDH_EWC

theorem fail_FLDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L (F t)))) := by
  intro h
  have stop : ¬ H (S (D (L (F (⟨9, by decide⟩ : B))))) (D (L (F (⟨9, by decide⟩ : B)))) := beyondH (D (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLDH_OWC

theorem fail_FLDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L (F t)))) := by
  intro h
  have stop : ¬ M (S (D (L (F (⟨2, by decide⟩ : B))))) (D (L (F (⟨2, by decide⟩ : B)))) := beyondM (D (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLDM_RE

theorem fail_FLDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L (F t)))) := by
  intro h
  have stop : ¬ M (S (D (L (F (⟨3, by decide⟩ : B))))) (D (L (F (⟨3, by decide⟩ : B)))) := beyondM (D (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDM_RO

theorem fail_FLDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (L (F t)))) := by
  intro h
  have stop : ¬ M (S (D (L (F (⟨4, by decide⟩ : B))))) (D (L (F (⟨4, by decide⟩ : B)))) := beyondM (D (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDM_EWC

theorem fail_FLDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (L (F t)))) := by
  intro h
  have stop : ¬ M (S (D (L (F (⟨9, by decide⟩ : B))))) (D (L (F (⟨9, by decide⟩ : B)))) := beyondM (D (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLDM_OWC

theorem fail_FLDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLDX_GMRE

theorem fail_FLDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDX_GHXRO

theorem fail_FLDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDX_GHMEWC

theorem fail_FLDX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (D (L (F t)))) := by
  intro h
  have stop : ¬ X (S (D (L (F (⟨9, by decide⟩ : B))))) (D (L (F (⟨9, by decide⟩ : B)))) := beyondX (D (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLDX_OWC

theorem fail_FLDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L (F t)))) := by
  intro h
  have stop : ¬ R (D (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLDR_GMRE

theorem fail_FLDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L (F t)))) := by
  intro h
  have stop : ¬ R (D (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDR_GHXRO

theorem fail_FLDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L (F t)))) := by
  intro h
  have stop : ¬ R (D (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDR_GHMEWC

theorem fail_FLDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L (F t)))) := by
  intro h
  have stop : ¬ O (D (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLDO_GMRE

theorem fail_FLDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L (F t)))) := by
  intro h
  have stop : ¬ O (D (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDO_GHXRO

theorem fail_FLDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L (F t)))) := by
  intro h
  have stop : ¬ O (D (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDO_GHMEWC

theorem fail_FLDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L (F t)))) := by
  intro h
  have stop : ¬ W (D (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLD_3]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLDW_GHXRO

theorem fail_FLDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (L (F t)))) := by
  intro h
  have stop : ¬ W (D (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLD_4]
    exact nonsquare (⟨10708457760, by decide⟩ : B) 103481 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLDW_GHMEWC

theorem fail_FLQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (F (⟨2, by decide⟩ : B))))) (Q (L (F (⟨2, by decide⟩ : B)))) := beyondG (Q (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLQG_RE

theorem fail_FLQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (F (⟨3, by decide⟩ : B))))) (Q (L (F (⟨3, by decide⟩ : B)))) := beyondG (Q (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLQG_RO

theorem fail_FLQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (L (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (F (⟨4, by decide⟩ : B))))) (Q (L (F (⟨4, by decide⟩ : B)))) := beyondG (Q (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLQG_EWC

theorem fail_FLQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (F (⟨9, by decide⟩ : B))))) (Q (L (F (⟨9, by decide⟩ : B)))) := beyondG (Q (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLQG_OWC

theorem fail_FLQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (F (⟨2, by decide⟩ : B))))) (Q (L (F (⟨2, by decide⟩ : B)))) := beyondH (Q (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLQH_RE

theorem fail_FLQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (F (⟨3, by decide⟩ : B))))) (Q (L (F (⟨3, by decide⟩ : B)))) := beyondH (Q (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLQH_RO

theorem fail_FLQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (L (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (F (⟨4, by decide⟩ : B))))) (Q (L (F (⟨4, by decide⟩ : B)))) := beyondH (Q (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLQH_EWC

theorem fail_FLQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (F (⟨9, by decide⟩ : B))))) (Q (L (F (⟨9, by decide⟩ : B)))) := beyondH (Q (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLQH_OWC

theorem fail_FLQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (F (⟨2, by decide⟩ : B))))) (Q (L (F (⟨2, by decide⟩ : B)))) := beyondM (Q (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLQM_RE

theorem fail_FLQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (F (⟨3, by decide⟩ : B))))) (Q (L (F (⟨3, by decide⟩ : B)))) := beyondM (Q (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLQM_RO

theorem fail_FLQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (L (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (F (⟨4, by decide⟩ : B))))) (Q (L (F (⟨4, by decide⟩ : B)))) := beyondM (Q (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLQM_EWC

theorem fail_FLQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (L (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (F (⟨9, by decide⟩ : B))))) (Q (L (F (⟨9, by decide⟩ : B)))) := beyondM (Q (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLQM_OWC

theorem fail_FLQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLQX_GMRE

theorem fail_FLQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLQX_GHXRO

theorem fail_FLQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLQX_GHMEWC

theorem fail_FLQX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (Q (L (F t)))) := by
  intro h
  have stop : ¬ X (S (Q (L (F (⟨9, by decide⟩ : B))))) (Q (L (F (⟨9, by decide⟩ : B)))) := beyondX (Q (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLQX_OWC

theorem fail_FLQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L (F t)))) := by
  intro h
  have stop : ¬ R (Q (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLQR_GMRE

theorem fail_FLQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L (F t)))) := by
  intro h
  have stop : ¬ R (Q (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLQR_GHXRO

theorem fail_FLQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L (F t)))) := by
  intro h
  have stop : ¬ R (Q (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLQR_GHMEWC

theorem fail_FLQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L (F t)))) := by
  intro h
  have stop : ¬ O (Q (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLQO_GMRE

theorem fail_FLQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L (F t)))) := by
  intro h
  have stop : ¬ O (Q (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLQO_GHXRO

theorem fail_FLQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L (F t)))) := by
  intro h
  have stop : ¬ O (Q (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLQO_GHMEWC

theorem fail_FLFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L (F t)))) := by
  intro h
  have stop : ¬ G (S (F (L (F (⟨2, by decide⟩ : B))))) (F (L (F (⟨2, by decide⟩ : B)))) := beyondG (F (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFG_RE

theorem fail_FLFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L (F t)))) := by
  intro h
  have stop : ¬ G (S (F (L (F (⟨3, by decide⟩ : B))))) (F (L (F (⟨3, by decide⟩ : B)))) := beyondG (F (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFG_RO

theorem fail_FLFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (L (F t)))) := by
  intro h
  have stop : ¬ G (S (F (L (F (⟨4, by decide⟩ : B))))) (F (L (F (⟨4, by decide⟩ : B)))) := beyondG (F (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLFG_EWC

theorem fail_FLFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L (F t)))) := by
  intro h
  have stop : ¬ G (S (F (L (F (⟨9, by decide⟩ : B))))) (F (L (F (⟨9, by decide⟩ : B)))) := beyondG (F (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLFG_OWC

theorem fail_FLFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (L (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFH_GMRE

theorem fail_FLFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L (F t)))) := by
  intro h
  have stop : ¬ H (S (F (L (F (⟨3, by decide⟩ : B))))) (F (L (F (⟨3, by decide⟩ : B)))) := beyondH (F (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFH_RO

theorem fail_FLFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (L (F t)))) := by
  intro h
  have stop : ¬ H (S (F (L (F (⟨4, by decide⟩ : B))))) (F (L (F (⟨4, by decide⟩ : B)))) := beyondH (F (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLFH_EWC

theorem fail_FLFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L (F t)))) := by
  intro h
  have stop : ¬ H (S (F (L (F (⟨9, by decide⟩ : B))))) (F (L (F (⟨9, by decide⟩ : B)))) := beyondH (F (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLFH_OWC

theorem fail_FLFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L (F t)))) := by
  intro h
  have stop : ¬ M (S (F (L (F (⟨2, by decide⟩ : B))))) (F (L (F (⟨2, by decide⟩ : B)))) := beyondM (F (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFM_RE

theorem fail_FLFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L (F t)))) := by
  intro h
  have stop : ¬ M (S (F (L (F (⟨3, by decide⟩ : B))))) (F (L (F (⟨3, by decide⟩ : B)))) := beyondM (F (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFM_RO

theorem fail_FLFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (L (F t)))) := by
  intro h
  have stop : ¬ M (S (F (L (F (⟨4, by decide⟩ : B))))) (F (L (F (⟨4, by decide⟩ : B)))) := beyondM (F (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLFM_EWC

theorem fail_FLFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (L (F t)))) := by
  intro h
  have stop : ¬ M (S (F (L (F (⟨9, by decide⟩ : B))))) (F (L (F (⟨9, by decide⟩ : B)))) := beyondM (F (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLFM_OWC

theorem fail_FLFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFX_GMRE

theorem fail_FLFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFX_GHXRO

theorem fail_FLFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (L (F t)))) := by
  intro h
  have stop : ¬ X (S (F (L (F (⟨4, by decide⟩ : B))))) (F (L (F (⟨4, by decide⟩ : B)))) := beyondX (F (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLFX_EWC

theorem fail_FLFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (L (F t)))) := by
  intro h
  have stop : ¬ X (S (F (L (F (⟨9, by decide⟩ : B))))) (F (L (F (⟨9, by decide⟩ : B)))) := beyondX (F (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLFX_OWC

theorem fail_FLFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L (F t)))) := by
  intro h
  have stop : ¬ R (F (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFR_GHXRO

theorem fail_FLFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L (F t)))) := by
  intro h
  have stop : ¬ O (F (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFO_GMRE

theorem fail_FLFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L (F t)))) := by
  intro h
  have stop : ¬ O (F (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFO_GHXRO

theorem fail_FLFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L (F t)))) := by
  intro h
  have stop : ¬ W (F (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFW_GMRE

theorem fail_FLFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L (F t)))) := by
  intro h
  have stop : ¬ W (F (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLF_3]
    exact nonsquare (⟨8320987112741390144276341183223364380754172606361245952449277696409600000000000000, by decide⟩ : B) 91219444817107882594696857529818207676198 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLFW_GHXRO

theorem fail_FLFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (L (F t)))) := by
  intro h
  have stop : ¬ C (F (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLFC_GMRE

theorem fail_FLLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L (F t)))) := by
  intro h
  have stop : ¬ G (S (L (L (F (⟨2, by decide⟩ : B))))) (L (L (F (⟨2, by decide⟩ : B)))) := beyondG (L (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLG_RE

theorem fail_FLLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L (F t)))) := by
  intro h
  have stop : ¬ G (S (L (L (F (⟨3, by decide⟩ : B))))) (L (L (F (⟨3, by decide⟩ : B)))) := beyondG (L (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLG_RO

theorem fail_FLLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (L (F t)))) := by
  intro h
  have stop : ¬ G (S (L (L (F (⟨4, by decide⟩ : B))))) (L (L (F (⟨4, by decide⟩ : B)))) := beyondG (L (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLLG_EWC

theorem fail_FLLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L (F t)))) := by
  intro h
  have stop : ¬ G (S (L (L (F (⟨9, by decide⟩ : B))))) (L (L (F (⟨9, by decide⟩ : B)))) := beyondG (L (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLLG_OWC

theorem fail_FLLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (L (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLH_GMRE

theorem fail_FLLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L (F t)))) := by
  intro h
  have stop : ¬ H (S (L (L (F (⟨3, by decide⟩ : B))))) (L (L (F (⟨3, by decide⟩ : B)))) := beyondH (L (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLH_RO

theorem fail_FLLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (L (F t)))) := by
  intro h
  have stop : ¬ H (S (L (L (F (⟨4, by decide⟩ : B))))) (L (L (F (⟨4, by decide⟩ : B)))) := beyondH (L (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLLH_EWC

theorem fail_FLLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L (F t)))) := by
  intro h
  have stop : ¬ H (S (L (L (F (⟨9, by decide⟩ : B))))) (L (L (F (⟨9, by decide⟩ : B)))) := beyondH (L (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLLH_OWC

theorem fail_FLLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L (F t)))) := by
  intro h
  have stop : ¬ M (S (L (L (F (⟨2, by decide⟩ : B))))) (L (L (F (⟨2, by decide⟩ : B)))) := beyondM (L (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLM_RE

theorem fail_FLLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L (F t)))) := by
  intro h
  have stop : ¬ M (S (L (L (F (⟨3, by decide⟩ : B))))) (L (L (F (⟨3, by decide⟩ : B)))) := beyondM (L (L (F (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLM_RO

theorem fail_FLLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (L (F t)))) := by
  intro h
  have stop : ¬ M (S (L (L (F (⟨4, by decide⟩ : B))))) (L (L (F (⟨4, by decide⟩ : B)))) := beyondM (L (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLLM_EWC

theorem fail_FLLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (L (F t)))) := by
  intro h
  have stop : ¬ M (S (L (L (F (⟨9, by decide⟩ : B))))) (L (L (F (⟨9, by decide⟩ : B)))) := beyondM (L (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLLM_OWC

theorem fail_FLLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLX_GMRE

theorem fail_FLLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLX_GHXRO

theorem fail_FLLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (L (F t)))) := by
  intro h
  have stop : ¬ X (S (L (L (F (⟨4, by decide⟩ : B))))) (L (L (F (⟨4, by decide⟩ : B)))) := beyondX (L (L (F (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLLX_EWC

theorem fail_FLLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (L (F t)))) := by
  intro h
  have stop : ¬ X (S (L (L (F (⟨9, by decide⟩ : B))))) (L (L (F (⟨9, by decide⟩ : B)))) := beyondX (L (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLLX_OWC

theorem fail_FLLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L (F t)))) := by
  intro h
  have stop : ¬ R (L (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLR_GHXRO

theorem fail_FLLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L (F t)))) := by
  intro h
  have stop : ¬ O (L (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLO_GMRE

theorem fail_FLLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L (F t)))) := by
  intro h
  have stop : ¬ O (L (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLO_GHXRO

theorem fail_FLLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L (F t)))) := by
  intro h
  have stop : ¬ W (L (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLW_GMRE

theorem fail_FLLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L (F t)))) := by
  intro h
  have stop : ¬ W (L (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLL_3]
    exact nonsquare (⟨9690712164777231700912800, by decide⟩ : B) 3112990871296 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLLW_GHXRO

theorem fail_FLLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (L (F t)))) := by
  intro h
  have stop : ¬ C (L (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLLC_GMRE

theorem fail_FLPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L (F t)))) := by
  intro h
  have stop : ¬ G (S (P (L (F (⟨2, by decide⟩ : B))))) (P (L (F (⟨2, by decide⟩ : B)))) := beyondG (P (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPG_RE

theorem fail_FLPG_GRO : ¬ (∀ n t : B, G n t → R t → O t → G n (P (L (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_3_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPG_GRO

theorem fail_FLPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (L (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_3_4 srcF_H_3_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPG_GHEWC

theorem fail_FLPG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (P (L (F t)))) := by
  intro h
  have stop : ¬ G (S (P (L (F (⟨9, by decide⟩ : B))))) (P (L (F (⟨9, by decide⟩ : B)))) := beyondG (P (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLPG_OWC

theorem fail_FLPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPH_GMRE

theorem fail_FLPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPH_GHXRO

theorem fail_FLPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPH_GHMEWC

theorem fail_FLPH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (P (L (F t)))) := by
  intro h
  have stop : ¬ H (S (P (L (F (⟨9, by decide⟩ : B))))) (P (L (F (⟨9, by decide⟩ : B)))) := beyondH (P (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLPH_OWC

theorem fail_FLPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L (F t)))) := by
  intro h
  have stop : ¬ M (S (P (L (F (⟨2, by decide⟩ : B))))) (P (L (F (⟨2, by decide⟩ : B)))) := beyondM (P (L (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPM_RE

theorem fail_FLPM_GRO : ¬ (∀ n t : B, G n t → R t → O t → M n (P (L (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_3_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPM_GRO

theorem fail_FLPM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (P (L (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_3_4 srcF_H_3_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPM_GHEWC

theorem fail_FLPM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (P (L (F t)))) := by
  intro h
  have stop : ¬ M (S (P (L (F (⟨9, by decide⟩ : B))))) (P (L (F (⟨9, by decide⟩ : B)))) := beyondM (P (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLPM_OWC

theorem fail_FLPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPX_GMRE

theorem fail_FLPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPX_GHXRO

theorem fail_FLPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPX_GHMEWC

theorem fail_FLPX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (P (L (F t)))) := by
  intro h
  have stop : ¬ X (S (P (L (F (⟨9, by decide⟩ : B))))) (P (L (F (⟨9, by decide⟩ : B)))) := beyondX (P (L (F (⟨9, by decide⟩ : B))))
  exact stop (h (S (P (L (F (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FLPX_OWC

theorem fail_FLPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L (F t)))) := by
  intro h
  have stop : ¬ O (P (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPO_GMRE

theorem fail_FLPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L (F t)))) := by
  intro h
  have stop : ¬ O (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPO_GHXRO

theorem fail_FLPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L (F t)))) := by
  intro h
  have stop : ¬ O (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPO_GHMEWC

theorem fail_FLPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L (F t)))) := by
  intro h
  have stop : ¬ W (P (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPW_GMRE

theorem fail_FLPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L (F t)))) := by
  intro h
  have stop : ¬ W (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPW_GHXRO

theorem fail_FLPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L (F t)))) := by
  intro h
  have stop : ¬ W (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPW_GHMEWC

theorem fail_FLPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L (F t)))) := by
  intro h
  have stop : ¬ C (P (L (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FLP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FLPC_GMRE

theorem fail_FLPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L (F t)))) := by
  intro h
  have stop : ¬ C (P (L (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FLP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FLPC_GHXRO

theorem fail_FLPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L (F t)))) := by
  intro h
  have stop : ¬ C (P (L (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FLP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FLPC_GHMEWC

theorem fail_FPSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P (F t)))) := by
  intro h
  have stop : ¬ G (S (S (P (F (⟨2, by decide⟩ : B))))) (S (P (F (⟨2, by decide⟩ : B)))) := beyondG (S (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSG_RE

theorem fail_FPSG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (S (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPS_5]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_4_5 srcF_H_4_5 srcF_X_4_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPSG_GHXRO

theorem fail_FPSG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (S (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPS_25]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_4_25 srcF_H_4_25 srcF_X_4_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPSG_GHXOWC

theorem fail_FPSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_4_36 srcF_H_4_36 srcF_M_4_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPSG_GHMEWC

theorem fail_FPSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P (F t)))) := by
  intro h
  have stop : ¬ H (S (S (P (F (⟨2, by decide⟩ : B))))) (S (P (F (⟨2, by decide⟩ : B)))) := beyondH (S (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSH_RE

theorem fail_FPSH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (S (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPS_5]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPSH_GHXRO

theorem fail_FPSH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (S (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPS_25]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPSH_GHXOWC

theorem fail_FPSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPSH_GHMEWC

theorem fail_FPSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSM_GMRE

theorem fail_FPSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPSM_GHXRO

theorem fail_FPSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPSM_GHMEWC

theorem fail_FPSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPSM_GHXOWC

theorem fail_FPSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (P (F t)))) := by
  intro h
  have stop : ¬ X (S (S (P (F (⟨2, by decide⟩ : B))))) (S (P (F (⟨2, by decide⟩ : B)))) := beyondX (S (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSX_RE

theorem fail_FPSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPSX_GHXRO

theorem fail_FPSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPSX_GHXOWC

theorem fail_FPSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPSX_GHMEWC

theorem fail_FPSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (P (F t)))) := by
  intro h
  have stop : ¬ E (S (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSE_GMRE

theorem fail_FPSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (P (F t)))) := by
  intro h
  have stop : ¬ E (S (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPSE_GHXRO

theorem fail_FPSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (P (F t)))) := by
  intro h
  have stop : ¬ E (S (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPSE_GHMEWC

theorem fail_FPSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (P (F t)))) := by
  intro h
  have stop : ¬ E (S (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPSE_GHXOWC

theorem fail_FPSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (P (F t)))) := by
  intro h
  have stop : ¬ W (S (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSW_GMRE

theorem fail_FPSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P (F t)))) := by
  intro h
  have stop : ¬ W (S (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPS_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPSW_GHXRO

theorem fail_FPSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P (F t)))) := by
  intro h
  have stop : ¬ W (S (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPSW_GHMEWC

theorem fail_FPSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P (F t)))) := by
  intro h
  have stop : ¬ W (S (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPS_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPSW_GHXOWC

theorem fail_FPSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (P (F t)))) := by
  intro h
  have stop : ¬ C (S (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPSC_GMRE

theorem fail_FPSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (P (F t)))) := by
  intro h
  have stop : ¬ C (S (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPS_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPSC_GHXRO

theorem fail_FPSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (P (F t)))) := by
  intro h
  have stop : ¬ C (S (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPSC_GHMEWC

theorem fail_FPSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (P (F t)))) := by
  intro h
  have stop : ¬ C (S (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPS_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPSC_GHXOWC

theorem fail_FPDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P (F t)))) := by
  intro h
  have stop : ¬ G (S (D (P (F (⟨2, by decide⟩ : B))))) (D (P (F (⟨2, by decide⟩ : B)))) := beyondG (D (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPDG_RE

theorem fail_FPDG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (D (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (F (⟨7, by decide⟩ : B)))) := by
    rw [value_FPD_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcF_G_5_7 srcF_H_5_7 srcF_X_5_7 srcF_R_0_7 srcF_O_0_7)
#print axioms fail_FPDG_GHXRO

theorem fail_FPDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (F (⟨16, by decide⟩ : B)))) := by
    rw [value_FPD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcF_G_5_16 srcF_H_5_16 srcF_E_0_16 srcF_W_0_16 srcF_C_0_16)
#print axioms fail_FPDG_GHEWC

theorem fail_FPDG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (D (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (F (⟨49, by decide⟩ : B)))) := by
    rw [value_FPD_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcF_G_5_49 srcF_H_5_49 srcF_X_5_49 srcF_O_0_49 srcF_W_0_49 srcF_C_0_49)
#print axioms fail_FPDG_GHXOWC

theorem fail_FPDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P (F t)))) := by
  intro h
  have stop : ¬ H (S (D (P (F (⟨2, by decide⟩ : B))))) (D (P (F (⟨2, by decide⟩ : B)))) := beyondH (D (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPDH_RE

theorem fail_FPDH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (D (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPD_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_4_5 srcF_H_4_5 srcF_X_4_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPDH_GHXRO

theorem fail_FPDH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (D (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPD_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_4_25 srcF_H_4_25 srcF_X_4_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPDH_GHXOWC

theorem fail_FPDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_4_36 srcF_H_4_36 srcF_M_4_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPDH_GHMEWC

theorem fail_FPDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P (F t)))) := by
  intro h
  have stop : ¬ M (S (D (P (F (⟨2, by decide⟩ : B))))) (D (P (F (⟨2, by decide⟩ : B)))) := beyondM (D (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPDM_RE

theorem fail_FPDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPDM_GHXRO

theorem fail_FPDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPDM_GHXOWC

theorem fail_FPDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPDM_GHMEWC

theorem fail_FPDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPDX_GMRE

theorem fail_FPDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPDX_GHXRO

theorem fail_FPDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPDX_GHMEWC

theorem fail_FPDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPDX_GHXOWC

theorem fail_FPDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P (F t)))) := by
  intro h
  have stop : ¬ R (D (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPDR_GMRE

theorem fail_FPDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P (F t)))) := by
  intro h
  have stop : ¬ R (D (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPDR_GHXRO

theorem fail_FPDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P (F t)))) := by
  intro h
  have stop : ¬ R (D (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPDR_GHMEWC

theorem fail_FPDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P (F t)))) := by
  intro h
  have stop : ¬ R (D (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPDR_GHXOWC

theorem fail_FPDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P (F t)))) := by
  intro h
  have stop : ¬ O (D (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPDO_GMRE

theorem fail_FPDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P (F t)))) := by
  intro h
  have stop : ¬ O (D (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPDO_GHXRO

theorem fail_FPDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P (F t)))) := by
  intro h
  have stop : ¬ O (D (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPDO_GHMEWC

theorem fail_FPDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P (F t)))) := by
  intro h
  have stop : ¬ O (D (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPDO_GHXOWC

theorem fail_FPQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P (F t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (F (⟨2, by decide⟩ : B))))) (Q (P (F (⟨2, by decide⟩ : B)))) := beyondG (Q (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPQG_RE

theorem fail_FPQG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (Q (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (F (⟨7, by decide⟩ : B)))) := by
    rw [value_FPQ_7]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨7, by decide⟩ : B) srcF_G_5_7 srcF_H_5_7 srcF_X_5_7 srcF_R_0_7 srcF_O_0_7)
#print axioms fail_FPQG_GHXRO

theorem fail_FPQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (F (⟨16, by decide⟩ : B)))) := by
    rw [value_FPQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcF_G_5_16 srcF_H_5_16 srcF_E_0_16 srcF_W_0_16 srcF_C_0_16)
#print axioms fail_FPQG_GHEWC

theorem fail_FPQG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (Q (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (F (⟨49, by decide⟩ : B)))) := by
    rw [value_FPQ_49]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨49, by decide⟩ : B) srcF_G_5_49 srcF_H_5_49 srcF_X_5_49 srcF_O_0_49 srcF_W_0_49 srcF_C_0_49)
#print axioms fail_FPQG_GHXOWC

theorem fail_FPQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P (F t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (F (⟨2, by decide⟩ : B))))) (Q (P (F (⟨2, by decide⟩ : B)))) := beyondH (Q (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPQH_RE

theorem fail_FPQH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (Q (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPQ_5]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_4_5 srcF_H_4_5 srcF_X_4_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPQH_GHXRO

theorem fail_FPQH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (Q (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPQ_25]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_4_25 srcF_H_4_25 srcF_X_4_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPQH_GHXOWC

theorem fail_FPQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_4_36 srcF_H_4_36 srcF_M_4_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPQH_GHMEWC

theorem fail_FPQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (P (F t)))) := by
  intro h
  have stop : ¬ M (S (Q (P (F (⟨2, by decide⟩ : B))))) (Q (P (F (⟨2, by decide⟩ : B)))) := beyondM (Q (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPQM_RE

theorem fail_FPQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPQM_GHXRO

theorem fail_FPQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPQM_GHXOWC

theorem fail_FPQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPQM_GHMEWC

theorem fail_FPQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPQX_GMRE

theorem fail_FPQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPQX_GHXRO

theorem fail_FPQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPQX_GHMEWC

theorem fail_FPQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPQX_GHXOWC

theorem fail_FPQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P (F t)))) := by
  intro h
  have stop : ¬ R (Q (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPQR_GMRE

theorem fail_FPQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P (F t)))) := by
  intro h
  have stop : ¬ R (Q (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPQR_GHXRO

theorem fail_FPQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P (F t)))) := by
  intro h
  have stop : ¬ R (Q (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPQR_GHMEWC

theorem fail_FPQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P (F t)))) := by
  intro h
  have stop : ¬ R (Q (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPQR_GHXOWC

theorem fail_FPQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (P (F t)))) := by
  intro h
  have stop : ¬ O (Q (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPQO_GMRE

theorem fail_FPQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (P (F t)))) := by
  intro h
  have stop : ¬ O (Q (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPQO_GHXRO

theorem fail_FPQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (P (F t)))) := by
  intro h
  have stop : ¬ O (Q (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPQO_GHMEWC

theorem fail_FPQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (P (F t)))) := by
  intro h
  have stop : ¬ O (Q (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPQO_GHXOWC

theorem fail_FPFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P (F t)))) := by
  intro h
  have stop : ¬ G (S (F (P (F (⟨2, by decide⟩ : B))))) (F (P (F (⟨2, by decide⟩ : B)))) := beyondG (F (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFG_RE

theorem fail_FPFG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (F (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPF_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPFG_GHXRO

theorem fail_FPFG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (F (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPF_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPFG_GHXOWC

theorem fail_FPFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPFG_GHMEWC

theorem fail_FPFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFH_GMRE

theorem fail_FPFH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (F (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPF_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPFH_GHXRO

theorem fail_FPFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPFH_GHMEWC

theorem fail_FPFH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (F (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPF_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPFH_GHXOWC

theorem fail_FPFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P (F t)))) := by
  intro h
  have stop : ¬ M (S (F (P (F (⟨2, by decide⟩ : B))))) (F (P (F (⟨2, by decide⟩ : B)))) := beyondM (F (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFM_RE

theorem fail_FPFM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (F (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPF_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPFM_GHXRO

theorem fail_FPFM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (F (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPF_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPFM_GHXOWC

theorem fail_FPFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPFM_GHMEWC

theorem fail_FPFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFX_GMRE

theorem fail_FPFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPFX_GHXRO

theorem fail_FPFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPFX_GHMEWC

theorem fail_FPFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPFX_GHXOWC

theorem fail_FPFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P (F t)))) := by
  intro h
  have stop : ¬ O (F (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFO_GMRE

theorem fail_FPFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P (F t)))) := by
  intro h
  have stop : ¬ O (F (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPFO_GHXRO

theorem fail_FPFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P (F t)))) := by
  intro h
  have stop : ¬ O (F (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPFO_GHMEWC

theorem fail_FPFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P (F t)))) := by
  intro h
  have stop : ¬ O (F (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPFO_GHXOWC

theorem fail_FPFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P (F t)))) := by
  intro h
  have stop : ¬ W (F (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFW_GMRE

theorem fail_FPFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P (F t)))) := by
  intro h
  have stop : ¬ W (F (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPF_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPFW_GHXRO

theorem fail_FPFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P (F t)))) := by
  intro h
  have stop : ¬ W (F (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPFW_GHMEWC

theorem fail_FPFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P (F t)))) := by
  intro h
  have stop : ¬ W (F (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPF_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPFW_GHXOWC

theorem fail_FPFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (P (F t)))) := by
  intro h
  have stop : ¬ C (F (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPFC_GMRE

theorem fail_FPFC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (F (P (F t)))) := by
  intro h
  have stop : ¬ C (F (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPF_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPFC_GHXRO

theorem fail_FPFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (P (F t)))) := by
  intro h
  have stop : ¬ C (F (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPFC_GHMEWC

theorem fail_FPFC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (F (P (F t)))) := by
  intro h
  have stop : ¬ C (F (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPF_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPFC_GHXOWC

theorem fail_FPLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P (F t)))) := by
  intro h
  have stop : ¬ G (S (L (P (F (⟨2, by decide⟩ : B))))) (L (P (F (⟨2, by decide⟩ : B)))) := beyondG (L (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLG_RE

theorem fail_FPLG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (L (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPL_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPLG_GHXRO

theorem fail_FPLG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (L (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPL_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPLG_GHXOWC

theorem fail_FPLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPLG_GHMEWC

theorem fail_FPLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLH_GMRE

theorem fail_FPLH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (L (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPL_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPLH_GHXRO

theorem fail_FPLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPLH_GHMEWC

theorem fail_FPLH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (L (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPL_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPLH_GHXOWC

theorem fail_FPLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P (F t)))) := by
  intro h
  have stop : ¬ M (S (L (P (F (⟨2, by decide⟩ : B))))) (L (P (F (⟨2, by decide⟩ : B)))) := beyondM (L (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLM_RE

theorem fail_FPLM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (L (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPL_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPLM_GHXRO

theorem fail_FPLM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (L (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPL_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPLM_GHXOWC

theorem fail_FPLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPLM_GHMEWC

theorem fail_FPLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLX_GMRE

theorem fail_FPLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPLX_GHXRO

theorem fail_FPLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPLX_GHMEWC

theorem fail_FPLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPLX_GHXOWC

theorem fail_FPLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P (F t)))) := by
  intro h
  have stop : ¬ O (L (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLO_GMRE

theorem fail_FPLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P (F t)))) := by
  intro h
  have stop : ¬ O (L (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPLO_GHXRO

theorem fail_FPLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P (F t)))) := by
  intro h
  have stop : ¬ O (L (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPLO_GHMEWC

theorem fail_FPLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P (F t)))) := by
  intro h
  have stop : ¬ O (L (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPLO_GHXOWC

theorem fail_FPLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P (F t)))) := by
  intro h
  have stop : ¬ W (L (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLW_GMRE

theorem fail_FPLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P (F t)))) := by
  intro h
  have stop : ¬ W (L (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPL_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPLW_GHXRO

theorem fail_FPLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P (F t)))) := by
  intro h
  have stop : ¬ W (L (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPLW_GHMEWC

theorem fail_FPLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P (F t)))) := by
  intro h
  have stop : ¬ W (L (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPL_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPLW_GHXOWC

theorem fail_FPLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (P (F t)))) := by
  intro h
  have stop : ¬ C (L (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPLC_GMRE

theorem fail_FPLC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (L (P (F t)))) := by
  intro h
  have stop : ¬ C (L (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPL_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPLC_GHXRO

theorem fail_FPLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (P (F t)))) := by
  intro h
  have stop : ¬ C (L (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPLC_GHMEWC

theorem fail_FPLC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (L (P (F t)))) := by
  intro h
  have stop : ¬ C (L (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPL_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPLC_GHXOWC

theorem fail_FPPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P (F t)))) := by
  intro h
  have stop : ¬ G (S (P (P (F (⟨2, by decide⟩ : B))))) (P (P (F (⟨2, by decide⟩ : B)))) := beyondG (P (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPG_RE

theorem fail_FPPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPPG_GHXRO

theorem fail_FPPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPPG_GHXOWC

theorem fail_FPPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (P (F t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPPG_GHMEWC

theorem fail_FPPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPH_GMRE

theorem fail_FPPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPPH_GHXRO

theorem fail_FPPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPPH_GHMEWC

theorem fail_FPPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (P (F t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPPH_GHXOWC

theorem fail_FPPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (P (F t)))) := by
  intro h
  have stop : ¬ M (S (P (P (F (⟨2, by decide⟩ : B))))) (P (P (F (⟨2, by decide⟩ : B)))) := beyondM (P (P (F (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (F (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPM_RE

theorem fail_FPPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (F (⟨5, by decide⟩ : B)))) := by
    rw [value_FPP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcF_G_3_5 srcF_H_3_5 srcF_X_3_5 srcF_R_0_5 srcF_O_0_5)
#print axioms fail_FPPM_GHXRO

theorem fail_FPPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (F (⟨25, by decide⟩ : B)))) := by
    rw [value_FPP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcF_G_3_25 srcF_H_3_25 srcF_X_3_25 srcF_O_0_25 srcF_W_0_25 srcF_C_0_25)
#print axioms fail_FPPM_GHXOWC

theorem fail_FPPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P (F t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (F (⟨36, by decide⟩ : B)))) := by
    rw [value_FPP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcF_G_3_36 srcF_H_3_36 srcF_M_3_36 srcF_E_0_36 srcF_W_0_36 srcF_C_0_36)
#print axioms fail_FPPM_GHMEWC

theorem fail_FPPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPX_GMRE

theorem fail_FPPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPPX_GHXRO

theorem fail_FPPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPPX_GHMEWC

theorem fail_FPPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (P (F t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPPX_GHXOWC

theorem fail_FPPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (P (F t)))) := by
  intro h
  have stop : ¬ O (P (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPO_GMRE

theorem fail_FPPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (P (F t)))) := by
  intro h
  have stop : ¬ O (P (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPPO_GHXRO

theorem fail_FPPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (P (F t)))) := by
  intro h
  have stop : ¬ O (P (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPPO_GHMEWC

theorem fail_FPPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (P (F t)))) := by
  intro h
  have stop : ¬ O (P (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPPO_GHXOWC

theorem fail_FPPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P (F t)))) := by
  intro h
  have stop : ¬ W (P (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPW_GMRE

theorem fail_FPPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P (F t)))) := by
  intro h
  have stop : ¬ W (P (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPPW_GHXRO

theorem fail_FPPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P (F t)))) := by
  intro h
  have stop : ¬ W (P (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPPW_GHMEWC

theorem fail_FPPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P (F t)))) := by
  intro h
  have stop : ¬ W (P (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPPW_GHXOWC

theorem fail_FPPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P (F t)))) := by
  intro h
  have stop : ¬ C (P (P (F (⟨2, by decide⟩ : B)))) := by
    rw [value_FPP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcF_G_2_2 srcF_M_2_2 srcF_R_0_2 srcF_E_0_2)
#print axioms fail_FPPC_GMRE

theorem fail_FPPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P (F t)))) := by
  intro h
  have stop : ¬ C (P (P (F (⟨3, by decide⟩ : B)))) := by
    rw [value_FPP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcF_G_2_3 srcF_H_2_3 srcF_X_2_3 srcF_R_0_3 srcF_O_0_3)
#print axioms fail_FPPC_GHXRO

theorem fail_FPPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P (F t)))) := by
  intro h
  have stop : ¬ C (P (P (F (⟨4, by decide⟩ : B)))) := by
    rw [value_FPP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcF_G_2_4 srcF_H_2_4 srcF_M_2_4 srcF_E_0_4 srcF_W_0_4 srcF_C_0_4)
#print axioms fail_FPPC_GHMEWC

theorem fail_FPPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P (F t)))) := by
  intro h
  have stop : ¬ C (P (P (F (⟨9, by decide⟩ : B)))) := by
    rw [value_FPP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcF_G_2_9 srcF_H_2_9 srcF_X_2_9 srcF_O_0_9 srcF_W_0_9 srcF_C_0_9)
#print axioms fail_FPPC_GHXOWC

end ProofNodes
