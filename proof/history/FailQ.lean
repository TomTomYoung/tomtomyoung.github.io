import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem srcQ_R_0_2 : R (⟨2, by decide⟩ : B) := primeCert 2 0 (by decide) (by decide) (by decide)
theorem srcQ_E_0_2 : E (⟨2, by decide⟩ : B) := by unfold E; decide
theorem srcQ_R_0_3 : R (⟨3, by decide⟩ : B) := primeCert 3 0 (by decide) (by decide) (by decide)
theorem srcQ_O_0_3 : O (⟨3, by decide⟩ : B) := by unfold O; decide
theorem srcQ_E_0_4 : E (⟨4, by decide⟩ : B) := by unfold E; decide
theorem srcQ_W_0_4 : W (⟨4, by decide⟩ : B) := ⟨2, by decide⟩
theorem srcQ_C_0_4 : C (⟨4, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcQ_O_0_9 : O (⟨9, by decide⟩ : B) := by unfold O; decide
theorem srcQ_W_0_9 : W (⟨9, by decide⟩ : B) := ⟨3, by decide⟩
theorem srcQ_C_0_9 : C (⟨9, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcQ_G_2_3 : G (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_3 : H (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_2_3 : X (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_2_9 : G (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_9 : H (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_2_9 : X (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_3_36 : G (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_3_36 : H (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcQ_M_3_36 : M (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcQ_E_0_36 : E (⟨36, by decide⟩ : B) := by unfold E; decide
theorem srcQ_W_0_36 : W (⟨36, by decide⟩ : B) := ⟨6, by decide⟩
theorem srcQ_C_0_36 : C (⟨36, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcQ_G_2_2 : G (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by unfold G; decide
theorem srcQ_M_2_2 : M (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_2_4 : G (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_4 : H (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcQ_M_2_4 : M (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_3_5 : G (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_3_5 : H (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_3_5 : X (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcQ_R_0_5 : R (⟨5, by decide⟩ : B) := primeCert 5 1 (by decide) (by decide) (by decide)
theorem srcQ_O_0_5 : O (⟨5, by decide⟩ : B) := by unfold O; decide
theorem srcQ_G_3_25 : G (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_3_25 : H (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_3_25 : X (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcQ_O_0_25 : O (⟨25, by decide⟩ : B) := by unfold O; decide
theorem srcQ_W_0_25 : W (⟨25, by decide⟩ : B) := ⟨5, by decide⟩
theorem srcQ_C_0_25 : C (⟨25, by decide⟩ : B) := ⟨5, by decide, by decide, by decide⟩
theorem srcQ_G_2_5 : G (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_5 : H (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_2_5 : X (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_2_25 : G (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_25 : H (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_2_25 : X (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_17_64 : G (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_17_64 : H (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide
theorem srcQ_E_0_64 : E (⟨64, by decide⟩ : B) := by unfold E; decide
theorem srcQ_W_0_64 : W (⟨64, by decide⟩ : B) := ⟨8, by decide⟩
theorem srcQ_C_0_64 : C (⟨64, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcQ_G_18_64 : G (⟨18, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_18_64 : H (⟨18, by decide⟩ : B) (⟨64, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_3_4 : G (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_3_4 : H (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_2_36 : G (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_36 : H (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcQ_M_2_36 : M (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_G_17_36 : G (⟨17, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_17_36 : H (⟨17, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_3_3 : G (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) := by unfold G; decide
theorem srcQ_G_3_9 : G (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_3_9 : H (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_4_9 : G (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_4_9 : H (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_3_6 : G (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_3_6 : H (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) := by unfold H; decide
theorem srcQ_M_3_6 : M (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 3 at le
  have z : d = 2 ∨ d = 3 := by omega
  rcases z with rfl | rfl <;> decide
theorem srcQ_E_0_6 : E (⟨6, by decide⟩ : B) := by unfold E; decide
theorem srcQ_C_0_6 : C (⟨6, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcQ_G_2_7 : G (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_2_7 : H (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_2_7 : X (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 2 at le
  have z : d = 2 := by omega
  rcases z with rfl <;> decide
theorem srcQ_R_0_7 : R (⟨7, by decide⟩ : B) := primeCert 7 1 (by decide) (by decide) (by decide)
theorem srcQ_O_0_7 : O (⟨7, by decide⟩ : B) := by unfold O; decide
theorem srcQ_G_5_9 : G (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_5_9 : H (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_4_36 : G (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_4_36 : H (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by unfold H; decide
theorem srcQ_M_4_36 : M (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcQ_G_4_5 : G (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_4_5 : H (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_4_5 : X (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcQ_G_4_25 : G (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_4_25 : H (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by unfold H; decide
theorem srcQ_X_4_25 : X (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) := by
  intro d hd le
  change d ≤ 4 at le
  have z : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases z with rfl | rfl | rfl <;> decide
theorem srcQ_G_7_9 : G (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_7_9 : H (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_5_16 : G (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_5_16 : H (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) := by unfold H; decide
theorem srcQ_E_0_16 : E (⟨16, by decide⟩ : B) := by unfold E; decide
theorem srcQ_W_0_16 : W (⟨16, by decide⟩ : B) := ⟨4, by decide⟩
theorem srcQ_C_0_16 : C (⟨16, by decide⟩ : B) := ⟨2, by decide, by decide, by decide⟩
theorem srcQ_G_6_9 : G (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_6_9 : H (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) := by unfold H; decide
theorem srcQ_G_10_81 : G (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_10_81 : H (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide
theorem srcQ_O_0_81 : O (⟨81, by decide⟩ : B) := by unfold O; decide
theorem srcQ_W_0_81 : W (⟨81, by decide⟩ : B) := ⟨9, by decide⟩
theorem srcQ_C_0_81 : C (⟨81, by decide⟩ : B) := ⟨3, by decide, by decide, by decide⟩
theorem srcQ_G_9_81 : G (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold G; decide
theorem srcQ_H_9_81 : H (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) := by unfold H; decide
theorem value_QSS_3 : (S (S (Q (⟨3, by decide⟩ : B)))) = (⟨11, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSS_9 : (S (S (Q (⟨9, by decide⟩ : B)))) = (⟨83, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSS_36 : (S (S (Q (⟨36, by decide⟩ : B)))) = (⟨1298, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSS_2 : (S (S (Q (⟨2, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSS_4 : (S (S (Q (⟨4, by decide⟩ : B)))) = (⟨18, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSS_5 : (S (S (Q (⟨5, by decide⟩ : B)))) = (⟨27, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSS_25 : (S (S (Q (⟨25, by decide⟩ : B)))) = (⟨627, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_5 : (D (S (Q (⟨5, by decide⟩ : B)))) = (⟨52, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_25 : (D (S (Q (⟨25, by decide⟩ : B)))) = (⟨1252, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_36 : (D (S (Q (⟨36, by decide⟩ : B)))) = (⟨2594, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_2 : (D (S (Q (⟨2, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_3 : (D (S (Q (⟨3, by decide⟩ : B)))) = (⟨20, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_4 : (D (S (Q (⟨4, by decide⟩ : B)))) = (⟨34, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSD_9 : (D (S (Q (⟨9, by decide⟩ : B)))) = (⟨164, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_2 : (Q (S (Q (⟨2, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_4 : (Q (S (Q (⟨4, by decide⟩ : B)))) = (⟨289, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_5 : (Q (S (Q (⟨5, by decide⟩ : B)))) = (⟨676, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_25 : (Q (S (Q (⟨25, by decide⟩ : B)))) = (⟨391876, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_3 : (Q (S (Q (⟨3, by decide⟩ : B)))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_9 : (Q (S (Q (⟨9, by decide⟩ : B)))) = (⟨6724, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSQ_64 : (Q (S (Q (⟨64, by decide⟩ : B)))) = (⟨16785409, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSF_2 : (F (S (Q (⟨2, by decide⟩ : B)))) = (⟨120, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSF_3 : (F (S (Q (⟨3, by decide⟩ : B)))) = (⟨3628800, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSF_4 : (F (S (Q (⟨4, by decide⟩ : B)))) = (⟨355687428096000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSF_9 : (F (S (Q (⟨9, by decide⟩ : B)))) = (⟨475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSL_2 : (L (S (Q (⟨2, by decide⟩ : B)))) = (⟨60, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSL_3 : (L (S (Q (⟨3, by decide⟩ : B)))) = (⟨2520, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSL_4 : (L (S (Q (⟨4, by decide⟩ : B)))) = (⟨12252240, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSL_9 : (L (S (Q (⟨9, by decide⟩ : B)))) = (⟨97301577764381948734868316916891200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_5 : (P (S (Q (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_25 : (P (S (Q (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_64 : (P (S (Q (⟨64, by decide⟩ : B)))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_3 : (P (S (Q (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_9 : (P (S (Q (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_2 : (P (S (Q (⟨2, by decide⟩ : B)))) = (⟨5, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QSP_4 : (P (S (Q (⟨4, by decide⟩ : B)))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_2 : (S (D (Q (⟨2, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_3 : (S (D (Q (⟨3, by decide⟩ : B)))) = (⟨19, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_4 : (S (D (Q (⟨4, by decide⟩ : B)))) = (⟨33, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_9 : (S (D (Q (⟨9, by decide⟩ : B)))) = (⟨163, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_5 : (S (D (Q (⟨5, by decide⟩ : B)))) = (⟨51, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_25 : (S (D (Q (⟨25, by decide⟩ : B)))) = (⟨1251, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDS_36 : (S (D (Q (⟨36, by decide⟩ : B)))) = (⟨2593, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDD_4 : (D (D (Q (⟨4, by decide⟩ : B)))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDD_5 : (D (D (Q (⟨5, by decide⟩ : B)))) = (⟨100, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDD_25 : (D (D (Q (⟨25, by decide⟩ : B)))) = (⟨2500, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDD_2 : (D (D (Q (⟨2, by decide⟩ : B)))) = (⟨16, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDD_3 : (D (D (Q (⟨3, by decide⟩ : B)))) = (⟨36, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDD_9 : (D (D (Q (⟨9, by decide⟩ : B)))) = (⟨324, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDQ_4 : (Q (D (Q (⟨4, by decide⟩ : B)))) = (⟨1024, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDQ_5 : (Q (D (Q (⟨5, by decide⟩ : B)))) = (⟨2500, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDQ_25 : (Q (D (Q (⟨25, by decide⟩ : B)))) = (⟨1562500, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDQ_2 : (Q (D (Q (⟨2, by decide⟩ : B)))) = (⟨64, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDQ_3 : (Q (D (Q (⟨3, by decide⟩ : B)))) = (⟨324, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDQ_9 : (Q (D (Q (⟨9, by decide⟩ : B)))) = (⟨26244, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDF_2 : (F (D (Q (⟨2, by decide⟩ : B)))) = (⟨40320, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDF_3 : (F (D (Q (⟨3, by decide⟩ : B)))) = (⟨6402373705728000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDF_4 : (F (D (Q (⟨4, by decide⟩ : B)))) = (⟨263130836933693530167218012160000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDL_2 : (L (D (Q (⟨2, by decide⟩ : B)))) = (⟨840, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDL_3 : (L (D (Q (⟨3, by decide⟩ : B)))) = (⟨12252240, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDL_4 : (L (D (Q (⟨4, by decide⟩ : B)))) = (⟨144403552893600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_5 : (P (D (Q (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_25 : (P (D (Q (⟨25, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_36 : (P (D (Q (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_2 : (P (D (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_3 : (P (D (Q (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_4 : (P (D (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QDP_9 : (P (D (Q (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_2 : (S (Q (Q (⟨2, by decide⟩ : B)))) = (⟨17, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_4 : (S (Q (Q (⟨4, by decide⟩ : B)))) = (⟨257, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_5 : (S (Q (Q (⟨5, by decide⟩ : B)))) = (⟨626, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_25 : (S (Q (Q (⟨25, by decide⟩ : B)))) = (⟨390626, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_3 : (S (Q (Q (⟨3, by decide⟩ : B)))) = (⟨82, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_9 : (S (Q (Q (⟨9, by decide⟩ : B)))) = (⟨6562, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQS_36 : (S (Q (Q (⟨36, by decide⟩ : B)))) = (⟨1679617, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQD_4 : (D (Q (Q (⟨4, by decide⟩ : B)))) = (⟨512, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQD_5 : (D (Q (Q (⟨5, by decide⟩ : B)))) = (⟨1250, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQD_25 : (D (Q (Q (⟨25, by decide⟩ : B)))) = (⟨781250, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQD_2 : (D (Q (Q (⟨2, by decide⟩ : B)))) = (⟨32, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQD_3 : (D (Q (Q (⟨3, by decide⟩ : B)))) = (⟨162, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQD_9 : (D (Q (Q (⟨9, by decide⟩ : B)))) = (⟨13122, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQQ_3 : (Q (Q (Q (⟨3, by decide⟩ : B)))) = (⟨6561, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQQ_4 : (Q (Q (Q (⟨4, by decide⟩ : B)))) = (⟨65536, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQQ_9 : (Q (Q (Q (⟨9, by decide⟩ : B)))) = (⟨43046721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQQ_2 : (Q (Q (Q (⟨2, by decide⟩ : B)))) = (⟨256, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQF_2 : (F (Q (Q (⟨2, by decide⟩ : B)))) = (⟨20922789888000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQF_3 : (F (Q (Q (⟨3, by decide⟩ : B)))) = (⟨5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQL_2 : (L (Q (Q (⟨2, by decide⟩ : B)))) = (⟨720720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQL_3 : (L (Q (Q (⟨3, by decide⟩ : B)))) = (⟨97301577764381948734868316916891200, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQP_9 : (P (Q (Q (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQP_36 : (P (Q (Q (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQP_2 : (P (Q (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQP_3 : (P (Q (Q (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QQP_4 : (P (Q (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFS_2 : (S (F (Q (⟨2, by decide⟩ : B)))) = (⟨25, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFS_3 : (S (F (Q (⟨3, by decide⟩ : B)))) = (⟨362881, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFS_4 : (S (F (Q (⟨4, by decide⟩ : B)))) = (⟨20922789888001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFS_9 : (S (F (Q (⟨9, by decide⟩ : B)))) = (⟨5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000001, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFD_2 : (D (F (Q (⟨2, by decide⟩ : B)))) = (⟨48, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFD_3 : (D (F (Q (⟨3, by decide⟩ : B)))) = (⟨725760, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFD_4 : (D (F (Q (⟨4, by decide⟩ : B)))) = (⟨41845579776000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFD_9 : (D (F (Q (⟨9, by decide⟩ : B)))) = (⟨11594252041494735971759468463156218210824714489463251917491730099432780359387784112512369068499491880960000000000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFQ_2 : (Q (F (Q (⟨2, by decide⟩ : B)))) = (⟨576, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFQ_3 : (Q (F (Q (⟨3, by decide⟩ : B)))) = (⟨131681894400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFQ_4 : (Q (F (Q (⟨4, by decide⟩ : B)))) = (⟨437763136697395052544000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFQ_9 : (Q (F (Q (⟨9, by decide⟩ : B)))) = (⟨33606670100426213195475358715450254540523839888593131680798942226305326349876834870508672907477392606539841001365000906338705550302113731465856662800618230379182779487528863663400904582894107426239702630400000000000000000000000000000000000000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFF_2 : (F (F (Q (⟨2, by decide⟩ : B)))) = (⟨620448401733239439360000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFL_2 : (L (F (Q (⟨2, by decide⟩ : B)))) = (⟨5354228880, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFP_4 : (P (F (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFP_5 : (P (F (Q (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFP_6 : (P (F (Q (⟨6, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFP_9 : (P (F (Q (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFP_2 : (P (F (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QFP_3 : (P (F (Q (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLS_2 : (S (L (Q (⟨2, by decide⟩ : B)))) = (⟨13, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLS_3 : (S (L (Q (⟨3, by decide⟩ : B)))) = (⟨2521, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLS_4 : (S (L (Q (⟨4, by decide⟩ : B)))) = (⟨720721, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLS_9 : (S (L (Q (⟨9, by decide⟩ : B)))) = (⟨97301577764381948734868316916891201, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLS_7 : (S (L (Q (⟨7, by decide⟩ : B)))) = (⟨3099044504245996706401, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLD_2 : (D (L (Q (⟨2, by decide⟩ : B)))) = (⟨24, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLD_3 : (D (L (Q (⟨3, by decide⟩ : B)))) = (⟨5040, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLD_4 : (D (L (Q (⟨4, by decide⟩ : B)))) = (⟨1441440, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLD_9 : (D (L (Q (⟨9, by decide⟩ : B)))) = (⟨194603155528763897469736633833782400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLQ_2 : (Q (L (Q (⟨2, by decide⟩ : B)))) = (⟨144, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLQ_3 : (Q (L (Q (⟨3, by decide⟩ : B)))) = (⟨6350400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLQ_4 : (Q (L (Q (⟨4, by decide⟩ : B)))) = (⟨519437318400, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLQ_9 : (Q (L (Q (⟨9, by decide⟩ : B)))) = (⟨9467597035438067668751447798413439151705542328379641039127872637440000, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLF_2 : (F (L (Q (⟨2, by decide⟩ : B)))) = (⟨479001600, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLL_2 : (L (L (Q (⟨2, by decide⟩ : B)))) = (⟨27720, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLP_4 : (P (L (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLP_5 : (P (L (Q (⟨5, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLP_6 : (P (L (Q (⟨6, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLP_9 : (P (L (Q (⟨9, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLP_2 : (P (L (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QLP_3 : (P (L (Q (⟨3, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_9 : (S (P (Q (⟨9, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_36 : (S (P (Q (⟨36, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_2 : (S (P (Q (⟨2, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_4 : (S (P (Q (⟨4, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_5 : (S (P (Q (⟨5, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_25 : (S (P (Q (⟨25, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPS_3 : (S (P (Q (⟨3, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_9 : (D (P (Q (⟨9, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_16 : (D (P (Q (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_36 : (D (P (Q (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_5 : (D (P (Q (⟨5, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_25 : (D (P (Q (⟨25, by decide⟩ : B)))) = (⟨10, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_2 : (D (P (Q (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_3 : (D (P (Q (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPD_4 : (D (P (Q (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_16 : (Q (P (Q (⟨16, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_81 : (Q (P (Q (⟨81, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_36 : (Q (P (Q (⟨36, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_3 : (Q (P (Q (⟨3, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_9 : (Q (P (Q (⟨9, by decide⟩ : B)))) = (⟨9, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_2 : (Q (P (Q (⟨2, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPQ_4 : (Q (P (Q (⟨4, by decide⟩ : B)))) = (⟨4, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPF_9 : (F (P (Q (⟨9, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPF_36 : (F (P (Q (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPF_2 : (F (P (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPF_4 : (F (P (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPF_3 : (F (P (Q (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPL_9 : (L (P (Q (⟨9, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPL_36 : (L (P (Q (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPL_2 : (L (P (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPL_4 : (L (P (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPL_3 : (L (P (Q (⟨3, by decide⟩ : B)))) = (⟨6, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPP_9 : (P (P (Q (⟨9, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPP_36 : (P (P (Q (⟨36, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPP_2 : (P (P (Q (⟨2, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPP_3 : (P (P (Q (⟨3, by decide⟩ : B)))) = (⟨3, by decide⟩ : B) := Subtype.ext (by decide)
theorem value_QPP_4 : (P (P (Q (⟨4, by decide⟩ : B)))) = (⟨2, by decide⟩ : B) := Subtype.ext (by decide)
theorem fail_QSSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (S (Q (⟨2, by decide⟩ : B))))) (S (S (Q (⟨2, by decide⟩ : B)))) := beyondG (S (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSG_RE

theorem fail_QSSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (S (Q (⟨3, by decide⟩ : B))))) (S (S (Q (⟨3, by decide⟩ : B)))) := beyondG (S (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSSG_RO

theorem fail_QSSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (S (Q (⟨4, by decide⟩ : B))))) (S (S (Q (⟨4, by decide⟩ : B)))) := beyondG (S (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSSG_EWC

theorem fail_QSSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (S (Q (⟨9, by decide⟩ : B))))) (S (S (Q (⟨9, by decide⟩ : B)))) := beyondG (S (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSSG_OWC

theorem fail_QSSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (S (Q (⟨2, by decide⟩ : B))))) (S (S (Q (⟨2, by decide⟩ : B)))) := beyondH (S (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSH_RE

theorem fail_QSSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (S (Q (⟨3, by decide⟩ : B))))) (S (S (Q (⟨3, by decide⟩ : B)))) := beyondH (S (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSSH_RO

theorem fail_QSSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (S (Q (⟨4, by decide⟩ : B))))) (S (S (Q (⟨4, by decide⟩ : B)))) := beyondH (S (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSSH_EWC

theorem fail_QSSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (S (Q (⟨9, by decide⟩ : B))))) (S (S (Q (⟨9, by decide⟩ : B)))) := beyondH (S (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSSH_OWC

theorem fail_QSSM_RE : ¬ (∀ n t : B, R t → E t → M n (S (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (S (S (Q (⟨2, by decide⟩ : B))))) (S (S (Q (⟨2, by decide⟩ : B)))) := beyondM (S (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSM_RE

theorem fail_QSSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 11) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSSM_GHXRO

theorem fail_QSSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 83) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSSM_GHXOWC

theorem fail_QSSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (S (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QSS_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1298) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QSSM_GHMEWC

theorem fail_QSSX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (S (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSS_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSX_GMRE

theorem fail_QSSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSS_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSSX_GHMEWC

theorem fail_QSSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QSS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QSSX_GHXRO

theorem fail_QSSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (S (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QSS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QSSX_GHXOWC

theorem fail_QSSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (S (Q t)))) := by
  intro h
  have stop : ¬ R (S (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSS_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSR_GMRE

theorem fail_QSSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (S (Q t)))) := by
  intro h
  have stop : ¬ R (S (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSS_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSSR_GHMEWC

theorem fail_QSSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (S (Q t)))) := by
  intro h
  have stop : ¬ R (S (S (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QSS_5]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_2_5 srcQ_H_2_5 srcQ_X_2_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QSSR_GHXRO

theorem fail_QSSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (S (Q t)))) := by
  intro h
  have stop : ¬ R (S (S (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QSS_25]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_2_25 srcQ_H_2_25 srcQ_X_2_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QSSR_GHXOWC

theorem fail_QSSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (S (Q t)))) := by
  intro h
  have stop : ¬ E (S (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSSE_GHXRO

theorem fail_QSSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (S (Q t)))) := by
  intro h
  have stop : ¬ E (S (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSSE_GHXOWC

theorem fail_QSSO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (S (S (Q t)))) := by
  intro h
  have stop : ¬ O (S (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSS_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSO_GMRE

theorem fail_QSSO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (S (S (Q t)))) := by
  intro h
  have stop : ¬ O (S (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSS_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSSO_GHMEWC

theorem fail_QSSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (S (Q t)))) := by
  intro h
  have stop : ¬ W (S (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSS_2]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSSW_GMRE

theorem fail_QSSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (S (Q t)))) := by
  intro h
  have stop : ¬ W (S (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSS_3]
    exact nonsquare (⟨11, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSSW_GHXRO

theorem fail_QSSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (S (Q t)))) := by
  intro h
  have stop : ¬ W (S (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSS_4]
    exact nonsquare (⟨18, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSSW_GHMEWC

theorem fail_QSSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (S (Q t)))) := by
  intro h
  have stop : ¬ W (S (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSS_9]
    exact nonsquare (⟨83, by decide⟩ : B) 9 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSSW_GHXOWC

theorem fail_QSSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (S (Q t)))) := by
  intro h
  have stop : ¬ C (S (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSS_3]
    exact fun h => incompatible (show R (⟨11, by decide⟩ : B) from primeCert 11 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSSC_GHXRO

theorem fail_QSSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (S (Q t)))) := by
  intro h
  have stop : ¬ C (S (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSS_9]
    exact fun h => incompatible (show R (⟨83, by decide⟩ : B) from primeCert 83 8 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSSC_GHXOWC

theorem fail_QSDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (S (Q (⟨2, by decide⟩ : B))))) (D (S (Q (⟨2, by decide⟩ : B)))) := beyondG (D (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDG_RE

theorem fail_QSDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (S (Q (⟨3, by decide⟩ : B))))) (D (S (Q (⟨3, by decide⟩ : B)))) := beyondG (D (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSDG_RO

theorem fail_QSDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (S (Q (⟨4, by decide⟩ : B))))) (D (S (Q (⟨4, by decide⟩ : B)))) := beyondG (D (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSDG_EWC

theorem fail_QSDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (S (Q (⟨9, by decide⟩ : B))))) (D (S (Q (⟨9, by decide⟩ : B)))) := beyondG (D (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSDG_OWC

theorem fail_QSDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (S (Q (⟨2, by decide⟩ : B))))) (D (S (Q (⟨2, by decide⟩ : B)))) := beyondH (D (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDH_RE

theorem fail_QSDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (S (Q (⟨3, by decide⟩ : B))))) (D (S (Q (⟨3, by decide⟩ : B)))) := beyondH (D (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSDH_RO

theorem fail_QSDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (S (Q (⟨4, by decide⟩ : B))))) (D (S (Q (⟨4, by decide⟩ : B)))) := beyondH (D (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSDH_EWC

theorem fail_QSDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (S (Q (⟨9, by decide⟩ : B))))) (D (S (Q (⟨9, by decide⟩ : B)))) := beyondH (D (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSDH_OWC

theorem fail_QSDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (S (Q (⟨2, by decide⟩ : B))))) (D (S (Q (⟨2, by decide⟩ : B)))) := beyondM (D (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDM_RE

theorem fail_QSDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QSD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 52) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QSDM_GHXRO

theorem fail_QSDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QSD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1252) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QSDM_GHXOWC

theorem fail_QSDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (S (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QSD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2594) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QSDM_GHMEWC

theorem fail_QSDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDX_GMRE

theorem fail_QSDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSDX_GHXRO

theorem fail_QSDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSDX_GHMEWC

theorem fail_QSDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSDX_GHXOWC

theorem fail_QSDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (S (Q t)))) := by
  intro h
  have stop : ¬ R (D (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDR_GMRE

theorem fail_QSDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (S (Q t)))) := by
  intro h
  have stop : ¬ R (D (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSDR_GHXRO

theorem fail_QSDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (S (Q t)))) := by
  intro h
  have stop : ¬ R (D (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSDR_GHMEWC

theorem fail_QSDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (S (Q t)))) := by
  intro h
  have stop : ¬ R (D (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSDR_GHXOWC

theorem fail_QSDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (S (Q t)))) := by
  intro h
  have stop : ¬ O (D (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDO_GMRE

theorem fail_QSDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (S (Q t)))) := by
  intro h
  have stop : ¬ O (D (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSDO_GHXRO

theorem fail_QSDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (S (Q t)))) := by
  intro h
  have stop : ¬ O (D (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSDO_GHMEWC

theorem fail_QSDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (S (Q t)))) := by
  intro h
  have stop : ¬ O (D (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSDO_GHXOWC

theorem fail_QSDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (S (Q t)))) := by
  intro h
  have stop : ¬ W (D (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSD_2]
    exact nonsquare (⟨10, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSDW_GMRE

theorem fail_QSDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (S (Q t)))) := by
  intro h
  have stop : ¬ W (D (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSD_3]
    exact nonsquare (⟨20, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSDW_GHXRO

theorem fail_QSDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (S (Q t)))) := by
  intro h
  have stop : ¬ W (D (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSD_4]
    exact nonsquare (⟨34, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSDW_GHMEWC

theorem fail_QSDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (S (Q t)))) := by
  intro h
  have stop : ¬ W (D (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSD_9]
    exact nonsquare (⟨164, by decide⟩ : B) 12 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSDW_GHXOWC

theorem fail_QSQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (Q (⟨2, by decide⟩ : B))))) (Q (S (Q (⟨2, by decide⟩ : B)))) := beyondG (Q (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSQG_RE

theorem fail_QSQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (Q (⟨3, by decide⟩ : B))))) (Q (S (Q (⟨3, by decide⟩ : B)))) := beyondG (Q (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSQG_RO

theorem fail_QSQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (Q (⟨4, by decide⟩ : B))))) (Q (S (Q (⟨4, by decide⟩ : B)))) := beyondG (Q (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSQG_EWC

theorem fail_QSQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (S (Q (⟨9, by decide⟩ : B))))) (Q (S (Q (⟨9, by decide⟩ : B)))) := beyondG (Q (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSQG_OWC

theorem fail_QSQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (Q (⟨2, by decide⟩ : B))))) (Q (S (Q (⟨2, by decide⟩ : B)))) := beyondH (Q (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSQH_RE

theorem fail_QSQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (Q (⟨3, by decide⟩ : B))))) (Q (S (Q (⟨3, by decide⟩ : B)))) := beyondH (Q (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSQH_RO

theorem fail_QSQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (Q (⟨4, by decide⟩ : B))))) (Q (S (Q (⟨4, by decide⟩ : B)))) := beyondH (Q (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSQH_EWC

theorem fail_QSQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (S (Q (⟨9, by decide⟩ : B))))) (Q (S (Q (⟨9, by decide⟩ : B)))) := beyondH (Q (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSQH_OWC

theorem fail_QSQM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSQ_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSQM_GMRE

theorem fail_QSQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSQ_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 289) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSQM_GHMEWC

theorem fail_QSQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QSQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 676) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QSQM_GHXRO

theorem fail_QSQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (S (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QSQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 391876) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QSQM_GHXOWC

theorem fail_QSQX_RE : ¬ (∀ n t : B, R t → E t → X n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ X (S (Q (S (Q (⟨2, by decide⟩ : B))))) (Q (S (Q (⟨2, by decide⟩ : B)))) := beyondX (Q (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSQX_RE

theorem fail_QSQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSQX_GHXRO

theorem fail_QSQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSQX_GHXOWC

theorem fail_QSQX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (Q (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨17, by decide⟩ : B) (Q (S (Q (⟨64, by decide⟩ : B)))) := by
    rw [value_QSQ_64]
    exact fun h => h 17 (by decide) (by decide) (by decide)
  exact stop (h (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) srcQ_G_17_64 srcQ_H_17_64 srcQ_E_0_64 srcQ_W_0_64 srcQ_C_0_64)
#print axioms fail_QSQX_GHEWC

theorem fail_QSQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (S (Q t)))) := by
  intro h
  have stop : ¬ R (Q (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSQ_2]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSQR_GMRE

theorem fail_QSQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (S (Q t)))) := by
  intro h
  have stop : ¬ R (Q (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSQR_GHXRO

theorem fail_QSQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (S (Q t)))) := by
  intro h
  have stop : ¬ R (Q (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSQ_4]
    exact fun h => incompatible h ⟨17, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSQR_GHMEWC

theorem fail_QSQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (S (Q t)))) := by
  intro h
  have stop : ¬ R (Q (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSQR_GHXOWC

theorem fail_QSQE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (Q (S (Q t)))) := by
  intro h
  have stop : ¬ E (Q (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSQ_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSQE_GMRE

theorem fail_QSQE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (Q (S (Q t)))) := by
  intro h
  have stop : ¬ E (Q (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSQ_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSQE_GHMEWC

theorem fail_QSQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (S (Q t)))) := by
  intro h
  have stop : ¬ O (Q (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSQO_GHXRO

theorem fail_QSQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (S (Q t)))) := by
  intro h
  have stop : ¬ O (Q (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSQO_GHXOWC

theorem fail_QSFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (S (Q (⟨2, by decide⟩ : B))))) (F (S (Q (⟨2, by decide⟩ : B)))) := beyondG (F (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFG_RE

theorem fail_QSFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (S (Q (⟨3, by decide⟩ : B))))) (F (S (Q (⟨3, by decide⟩ : B)))) := beyondG (F (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFG_RO

theorem fail_QSFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (S (Q (⟨4, by decide⟩ : B))))) (F (S (Q (⟨4, by decide⟩ : B)))) := beyondG (F (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFG_EWC

theorem fail_QSFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (S (Q (⟨9, by decide⟩ : B))))) (F (S (Q (⟨9, by decide⟩ : B)))) := beyondG (F (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFG_OWC

theorem fail_QSFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (S (Q (⟨2, by decide⟩ : B))))) (F (S (Q (⟨2, by decide⟩ : B)))) := beyondH (F (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFH_RE

theorem fail_QSFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (S (Q (⟨3, by decide⟩ : B))))) (F (S (Q (⟨3, by decide⟩ : B)))) := beyondH (F (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFH_RO

theorem fail_QSFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (S (Q (⟨4, by decide⟩ : B))))) (F (S (Q (⟨4, by decide⟩ : B)))) := beyondH (F (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFH_EWC

theorem fail_QSFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (S (Q (⟨9, by decide⟩ : B))))) (F (S (Q (⟨9, by decide⟩ : B)))) := beyondH (F (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFH_OWC

theorem fail_QSFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (S (Q (⟨2, by decide⟩ : B))))) (F (S (Q (⟨2, by decide⟩ : B)))) := beyondM (F (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFM_RE

theorem fail_QSFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (S (Q (⟨3, by decide⟩ : B))))) (F (S (Q (⟨3, by decide⟩ : B)))) := beyondM (F (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFM_RO

theorem fail_QSFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (S (Q (⟨4, by decide⟩ : B))))) (F (S (Q (⟨4, by decide⟩ : B)))) := beyondM (F (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFM_EWC

theorem fail_QSFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (S (Q (⟨9, by decide⟩ : B))))) (F (S (Q (⟨9, by decide⟩ : B)))) := beyondM (F (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFM_OWC

theorem fail_QSFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFX_GMRE

theorem fail_QSFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFX_GHXRO

theorem fail_QSFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFX_GHMEWC

theorem fail_QSFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFX_GHXOWC

theorem fail_QSFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (S (Q t)))) := by
  intro h
  have stop : ¬ R (F (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFR_GMRE

theorem fail_QSFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (S (Q t)))) := by
  intro h
  have stop : ¬ R (F (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFR_GHXRO

theorem fail_QSFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (S (Q t)))) := by
  intro h
  have stop : ¬ R (F (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFR_GHMEWC

theorem fail_QSFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S (Q t)))) := by
  intro h
  have stop : ¬ R (F (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFR_GHXOWC

theorem fail_QSFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (S (Q t)))) := by
  intro h
  have stop : ¬ O (F (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFO_GMRE

theorem fail_QSFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (S (Q t)))) := by
  intro h
  have stop : ¬ O (F (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFO_GHXRO

theorem fail_QSFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (S (Q t)))) := by
  intro h
  have stop : ¬ O (F (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFO_GHMEWC

theorem fail_QSFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S (Q t)))) := by
  intro h
  have stop : ¬ O (F (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFO_GHXOWC

theorem fail_QSFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (S (Q t)))) := by
  intro h
  have stop : ¬ W (F (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSF_2]
    exact nonsquare (⟨120, by decide⟩ : B) 10 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSFW_GMRE

theorem fail_QSFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (S (Q t)))) := by
  intro h
  have stop : ¬ W (F (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSF_3]
    exact nonsquare (⟨3628800, by decide⟩ : B) 1904 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSFW_GHXRO

theorem fail_QSFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (S (Q t)))) := by
  intro h
  have stop : ¬ W (F (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSF_4]
    exact nonsquare (⟨355687428096000, by decide⟩ : B) 18859677 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSFW_GHMEWC

theorem fail_QSFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S (Q t)))) := by
  intro h
  have stop : ¬ W (F (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSF_9]
    exact nonsquare (⟨475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000, by decide⟩ : B) 21802851503903891305843592056331800458090082265244558375673041 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSFW_GHXOWC

theorem fail_QSLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (S (Q (⟨2, by decide⟩ : B))))) (L (S (Q (⟨2, by decide⟩ : B)))) := beyondG (L (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLG_RE

theorem fail_QSLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (S (Q (⟨3, by decide⟩ : B))))) (L (S (Q (⟨3, by decide⟩ : B)))) := beyondG (L (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLG_RO

theorem fail_QSLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (S (Q (⟨4, by decide⟩ : B))))) (L (S (Q (⟨4, by decide⟩ : B)))) := beyondG (L (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLG_EWC

theorem fail_QSLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (S (Q (⟨9, by decide⟩ : B))))) (L (S (Q (⟨9, by decide⟩ : B)))) := beyondG (L (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLG_OWC

theorem fail_QSLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (S (Q (⟨2, by decide⟩ : B))))) (L (S (Q (⟨2, by decide⟩ : B)))) := beyondH (L (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLH_RE

theorem fail_QSLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (S (Q (⟨3, by decide⟩ : B))))) (L (S (Q (⟨3, by decide⟩ : B)))) := beyondH (L (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLH_RO

theorem fail_QSLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (S (Q (⟨4, by decide⟩ : B))))) (L (S (Q (⟨4, by decide⟩ : B)))) := beyondH (L (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLH_EWC

theorem fail_QSLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (S (Q (⟨9, by decide⟩ : B))))) (L (S (Q (⟨9, by decide⟩ : B)))) := beyondH (L (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLH_OWC

theorem fail_QSLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (S (Q (⟨2, by decide⟩ : B))))) (L (S (Q (⟨2, by decide⟩ : B)))) := beyondM (L (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLM_RE

theorem fail_QSLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (S (Q (⟨3, by decide⟩ : B))))) (L (S (Q (⟨3, by decide⟩ : B)))) := beyondM (L (S (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLM_RO

theorem fail_QSLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (S (Q (⟨4, by decide⟩ : B))))) (L (S (Q (⟨4, by decide⟩ : B)))) := beyondM (L (S (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLM_EWC

theorem fail_QSLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (S (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (S (Q (⟨9, by decide⟩ : B))))) (L (S (Q (⟨9, by decide⟩ : B)))) := beyondM (L (S (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (S (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLM_OWC

theorem fail_QSLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLX_GMRE

theorem fail_QSLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLX_GHXRO

theorem fail_QSLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLX_GHMEWC

theorem fail_QSLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLX_GHXOWC

theorem fail_QSLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (S (Q t)))) := by
  intro h
  have stop : ¬ R (L (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLR_GMRE

theorem fail_QSLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (S (Q t)))) := by
  intro h
  have stop : ¬ R (L (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLR_GHXRO

theorem fail_QSLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (S (Q t)))) := by
  intro h
  have stop : ¬ R (L (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLR_GHMEWC

theorem fail_QSLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S (Q t)))) := by
  intro h
  have stop : ¬ R (L (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLR_GHXOWC

theorem fail_QSLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (S (Q t)))) := by
  intro h
  have stop : ¬ O (L (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLO_GMRE

theorem fail_QSLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (S (Q t)))) := by
  intro h
  have stop : ¬ O (L (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLO_GHXRO

theorem fail_QSLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (S (Q t)))) := by
  intro h
  have stop : ¬ O (L (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLO_GHMEWC

theorem fail_QSLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S (Q t)))) := by
  intro h
  have stop : ¬ O (L (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLO_GHXOWC

theorem fail_QSLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (S (Q t)))) := by
  intro h
  have stop : ¬ W (L (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSL_2]
    exact nonsquare (⟨60, by decide⟩ : B) 7 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSLW_GMRE

theorem fail_QSLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (S (Q t)))) := by
  intro h
  have stop : ¬ W (L (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSL_3]
    exact nonsquare (⟨2520, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSLW_GHXRO

theorem fail_QSLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (S (Q t)))) := by
  intro h
  have stop : ¬ W (L (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSL_4]
    exact nonsquare (⟨12252240, by decide⟩ : B) 3500 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSLW_GHMEWC

theorem fail_QSLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S (Q t)))) := by
  intro h
  have stop : ¬ W (L (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSL_9]
    exact nonsquare (⟨97301577764381948734868316916891200, by decide⟩ : B) 311932008239587283 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSLW_GHXOWC

theorem fail_QSPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (S (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (S (Q (⟨2, by decide⟩ : B))))) (P (S (Q (⟨2, by decide⟩ : B)))) := beyondG (P (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPG_RE

theorem fail_QSPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (S (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QSP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QSPG_GHXRO

theorem fail_QSPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (S (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (S (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QSP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QSPG_GHXOWC

theorem fail_QSPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (S (Q t)))) := by
  intro h
  have stop : ¬ G (⟨18, by decide⟩ : B) (P (S (Q (⟨64, by decide⟩ : B)))) := by
    rw [value_QSP_64]
    exact by unfold G; decide
  exact stop (h (⟨18, by decide⟩ : B) (⟨64, by decide⟩ : B) srcQ_G_18_64 srcQ_H_18_64 srcQ_E_0_64 srcQ_W_0_64 srcQ_C_0_64)
#print axioms fail_QSPG_GHEWC

theorem fail_QSPH_RE : ¬ (∀ n t : B, R t → E t → H n (P (S (Q t)))) := by
  intro h
  have stop : ¬ H (S (P (S (Q (⟨2, by decide⟩ : B))))) (P (S (Q (⟨2, by decide⟩ : B)))) := beyondH (P (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPH_RE

theorem fail_QSPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (S (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSPH_GHXRO

theorem fail_QSPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (S (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSPH_GHXOWC

theorem fail_QSPH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (P (S (Q t)))) := by
  intro h
  have stop : ¬ H (⟨17, by decide⟩ : B) (P (S (Q (⟨64, by decide⟩ : B)))) := by
    rw [value_QSP_64]
    exact by unfold H; decide
  exact stop (h (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) srcQ_G_17_64 srcQ_H_17_64 srcQ_E_0_64 srcQ_W_0_64 srcQ_C_0_64)
#print axioms fail_QSPH_GHEWC

theorem fail_QSPM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (P (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSP_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPM_GMRE

theorem fail_QSPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSP_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 17) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSPM_GHMEWC

theorem fail_QSPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QSP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QSPM_GHXRO

theorem fail_QSPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (S (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QSP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QSPM_GHXOWC

theorem fail_QSPX_RE : ¬ (∀ n t : B, R t → E t → X n (P (S (Q t)))) := by
  intro h
  have stop : ¬ X (S (P (S (Q (⟨2, by decide⟩ : B))))) (P (S (Q (⟨2, by decide⟩ : B)))) := beyondX (P (S (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (S (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPX_RE

theorem fail_QSPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSPX_GHXRO

theorem fail_QSPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSPX_GHXOWC

theorem fail_QSPX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (P (S (Q t)))) := by
  intro h
  have stop : ¬ X (⟨17, by decide⟩ : B) (P (S (Q (⟨64, by decide⟩ : B)))) := by
    rw [value_QSP_64]
    exact fun h => h 17 (by decide) (by decide) (by decide)
  exact stop (h (⟨17, by decide⟩ : B) (⟨64, by decide⟩ : B) srcQ_G_17_64 srcQ_H_17_64 srcQ_E_0_64 srcQ_W_0_64 srcQ_C_0_64)
#print axioms fail_QSPX_GHEWC

theorem fail_QSPE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (P (S (Q t)))) := by
  intro h
  have stop : ¬ E (P (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSP_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPE_GMRE

theorem fail_QSPE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (P (S (Q t)))) := by
  intro h
  have stop : ¬ E (P (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSP_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSPE_GHMEWC

theorem fail_QSPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (S (Q t)))) := by
  intro h
  have stop : ¬ O (P (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSPO_GHXRO

theorem fail_QSPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (S (Q t)))) := by
  intro h
  have stop : ¬ O (P (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSPO_GHXOWC

theorem fail_QSPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (S (Q t)))) := by
  intro h
  have stop : ¬ W (P (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSP_2]
    exact nonsquare (⟨5, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPW_GMRE

theorem fail_QSPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (S (Q t)))) := by
  intro h
  have stop : ¬ W (P (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSPW_GHXRO

theorem fail_QSPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (S (Q t)))) := by
  intro h
  have stop : ¬ W (P (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSP_4]
    exact nonsquare (⟨17, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSPW_GHMEWC

theorem fail_QSPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S (Q t)))) := by
  intro h
  have stop : ¬ W (P (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSPW_GHXOWC

theorem fail_QSPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (S (Q t)))) := by
  intro h
  have stop : ¬ C (P (S (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QSP_2]
    exact fun h => incompatible (show R (⟨5, by decide⟩ : B) from primeCert 5 1 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QSPC_GMRE

theorem fail_QSPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (S (Q t)))) := by
  intro h
  have stop : ¬ C (P (S (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QSP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QSPC_GHXRO

theorem fail_QSPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (S (Q t)))) := by
  intro h
  have stop : ¬ C (P (S (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QSP_4]
    exact fun h => incompatible (show R (⟨17, by decide⟩ : B) from primeCert 17 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QSPC_GHMEWC

theorem fail_QSPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S (Q t)))) := by
  intro h
  have stop : ¬ C (P (S (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QSP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QSPC_GHXOWC

theorem fail_QDSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (D (Q (⟨2, by decide⟩ : B))))) (S (D (Q (⟨2, by decide⟩ : B)))) := beyondG (S (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDSG_RE

theorem fail_QDSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (D (Q (⟨3, by decide⟩ : B))))) (S (D (Q (⟨3, by decide⟩ : B)))) := beyondG (S (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDSG_RO

theorem fail_QDSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (D (Q (⟨4, by decide⟩ : B))))) (S (D (Q (⟨4, by decide⟩ : B)))) := beyondG (S (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSG_EWC

theorem fail_QDSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (D (Q (⟨9, by decide⟩ : B))))) (S (D (Q (⟨9, by decide⟩ : B)))) := beyondG (S (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDSG_OWC

theorem fail_QDSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (D (Q (⟨2, by decide⟩ : B))))) (S (D (Q (⟨2, by decide⟩ : B)))) := beyondH (S (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDSH_RE

theorem fail_QDSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (D (Q (⟨3, by decide⟩ : B))))) (S (D (Q (⟨3, by decide⟩ : B)))) := beyondH (S (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDSH_RO

theorem fail_QDSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (D (Q (⟨4, by decide⟩ : B))))) (S (D (Q (⟨4, by decide⟩ : B)))) := beyondH (S (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSH_EWC

theorem fail_QDSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (D (Q (⟨9, by decide⟩ : B))))) (S (D (Q (⟨9, by decide⟩ : B)))) := beyondH (S (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDSH_OWC

theorem fail_QDSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDSM_GMRE

theorem fail_QDSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 19) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDSM_GHXRO

theorem fail_QDSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 33) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSM_GHMEWC

theorem fail_QDSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 163) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDSM_GHXOWC

theorem fail_QDSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (D (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (D (Q (⟨2, by decide⟩ : B))))) (S (D (Q (⟨2, by decide⟩ : B)))) := beyondX (S (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDSX_RE

theorem fail_QDSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDS_4]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSX_GHEWC

theorem fail_QDSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QDS_5]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QDSX_GHXRO

theorem fail_QDSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (D (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QDS_25]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QDSX_GHXOWC

theorem fail_QDSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (D (Q t)))) := by
  intro h
  have stop : ¬ R (S (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDS_2]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDSR_GMRE

theorem fail_QDSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (D (Q t)))) := by
  intro h
  have stop : ¬ R (S (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDS_4]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSR_GHMEWC

theorem fail_QDSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (D (Q t)))) := by
  intro h
  have stop : ¬ R (S (D (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QDS_5]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_2_5 srcQ_H_2_5 srcQ_X_2_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QDSR_GHXRO

theorem fail_QDSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (D (Q t)))) := by
  intro h
  have stop : ¬ R (S (D (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QDS_25]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_2_25 srcQ_H_2_25 srcQ_X_2_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QDSR_GHXOWC

theorem fail_QDSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (D (Q t)))) := by
  intro h
  have stop : ¬ E (S (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDSE_GMRE

theorem fail_QDSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (D (Q t)))) := by
  intro h
  have stop : ¬ E (S (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDSE_GHXRO

theorem fail_QDSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (D (Q t)))) := by
  intro h
  have stop : ¬ E (S (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSE_GHMEWC

theorem fail_QDSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (D (Q t)))) := by
  intro h
  have stop : ¬ E (S (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDSE_GHXOWC

theorem fail_QDSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (D (Q t)))) := by
  intro h
  have stop : ¬ W (S (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDS_3]
    exact nonsquare (⟨19, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDSW_GHXRO

theorem fail_QDSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (D (Q t)))) := by
  intro h
  have stop : ¬ W (S (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDS_4]
    exact nonsquare (⟨33, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDSW_GHMEWC

theorem fail_QDSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (D (Q t)))) := by
  intro h
  have stop : ¬ W (S (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDS_9]
    exact nonsquare (⟨163, by decide⟩ : B) 12 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDSW_GHXOWC

theorem fail_QDSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (D (Q t)))) := by
  intro h
  have stop : ¬ C (S (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDS_3]
    exact fun h => incompatible (show R (⟨19, by decide⟩ : B) from primeCert 19 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDSC_GHXRO

theorem fail_QDSC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (S (D (Q t)))) := by
  intro h
  have stop : ¬ C (S (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDS_9]
    exact fun h => incompatible (show R (⟨163, by decide⟩ : B) from primeCert 163 11 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDSC_GHXOWC

theorem fail_QDSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (D (Q t)))) := by
  intro h
  have stop : ¬ C (S (D (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QDS_36]
    exact fun h => incompatible (show R (⟨2593, by decide⟩ : B) from primeCert 2593 49 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_2_36 srcQ_H_2_36 srcQ_M_2_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QDSC_GHMEWC

theorem fail_QDDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (D (Q (⟨2, by decide⟩ : B))))) (D (D (Q (⟨2, by decide⟩ : B)))) := beyondG (D (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDDG_RE

theorem fail_QDDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (D (Q (⟨3, by decide⟩ : B))))) (D (D (Q (⟨3, by decide⟩ : B)))) := beyondG (D (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDDG_RO

theorem fail_QDDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (D (Q (⟨4, by decide⟩ : B))))) (D (D (Q (⟨4, by decide⟩ : B)))) := beyondG (D (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDDG_EWC

theorem fail_QDDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (D (Q (⟨9, by decide⟩ : B))))) (D (D (Q (⟨9, by decide⟩ : B)))) := beyondG (D (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDDG_OWC

theorem fail_QDDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (D (Q (⟨2, by decide⟩ : B))))) (D (D (Q (⟨2, by decide⟩ : B)))) := beyondH (D (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDDH_RE

theorem fail_QDDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (D (Q (⟨3, by decide⟩ : B))))) (D (D (Q (⟨3, by decide⟩ : B)))) := beyondH (D (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDDH_RO

theorem fail_QDDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (D (Q (⟨4, by decide⟩ : B))))) (D (D (Q (⟨4, by decide⟩ : B)))) := beyondH (D (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDDH_EWC

theorem fail_QDDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (D (Q (⟨9, by decide⟩ : B))))) (D (D (Q (⟨9, by decide⟩ : B)))) := beyondH (D (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDDH_OWC

theorem fail_QDDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (D (Q (⟨2, by decide⟩ : B))))) (D (D (Q (⟨2, by decide⟩ : B)))) := beyondM (D (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDDM_RE

theorem fail_QDDM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDD_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 64) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDDM_GHEWC

theorem fail_QDDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QDD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 100) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QDDM_GHXRO

theorem fail_QDDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (D (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QDD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2500) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QDDM_GHXOWC

theorem fail_QDDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDDX_GMRE

theorem fail_QDDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDDX_GHXRO

theorem fail_QDDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDDX_GHMEWC

theorem fail_QDDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDDX_GHXOWC

theorem fail_QDDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (D (Q t)))) := by
  intro h
  have stop : ¬ R (D (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDDR_GMRE

theorem fail_QDDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (D (Q t)))) := by
  intro h
  have stop : ¬ R (D (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDDR_GHXRO

theorem fail_QDDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (D (Q t)))) := by
  intro h
  have stop : ¬ R (D (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDDR_GHMEWC

theorem fail_QDDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (D (Q t)))) := by
  intro h
  have stop : ¬ R (D (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDDR_GHXOWC

theorem fail_QDDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (D (Q t)))) := by
  intro h
  have stop : ¬ O (D (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDDO_GMRE

theorem fail_QDDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (D (Q t)))) := by
  intro h
  have stop : ¬ O (D (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDDO_GHXRO

theorem fail_QDDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (D (Q t)))) := by
  intro h
  have stop : ¬ O (D (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDDO_GHMEWC

theorem fail_QDDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (D (Q t)))) := by
  intro h
  have stop : ¬ O (D (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDDO_GHXOWC

theorem fail_QDQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (Q (⟨2, by decide⟩ : B))))) (Q (D (Q (⟨2, by decide⟩ : B)))) := beyondG (Q (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDQG_RE

theorem fail_QDQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (Q (⟨3, by decide⟩ : B))))) (Q (D (Q (⟨3, by decide⟩ : B)))) := beyondG (Q (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDQG_RO

theorem fail_QDQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (Q (⟨4, by decide⟩ : B))))) (Q (D (Q (⟨4, by decide⟩ : B)))) := beyondG (Q (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDQG_EWC

theorem fail_QDQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (D (Q (⟨9, by decide⟩ : B))))) (Q (D (Q (⟨9, by decide⟩ : B)))) := beyondG (Q (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDQG_OWC

theorem fail_QDQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (Q (⟨2, by decide⟩ : B))))) (Q (D (Q (⟨2, by decide⟩ : B)))) := beyondH (Q (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDQH_RE

theorem fail_QDQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (Q (⟨3, by decide⟩ : B))))) (Q (D (Q (⟨3, by decide⟩ : B)))) := beyondH (Q (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDQH_RO

theorem fail_QDQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (Q (⟨4, by decide⟩ : B))))) (Q (D (Q (⟨4, by decide⟩ : B)))) := beyondH (Q (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDQH_EWC

theorem fail_QDQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (D (Q (⟨9, by decide⟩ : B))))) (Q (D (Q (⟨9, by decide⟩ : B)))) := beyondH (Q (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDQH_OWC

theorem fail_QDQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (D (Q (⟨2, by decide⟩ : B))))) (Q (D (Q (⟨2, by decide⟩ : B)))) := beyondM (Q (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDQM_RE

theorem fail_QDQM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDQ_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1024) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDQM_GHEWC

theorem fail_QDQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QDQ_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2500) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QDQM_GHXRO

theorem fail_QDQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (D (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QDQ_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1562500) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QDQM_GHXOWC

theorem fail_QDQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDQX_GMRE

theorem fail_QDQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDQX_GHXRO

theorem fail_QDQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDQX_GHMEWC

theorem fail_QDQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDQX_GHXOWC

theorem fail_QDQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (D (Q t)))) := by
  intro h
  have stop : ¬ R (Q (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDQR_GMRE

theorem fail_QDQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (D (Q t)))) := by
  intro h
  have stop : ¬ R (Q (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDQR_GHXRO

theorem fail_QDQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (D (Q t)))) := by
  intro h
  have stop : ¬ R (Q (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDQR_GHMEWC

theorem fail_QDQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (D (Q t)))) := by
  intro h
  have stop : ¬ R (Q (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDQR_GHXOWC

theorem fail_QDQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (D (Q t)))) := by
  intro h
  have stop : ¬ O (Q (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDQO_GMRE

theorem fail_QDQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (D (Q t)))) := by
  intro h
  have stop : ¬ O (Q (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDQO_GHXRO

theorem fail_QDQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (D (Q t)))) := by
  intro h
  have stop : ¬ O (Q (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDQO_GHMEWC

theorem fail_QDQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (D (Q t)))) := by
  intro h
  have stop : ¬ O (Q (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDQO_GHXOWC

theorem fail_QDFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (D (Q (⟨2, by decide⟩ : B))))) (F (D (Q (⟨2, by decide⟩ : B)))) := beyondG (F (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFG_RE

theorem fail_QDFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (D (Q (⟨3, by decide⟩ : B))))) (F (D (Q (⟨3, by decide⟩ : B)))) := beyondG (F (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFG_RO

theorem fail_QDFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (D (Q (⟨4, by decide⟩ : B))))) (F (D (Q (⟨4, by decide⟩ : B)))) := beyondG (F (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFG_EWC

theorem fail_QDFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (D (Q (⟨9, by decide⟩ : B))))) (F (D (Q (⟨9, by decide⟩ : B)))) := beyondG (F (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDFG_OWC

theorem fail_QDFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (D (Q (⟨2, by decide⟩ : B))))) (F (D (Q (⟨2, by decide⟩ : B)))) := beyondH (F (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFH_RE

theorem fail_QDFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (D (Q (⟨3, by decide⟩ : B))))) (F (D (Q (⟨3, by decide⟩ : B)))) := beyondH (F (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFH_RO

theorem fail_QDFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (D (Q (⟨4, by decide⟩ : B))))) (F (D (Q (⟨4, by decide⟩ : B)))) := beyondH (F (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFH_EWC

theorem fail_QDFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (D (Q (⟨9, by decide⟩ : B))))) (F (D (Q (⟨9, by decide⟩ : B)))) := beyondH (F (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDFH_OWC

theorem fail_QDFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (D (Q (⟨2, by decide⟩ : B))))) (F (D (Q (⟨2, by decide⟩ : B)))) := beyondM (F (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFM_RE

theorem fail_QDFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (D (Q (⟨3, by decide⟩ : B))))) (F (D (Q (⟨3, by decide⟩ : B)))) := beyondM (F (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFM_RO

theorem fail_QDFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (D (Q (⟨4, by decide⟩ : B))))) (F (D (Q (⟨4, by decide⟩ : B)))) := beyondM (F (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFM_EWC

theorem fail_QDFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (D (Q (⟨9, by decide⟩ : B))))) (F (D (Q (⟨9, by decide⟩ : B)))) := beyondM (F (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDFM_OWC

theorem fail_QDFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFX_GMRE

theorem fail_QDFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFX_GHXRO

theorem fail_QDFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFX_GHMEWC

theorem fail_QDFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (D (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (D (Q (⟨9, by decide⟩ : B))))) (F (D (Q (⟨9, by decide⟩ : B)))) := beyondX (F (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDFX_OWC

theorem fail_QDFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (D (Q t)))) := by
  intro h
  have stop : ¬ R (F (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFR_GMRE

theorem fail_QDFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (D (Q t)))) := by
  intro h
  have stop : ¬ R (F (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFR_GHXRO

theorem fail_QDFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (D (Q t)))) := by
  intro h
  have stop : ¬ R (F (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDF_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFR_GHMEWC

theorem fail_QDFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (D (Q t)))) := by
  intro h
  have stop : ¬ O (F (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFO_GMRE

theorem fail_QDFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (D (Q t)))) := by
  intro h
  have stop : ¬ O (F (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFO_GHXRO

theorem fail_QDFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (D (Q t)))) := by
  intro h
  have stop : ¬ O (F (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFO_GHMEWC

theorem fail_QDFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (D (Q t)))) := by
  intro h
  have stop : ¬ W (F (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDF_2]
    exact nonsquare (⟨40320, by decide⟩ : B) 200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDFW_GMRE

theorem fail_QDFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (D (Q t)))) := by
  intro h
  have stop : ¬ W (F (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDF_3]
    exact nonsquare (⟨6402373705728000, by decide⟩ : B) 80014834 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDFW_GHXRO

theorem fail_QDFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (D (Q t)))) := by
  intro h
  have stop : ¬ W (F (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDF_4]
    exact nonsquare (⟨263130836933693530167218012160000000, by decide⟩ : B) 512962802680363491 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDFW_GHMEWC

theorem fail_QDLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (D (Q (⟨2, by decide⟩ : B))))) (L (D (Q (⟨2, by decide⟩ : B)))) := beyondG (L (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLG_RE

theorem fail_QDLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (D (Q (⟨3, by decide⟩ : B))))) (L (D (Q (⟨3, by decide⟩ : B)))) := beyondG (L (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLG_RO

theorem fail_QDLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (D (Q (⟨4, by decide⟩ : B))))) (L (D (Q (⟨4, by decide⟩ : B)))) := beyondG (L (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLG_EWC

theorem fail_QDLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (D (Q (⟨9, by decide⟩ : B))))) (L (D (Q (⟨9, by decide⟩ : B)))) := beyondG (L (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDLG_OWC

theorem fail_QDLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (D (Q (⟨2, by decide⟩ : B))))) (L (D (Q (⟨2, by decide⟩ : B)))) := beyondH (L (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLH_RE

theorem fail_QDLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (D (Q (⟨3, by decide⟩ : B))))) (L (D (Q (⟨3, by decide⟩ : B)))) := beyondH (L (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLH_RO

theorem fail_QDLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (D (Q (⟨4, by decide⟩ : B))))) (L (D (Q (⟨4, by decide⟩ : B)))) := beyondH (L (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLH_EWC

theorem fail_QDLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (D (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (D (Q (⟨9, by decide⟩ : B))))) (L (D (Q (⟨9, by decide⟩ : B)))) := beyondH (L (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDLH_OWC

theorem fail_QDLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (D (Q (⟨2, by decide⟩ : B))))) (L (D (Q (⟨2, by decide⟩ : B)))) := beyondM (L (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLM_RE

theorem fail_QDLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (D (Q (⟨3, by decide⟩ : B))))) (L (D (Q (⟨3, by decide⟩ : B)))) := beyondM (L (D (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLM_RO

theorem fail_QDLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (D (Q (⟨4, by decide⟩ : B))))) (L (D (Q (⟨4, by decide⟩ : B)))) := beyondM (L (D (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLM_EWC

theorem fail_QDLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (D (Q (⟨9, by decide⟩ : B))))) (L (D (Q (⟨9, by decide⟩ : B)))) := beyondM (L (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDLM_OWC

theorem fail_QDLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLX_GMRE

theorem fail_QDLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLX_GHXRO

theorem fail_QDLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLX_GHMEWC

theorem fail_QDLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (D (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (D (Q (⟨9, by decide⟩ : B))))) (L (D (Q (⟨9, by decide⟩ : B)))) := beyondX (L (D (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (D (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDLX_OWC

theorem fail_QDLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (D (Q t)))) := by
  intro h
  have stop : ¬ R (L (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLR_GMRE

theorem fail_QDLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (D (Q t)))) := by
  intro h
  have stop : ¬ R (L (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLR_GHXRO

theorem fail_QDLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (D (Q t)))) := by
  intro h
  have stop : ¬ R (L (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDL_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLR_GHMEWC

theorem fail_QDLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (D (Q t)))) := by
  intro h
  have stop : ¬ O (L (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLO_GMRE

theorem fail_QDLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (D (Q t)))) := by
  intro h
  have stop : ¬ O (L (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLO_GHXRO

theorem fail_QDLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (D (Q t)))) := by
  intro h
  have stop : ¬ O (L (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLO_GHMEWC

theorem fail_QDLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (D (Q t)))) := by
  intro h
  have stop : ¬ W (L (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDL_2]
    exact nonsquare (⟨840, by decide⟩ : B) 28 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDLW_GMRE

theorem fail_QDLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (D (Q t)))) := by
  intro h
  have stop : ¬ W (L (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDL_3]
    exact nonsquare (⟨12252240, by decide⟩ : B) 3500 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDLW_GHXRO

theorem fail_QDLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (D (Q t)))) := by
  intro h
  have stop : ¬ W (L (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDL_4]
    exact nonsquare (⟨144403552893600, by decide⟩ : B) 12016802 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDLW_GHMEWC

theorem fail_QDPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (D (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (D (Q (⟨2, by decide⟩ : B))))) (P (D (Q (⟨2, by decide⟩ : B)))) := beyondG (P (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPG_RE

theorem fail_QDPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (D (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QDP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QDPG_GHXRO

theorem fail_QDPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (D (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QDP_25]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QDPG_GHXOWC

theorem fail_QDPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (D (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (D (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QDP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QDPG_GHMEWC

theorem fail_QDPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (D (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPH_GMRE

theorem fail_QDPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (D (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDPH_GHXRO

theorem fail_QDPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (D (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDPH_GHMEWC

theorem fail_QDPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (D (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDPH_GHXOWC

theorem fail_QDPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (D (Q t)))) := by
  intro h
  have stop : ¬ M (S (P (D (Q (⟨2, by decide⟩ : B))))) (P (D (Q (⟨2, by decide⟩ : B)))) := beyondM (P (D (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (D (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPM_RE

theorem fail_QDPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QDP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QDPM_GHXRO

theorem fail_QDPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QDP_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QDPM_GHXOWC

theorem fail_QDPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (D (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (D (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QDP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QDPM_GHMEWC

theorem fail_QDPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPX_GMRE

theorem fail_QDPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDPX_GHXRO

theorem fail_QDPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDPX_GHMEWC

theorem fail_QDPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (D (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDPX_GHXOWC

theorem fail_QDPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (D (Q t)))) := by
  intro h
  have stop : ¬ O (P (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPO_GMRE

theorem fail_QDPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (D (Q t)))) := by
  intro h
  have stop : ¬ O (P (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDPO_GHXRO

theorem fail_QDPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (D (Q t)))) := by
  intro h
  have stop : ¬ O (P (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDPO_GHMEWC

theorem fail_QDPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (D (Q t)))) := by
  intro h
  have stop : ¬ O (P (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDPO_GHXOWC

theorem fail_QDPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (D (Q t)))) := by
  intro h
  have stop : ¬ W (P (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPW_GMRE

theorem fail_QDPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (D (Q t)))) := by
  intro h
  have stop : ¬ W (P (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDPW_GHXRO

theorem fail_QDPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (D (Q t)))) := by
  intro h
  have stop : ¬ W (P (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDPW_GHMEWC

theorem fail_QDPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (D (Q t)))) := by
  intro h
  have stop : ¬ W (P (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDPW_GHXOWC

theorem fail_QDPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (D (Q t)))) := by
  intro h
  have stop : ¬ C (P (D (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QDP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QDPC_GMRE

theorem fail_QDPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (D (Q t)))) := by
  intro h
  have stop : ¬ C (P (D (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QDP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QDPC_GHXRO

theorem fail_QDPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (D (Q t)))) := by
  intro h
  have stop : ¬ C (P (D (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QDP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QDPC_GHMEWC

theorem fail_QDPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (D (Q t)))) := by
  intro h
  have stop : ¬ C (P (D (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QDP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QDPC_GHXOWC

theorem fail_QQSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (Q (⟨2, by decide⟩ : B))))) (S (Q (Q (⟨2, by decide⟩ : B)))) := beyondG (S (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSG_RE

theorem fail_QQSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (Q (⟨3, by decide⟩ : B))))) (S (Q (Q (⟨3, by decide⟩ : B)))) := beyondG (S (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQSG_RO

theorem fail_QQSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (Q (⟨4, by decide⟩ : B))))) (S (Q (Q (⟨4, by decide⟩ : B)))) := beyondG (S (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQSG_EWC

theorem fail_QQSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (Q (Q (⟨9, by decide⟩ : B))))) (S (Q (Q (⟨9, by decide⟩ : B)))) := beyondG (S (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQSG_OWC

theorem fail_QQSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (Q (⟨2, by decide⟩ : B))))) (S (Q (Q (⟨2, by decide⟩ : B)))) := beyondH (S (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSH_RE

theorem fail_QQSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (Q (⟨3, by decide⟩ : B))))) (S (Q (Q (⟨3, by decide⟩ : B)))) := beyondH (S (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQSH_RO

theorem fail_QQSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (Q (⟨4, by decide⟩ : B))))) (S (Q (Q (⟨4, by decide⟩ : B)))) := beyondH (S (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQSH_EWC

theorem fail_QQSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (Q (Q (⟨9, by decide⟩ : B))))) (S (Q (Q (⟨9, by decide⟩ : B)))) := beyondH (S (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQSH_OWC

theorem fail_QQSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 17) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSM_GMRE

theorem fail_QQSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 257) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQSM_GHMEWC

theorem fail_QQSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QQS_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 626) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QQSM_GHXRO

theorem fail_QQSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (S (Q (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QQS_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 390626) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QQSM_GHXOWC

theorem fail_QQSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (Q (Q (⟨2, by decide⟩ : B))))) (S (Q (Q (⟨2, by decide⟩ : B)))) := beyondX (S (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSX_RE

theorem fail_QQSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQSX_GHXRO

theorem fail_QQSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQSX_GHXOWC

theorem fail_QQSX_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → X n (S (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨17, by decide⟩ : B) (S (Q (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QQS_36]
    exact fun h => h 17 (by decide) (by decide) (by decide)
  exact stop (h (⟨17, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_17_36 srcQ_H_17_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QQSX_GHEWC

theorem fail_QQSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (Q (Q t)))) := by
  intro h
  have stop : ¬ R (S (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQSR_GHXRO

theorem fail_QQSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (Q (Q t)))) := by
  intro h
  have stop : ¬ R (S (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQSR_GHXOWC

theorem fail_QQSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (Q (Q t)))) := by
  intro h
  have stop : ¬ R (S (Q (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QQS_36]
    exact fun h => incompatible h ⟨17, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_2_36 srcQ_H_2_36 srcQ_M_2_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QQSR_GHMEWC

theorem fail_QQSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (Q (Q t)))) := by
  intro h
  have stop : ¬ E (S (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSE_GMRE

theorem fail_QQSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (Q (Q t)))) := by
  intro h
  have stop : ¬ E (S (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQSE_GHMEWC

theorem fail_QQSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (Q (Q t)))) := by
  intro h
  have stop : ¬ O (S (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQSO_GHXRO

theorem fail_QQSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (Q (Q t)))) := by
  intro h
  have stop : ¬ O (S (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQSO_GHXOWC

theorem fail_QQSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (Q (Q t)))) := by
  intro h
  have stop : ¬ W (S (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQS_2]
    exact nonsquare (⟨17, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSW_GMRE

theorem fail_QQSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (Q (Q t)))) := by
  intro h
  have stop : ¬ W (S (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQS_3]
    exact nonsquare (⟨82, by decide⟩ : B) 9 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQSW_GHXRO

theorem fail_QQSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (Q (Q t)))) := by
  intro h
  have stop : ¬ W (S (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQS_4]
    exact nonsquare (⟨257, by decide⟩ : B) 16 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQSW_GHMEWC

theorem fail_QQSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (Q (Q t)))) := by
  intro h
  have stop : ¬ W (S (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQS_9]
    exact nonsquare (⟨6562, by decide⟩ : B) 81 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQSW_GHXOWC

theorem fail_QQSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (Q (Q t)))) := by
  intro h
  have stop : ¬ C (S (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQS_2]
    exact fun h => incompatible (show R (⟨17, by decide⟩ : B) from primeCert 17 3 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQSC_GMRE

theorem fail_QQSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (Q (Q t)))) := by
  intro h
  have stop : ¬ C (S (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQS_4]
    exact fun h => incompatible (show R (⟨257, by decide⟩ : B) from primeCert 257 15 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQSC_GHMEWC

theorem fail_QQDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (Q (⟨2, by decide⟩ : B))))) (D (Q (Q (⟨2, by decide⟩ : B)))) := beyondG (D (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDG_RE

theorem fail_QQDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (Q (⟨3, by decide⟩ : B))))) (D (Q (Q (⟨3, by decide⟩ : B)))) := beyondG (D (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQDG_RO

theorem fail_QQDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (Q (⟨4, by decide⟩ : B))))) (D (Q (Q (⟨4, by decide⟩ : B)))) := beyondG (D (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDG_EWC

theorem fail_QQDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (Q (Q (⟨9, by decide⟩ : B))))) (D (Q (Q (⟨9, by decide⟩ : B)))) := beyondG (D (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQDG_OWC

theorem fail_QQDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (Q (⟨2, by decide⟩ : B))))) (D (Q (Q (⟨2, by decide⟩ : B)))) := beyondH (D (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDH_RE

theorem fail_QQDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (Q (⟨3, by decide⟩ : B))))) (D (Q (Q (⟨3, by decide⟩ : B)))) := beyondH (D (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQDH_RO

theorem fail_QQDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (Q (⟨4, by decide⟩ : B))))) (D (Q (Q (⟨4, by decide⟩ : B)))) := beyondH (D (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDH_EWC

theorem fail_QQDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (Q (Q (⟨9, by decide⟩ : B))))) (D (Q (Q (⟨9, by decide⟩ : B)))) := beyondH (D (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQDH_OWC

theorem fail_QQDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (Q (Q (⟨2, by decide⟩ : B))))) (D (Q (Q (⟨2, by decide⟩ : B)))) := beyondM (D (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDM_RE

theorem fail_QQDM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQD_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 512) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDM_GHEWC

theorem fail_QQDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QQD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 1250) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QQDM_GHXRO

theorem fail_QQDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (Q (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QQD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 781250) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QQDM_GHXOWC

theorem fail_QQDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDX_GMRE

theorem fail_QQDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQDX_GHXRO

theorem fail_QQDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDX_GHMEWC

theorem fail_QQDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQDX_GHXOWC

theorem fail_QQDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (Q (Q t)))) := by
  intro h
  have stop : ¬ R (D (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDR_GMRE

theorem fail_QQDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (Q (Q t)))) := by
  intro h
  have stop : ¬ R (D (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQDR_GHXRO

theorem fail_QQDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (Q (Q t)))) := by
  intro h
  have stop : ¬ R (D (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDR_GHMEWC

theorem fail_QQDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (Q (Q t)))) := by
  intro h
  have stop : ¬ R (D (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQDR_GHXOWC

theorem fail_QQDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (Q (Q t)))) := by
  intro h
  have stop : ¬ O (D (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDO_GMRE

theorem fail_QQDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (Q (Q t)))) := by
  intro h
  have stop : ¬ O (D (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQDO_GHXRO

theorem fail_QQDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (Q (Q t)))) := by
  intro h
  have stop : ¬ O (D (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDO_GHMEWC

theorem fail_QQDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (Q (Q t)))) := by
  intro h
  have stop : ¬ O (D (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQDO_GHXOWC

theorem fail_QQDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (Q (Q t)))) := by
  intro h
  have stop : ¬ W (D (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQD_2]
    exact nonsquare (⟨32, by decide⟩ : B) 5 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQDW_GMRE

theorem fail_QQDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (Q (Q t)))) := by
  intro h
  have stop : ¬ W (D (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQD_3]
    exact nonsquare (⟨162, by decide⟩ : B) 12 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQDW_GHXRO

theorem fail_QQDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (Q (Q t)))) := by
  intro h
  have stop : ¬ W (D (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQD_4]
    exact nonsquare (⟨512, by decide⟩ : B) 22 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQDW_GHMEWC

theorem fail_QQDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (Q (Q t)))) := by
  intro h
  have stop : ¬ W (D (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQD_9]
    exact nonsquare (⟨13122, by decide⟩ : B) 114 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQDW_GHXOWC

theorem fail_QQQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (Q (⟨2, by decide⟩ : B))))) (Q (Q (Q (⟨2, by decide⟩ : B)))) := beyondG (Q (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQQG_RE

theorem fail_QQQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (Q (⟨3, by decide⟩ : B))))) (Q (Q (Q (⟨3, by decide⟩ : B)))) := beyondG (Q (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQQG_RO

theorem fail_QQQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (Q (⟨4, by decide⟩ : B))))) (Q (Q (Q (⟨4, by decide⟩ : B)))) := beyondG (Q (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQQG_EWC

theorem fail_QQQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (Q (Q (⟨9, by decide⟩ : B))))) (Q (Q (Q (⟨9, by decide⟩ : B)))) := beyondG (Q (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQQG_OWC

theorem fail_QQQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (Q (⟨2, by decide⟩ : B))))) (Q (Q (Q (⟨2, by decide⟩ : B)))) := beyondH (Q (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQQH_RE

theorem fail_QQQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (Q (⟨3, by decide⟩ : B))))) (Q (Q (Q (⟨3, by decide⟩ : B)))) := beyondH (Q (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQQH_RO

theorem fail_QQQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (Q (⟨4, by decide⟩ : B))))) (Q (Q (Q (⟨4, by decide⟩ : B)))) := beyondH (Q (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQQH_EWC

theorem fail_QQQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (Q (Q (⟨9, by decide⟩ : B))))) (Q (Q (Q (⟨9, by decide⟩ : B)))) := beyondH (Q (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQQH_OWC

theorem fail_QQQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (Q (Q (⟨2, by decide⟩ : B))))) (Q (Q (Q (⟨2, by decide⟩ : B)))) := beyondM (Q (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQQM_RE

theorem fail_QQQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 6561) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQQM_GHXRO

theorem fail_QQQM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQQ_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 65536) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQQM_GHEWC

theorem fail_QQQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 43046721) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQQM_GHXOWC

theorem fail_QQQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQQX_GMRE

theorem fail_QQQX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQQ_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_3_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQQX_GRO

theorem fail_QQQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQQX_GHMEWC

theorem fail_QQQX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQQ_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQQX_GHOWC

theorem fail_QQQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ R (Q (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQQR_GMRE

theorem fail_QQQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ R (Q (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQQ_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQQR_GHXRO

theorem fail_QQQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ R (Q (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQQR_GHMEWC

theorem fail_QQQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ R (Q (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQQ_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQQR_GHXOWC

theorem fail_QQQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ E (Q (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQQE_GHXRO

theorem fail_QQQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ E (Q (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQQE_GHXOWC

theorem fail_QQQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ O (Q (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQQO_GMRE

theorem fail_QQQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (Q (Q t)))) := by
  intro h
  have stop : ¬ O (Q (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQQO_GHMEWC

theorem fail_QQFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (Q (⟨2, by decide⟩ : B))))) (F (Q (Q (⟨2, by decide⟩ : B)))) := beyondG (F (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFG_RE

theorem fail_QQFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (Q (⟨3, by decide⟩ : B))))) (F (Q (Q (⟨3, by decide⟩ : B)))) := beyondG (F (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFG_RO

theorem fail_QQFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (Q (⟨4, by decide⟩ : B))))) (F (Q (Q (⟨4, by decide⟩ : B)))) := beyondG (F (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQFG_EWC

theorem fail_QQFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (Q (Q (⟨9, by decide⟩ : B))))) (F (Q (Q (⟨9, by decide⟩ : B)))) := beyondG (F (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQFG_OWC

theorem fail_QQFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (Q (⟨2, by decide⟩ : B))))) (F (Q (Q (⟨2, by decide⟩ : B)))) := beyondH (F (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFH_RE

theorem fail_QQFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (Q (⟨3, by decide⟩ : B))))) (F (Q (Q (⟨3, by decide⟩ : B)))) := beyondH (F (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFH_RO

theorem fail_QQFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (Q (⟨4, by decide⟩ : B))))) (F (Q (Q (⟨4, by decide⟩ : B)))) := beyondH (F (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQFH_EWC

theorem fail_QQFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (Q (Q (⟨9, by decide⟩ : B))))) (F (Q (Q (⟨9, by decide⟩ : B)))) := beyondH (F (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQFH_OWC

theorem fail_QQFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (Q (⟨2, by decide⟩ : B))))) (F (Q (Q (⟨2, by decide⟩ : B)))) := beyondM (F (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFM_RE

theorem fail_QQFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (Q (⟨3, by decide⟩ : B))))) (F (Q (Q (⟨3, by decide⟩ : B)))) := beyondM (F (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFM_RO

theorem fail_QQFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (Q (⟨4, by decide⟩ : B))))) (F (Q (Q (⟨4, by decide⟩ : B)))) := beyondM (F (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQFM_EWC

theorem fail_QQFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (Q (Q (⟨9, by decide⟩ : B))))) (F (Q (Q (⟨9, by decide⟩ : B)))) := beyondM (F (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQFM_OWC

theorem fail_QQFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFX_GMRE

theorem fail_QQFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFX_GHXRO

theorem fail_QQFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (Q (⟨4, by decide⟩ : B))))) (F (Q (Q (⟨4, by decide⟩ : B)))) := beyondX (F (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQFX_EWC

theorem fail_QQFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (Q (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (Q (Q (⟨9, by decide⟩ : B))))) (F (Q (Q (⟨9, by decide⟩ : B)))) := beyondX (F (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQFX_OWC

theorem fail_QQFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (Q (Q t)))) := by
  intro h
  have stop : ¬ R (F (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFR_GMRE

theorem fail_QQFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (Q (Q t)))) := by
  intro h
  have stop : ¬ R (F (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFR_GHXRO

theorem fail_QQFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (Q (Q t)))) := by
  intro h
  have stop : ¬ O (F (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFO_GMRE

theorem fail_QQFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (Q (Q t)))) := by
  intro h
  have stop : ¬ O (F (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFO_GHXRO

theorem fail_QQFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (Q (Q t)))) := by
  intro h
  have stop : ¬ W (F (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQF_2]
    exact nonsquare (⟨20922789888000, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQFW_GMRE

theorem fail_QQFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (Q (Q t)))) := by
  intro h
  have stop : ¬ W (F (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQF_3]
    exact nonsquare (⟨5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000, by decide⟩ : B) 2407722164359369763593410108383445033576784355738468399250368 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQFW_GHXRO

theorem fail_QQLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (Q (⟨2, by decide⟩ : B))))) (L (Q (Q (⟨2, by decide⟩ : B)))) := beyondG (L (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLG_RE

theorem fail_QQLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (Q (⟨3, by decide⟩ : B))))) (L (Q (Q (⟨3, by decide⟩ : B)))) := beyondG (L (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLG_RO

theorem fail_QQLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (Q (⟨4, by decide⟩ : B))))) (L (Q (Q (⟨4, by decide⟩ : B)))) := beyondG (L (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQLG_EWC

theorem fail_QQLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (Q (Q (⟨9, by decide⟩ : B))))) (L (Q (Q (⟨9, by decide⟩ : B)))) := beyondG (L (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQLG_OWC

theorem fail_QQLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (Q (⟨2, by decide⟩ : B))))) (L (Q (Q (⟨2, by decide⟩ : B)))) := beyondH (L (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLH_RE

theorem fail_QQLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (Q (⟨3, by decide⟩ : B))))) (L (Q (Q (⟨3, by decide⟩ : B)))) := beyondH (L (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLH_RO

theorem fail_QQLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (Q (⟨4, by decide⟩ : B))))) (L (Q (Q (⟨4, by decide⟩ : B)))) := beyondH (L (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQLH_EWC

theorem fail_QQLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (Q (Q (⟨9, by decide⟩ : B))))) (L (Q (Q (⟨9, by decide⟩ : B)))) := beyondH (L (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQLH_OWC

theorem fail_QQLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (Q (⟨2, by decide⟩ : B))))) (L (Q (Q (⟨2, by decide⟩ : B)))) := beyondM (L (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLM_RE

theorem fail_QQLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (Q (⟨3, by decide⟩ : B))))) (L (Q (Q (⟨3, by decide⟩ : B)))) := beyondM (L (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLM_RO

theorem fail_QQLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (Q (⟨4, by decide⟩ : B))))) (L (Q (Q (⟨4, by decide⟩ : B)))) := beyondM (L (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQLM_EWC

theorem fail_QQLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (Q (Q (⟨9, by decide⟩ : B))))) (L (Q (Q (⟨9, by decide⟩ : B)))) := beyondM (L (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQLM_OWC

theorem fail_QQLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLX_GMRE

theorem fail_QQLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLX_GHXRO

theorem fail_QQLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (Q (⟨4, by decide⟩ : B))))) (L (Q (Q (⟨4, by decide⟩ : B)))) := beyondX (L (Q (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQLX_EWC

theorem fail_QQLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (Q (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (Q (Q (⟨9, by decide⟩ : B))))) (L (Q (Q (⟨9, by decide⟩ : B)))) := beyondX (L (Q (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (Q (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQLX_OWC

theorem fail_QQLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (Q (Q t)))) := by
  intro h
  have stop : ¬ R (L (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLR_GMRE

theorem fail_QQLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (Q (Q t)))) := by
  intro h
  have stop : ¬ R (L (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLR_GHXRO

theorem fail_QQLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (Q (Q t)))) := by
  intro h
  have stop : ¬ O (L (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLO_GMRE

theorem fail_QQLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (Q (Q t)))) := by
  intro h
  have stop : ¬ O (L (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLO_GHXRO

theorem fail_QQLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (Q (Q t)))) := by
  intro h
  have stop : ¬ W (L (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQL_2]
    exact nonsquare (⟨720720, by decide⟩ : B) 848 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQLW_GMRE

theorem fail_QQLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (Q (Q t)))) := by
  intro h
  have stop : ¬ W (L (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQL_3]
    exact nonsquare (⟨97301577764381948734868316916891200, by decide⟩ : B) 311932008239587283 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQLW_GHXRO

theorem fail_QQPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (Q (⟨2, by decide⟩ : B))))) (P (Q (Q (⟨2, by decide⟩ : B)))) := beyondG (P (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPG_RE

theorem fail_QQPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (Q (Q (⟨3, by decide⟩ : B))))) (P (Q (Q (⟨3, by decide⟩ : B)))) := beyondG (P (Q (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (Q (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPG_RO

theorem fail_QQPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_4_9 srcQ_H_4_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPG_GHOWC

theorem fail_QQPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (Q (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QQP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QQPG_GHMEWC

theorem fail_QQPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPH_GMRE

theorem fail_QQPH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQP_3]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_3_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPH_GRO

theorem fail_QQPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQPH_GHMEWC

theorem fail_QQPH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPH_GHOWC

theorem fail_QQPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ M (S (P (Q (Q (⟨2, by decide⟩ : B))))) (P (Q (Q (⟨2, by decide⟩ : B)))) := beyondM (P (Q (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (Q (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPM_RE

theorem fail_QQPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPM_GHXRO

theorem fail_QQPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPM_GHXOWC

theorem fail_QQPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (Q (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QQP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QQPM_GHMEWC

theorem fail_QQPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPX_GMRE

theorem fail_QQPX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQP_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_3_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPX_GRO

theorem fail_QQPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQPX_GHMEWC

theorem fail_QQPX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P (Q (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPX_GHOWC

theorem fail_QQPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (Q (Q t)))) := by
  intro h
  have stop : ¬ E (P (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPE_GHXRO

theorem fail_QQPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (Q (Q t)))) := by
  intro h
  have stop : ¬ E (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPE_GHXOWC

theorem fail_QQPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (Q (Q t)))) := by
  intro h
  have stop : ¬ O (P (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPO_GMRE

theorem fail_QQPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (Q (Q t)))) := by
  intro h
  have stop : ¬ O (P (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQPO_GHMEWC

theorem fail_QQPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (Q (Q t)))) := by
  intro h
  have stop : ¬ W (P (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPW_GMRE

theorem fail_QQPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (Q (Q t)))) := by
  intro h
  have stop : ¬ W (P (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQP_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPW_GHXRO

theorem fail_QQPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (Q (Q t)))) := by
  intro h
  have stop : ¬ W (P (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQPW_GHMEWC

theorem fail_QQPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (Q (Q t)))) := by
  intro h
  have stop : ¬ W (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPW_GHXOWC

theorem fail_QQPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (Q (Q t)))) := by
  intro h
  have stop : ¬ C (P (Q (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QQP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QQPC_GMRE

theorem fail_QQPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (Q (Q t)))) := by
  intro h
  have stop : ¬ C (P (Q (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QQP_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QQPC_GHXRO

theorem fail_QQPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (Q (Q t)))) := by
  intro h
  have stop : ¬ C (P (Q (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QQP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QQPC_GHMEWC

theorem fail_QQPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (Q (Q t)))) := by
  intro h
  have stop : ¬ C (P (Q (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QQP_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QQPC_GHXOWC

theorem fail_QFSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (F (Q (⟨2, by decide⟩ : B))))) (S (F (Q (⟨2, by decide⟩ : B)))) := beyondG (S (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFSG_RE

theorem fail_QFSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (F (Q (⟨3, by decide⟩ : B))))) (S (F (Q (⟨3, by decide⟩ : B)))) := beyondG (S (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSG_RO

theorem fail_QFSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (F (Q (⟨4, by decide⟩ : B))))) (S (F (Q (⟨4, by decide⟩ : B)))) := beyondG (S (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSG_EWC

theorem fail_QFSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (F (Q (⟨9, by decide⟩ : B))))) (S (F (Q (⟨9, by decide⟩ : B)))) := beyondG (S (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSG_OWC

theorem fail_QFSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (F (Q (⟨2, by decide⟩ : B))))) (S (F (Q (⟨2, by decide⟩ : B)))) := beyondH (S (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFSH_RE

theorem fail_QFSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (F (Q (⟨3, by decide⟩ : B))))) (S (F (Q (⟨3, by decide⟩ : B)))) := beyondH (S (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSH_RO

theorem fail_QFSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (F (Q (⟨4, by decide⟩ : B))))) (S (F (Q (⟨4, by decide⟩ : B)))) := beyondH (S (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSH_EWC

theorem fail_QFSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (F (Q (⟨9, by decide⟩ : B))))) (S (F (Q (⟨9, by decide⟩ : B)))) := beyondH (S (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSH_OWC

theorem fail_QFSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 25) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFSM_GMRE

theorem fail_QFSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 362881) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSM_GHXRO

theorem fail_QFSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 20922789888001) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSM_GHMEWC

theorem fail_QFSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000001) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSM_GHXOWC

theorem fail_QFSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (F (Q (⟨2, by decide⟩ : B))))) (S (F (Q (⟨2, by decide⟩ : B)))) := beyondX (S (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFSX_RE

theorem fail_QFSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (F (Q (⟨3, by decide⟩ : B))))) (S (F (Q (⟨3, by decide⟩ : B)))) := beyondX (S (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSX_RO

theorem fail_QFSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (F (Q (⟨4, by decide⟩ : B))))) (S (F (Q (⟨4, by decide⟩ : B)))) := beyondX (S (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSX_EWC

theorem fail_QFSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (F (Q (⟨9, by decide⟩ : B))))) (S (F (Q (⟨9, by decide⟩ : B)))) := beyondX (S (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSX_OWC

theorem fail_QFSR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (S (F (Q t)))) := by
  intro h
  have stop : ¬ R (S (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFS_2]
    exact fun h => incompatible h ⟨5, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFSR_GMRE

theorem fail_QFSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (F (Q t)))) := by
  intro h
  have stop : ¬ R (S (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFS_3]
    exact fun h => incompatible h ⟨19, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSR_GHXRO

theorem fail_QFSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (F (Q t)))) := by
  intro h
  have stop : ¬ R (S (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFS_4]
    exact fun h => incompatible h ⟨17, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSR_GHMEWC

theorem fail_QFSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (F (Q t)))) := by
  intro h
  have stop : ¬ R (S (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFS_9]
    exact fun h => incompatible h ⟨163, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSR_GHXOWC

theorem fail_QFSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (F (Q t)))) := by
  intro h
  have stop : ¬ E (S (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFSE_GMRE

theorem fail_QFSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (F (Q t)))) := by
  intro h
  have stop : ¬ E (S (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSE_GHXRO

theorem fail_QFSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (F (Q t)))) := by
  intro h
  have stop : ¬ E (S (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSE_GHMEWC

theorem fail_QFSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F (Q t)))) := by
  intro h
  have stop : ¬ E (S (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSE_GHXOWC

theorem fail_QFSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (F (Q t)))) := by
  intro h
  have stop : ¬ W (S (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFS_3]
    exact nonsquare (⟨362881, by decide⟩ : B) 602 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFSW_GHXRO

theorem fail_QFSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (F (Q t)))) := by
  intro h
  have stop : ¬ W (S (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFS_4]
    exact nonsquare (⟨20922789888001, by decide⟩ : B) 4574143 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFSW_GHMEWC

theorem fail_QFSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (F (Q t)))) := by
  intro h
  have stop : ¬ W (S (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFS_9]
    exact nonsquare (⟨5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000001, by decide⟩ : B) 2407722164359369763593410108383445033576784355738468399250368 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFSW_GHXOWC

theorem fail_QFDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (F (Q (⟨2, by decide⟩ : B))))) (D (F (Q (⟨2, by decide⟩ : B)))) := beyondG (D (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDG_RE

theorem fail_QFDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (F (Q (⟨3, by decide⟩ : B))))) (D (F (Q (⟨3, by decide⟩ : B)))) := beyondG (D (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDG_RO

theorem fail_QFDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (F (Q (⟨4, by decide⟩ : B))))) (D (F (Q (⟨4, by decide⟩ : B)))) := beyondG (D (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDG_EWC

theorem fail_QFDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (F (Q (⟨9, by decide⟩ : B))))) (D (F (Q (⟨9, by decide⟩ : B)))) := beyondG (D (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDG_OWC

theorem fail_QFDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (F (Q (⟨2, by decide⟩ : B))))) (D (F (Q (⟨2, by decide⟩ : B)))) := beyondH (D (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDH_RE

theorem fail_QFDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (F (Q (⟨3, by decide⟩ : B))))) (D (F (Q (⟨3, by decide⟩ : B)))) := beyondH (D (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDH_RO

theorem fail_QFDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (F (Q (⟨4, by decide⟩ : B))))) (D (F (Q (⟨4, by decide⟩ : B)))) := beyondH (D (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDH_EWC

theorem fail_QFDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (F (Q (⟨9, by decide⟩ : B))))) (D (F (Q (⟨9, by decide⟩ : B)))) := beyondH (D (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDH_OWC

theorem fail_QFDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (F (Q (⟨2, by decide⟩ : B))))) (D (F (Q (⟨2, by decide⟩ : B)))) := beyondM (D (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDM_RE

theorem fail_QFDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (F (Q (⟨3, by decide⟩ : B))))) (D (F (Q (⟨3, by decide⟩ : B)))) := beyondM (D (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDM_RO

theorem fail_QFDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (F (Q (⟨4, by decide⟩ : B))))) (D (F (Q (⟨4, by decide⟩ : B)))) := beyondM (D (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDM_EWC

theorem fail_QFDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (F (Q (⟨9, by decide⟩ : B))))) (D (F (Q (⟨9, by decide⟩ : B)))) := beyondM (D (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDM_OWC

theorem fail_QFDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDX_GMRE

theorem fail_QFDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDX_GHXRO

theorem fail_QFDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDX_GHMEWC

theorem fail_QFDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDX_GHXOWC

theorem fail_QFDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (F (Q t)))) := by
  intro h
  have stop : ¬ R (D (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDR_GMRE

theorem fail_QFDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (F (Q t)))) := by
  intro h
  have stop : ¬ R (D (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDR_GHXRO

theorem fail_QFDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (F (Q t)))) := by
  intro h
  have stop : ¬ R (D (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDR_GHMEWC

theorem fail_QFDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F (Q t)))) := by
  intro h
  have stop : ¬ R (D (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDR_GHXOWC

theorem fail_QFDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (F (Q t)))) := by
  intro h
  have stop : ¬ O (D (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDO_GMRE

theorem fail_QFDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (F (Q t)))) := by
  intro h
  have stop : ¬ O (D (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDO_GHXRO

theorem fail_QFDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (F (Q t)))) := by
  intro h
  have stop : ¬ O (D (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDO_GHMEWC

theorem fail_QFDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F (Q t)))) := by
  intro h
  have stop : ¬ O (D (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDO_GHXOWC

theorem fail_QFDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (F (Q t)))) := by
  intro h
  have stop : ¬ W (D (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFD_2]
    exact nonsquare (⟨48, by decide⟩ : B) 6 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFDW_GMRE

theorem fail_QFDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (F (Q t)))) := by
  intro h
  have stop : ¬ W (D (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFD_3]
    exact nonsquare (⟨725760, by decide⟩ : B) 851 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFDW_GHXRO

theorem fail_QFDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (F (Q t)))) := by
  intro h
  have stop : ¬ W (D (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFD_4]
    exact nonsquare (⟨41845579776000, by decide⟩ : B) 6468815 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFDW_GHMEWC

theorem fail_QFDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (F (Q t)))) := by
  intro h
  have stop : ¬ W (D (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFD_9]
    exact nonsquare (⟨11594252041494735971759468463156218210824714489463251917491730099432780359387784112512369068499491880960000000000000000000, by decide⟩ : B) 3405033339263322979859101090498065994451994577515191308748898 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFDW_GHXOWC

theorem fail_QFQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (Q (⟨2, by decide⟩ : B))))) (Q (F (Q (⟨2, by decide⟩ : B)))) := beyondG (Q (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFQG_RE

theorem fail_QFQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (Q (⟨3, by decide⟩ : B))))) (Q (F (Q (⟨3, by decide⟩ : B)))) := beyondG (Q (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFQG_RO

theorem fail_QFQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (Q (⟨4, by decide⟩ : B))))) (Q (F (Q (⟨4, by decide⟩ : B)))) := beyondG (Q (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFQG_EWC

theorem fail_QFQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (F (Q (⟨9, by decide⟩ : B))))) (Q (F (Q (⟨9, by decide⟩ : B)))) := beyondG (Q (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFQG_OWC

theorem fail_QFQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (Q (⟨2, by decide⟩ : B))))) (Q (F (Q (⟨2, by decide⟩ : B)))) := beyondH (Q (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFQH_RE

theorem fail_QFQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (Q (⟨3, by decide⟩ : B))))) (Q (F (Q (⟨3, by decide⟩ : B)))) := beyondH (Q (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFQH_RO

theorem fail_QFQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (Q (⟨4, by decide⟩ : B))))) (Q (F (Q (⟨4, by decide⟩ : B)))) := beyondH (Q (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFQH_EWC

theorem fail_QFQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (F (Q (⟨9, by decide⟩ : B))))) (Q (F (Q (⟨9, by decide⟩ : B)))) := beyondH (Q (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFQH_OWC

theorem fail_QFQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (Q (⟨2, by decide⟩ : B))))) (Q (F (Q (⟨2, by decide⟩ : B)))) := beyondM (Q (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFQM_RE

theorem fail_QFQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (Q (⟨3, by decide⟩ : B))))) (Q (F (Q (⟨3, by decide⟩ : B)))) := beyondM (Q (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFQM_RO

theorem fail_QFQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (Q (⟨4, by decide⟩ : B))))) (Q (F (Q (⟨4, by decide⟩ : B)))) := beyondM (Q (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFQM_EWC

theorem fail_QFQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (F (Q (⟨9, by decide⟩ : B))))) (Q (F (Q (⟨9, by decide⟩ : B)))) := beyondM (Q (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFQM_OWC

theorem fail_QFQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFQX_GMRE

theorem fail_QFQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFQX_GHXRO

theorem fail_QFQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFQX_GHMEWC

theorem fail_QFQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFQX_GHXOWC

theorem fail_QFQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (F (Q t)))) := by
  intro h
  have stop : ¬ R (Q (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFQR_GMRE

theorem fail_QFQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (F (Q t)))) := by
  intro h
  have stop : ¬ R (Q (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFQR_GHXRO

theorem fail_QFQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (F (Q t)))) := by
  intro h
  have stop : ¬ R (Q (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFQR_GHMEWC

theorem fail_QFQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F (Q t)))) := by
  intro h
  have stop : ¬ R (Q (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFQR_GHXOWC

theorem fail_QFQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (F (Q t)))) := by
  intro h
  have stop : ¬ O (Q (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFQO_GMRE

theorem fail_QFQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (F (Q t)))) := by
  intro h
  have stop : ¬ O (Q (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFQO_GHXRO

theorem fail_QFQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (F (Q t)))) := by
  intro h
  have stop : ¬ O (Q (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFQO_GHMEWC

theorem fail_QFQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F (Q t)))) := by
  intro h
  have stop : ¬ O (Q (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFQO_GHXOWC

theorem fail_QFFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (F (Q (⟨2, by decide⟩ : B))))) (F (F (Q (⟨2, by decide⟩ : B)))) := beyondG (F (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFG_RE

theorem fail_QFFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (F (Q (⟨3, by decide⟩ : B))))) (F (F (Q (⟨3, by decide⟩ : B)))) := beyondG (F (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFFG_RO

theorem fail_QFFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (F (Q (⟨4, by decide⟩ : B))))) (F (F (Q (⟨4, by decide⟩ : B)))) := beyondG (F (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFFG_EWC

theorem fail_QFFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (F (Q (⟨9, by decide⟩ : B))))) (F (F (Q (⟨9, by decide⟩ : B)))) := beyondG (F (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFFG_OWC

theorem fail_QFFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (F (Q (⟨2, by decide⟩ : B))))) (F (F (Q (⟨2, by decide⟩ : B)))) := beyondH (F (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFH_RE

theorem fail_QFFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (F (Q (⟨3, by decide⟩ : B))))) (F (F (Q (⟨3, by decide⟩ : B)))) := beyondH (F (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFFH_RO

theorem fail_QFFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (F (Q (⟨4, by decide⟩ : B))))) (F (F (Q (⟨4, by decide⟩ : B)))) := beyondH (F (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFFH_EWC

theorem fail_QFFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (F (Q (⟨9, by decide⟩ : B))))) (F (F (Q (⟨9, by decide⟩ : B)))) := beyondH (F (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFFH_OWC

theorem fail_QFFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (F (Q (⟨2, by decide⟩ : B))))) (F (F (Q (⟨2, by decide⟩ : B)))) := beyondM (F (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFM_RE

theorem fail_QFFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (F (Q (⟨3, by decide⟩ : B))))) (F (F (Q (⟨3, by decide⟩ : B)))) := beyondM (F (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFFM_RO

theorem fail_QFFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (F (Q (⟨4, by decide⟩ : B))))) (F (F (Q (⟨4, by decide⟩ : B)))) := beyondM (F (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFFM_EWC

theorem fail_QFFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (F (Q (⟨9, by decide⟩ : B))))) (F (F (Q (⟨9, by decide⟩ : B)))) := beyondM (F (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFFM_OWC

theorem fail_QFFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFX_GMRE

theorem fail_QFFX_RO : ¬ (∀ n t : B, R t → O t → X n (F (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (F (Q (⟨3, by decide⟩ : B))))) (F (F (Q (⟨3, by decide⟩ : B)))) := beyondX (F (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFFX_RO

theorem fail_QFFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (F (Q (⟨4, by decide⟩ : B))))) (F (F (Q (⟨4, by decide⟩ : B)))) := beyondX (F (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFFX_EWC

theorem fail_QFFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (F (Q (⟨9, by decide⟩ : B))))) (F (F (Q (⟨9, by decide⟩ : B)))) := beyondX (F (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFFX_OWC

theorem fail_QFFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (F (Q t)))) := by
  intro h
  have stop : ¬ R (F (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFR_GMRE

theorem fail_QFFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (F (Q t)))) := by
  intro h
  have stop : ¬ O (F (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFO_GMRE

theorem fail_QFFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (F (Q t)))) := by
  intro h
  have stop : ¬ W (F (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFF_2]
    exact nonsquare (⟨620448401733239439360000, by decide⟩ : B) 787685471322 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFFW_GMRE

theorem fail_QFLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (F (Q (⟨2, by decide⟩ : B))))) (L (F (Q (⟨2, by decide⟩ : B)))) := beyondG (L (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLG_RE

theorem fail_QFLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (F (Q (⟨3, by decide⟩ : B))))) (L (F (Q (⟨3, by decide⟩ : B)))) := beyondG (L (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFLG_RO

theorem fail_QFLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (F (Q (⟨4, by decide⟩ : B))))) (L (F (Q (⟨4, by decide⟩ : B)))) := beyondG (L (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFLG_EWC

theorem fail_QFLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (F (Q (⟨9, by decide⟩ : B))))) (L (F (Q (⟨9, by decide⟩ : B)))) := beyondG (L (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFLG_OWC

theorem fail_QFLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (F (Q (⟨2, by decide⟩ : B))))) (L (F (Q (⟨2, by decide⟩ : B)))) := beyondH (L (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLH_RE

theorem fail_QFLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (F (Q (⟨3, by decide⟩ : B))))) (L (F (Q (⟨3, by decide⟩ : B)))) := beyondH (L (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFLH_RO

theorem fail_QFLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (F (Q (⟨4, by decide⟩ : B))))) (L (F (Q (⟨4, by decide⟩ : B)))) := beyondH (L (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFLH_EWC

theorem fail_QFLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (F (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (F (Q (⟨9, by decide⟩ : B))))) (L (F (Q (⟨9, by decide⟩ : B)))) := beyondH (L (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFLH_OWC

theorem fail_QFLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (F (Q (⟨2, by decide⟩ : B))))) (L (F (Q (⟨2, by decide⟩ : B)))) := beyondM (L (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLM_RE

theorem fail_QFLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (F (Q (⟨3, by decide⟩ : B))))) (L (F (Q (⟨3, by decide⟩ : B)))) := beyondM (L (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFLM_RO

theorem fail_QFLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (F (Q (⟨4, by decide⟩ : B))))) (L (F (Q (⟨4, by decide⟩ : B)))) := beyondM (L (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFLM_EWC

theorem fail_QFLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (F (Q (⟨9, by decide⟩ : B))))) (L (F (Q (⟨9, by decide⟩ : B)))) := beyondM (L (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFLM_OWC

theorem fail_QFLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLX_GMRE

theorem fail_QFLX_RO : ¬ (∀ n t : B, R t → O t → X n (L (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (F (Q (⟨3, by decide⟩ : B))))) (L (F (Q (⟨3, by decide⟩ : B)))) := beyondX (L (F (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFLX_RO

theorem fail_QFLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (F (Q (⟨4, by decide⟩ : B))))) (L (F (Q (⟨4, by decide⟩ : B)))) := beyondX (L (F (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFLX_EWC

theorem fail_QFLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (F (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (F (Q (⟨9, by decide⟩ : B))))) (L (F (Q (⟨9, by decide⟩ : B)))) := beyondX (L (F (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (F (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFLX_OWC

theorem fail_QFLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (F (Q t)))) := by
  intro h
  have stop : ¬ R (L (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLR_GMRE

theorem fail_QFLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (F (Q t)))) := by
  intro h
  have stop : ¬ O (L (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLO_GMRE

theorem fail_QFLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (F (Q t)))) := by
  intro h
  have stop : ¬ W (L (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFL_2]
    exact nonsquare (⟨5354228880, by decide⟩ : B) 73172 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFLW_GMRE

theorem fail_QFPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (F (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (F (Q (⟨2, by decide⟩ : B))))) (P (F (Q (⟨2, by decide⟩ : B)))) := beyondG (P (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPG_RE

theorem fail_QFPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (F (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPG_GHEWC

theorem fail_QFPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QFP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QFPG_GHXRO

theorem fail_QFPG_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → G n (P (F (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (Q (⟨6, by decide⟩ : B)))) := by
    rw [value_QFP_6]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcQ_G_3_6 srcQ_H_3_6 srcQ_M_3_6 srcQ_E_0_6 srcQ_C_0_6)
#print axioms fail_QFPG_GHMEC

theorem fail_QFPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (F (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPG_GHOWC

theorem fail_QFPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (F (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPH_GMRE

theorem fail_QFPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (F (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFPH_GHXRO

theorem fail_QFPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (F (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPH_GHMEWC

theorem fail_QFPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPH_GHXOWC

theorem fail_QFPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (F (Q t)))) := by
  intro h
  have stop : ¬ M (S (P (F (Q (⟨2, by decide⟩ : B))))) (P (F (Q (⟨2, by decide⟩ : B)))) := beyondM (P (F (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (F (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPM_RE

theorem fail_QFPM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (P (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPM_GHEWC

theorem fail_QFPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QFP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QFPM_GHXRO

theorem fail_QFPM_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → M n (P (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (Q (⟨6, by decide⟩ : B)))) := by
    rw [value_QFP_6]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcQ_G_3_6 srcQ_H_3_6 srcQ_M_3_6 srcQ_E_0_6 srcQ_C_0_6)
#print axioms fail_QFPM_GHMEC

theorem fail_QFPM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (P (F (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPM_GHOWC

theorem fail_QFPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPX_GMRE

theorem fail_QFPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFPX_GHXRO

theorem fail_QFPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPX_GHMEWC

theorem fail_QFPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPX_GHXOWC

theorem fail_QFPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (F (Q t)))) := by
  intro h
  have stop : ¬ O (P (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPO_GMRE

theorem fail_QFPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (F (Q t)))) := by
  intro h
  have stop : ¬ O (P (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFPO_GHXRO

theorem fail_QFPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (F (Q t)))) := by
  intro h
  have stop : ¬ O (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPO_GHMEWC

theorem fail_QFPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F (Q t)))) := by
  intro h
  have stop : ¬ O (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPO_GHXOWC

theorem fail_QFPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (F (Q t)))) := by
  intro h
  have stop : ¬ W (P (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPW_GMRE

theorem fail_QFPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (F (Q t)))) := by
  intro h
  have stop : ¬ W (P (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFPW_GHXRO

theorem fail_QFPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (F (Q t)))) := by
  intro h
  have stop : ¬ W (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPW_GHMEWC

theorem fail_QFPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F (Q t)))) := by
  intro h
  have stop : ¬ W (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPW_GHXOWC

theorem fail_QFPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (F (Q t)))) := by
  intro h
  have stop : ¬ C (P (F (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QFP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QFPC_GMRE

theorem fail_QFPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (F (Q t)))) := by
  intro h
  have stop : ¬ C (P (F (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QFP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QFPC_GHXRO

theorem fail_QFPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (F (Q t)))) := by
  intro h
  have stop : ¬ C (P (F (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QFP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QFPC_GHMEWC

theorem fail_QFPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F (Q t)))) := by
  intro h
  have stop : ¬ C (P (F (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QFP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QFPC_GHXOWC

theorem fail_QLSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (L (Q (⟨2, by decide⟩ : B))))) (S (L (Q (⟨2, by decide⟩ : B)))) := beyondG (S (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSG_RE

theorem fail_QLSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (L (Q (⟨3, by decide⟩ : B))))) (S (L (Q (⟨3, by decide⟩ : B)))) := beyondG (S (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSG_RO

theorem fail_QLSG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (S (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (L (Q (⟨4, by decide⟩ : B))))) (S (L (Q (⟨4, by decide⟩ : B)))) := beyondG (S (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSG_EWC

theorem fail_QLSG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (S (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (L (Q (⟨9, by decide⟩ : B))))) (S (L (Q (⟨9, by decide⟩ : B)))) := beyondG (S (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLSG_OWC

theorem fail_QLSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (L (Q (⟨2, by decide⟩ : B))))) (S (L (Q (⟨2, by decide⟩ : B)))) := beyondH (S (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSH_RE

theorem fail_QLSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (L (Q (⟨3, by decide⟩ : B))))) (S (L (Q (⟨3, by decide⟩ : B)))) := beyondH (S (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSH_RO

theorem fail_QLSH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (S (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (L (Q (⟨4, by decide⟩ : B))))) (S (L (Q (⟨4, by decide⟩ : B)))) := beyondH (S (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSH_EWC

theorem fail_QLSH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (S (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (L (Q (⟨9, by decide⟩ : B))))) (S (L (Q (⟨9, by decide⟩ : B)))) := beyondH (S (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLSH_OWC

theorem fail_QLSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 13) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSM_GMRE

theorem fail_QLSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLS_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 2521) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSM_GHXRO

theorem fail_QLSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 720721) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSM_GHMEWC

theorem fail_QLSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLS_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 97301577764381948734868316916891201) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLSM_GHXOWC

theorem fail_QLSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (L (Q (⟨2, by decide⟩ : B))))) (S (L (Q (⟨2, by decide⟩ : B)))) := beyondX (S (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSX_RE

theorem fail_QLSX_RO : ¬ (∀ n t : B, R t → O t → X n (S (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (L (Q (⟨3, by decide⟩ : B))))) (S (L (Q (⟨3, by decide⟩ : B)))) := beyondX (S (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSX_RO

theorem fail_QLSX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (S (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (L (Q (⟨4, by decide⟩ : B))))) (S (L (Q (⟨4, by decide⟩ : B)))) := beyondX (S (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSX_EWC

theorem fail_QLSX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (S (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (L (Q (⟨9, by decide⟩ : B))))) (S (L (Q (⟨9, by decide⟩ : B)))) := beyondX (S (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (S (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLSX_OWC

theorem fail_QLSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (L (Q t)))) := by
  intro h
  have stop : ¬ R (S (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLS_4]
    exact fun h => incompatible h ⟨71, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSR_GHMEWC

theorem fail_QLSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L (Q t)))) := by
  intro h
  have stop : ¬ R (S (L (Q (⟨7, by decide⟩ : B)))) := by
    rw [value_QLS_7]
    exact fun h => incompatible h ⟨593, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨7, by decide⟩ : B) srcQ_G_2_7 srcQ_H_2_7 srcQ_X_2_7 srcQ_R_0_7 srcQ_O_0_7)
#print axioms fail_QLSR_GHXRO

theorem fail_QLSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (L (Q t)))) := by
  intro h
  have stop : ¬ E (S (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSE_GMRE

theorem fail_QLSE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (S (L (Q t)))) := by
  intro h
  have stop : ¬ E (S (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLS_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSE_GHXRO

theorem fail_QLSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (L (Q t)))) := by
  intro h
  have stop : ¬ E (S (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSE_GHMEWC

theorem fail_QLSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L (Q t)))) := by
  intro h
  have stop : ¬ E (S (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLS_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLSE_GHXOWC

theorem fail_QLSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (L (Q t)))) := by
  intro h
  have stop : ¬ W (S (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLS_2]
    exact nonsquare (⟨13, by decide⟩ : B) 3 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSW_GMRE

theorem fail_QLSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (L (Q t)))) := by
  intro h
  have stop : ¬ W (S (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLS_3]
    exact nonsquare (⟨2521, by decide⟩ : B) 50 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSW_GHXRO

theorem fail_QLSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (L (Q t)))) := by
  intro h
  have stop : ¬ W (S (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLS_4]
    exact nonsquare (⟨720721, by decide⟩ : B) 848 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLSW_GHMEWC

theorem fail_QLSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (L (Q t)))) := by
  intro h
  have stop : ¬ W (S (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLS_9]
    exact nonsquare (⟨97301577764381948734868316916891201, by decide⟩ : B) 311932008239587283 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLSW_GHXOWC

theorem fail_QLSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (L (Q t)))) := by
  intro h
  have stop : ¬ C (S (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLS_2]
    exact fun h => incompatible (show R (⟨13, by decide⟩ : B) from primeCert 13 2 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLSC_GMRE

theorem fail_QLSC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (S (L (Q t)))) := by
  intro h
  have stop : ¬ C (S (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLS_3]
    exact fun h => incompatible (show R (⟨2521, by decide⟩ : B) from primeCert 2521 49 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLSC_GHXRO

theorem fail_QLDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (L (Q (⟨2, by decide⟩ : B))))) (D (L (Q (⟨2, by decide⟩ : B)))) := beyondG (D (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDG_RE

theorem fail_QLDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (L (Q (⟨3, by decide⟩ : B))))) (D (L (Q (⟨3, by decide⟩ : B)))) := beyondG (D (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDG_RO

theorem fail_QLDG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (D (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (L (Q (⟨4, by decide⟩ : B))))) (D (L (Q (⟨4, by decide⟩ : B)))) := beyondG (D (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDG_EWC

theorem fail_QLDG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (D (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (L (Q (⟨9, by decide⟩ : B))))) (D (L (Q (⟨9, by decide⟩ : B)))) := beyondG (D (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDG_OWC

theorem fail_QLDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (L (Q (⟨2, by decide⟩ : B))))) (D (L (Q (⟨2, by decide⟩ : B)))) := beyondH (D (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDH_RE

theorem fail_QLDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (L (Q (⟨3, by decide⟩ : B))))) (D (L (Q (⟨3, by decide⟩ : B)))) := beyondH (D (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDH_RO

theorem fail_QLDH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (D (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (L (Q (⟨4, by decide⟩ : B))))) (D (L (Q (⟨4, by decide⟩ : B)))) := beyondH (D (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDH_EWC

theorem fail_QLDH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (D (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (L (Q (⟨9, by decide⟩ : B))))) (D (L (Q (⟨9, by decide⟩ : B)))) := beyondH (D (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDH_OWC

theorem fail_QLDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (L (Q (⟨2, by decide⟩ : B))))) (D (L (Q (⟨2, by decide⟩ : B)))) := beyondM (D (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDM_RE

theorem fail_QLDM_RO : ¬ (∀ n t : B, R t → O t → M n (D (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (L (Q (⟨3, by decide⟩ : B))))) (D (L (Q (⟨3, by decide⟩ : B)))) := beyondM (D (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDM_RO

theorem fail_QLDM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (D (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (L (Q (⟨4, by decide⟩ : B))))) (D (L (Q (⟨4, by decide⟩ : B)))) := beyondM (D (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDM_EWC

theorem fail_QLDM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (D (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (L (Q (⟨9, by decide⟩ : B))))) (D (L (Q (⟨9, by decide⟩ : B)))) := beyondM (D (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (D (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDM_OWC

theorem fail_QLDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDX_GMRE

theorem fail_QLDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDX_GHXRO

theorem fail_QLDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDX_GHMEWC

theorem fail_QLDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDX_GHXOWC

theorem fail_QLDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (L (Q t)))) := by
  intro h
  have stop : ¬ R (D (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDR_GMRE

theorem fail_QLDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (L (Q t)))) := by
  intro h
  have stop : ¬ R (D (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDR_GHXRO

theorem fail_QLDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (L (Q t)))) := by
  intro h
  have stop : ¬ R (D (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDR_GHMEWC

theorem fail_QLDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L (Q t)))) := by
  intro h
  have stop : ¬ R (D (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDR_GHXOWC

theorem fail_QLDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (L (Q t)))) := by
  intro h
  have stop : ¬ O (D (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDO_GMRE

theorem fail_QLDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (L (Q t)))) := by
  intro h
  have stop : ¬ O (D (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDO_GHXRO

theorem fail_QLDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (L (Q t)))) := by
  intro h
  have stop : ¬ O (D (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDO_GHMEWC

theorem fail_QLDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L (Q t)))) := by
  intro h
  have stop : ¬ O (D (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDO_GHXOWC

theorem fail_QLDW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (D (L (Q t)))) := by
  intro h
  have stop : ¬ W (D (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLD_2]
    exact nonsquare (⟨24, by decide⟩ : B) 4 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLDW_GMRE

theorem fail_QLDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (L (Q t)))) := by
  intro h
  have stop : ¬ W (D (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLD_3]
    exact nonsquare (⟨5040, by decide⟩ : B) 70 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLDW_GHXRO

theorem fail_QLDW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (D (L (Q t)))) := by
  intro h
  have stop : ¬ W (D (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLD_4]
    exact nonsquare (⟨1441440, by decide⟩ : B) 1200 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLDW_GHMEWC

theorem fail_QLDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (L (Q t)))) := by
  intro h
  have stop : ¬ W (D (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLD_9]
    exact nonsquare (⟨194603155528763897469736633833782400, by decide⟩ : B) 441138476590700369 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLDW_GHXOWC

theorem fail_QLQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (Q (⟨2, by decide⟩ : B))))) (Q (L (Q (⟨2, by decide⟩ : B)))) := beyondG (Q (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLQG_RE

theorem fail_QLQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (Q (⟨3, by decide⟩ : B))))) (Q (L (Q (⟨3, by decide⟩ : B)))) := beyondG (Q (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLQG_RO

theorem fail_QLQG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (Q (⟨4, by decide⟩ : B))))) (Q (L (Q (⟨4, by decide⟩ : B)))) := beyondG (Q (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLQG_EWC

theorem fail_QLQG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (L (Q (⟨9, by decide⟩ : B))))) (Q (L (Q (⟨9, by decide⟩ : B)))) := beyondG (Q (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLQG_OWC

theorem fail_QLQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (Q (⟨2, by decide⟩ : B))))) (Q (L (Q (⟨2, by decide⟩ : B)))) := beyondH (Q (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLQH_RE

theorem fail_QLQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (Q (⟨3, by decide⟩ : B))))) (Q (L (Q (⟨3, by decide⟩ : B)))) := beyondH (Q (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLQH_RO

theorem fail_QLQH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (Q (⟨4, by decide⟩ : B))))) (Q (L (Q (⟨4, by decide⟩ : B)))) := beyondH (Q (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLQH_EWC

theorem fail_QLQH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (L (Q (⟨9, by decide⟩ : B))))) (Q (L (Q (⟨9, by decide⟩ : B)))) := beyondH (Q (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLQH_OWC

theorem fail_QLQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (Q (⟨2, by decide⟩ : B))))) (Q (L (Q (⟨2, by decide⟩ : B)))) := beyondM (Q (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLQM_RE

theorem fail_QLQM_RO : ¬ (∀ n t : B, R t → O t → M n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (Q (⟨3, by decide⟩ : B))))) (Q (L (Q (⟨3, by decide⟩ : B)))) := beyondM (Q (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLQM_RO

theorem fail_QLQM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (Q (⟨4, by decide⟩ : B))))) (Q (L (Q (⟨4, by decide⟩ : B)))) := beyondM (Q (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLQM_EWC

theorem fail_QLQM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (L (Q (⟨9, by decide⟩ : B))))) (Q (L (Q (⟨9, by decide⟩ : B)))) := beyondM (Q (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (Q (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLQM_OWC

theorem fail_QLQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLQX_GMRE

theorem fail_QLQX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLQ_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLQX_GHXRO

theorem fail_QLQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLQX_GHMEWC

theorem fail_QLQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLQ_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLQX_GHXOWC

theorem fail_QLQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (L (Q t)))) := by
  intro h
  have stop : ¬ R (Q (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLQR_GMRE

theorem fail_QLQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (L (Q t)))) := by
  intro h
  have stop : ¬ R (Q (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLQ_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLQR_GHXRO

theorem fail_QLQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (L (Q t)))) := by
  intro h
  have stop : ¬ R (Q (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLQR_GHMEWC

theorem fail_QLQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L (Q t)))) := by
  intro h
  have stop : ¬ R (Q (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLQ_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLQR_GHXOWC

theorem fail_QLQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (L (Q t)))) := by
  intro h
  have stop : ¬ O (Q (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLQO_GMRE

theorem fail_QLQO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (Q (L (Q t)))) := by
  intro h
  have stop : ¬ O (Q (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLQ_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLQO_GHXRO

theorem fail_QLQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (L (Q t)))) := by
  intro h
  have stop : ¬ O (Q (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLQO_GHMEWC

theorem fail_QLQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L (Q t)))) := by
  intro h
  have stop : ¬ O (Q (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLQ_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLQO_GHXOWC

theorem fail_QLFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (L (Q (⟨2, by decide⟩ : B))))) (F (L (Q (⟨2, by decide⟩ : B)))) := beyondG (F (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFG_RE

theorem fail_QLFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (L (Q (⟨3, by decide⟩ : B))))) (F (L (Q (⟨3, by decide⟩ : B)))) := beyondG (F (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLFG_RO

theorem fail_QLFG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (F (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (L (Q (⟨4, by decide⟩ : B))))) (F (L (Q (⟨4, by decide⟩ : B)))) := beyondG (F (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLFG_EWC

theorem fail_QLFG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (F (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (L (Q (⟨9, by decide⟩ : B))))) (F (L (Q (⟨9, by decide⟩ : B)))) := beyondG (F (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLFG_OWC

theorem fail_QLFH_RE : ¬ (∀ n t : B, R t → E t → H n (F (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (L (Q (⟨2, by decide⟩ : B))))) (F (L (Q (⟨2, by decide⟩ : B)))) := beyondH (F (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFH_RE

theorem fail_QLFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (L (Q (⟨3, by decide⟩ : B))))) (F (L (Q (⟨3, by decide⟩ : B)))) := beyondH (F (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLFH_RO

theorem fail_QLFH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (F (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (L (Q (⟨4, by decide⟩ : B))))) (F (L (Q (⟨4, by decide⟩ : B)))) := beyondH (F (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLFH_EWC

theorem fail_QLFH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (F (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (L (Q (⟨9, by decide⟩ : B))))) (F (L (Q (⟨9, by decide⟩ : B)))) := beyondH (F (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLFH_OWC

theorem fail_QLFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (L (Q (⟨2, by decide⟩ : B))))) (F (L (Q (⟨2, by decide⟩ : B)))) := beyondM (F (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFM_RE

theorem fail_QLFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (L (Q (⟨3, by decide⟩ : B))))) (F (L (Q (⟨3, by decide⟩ : B)))) := beyondM (F (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLFM_RO

theorem fail_QLFM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (F (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (L (Q (⟨4, by decide⟩ : B))))) (F (L (Q (⟨4, by decide⟩ : B)))) := beyondM (F (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLFM_EWC

theorem fail_QLFM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (F (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (L (Q (⟨9, by decide⟩ : B))))) (F (L (Q (⟨9, by decide⟩ : B)))) := beyondM (F (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLFM_OWC

theorem fail_QLFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFX_GMRE

theorem fail_QLFX_RO : ¬ (∀ n t : B, R t → O t → X n (F (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (L (Q (⟨3, by decide⟩ : B))))) (F (L (Q (⟨3, by decide⟩ : B)))) := beyondX (F (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLFX_RO

theorem fail_QLFX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (F (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (L (Q (⟨4, by decide⟩ : B))))) (F (L (Q (⟨4, by decide⟩ : B)))) := beyondX (F (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLFX_EWC

theorem fail_QLFX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (F (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (F (L (Q (⟨9, by decide⟩ : B))))) (F (L (Q (⟨9, by decide⟩ : B)))) := beyondX (F (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (F (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLFX_OWC

theorem fail_QLFR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (F (L (Q t)))) := by
  intro h
  have stop : ¬ R (F (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLF_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFR_GMRE

theorem fail_QLFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (L (Q t)))) := by
  intro h
  have stop : ¬ O (F (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFO_GMRE

theorem fail_QLFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (L (Q t)))) := by
  intro h
  have stop : ¬ W (F (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLF_2]
    exact nonsquare (⟨479001600, by decide⟩ : B) 21886 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLFW_GMRE

theorem fail_QLLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (L (Q (⟨2, by decide⟩ : B))))) (L (L (Q (⟨2, by decide⟩ : B)))) := beyondG (L (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLG_RE

theorem fail_QLLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (L (Q (⟨3, by decide⟩ : B))))) (L (L (Q (⟨3, by decide⟩ : B)))) := beyondG (L (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLLG_RO

theorem fail_QLLG_EWC : ¬ (∀ n t : B, E t → W t → C t → G n (L (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (L (Q (⟨4, by decide⟩ : B))))) (L (L (Q (⟨4, by decide⟩ : B)))) := beyondG (L (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLLG_EWC

theorem fail_QLLG_OWC : ¬ (∀ n t : B, O t → W t → C t → G n (L (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (L (Q (⟨9, by decide⟩ : B))))) (L (L (Q (⟨9, by decide⟩ : B)))) := beyondG (L (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLLG_OWC

theorem fail_QLLH_RE : ¬ (∀ n t : B, R t → E t → H n (L (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (L (Q (⟨2, by decide⟩ : B))))) (L (L (Q (⟨2, by decide⟩ : B)))) := beyondH (L (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLH_RE

theorem fail_QLLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (L (Q (⟨3, by decide⟩ : B))))) (L (L (Q (⟨3, by decide⟩ : B)))) := beyondH (L (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLLH_RO

theorem fail_QLLH_EWC : ¬ (∀ n t : B, E t → W t → C t → H n (L (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (L (Q (⟨4, by decide⟩ : B))))) (L (L (Q (⟨4, by decide⟩ : B)))) := beyondH (L (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLLH_EWC

theorem fail_QLLH_OWC : ¬ (∀ n t : B, O t → W t → C t → H n (L (L (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (L (Q (⟨9, by decide⟩ : B))))) (L (L (Q (⟨9, by decide⟩ : B)))) := beyondH (L (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLLH_OWC

theorem fail_QLLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (L (Q (⟨2, by decide⟩ : B))))) (L (L (Q (⟨2, by decide⟩ : B)))) := beyondM (L (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLM_RE

theorem fail_QLLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (L (Q (⟨3, by decide⟩ : B))))) (L (L (Q (⟨3, by decide⟩ : B)))) := beyondM (L (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLLM_RO

theorem fail_QLLM_EWC : ¬ (∀ n t : B, E t → W t → C t → M n (L (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (L (Q (⟨4, by decide⟩ : B))))) (L (L (Q (⟨4, by decide⟩ : B)))) := beyondM (L (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLLM_EWC

theorem fail_QLLM_OWC : ¬ (∀ n t : B, O t → W t → C t → M n (L (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (L (Q (⟨9, by decide⟩ : B))))) (L (L (Q (⟨9, by decide⟩ : B)))) := beyondM (L (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLLM_OWC

theorem fail_QLLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLX_GMRE

theorem fail_QLLX_RO : ¬ (∀ n t : B, R t → O t → X n (L (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (L (Q (⟨3, by decide⟩ : B))))) (L (L (Q (⟨3, by decide⟩ : B)))) := beyondX (L (L (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLLX_RO

theorem fail_QLLX_EWC : ¬ (∀ n t : B, E t → W t → C t → X n (L (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (L (Q (⟨4, by decide⟩ : B))))) (L (L (Q (⟨4, by decide⟩ : B)))) := beyondX (L (L (Q (⟨4, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨4, by decide⟩ : B))))) (⟨4, by decide⟩ : B) srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLLX_EWC

theorem fail_QLLX_OWC : ¬ (∀ n t : B, O t → W t → C t → X n (L (L (Q t)))) := by
  intro h
  have stop : ¬ X (S (L (L (Q (⟨9, by decide⟩ : B))))) (L (L (Q (⟨9, by decide⟩ : B)))) := beyondX (L (L (Q (⟨9, by decide⟩ : B))))
  exact stop (h (S (L (L (Q (⟨9, by decide⟩ : B))))) (⟨9, by decide⟩ : B) srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLLX_OWC

theorem fail_QLLR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (L (L (Q t)))) := by
  intro h
  have stop : ¬ R (L (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLL_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLR_GMRE

theorem fail_QLLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (L (Q t)))) := by
  intro h
  have stop : ¬ O (L (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLO_GMRE

theorem fail_QLLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (L (Q t)))) := by
  intro h
  have stop : ¬ W (L (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLL_2]
    exact nonsquare (⟨27720, by decide⟩ : B) 166 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLLW_GMRE

theorem fail_QLPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (L (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (L (Q (⟨2, by decide⟩ : B))))) (P (L (Q (⟨2, by decide⟩ : B)))) := beyondG (P (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPG_RE

theorem fail_QLPG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (P (L (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPG_GHEWC

theorem fail_QLPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QLP_5]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QLPG_GHXRO

theorem fail_QLPG_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → G n (P (L (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (Q (⟨6, by decide⟩ : B)))) := by
    rw [value_QLP_6]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcQ_G_3_6 srcQ_H_3_6 srcQ_M_3_6 srcQ_E_0_6 srcQ_C_0_6)
#print axioms fail_QLPG_GHMEC

theorem fail_QLPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (L (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPG_GHOWC

theorem fail_QLPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (L (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPH_GMRE

theorem fail_QLPH_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → H n (P (L (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLP_3]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLPH_GHXRO

theorem fail_QLPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (L (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPH_GHMEWC

theorem fail_QLPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPH_GHXOWC

theorem fail_QLPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (L (Q t)))) := by
  intro h
  have stop : ¬ M (S (P (L (Q (⟨2, by decide⟩ : B))))) (P (L (Q (⟨2, by decide⟩ : B)))) := beyondM (P (L (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (L (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPM_RE

theorem fail_QLPM_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → M n (P (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_3_4 srcQ_H_3_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPM_GHEWC

theorem fail_QLPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QLP_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QLPM_GHXRO

theorem fail_QLPM_GHMEC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → C t → M n (P (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (Q (⟨6, by decide⟩ : B)))) := by
    rw [value_QLP_6]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨6, by decide⟩ : B) srcQ_G_3_6 srcQ_H_3_6 srcQ_M_3_6 srcQ_E_0_6 srcQ_C_0_6)
#print axioms fail_QLPM_GHMEC

theorem fail_QLPM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (P (L (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPM_GHOWC

theorem fail_QLPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPX_GMRE

theorem fail_QLPX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (P (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLP_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLPX_GHXRO

theorem fail_QLPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPX_GHMEWC

theorem fail_QLPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPX_GHXOWC

theorem fail_QLPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (L (Q t)))) := by
  intro h
  have stop : ¬ O (P (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPO_GMRE

theorem fail_QLPO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (P (L (Q t)))) := by
  intro h
  have stop : ¬ O (P (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLP_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLPO_GHXRO

theorem fail_QLPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (L (Q t)))) := by
  intro h
  have stop : ¬ O (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPO_GHMEWC

theorem fail_QLPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L (Q t)))) := by
  intro h
  have stop : ¬ O (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPO_GHXOWC

theorem fail_QLPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (L (Q t)))) := by
  intro h
  have stop : ¬ W (P (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPW_GMRE

theorem fail_QLPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (L (Q t)))) := by
  intro h
  have stop : ¬ W (P (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLP_3]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLPW_GHXRO

theorem fail_QLPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (L (Q t)))) := by
  intro h
  have stop : ¬ W (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPW_GHMEWC

theorem fail_QLPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L (Q t)))) := by
  intro h
  have stop : ¬ W (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPW_GHXOWC

theorem fail_QLPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (L (Q t)))) := by
  intro h
  have stop : ¬ C (P (L (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QLP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QLPC_GMRE

theorem fail_QLPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (L (Q t)))) := by
  intro h
  have stop : ¬ C (P (L (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QLP_3]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QLPC_GHXRO

theorem fail_QLPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (L (Q t)))) := by
  intro h
  have stop : ¬ C (P (L (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QLP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QLPC_GHMEWC

theorem fail_QLPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L (Q t)))) := by
  intro h
  have stop : ¬ C (P (L (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QLP_9]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QLPC_GHXOWC

theorem fail_QPSG_RE : ¬ (∀ n t : B, R t → E t → G n (S (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (P (Q (⟨2, by decide⟩ : B))))) (S (P (Q (⟨2, by decide⟩ : B)))) := beyondG (S (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSG_RE

theorem fail_QPSG_RO : ¬ (∀ n t : B, R t → O t → G n (S (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (S (P (Q (⟨3, by decide⟩ : B))))) (S (P (Q (⟨3, by decide⟩ : B)))) := beyondG (S (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPSG_RO

theorem fail_QPSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (S (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPS_9]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_5_9 srcQ_H_5_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPSG_GHOWC

theorem fail_QPSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (S (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPS_36]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_4_36 srcQ_H_4_36 srcQ_M_4_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPSG_GHMEWC

theorem fail_QPSH_RE : ¬ (∀ n t : B, R t → E t → H n (S (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (P (Q (⟨2, by decide⟩ : B))))) (S (P (Q (⟨2, by decide⟩ : B)))) := beyondH (S (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSH_RE

theorem fail_QPSH_RO : ¬ (∀ n t : B, R t → O t → H n (S (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (S (P (Q (⟨3, by decide⟩ : B))))) (S (P (Q (⟨3, by decide⟩ : B)))) := beyondH (S (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (S (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPSH_RO

theorem fail_QPSH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (S (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (S (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPS_9]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_4_9 srcQ_H_4_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPSH_GHOWC

theorem fail_QPSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (S (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPS_36]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPSH_GHMEWC

theorem fail_QPSM_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → M n (S (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPS_2]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSM_GMRE

theorem fail_QPSM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (S (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (S (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPS_4]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPSM_GHMEWC

theorem fail_QPSM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (S (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (S (P (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QPS_5]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_4_5 srcQ_H_4_5 srcQ_X_4_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QPSM_GHXRO

theorem fail_QPSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (S (P (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QPS_25]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_4_25 srcQ_H_4_25 srcQ_X_4_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QPSM_GHXOWC

theorem fail_QPSX_RE : ¬ (∀ n t : B, R t → E t → X n (S (P (Q t)))) := by
  intro h
  have stop : ¬ X (S (S (P (Q (⟨2, by decide⟩ : B))))) (S (P (Q (⟨2, by decide⟩ : B)))) := beyondX (S (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (S (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSX_RE

theorem fail_QPSX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (S (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPS_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPSX_GHXRO

theorem fail_QPSX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (S (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (S (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPS_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPSX_GHXOWC

theorem fail_QPSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (S (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPS_36]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPSX_GHMEWC

theorem fail_QPSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (P (Q t)))) := by
  intro h
  have stop : ¬ R (S (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPS_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPSR_GHXRO

theorem fail_QPSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (P (Q t)))) := by
  intro h
  have stop : ¬ R (S (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPS_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPSR_GHXOWC

theorem fail_QPSE_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → E (S (P (Q t)))) := by
  intro h
  have stop : ¬ E (S (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPS_2]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSE_GMRE

theorem fail_QPSE_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → E (S (P (Q t)))) := by
  intro h
  have stop : ¬ E (S (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPS_4]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPSE_GHMEWC

theorem fail_QPSO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (S (P (Q t)))) := by
  intro h
  have stop : ¬ O (S (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPS_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPSO_GHXRO

theorem fail_QPSO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (S (P (Q t)))) := by
  intro h
  have stop : ¬ O (S (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPS_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPSO_GHXOWC

theorem fail_QPSW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (S (P (Q t)))) := by
  intro h
  have stop : ¬ W (S (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPS_2]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSW_GMRE

theorem fail_QPSW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (S (P (Q t)))) := by
  intro h
  have stop : ¬ W (S (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPS_4]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPSW_GHMEWC

theorem fail_QPSW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (S (P (Q t)))) := by
  intro h
  have stop : ¬ W (S (P (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QPS_5]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_2_5 srcQ_H_2_5 srcQ_X_2_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QPSW_GHXRO

theorem fail_QPSW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (S (P (Q t)))) := by
  intro h
  have stop : ¬ W (S (P (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QPS_25]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_2_25 srcQ_H_2_25 srcQ_X_2_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QPSW_GHXOWC

theorem fail_QPSC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (S (P (Q t)))) := by
  intro h
  have stop : ¬ C (S (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPS_2]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPSC_GMRE

theorem fail_QPSC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (S (P (Q t)))) := by
  intro h
  have stop : ¬ C (S (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPS_4]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPSC_GHMEWC

theorem fail_QPDG_RE : ¬ (∀ n t : B, R t → E t → G n (D (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (P (Q (⟨2, by decide⟩ : B))))) (D (P (Q (⟨2, by decide⟩ : B)))) := beyondG (D (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPDG_RE

theorem fail_QPDG_RO : ¬ (∀ n t : B, R t → O t → G n (D (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (D (P (Q (⟨3, by decide⟩ : B))))) (D (P (Q (⟨3, by decide⟩ : B)))) := beyondG (D (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPDG_RO

theorem fail_QPDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (D (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPD_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_7_9 srcQ_H_7_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPDG_GHOWC

theorem fail_QPDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (D (P (Q (⟨16, by decide⟩ : B)))) := by
    rw [value_QPD_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcQ_G_5_16 srcQ_H_5_16 srcQ_E_0_16 srcQ_W_0_16 srcQ_C_0_16)
#print axioms fail_QPDG_GHEWC

theorem fail_QPDH_RE : ¬ (∀ n t : B, R t → E t → H n (D (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (P (Q (⟨2, by decide⟩ : B))))) (D (P (Q (⟨2, by decide⟩ : B)))) := beyondH (D (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPDH_RE

theorem fail_QPDH_RO : ¬ (∀ n t : B, R t → O t → H n (D (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (D (P (Q (⟨3, by decide⟩ : B))))) (D (P (Q (⟨3, by decide⟩ : B)))) := beyondH (D (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (D (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPDH_RO

theorem fail_QPDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (D (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPD_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_6_9 srcQ_H_6_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPDH_GHOWC

theorem fail_QPDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (D (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPD_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_4_36 srcQ_H_4_36 srcQ_M_4_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPDH_GHMEWC

theorem fail_QPDM_RE : ¬ (∀ n t : B, R t → E t → M n (D (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (D (P (Q (⟨2, by decide⟩ : B))))) (D (P (Q (⟨2, by decide⟩ : B)))) := beyondM (D (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (D (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPDM_RE

theorem fail_QPDM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (D (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (Q (⟨5, by decide⟩ : B)))) := by
    rw [value_QPD_5]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) srcQ_G_3_5 srcQ_H_3_5 srcQ_X_3_5 srcQ_R_0_5 srcQ_O_0_5)
#print axioms fail_QPDM_GHXRO

theorem fail_QPDM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (D (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (Q (⟨25, by decide⟩ : B)))) := by
    rw [value_QPD_25]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 10) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) srcQ_G_3_25 srcQ_H_3_25 srcQ_X_3_25 srcQ_O_0_25 srcQ_W_0_25 srcQ_C_0_25)
#print axioms fail_QPDM_GHXOWC

theorem fail_QPDM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (D (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (D (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPD_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPDM_GHMEWC

theorem fail_QPDX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (D (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPD_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPDX_GMRE

theorem fail_QPDX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (D (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPD_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPDX_GHXRO

theorem fail_QPDX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (D (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPD_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPDX_GHMEWC

theorem fail_QPDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (D (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPD_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPDX_GHXOWC

theorem fail_QPDR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (D (P (Q t)))) := by
  intro h
  have stop : ¬ R (D (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPD_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPDR_GMRE

theorem fail_QPDR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (D (P (Q t)))) := by
  intro h
  have stop : ¬ R (D (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPD_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPDR_GHXRO

theorem fail_QPDR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (D (P (Q t)))) := by
  intro h
  have stop : ¬ R (D (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPD_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPDR_GHMEWC

theorem fail_QPDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (P (Q t)))) := by
  intro h
  have stop : ¬ R (D (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPD_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPDR_GHXOWC

theorem fail_QPDO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (D (P (Q t)))) := by
  intro h
  have stop : ¬ O (D (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPD_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPDO_GMRE

theorem fail_QPDO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (D (P (Q t)))) := by
  intro h
  have stop : ¬ O (D (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPD_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPDO_GHXRO

theorem fail_QPDO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (D (P (Q t)))) := by
  intro h
  have stop : ¬ O (D (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPD_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPDO_GHMEWC

theorem fail_QPDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (P (Q t)))) := by
  intro h
  have stop : ¬ O (D (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPD_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPDO_GHXOWC

theorem fail_QPDW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (D (P (Q t)))) := by
  intro h
  have stop : ¬ W (D (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPD_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPDW_GHXRO

theorem fail_QPDW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (D (P (Q t)))) := by
  intro h
  have stop : ¬ W (D (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPD_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPDW_GHXOWC

theorem fail_QPQG_RE : ¬ (∀ n t : B, R t → E t → G n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (Q (⟨2, by decide⟩ : B))))) (Q (P (Q (⟨2, by decide⟩ : B)))) := beyondG (Q (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPQG_RE

theorem fail_QPQG_RO : ¬ (∀ n t : B, R t → O t → G n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (Q (P (Q (⟨3, by decide⟩ : B))))) (Q (P (Q (⟨3, by decide⟩ : B)))) := beyondG (Q (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPQG_RO

theorem fail_QPQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨5, by decide⟩ : B) (Q (P (Q (⟨16, by decide⟩ : B)))) := by
    rw [value_QPQ_16]
    exact by unfold G; decide
  exact stop (h (⟨5, by decide⟩ : B) (⟨16, by decide⟩ : B) srcQ_G_5_16 srcQ_H_5_16 srcQ_E_0_16 srcQ_W_0_16 srcQ_C_0_16)
#print axioms fail_QPQG_GHEWC

theorem fail_QPQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨10, by decide⟩ : B) (Q (P (Q (⟨81, by decide⟩ : B)))) := by
    rw [value_QPQ_81]
    exact by unfold G; decide
  exact stop (h (⟨10, by decide⟩ : B) (⟨81, by decide⟩ : B) srcQ_G_10_81 srcQ_H_10_81 srcQ_O_0_81 srcQ_W_0_81 srcQ_C_0_81)
#print axioms fail_QPQG_GHOWC

theorem fail_QPQH_RE : ¬ (∀ n t : B, R t → E t → H n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (Q (⟨2, by decide⟩ : B))))) (Q (P (Q (⟨2, by decide⟩ : B)))) := beyondH (Q (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPQH_RE

theorem fail_QPQH_RO : ¬ (∀ n t : B, R t → O t → H n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (Q (P (Q (⟨3, by decide⟩ : B))))) (Q (P (Q (⟨3, by decide⟩ : B)))) := beyondH (Q (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (Q (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPQH_RO

theorem fail_QPQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨4, by decide⟩ : B) (Q (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPQ_36]
    exact by unfold H; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_4_36 srcQ_H_4_36 srcQ_M_4_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPQH_GHMEWC

theorem fail_QPQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨9, by decide⟩ : B) (Q (P (Q (⟨81, by decide⟩ : B)))) := by
    rw [value_QPQ_81]
    exact by unfold H; decide
  exact stop (h (⟨9, by decide⟩ : B) (⟨81, by decide⟩ : B) srcQ_G_9_81 srcQ_H_9_81 srcQ_O_0_81 srcQ_W_0_81 srcQ_C_0_81)
#print axioms fail_QPQH_GHOWC

theorem fail_QPQM_RE : ¬ (∀ n t : B, R t → E t → M n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (Q (P (Q (⟨2, by decide⟩ : B))))) (Q (P (Q (⟨2, by decide⟩ : B)))) := beyondM (Q (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (Q (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPQM_RE

theorem fail_QPQM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPQ_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPQM_GHXRO

theorem fail_QPQM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (Q (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPQ_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 9) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPQM_GHXOWC

theorem fail_QPQM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (Q (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPQ_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 4) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPQM_GHMEWC

theorem fail_QPQX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPQ_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPQX_GMRE

theorem fail_QPQX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPQ_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_3_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPQX_GRO

theorem fail_QPQX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (Q (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPQ_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPQX_GHMEWC

theorem fail_QPQX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (Q (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (Q (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPQ_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPQX_GHOWC

theorem fail_QPQR_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → R (Q (P (Q t)))) := by
  intro h
  have stop : ¬ R (Q (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPQ_2]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPQR_GMRE

theorem fail_QPQR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (Q (P (Q t)))) := by
  intro h
  have stop : ¬ R (Q (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPQ_3]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPQR_GHXRO

theorem fail_QPQR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (Q (P (Q t)))) := by
  intro h
  have stop : ¬ R (Q (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPQ_4]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPQR_GHMEWC

theorem fail_QPQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (P (Q t)))) := by
  intro h
  have stop : ¬ R (Q (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPQ_9]
    exact fun h => incompatible h ⟨3, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPQR_GHXOWC

theorem fail_QPQE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (Q (P (Q t)))) := by
  intro h
  have stop : ¬ E (Q (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPQ_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPQE_GHXRO

theorem fail_QPQE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (Q (P (Q t)))) := by
  intro h
  have stop : ¬ E (Q (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPQ_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPQE_GHXOWC

theorem fail_QPQO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (Q (P (Q t)))) := by
  intro h
  have stop : ¬ O (Q (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPQ_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPQO_GMRE

theorem fail_QPQO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (Q (P (Q t)))) := by
  intro h
  have stop : ¬ O (Q (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPQ_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPQO_GHMEWC

theorem fail_QPFG_RE : ¬ (∀ n t : B, R t → E t → G n (F (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (P (Q (⟨2, by decide⟩ : B))))) (F (P (Q (⟨2, by decide⟩ : B)))) := beyondG (F (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFG_RE

theorem fail_QPFG_RO : ¬ (∀ n t : B, R t → O t → G n (F (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (F (P (Q (⟨3, by decide⟩ : B))))) (F (P (Q (⟨3, by decide⟩ : B)))) := beyondG (F (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFG_RO

theorem fail_QPFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_7_9 srcQ_H_7_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFG_GHOWC

theorem fail_QPFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (F (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPF_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPFG_GHMEWC

theorem fail_QPFH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (F (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPF_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFH_GMRE

theorem fail_QPFH_RO : ¬ (∀ n t : B, R t → O t → H n (F (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (F (P (Q (⟨3, by decide⟩ : B))))) (F (P (Q (⟨3, by decide⟩ : B)))) := beyondH (F (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFH_RO

theorem fail_QPFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (F (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPF_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPFH_GHMEWC

theorem fail_QPFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_6_9 srcQ_H_6_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFH_GHOWC

theorem fail_QPFM_RE : ¬ (∀ n t : B, R t → E t → M n (F (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (P (Q (⟨2, by decide⟩ : B))))) (F (P (Q (⟨2, by decide⟩ : B)))) := beyondM (F (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (F (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFM_RE

theorem fail_QPFM_RO : ¬ (∀ n t : B, R t → O t → M n (F (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (F (P (Q (⟨3, by decide⟩ : B))))) (F (P (Q (⟨3, by decide⟩ : B)))) := beyondM (F (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (F (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFM_RO

theorem fail_QPFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_4_9 srcQ_H_4_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFM_GHOWC

theorem fail_QPFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (F (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPF_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPFM_GHMEWC

theorem fail_QPFX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (F (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPF_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFX_GMRE

theorem fail_QPFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPF_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFX_GHXRO

theorem fail_QPFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPF_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPFX_GHMEWC

theorem fail_QPFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFX_GHXOWC

theorem fail_QPFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (P (Q t)))) := by
  intro h
  have stop : ¬ R (F (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPF_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFR_GHXRO

theorem fail_QPFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (P (Q t)))) := by
  intro h
  have stop : ¬ R (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFR_GHXOWC

theorem fail_QPFO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (F (P (Q t)))) := by
  intro h
  have stop : ¬ O (F (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPF_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFO_GMRE

theorem fail_QPFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (P (Q t)))) := by
  intro h
  have stop : ¬ O (F (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPF_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFO_GHXRO

theorem fail_QPFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (P (Q t)))) := by
  intro h
  have stop : ¬ O (F (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPF_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPFO_GHMEWC

theorem fail_QPFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (P (Q t)))) := by
  intro h
  have stop : ¬ O (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFO_GHXOWC

theorem fail_QPFW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (F (P (Q t)))) := by
  intro h
  have stop : ¬ W (F (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPF_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFW_GMRE

theorem fail_QPFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (P (Q t)))) := by
  intro h
  have stop : ¬ W (F (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPF_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPFW_GHXRO

theorem fail_QPFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (P (Q t)))) := by
  intro h
  have stop : ¬ W (F (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPF_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPFW_GHMEWC

theorem fail_QPFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (P (Q t)))) := by
  intro h
  have stop : ¬ W (F (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPF_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPFW_GHXOWC

theorem fail_QPFC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (F (P (Q t)))) := by
  intro h
  have stop : ¬ C (F (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPF_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPFC_GMRE

theorem fail_QPFC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (F (P (Q t)))) := by
  intro h
  have stop : ¬ C (F (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPF_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPFC_GHMEWC

theorem fail_QPLG_RE : ¬ (∀ n t : B, R t → E t → G n (L (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (P (Q (⟨2, by decide⟩ : B))))) (L (P (Q (⟨2, by decide⟩ : B)))) := beyondG (L (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLG_RE

theorem fail_QPLG_RO : ¬ (∀ n t : B, R t → O t → G n (L (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (L (P (Q (⟨3, by decide⟩ : B))))) (L (P (Q (⟨3, by decide⟩ : B)))) := beyondG (L (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLG_RO

theorem fail_QPLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨7, by decide⟩ : B) (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact by unfold G; decide
  exact stop (h (⟨7, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_7_9 srcQ_H_7_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLG_GHOWC

theorem fail_QPLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (L (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPL_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPLG_GHMEWC

theorem fail_QPLH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (L (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPL_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLH_GMRE

theorem fail_QPLH_RO : ¬ (∀ n t : B, R t → O t → H n (L (P (Q t)))) := by
  intro h
  have stop : ¬ H (S (L (P (Q (⟨3, by decide⟩ : B))))) (L (P (Q (⟨3, by decide⟩ : B)))) := beyondH (L (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLH_RO

theorem fail_QPLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (L (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPL_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPLH_GHMEWC

theorem fail_QPLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨6, by decide⟩ : B) (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact by unfold H; decide
  exact stop (h (⟨6, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_6_9 srcQ_H_6_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLH_GHOWC

theorem fail_QPLM_RE : ¬ (∀ n t : B, R t → E t → M n (L (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (P (Q (⟨2, by decide⟩ : B))))) (L (P (Q (⟨2, by decide⟩ : B)))) := beyondM (L (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (L (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLM_RE

theorem fail_QPLM_RO : ¬ (∀ n t : B, R t → O t → M n (L (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (L (P (Q (⟨3, by decide⟩ : B))))) (L (P (Q (⟨3, by decide⟩ : B)))) := beyondM (L (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (L (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLM_RO

theorem fail_QPLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨4, by decide⟩ : B) (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact fun h => (by decide : ¬ (4 : Nat) ∣ 6) (h 4 (by decide) (by decide))
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_4_9 srcQ_H_4_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLM_GHOWC

theorem fail_QPLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (L (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPL_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPLM_GHMEWC

theorem fail_QPLX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (L (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPL_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLX_GMRE

theorem fail_QPLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPL_3]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLX_GHXRO

theorem fail_QPLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPL_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPLX_GHMEWC

theorem fail_QPLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLX_GHXOWC

theorem fail_QPLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (P (Q t)))) := by
  intro h
  have stop : ¬ R (L (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPL_3]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLR_GHXRO

theorem fail_QPLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (P (Q t)))) := by
  intro h
  have stop : ¬ R (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact fun h => incompatible h ⟨2, by decide, by decide, by decide⟩
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLR_GHXOWC

theorem fail_QPLO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (L (P (Q t)))) := by
  intro h
  have stop : ¬ O (L (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPL_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLO_GMRE

theorem fail_QPLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (P (Q t)))) := by
  intro h
  have stop : ¬ O (L (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPL_3]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLO_GHXRO

theorem fail_QPLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (P (Q t)))) := by
  intro h
  have stop : ¬ O (L (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPL_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPLO_GHMEWC

theorem fail_QPLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (P (Q t)))) := by
  intro h
  have stop : ¬ O (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLO_GHXOWC

theorem fail_QPLW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (L (P (Q t)))) := by
  intro h
  have stop : ¬ W (L (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPL_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLW_GMRE

theorem fail_QPLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (P (Q t)))) := by
  intro h
  have stop : ¬ W (L (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPL_3]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPLW_GHXRO

theorem fail_QPLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (P (Q t)))) := by
  intro h
  have stop : ¬ W (L (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPL_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPLW_GHMEWC

theorem fail_QPLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (P (Q t)))) := by
  intro h
  have stop : ¬ W (L (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPL_9]
    exact nonsquare (⟨6, by decide⟩ : B) 2 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPLW_GHXOWC

theorem fail_QPLC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (L (P (Q t)))) := by
  intro h
  have stop : ¬ C (L (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPL_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPLC_GMRE

theorem fail_QPLC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (L (P (Q t)))) := by
  intro h
  have stop : ¬ C (L (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPL_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPLC_GHMEWC

theorem fail_QPPG_RE : ¬ (∀ n t : B, R t → E t → G n (P (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (P (Q (⟨2, by decide⟩ : B))))) (P (P (Q (⟨2, by decide⟩ : B)))) := beyondG (P (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPG_RE

theorem fail_QPPG_RO : ¬ (∀ n t : B, R t → O t → G n (P (P (Q t)))) := by
  intro h
  have stop : ¬ G (S (P (P (Q (⟨3, by decide⟩ : B))))) (P (P (Q (⟨3, by decide⟩ : B)))) := beyondG (P (P (Q (⟨3, by decide⟩ : B))))
  exact stop (h (S (P (P (Q (⟨3, by decide⟩ : B))))) (⟨3, by decide⟩ : B) srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPG_RO

theorem fail_QPPG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (P (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨4, by decide⟩ : B) (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact by unfold G; decide
  exact stop (h (⟨4, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_4_9 srcQ_H_4_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPG_GHOWC

theorem fail_QPPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (P (Q t)))) := by
  intro h
  have stop : ¬ G (⟨3, by decide⟩ : B) (P (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPP_36]
    exact by unfold G; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPPG_GHMEWC

theorem fail_QPPH_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → H n (P (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPP_2]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPH_GMRE

theorem fail_QPPH_GRO : ¬ (∀ n t : B, G n t → R t → O t → H n (P (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPP_3]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_3_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPH_GRO

theorem fail_QPPH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (P (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨2, by decide⟩ : B) (P (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPP_4]
    exact by unfold H; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPPH_GHMEWC

theorem fail_QPPH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (P (P (Q t)))) := by
  intro h
  have stop : ¬ H (⟨3, by decide⟩ : B) (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact by unfold H; decide
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPH_GHOWC

theorem fail_QPPM_RE : ¬ (∀ n t : B, R t → E t → M n (P (P (Q t)))) := by
  intro h
  have stop : ¬ M (S (P (P (Q (⟨2, by decide⟩ : B))))) (P (P (Q (⟨2, by decide⟩ : B)))) := beyondM (P (P (Q (⟨2, by decide⟩ : B))))
  exact stop (h (S (P (P (Q (⟨2, by decide⟩ : B))))) (⟨2, by decide⟩ : B) srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPM_RE

theorem fail_QPPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPP_3]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPM_GHXRO

theorem fail_QPPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨2, by decide⟩ : B) (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact fun h => (by decide : ¬ (2 : Nat) ∣ 3) (h 2 (by decide) (by decide))
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPM_GHXOWC

theorem fail_QPPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (P (Q t)))) := by
  intro h
  have stop : ¬ M (⟨3, by decide⟩ : B) (P (P (Q (⟨36, by decide⟩ : B)))) := by
    rw [value_QPP_36]
    exact fun h => (by decide : ¬ (3 : Nat) ∣ 2) (h 3 (by decide) (by decide))
  exact stop (h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) srcQ_G_3_36 srcQ_H_3_36 srcQ_M_3_36 srcQ_E_0_36 srcQ_W_0_36 srcQ_C_0_36)
#print axioms fail_QPPM_GHMEWC

theorem fail_QPPX_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → X n (P (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPP_2]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPX_GMRE

theorem fail_QPPX_GRO : ¬ (∀ n t : B, G n t → R t → O t → X n (P (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPP_3]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_3_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPX_GRO

theorem fail_QPPX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (P (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨2, by decide⟩ : B) (P (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPP_4]
    exact fun h => h 2 (by decide) (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPPX_GHMEWC

theorem fail_QPPX_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → X n (P (P (Q t)))) := by
  intro h
  have stop : ¬ X (⟨3, by decide⟩ : B) (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact fun h => h 3 (by decide) (by decide) (by decide)
  exact stop (h (⟨3, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_3_9 srcQ_H_3_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPX_GHOWC

theorem fail_QPPE_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → E (P (P (Q t)))) := by
  intro h
  have stop : ¬ E (P (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPP_3]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPE_GHXRO

theorem fail_QPPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (P (Q t)))) := by
  intro h
  have stop : ¬ E (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact by unfold E; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPE_GHXOWC

theorem fail_QPPO_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → O (P (P (Q t)))) := by
  intro h
  have stop : ¬ O (P (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPP_2]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPO_GMRE

theorem fail_QPPO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (P (P (Q t)))) := by
  intro h
  have stop : ¬ O (P (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPP_4]
    exact by unfold O; decide
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPPO_GHMEWC

theorem fail_QPPW_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → W (P (P (Q t)))) := by
  intro h
  have stop : ¬ W (P (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPP_2]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPW_GMRE

theorem fail_QPPW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (P (P (Q t)))) := by
  intro h
  have stop : ¬ W (P (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPP_3]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPW_GHXRO

theorem fail_QPPW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (P (P (Q t)))) := by
  intro h
  have stop : ¬ W (P (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPP_4]
    exact nonsquare (⟨2, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPPW_GHMEWC

theorem fail_QPPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (P (Q t)))) := by
  intro h
  have stop : ¬ W (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact nonsquare (⟨3, by decide⟩ : B) 1 (by decide) (by decide)
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPW_GHXOWC

theorem fail_QPPC_GMRE : ¬ (∀ n t : B, G n t → M n t → R t → E t → C (P (P (Q t)))) := by
  intro h
  have stop : ¬ C (P (P (Q (⟨2, by decide⟩ : B)))) := by
    rw [value_QPP_2]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨2, by decide⟩ : B) srcQ_G_2_2 srcQ_M_2_2 srcQ_R_0_2 srcQ_E_0_2)
#print axioms fail_QPPC_GMRE

theorem fail_QPPC_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → C (P (P (Q t)))) := by
  intro h
  have stop : ¬ C (P (P (Q (⟨3, by decide⟩ : B)))) := by
    rw [value_QPP_3]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) srcQ_G_2_3 srcQ_H_2_3 srcQ_X_2_3 srcQ_R_0_3 srcQ_O_0_3)
#print axioms fail_QPPC_GHXRO

theorem fail_QPPC_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → C (P (P (Q t)))) := by
  intro h
  have stop : ¬ C (P (P (Q (⟨4, by decide⟩ : B)))) := by
    rw [value_QPP_4]
    exact fun h => incompatible (show R (⟨2, by decide⟩ : B) from primeCert 2 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) srcQ_G_2_4 srcQ_H_2_4 srcQ_M_2_4 srcQ_E_0_4 srcQ_W_0_4 srcQ_C_0_4)
#print axioms fail_QPPC_GHMEWC

theorem fail_QPPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (P (Q t)))) := by
  intro h
  have stop : ¬ C (P (P (Q (⟨9, by decide⟩ : B)))) := by
    rw [value_QPP_9]
    exact fun h => incompatible (show R (⟨3, by decide⟩ : B) from primeCert 3 0 (by decide) (by decide) (by decide)) h
  exact stop (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) srcQ_G_2_9 srcQ_H_2_9 srcQ_X_2_9 srcQ_O_0_9 srcQ_W_0_9 srcQ_C_0_9)
#print axioms fail_QPPC_GHXOWC

end ProofNodes
