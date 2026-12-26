import Aux
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem sup_SQFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (S t))) := by
  have hE3 : E (F (Q (S t))) := law_FE_nil n (Q (S t))
  exact hE3
#print axioms sup_SQFE_GHXOWC

theorem sup_SQFC_GHXOWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hC2 : C (Q (S t)) := law_IC_HE n (Q (S t)) hH2 hE2
  have hC3 : C (F (Q (S t))) := law_FC_C n (Q (S t)) hC2
  exact hC3
#print axioms sup_SQFC_GHXOWC

theorem bigPrime53 : Prime 53 := primeCert 53 6 (by decide) (by decide) (by decide)

theorem sup_SQLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (S t))) := by
  have hE3 : E (L (Q (S t))) := law_LE_nil n (Q (S t))
  exact hE3
#print axioms sup_SQLE_GHXOWC

theorem sup_SQLC_GHXOWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hC2 : C (Q (S t)) := law_IC_HE n (Q (S t)) hH2 hE2
  have hC3 : C (L (Q (S t))) := law_LC_C n (Q (S t)) hC2
  exact hC3
#print axioms sup_SQLC_GHXOWC

theorem sup_SFFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (F (S t))) := by
  have hE3 : E (F (F (S t))) := law_FE_nil n (F (S t))
  exact hE3
#print axioms sup_SFFE_GHMEWC

theorem sup_SFFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (F (S t))) := by
  have hE3 : E (F (F (S t))) := law_FE_nil n (F (S t))
  exact hE3
#print axioms sup_SFFE_GHXOWC

theorem sup_SFFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (F (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (F (S t)) := law_FC_O n (S t) hO1
  have hC3 : C (F (F (S t))) := law_FC_C n (F (S t)) hC2
  exact hC3
#print axioms sup_SFFC_GHMEWC

theorem sup_SFFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (F (S t))) := by
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (F (S t)) := law_FC_C n (S t) hC1
  have hC3 : C (F (F (S t))) := law_FC_C n (F (S t)) hC2
  exact hC3
#print axioms sup_SFFC_GHXOWC

theorem bigPrime61 : Prime 61 := primeCert 61 6 (by decide) (by decide) (by decide)

theorem sup_SFLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (F (S t))) := by
  have hE3 : E (L (F (S t))) := law_LE_nil n (F (S t))
  exact hE3
#print axioms sup_SFLE_GHMEWC

theorem sup_SFLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (F (S t))) := by
  have hE3 : E (L (F (S t))) := law_LE_nil n (F (S t))
  exact hE3
#print axioms sup_SFLE_GHXOWC

theorem sup_SFLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (F (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hC2 : C (F (S t)) := law_FC_O n (S t) hO1
  have hC3 : C (L (F (S t))) := law_LC_C n (F (S t)) hC2
  exact hC3
#print axioms sup_SFLC_GHMEWC

theorem sup_SFLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (F (S t))) := by
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (F (S t)) := law_FC_C n (S t) hC1
  have hC3 : C (L (F (S t))) := law_LC_C n (F (S t)) hC2
  exact hC3
#print axioms sup_SFLC_GHXOWC

theorem sup_SLFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (L (S t))) := by
  have hE3 : E (F (L (S t))) := law_FE_nil n (L (S t))
  exact hE3
#print axioms sup_SLFE_GHXOWC

theorem sup_SLFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (L (S t))) := by
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (L (S t)) := law_LC_C n (S t) hC1
  have hC3 : C (F (L (S t))) := law_FC_C n (L (S t)) hC2
  exact hC3
#print axioms sup_SLFC_GHXOWC

theorem bigPrime1277 : Prime 1277 := primeCert 1277 34 (by decide) (by decide) (by decide)

theorem sup_SLLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (L (S t))) := by
  have hE3 : E (L (L (S t))) := law_LE_nil n (L (S t))
  exact hE3
#print axioms sup_SLLE_GHXOWC

theorem sup_SLLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (L (S t))) := by
  have hC1 : C (S t) := law_SC_O n t hO0
  have hC2 : C (L (S t)) := law_LC_C n (S t) hC1
  have hC3 : C (L (L (S t))) := law_LC_C n (L (S t)) hC2
  exact hC3
#print axioms sup_SLLC_GHXOWC

theorem sup_DQFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (D t))) := by
  have hE3 : E (F (Q (D t))) := law_FE_nil n (Q (D t))
  exact hE3
#print axioms sup_DQFE_GHXOWC

theorem sup_DQFC_GHXOWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (Q (D t)) := law_QE_E n (D t) hE1
  have hC2 : C (Q (D t)) := law_IC_HE n (Q (D t)) hH2 hE2
  have hC3 : C (F (Q (D t))) := law_FC_C n (Q (D t)) hC2
  exact hC3
#print axioms sup_DQFC_GHXOWC

theorem bigPrime163 : Prime 163 := primeCert 163 11 (by decide) (by decide) (by decide)

theorem sup_DQLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (D t))) := by
  have hE3 : E (L (Q (D t))) := law_LE_nil n (Q (D t))
  exact hE3
#print axioms sup_DQLE_GHXOWC

theorem sup_DQLC_GHXOWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (Q (D t)) := law_QE_E n (D t) hE1
  have hC2 : C (Q (D t)) := law_IC_HE n (Q (D t)) hH2 hE2
  have hC3 : C (L (Q (D t))) := law_LC_C n (Q (D t)) hC2
  exact hC3
#print axioms sup_DQLC_GHXOWC

theorem sup_DFFE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (F (F (D t))) := by
  have hE3 : E (F (F (D t))) := law_FE_nil n (F (D t))
  exact hE3
#print axioms sup_DFFE_GHXRO

theorem sup_DFFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (F (D t))) := by
  have hE3 : E (F (F (D t))) := law_FE_nil n (F (D t))
  exact hE3
#print axioms sup_DFFE_GHMEWC

theorem sup_DFFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (F (D t))) := by
  have hE3 : E (F (F (D t))) := law_FE_nil n (F (D t))
  exact hE3
#print axioms sup_DFFE_GHXOWC

theorem sup_DFFC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : C (F (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (F (F (D t))) := law_FC_C n (F (D t)) hC2
  exact hC3
#print axioms sup_DFFC_GHXRO

theorem sup_DFFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (F (F (D t))) := law_FC_C n (F (D t)) hC2
  exact hC3
#print axioms sup_DFFC_GHMEWC

theorem sup_DFFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (F (F (D t))) := law_FC_C n (F (D t)) hC2
  exact hC3
#print axioms sup_DFFC_GHXOWC

theorem bigPrime367 : Prime 367 := primeCert 367 18 (by decide) (by decide) (by decide)

theorem bigPrime20161 : Prime 20161 := primeCert 20161 140 (by decide) (by decide) (by decide)

theorem sup_DFLE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (L (F (D t))) := by
  have hE3 : E (L (F (D t))) := law_LE_nil n (F (D t))
  exact hE3
#print axioms sup_DFLE_GHXRO

theorem sup_DFLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (F (D t))) := by
  have hE3 : E (L (F (D t))) := law_LE_nil n (F (D t))
  exact hE3
#print axioms sup_DFLE_GHMEWC

theorem sup_DFLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (F (D t))) := by
  have hE3 : E (L (F (D t))) := law_LE_nil n (F (D t))
  exact hE3
#print axioms sup_DFLE_GHXOWC

theorem sup_DFLC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : C (L (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (L (F (D t))) := law_LC_C n (F (D t)) hC2
  exact hC3
#print axioms sup_DFLC_GHXRO

theorem sup_DFLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (L (F (D t))) := law_LC_C n (F (D t)) hC2
  exact hC3
#print axioms sup_DFLC_GHMEWC

theorem sup_DFLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (L (F (D t))) := law_LC_C n (F (D t)) hC2
  exact hC3
#print axioms sup_DFLC_GHXOWC

theorem sup_DLFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (L (D t))) := by
  have hE3 : E (F (L (D t))) := law_FE_nil n (L (D t))
  exact hE3
#print axioms sup_DLFE_GHMEWC

theorem sup_DLFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (L (D t))) := by
  have hE3 : E (F (L (D t))) := law_FE_nil n (L (D t))
  exact hE3
#print axioms sup_DLFE_GHXOWC

theorem sup_DLFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (L (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  have hC3 : C (F (L (D t))) := law_FC_C n (L (D t)) hC2
  exact hC3
#print axioms sup_DLFC_GHMEWC

theorem sup_DLFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (L (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  have hC3 : C (F (L (D t))) := law_FC_C n (L (D t)) hC2
  exact hC3
#print axioms sup_DLFC_GHXOWC

theorem bigPrime421 : Prime 421 := primeCert 421 19 (by decide) (by decide) (by decide)

theorem sup_DLLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (L (D t))) := by
  have hE3 : E (L (L (D t))) := law_LE_nil n (L (D t))
  exact hE3
#print axioms sup_DLLE_GHMEWC

theorem sup_DLLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (L (D t))) := by
  have hE3 : E (L (L (D t))) := law_LE_nil n (L (D t))
  exact hE3
#print axioms sup_DLLE_GHXOWC

theorem sup_DLLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (L (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  have hC3 : C (L (L (D t))) := law_LC_C n (L (D t)) hC2
  exact hC3
#print axioms sup_DLLC_GHMEWC

theorem sup_DLLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (L (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  have hC3 : C (L (L (D t))) := law_LC_C n (L (D t)) hC2
  exact hC3
#print axioms sup_DLLC_GHXOWC

theorem sup_QDFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (D (Q t))) := by
  have hE3 : E (F (D (Q t))) := law_FE_nil n (D (Q t))
  exact hE3
#print axioms sup_QDFE_GHXOWC

theorem sup_QDFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (D (Q t))) := by
  have hC2 : C (D (Q t)) := law_DC_nil n (Q t)
  have hC3 : C (F (D (Q t))) := law_FC_C n (D (Q t)) hC2
  exact hC3
#print axioms sup_QDFC_GHXOWC

theorem bigPrime83 : Prime 83 := primeCert 83 8 (by decide) (by decide) (by decide)

theorem sup_QDLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (D (Q t))) := by
  have hE3 : E (L (D (Q t))) := law_LE_nil n (D (Q t))
  exact hE3
#print axioms sup_QDLE_GHXOWC

theorem sup_QDLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (D (Q t))) := by
  have hC2 : C (D (Q t)) := law_DC_nil n (Q t)
  have hC3 : C (L (D (Q t))) := law_LC_C n (D (Q t)) hC2
  exact hC3
#print axioms sup_QDLC_GHXOWC

theorem sup_QQFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (Q t))) := by
  have hE3 : E (F (Q (Q t))) := law_FE_nil n (Q (Q t))
  exact hE3
#print axioms sup_QQFE_GHMEWC

theorem sup_QQFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (Q t))) := by
  have hE3 : E (F (Q (Q t))) := law_FE_nil n (Q (Q t))
  exact hE3
#print axioms sup_QQFE_GHXOWC

theorem sup_QQFC_GHMEWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hC2 : C (Q (Q t)) := law_IC_HE n (Q (Q t)) hH2 hE2
  have hC3 : C (F (Q (Q t))) := law_FC_C n (Q (Q t)) hC2
  exact hC3
#print axioms sup_QQFC_GHMEWC

theorem sup_QQFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hC3 : C (F (Q (Q t))) := law_FC_O n (Q (Q t)) hO2
  exact hC3
#print axioms sup_QQFC_GHXOWC

theorem bigPrime131 : Prime 131 := primeCert 131 10 (by decide) (by decide) (by decide)

theorem bigPrime3299 : Prime 3299 := primeCert 3299 56 (by decide) (by decide) (by decide)

theorem sup_QQLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (Q t))) := by
  have hE3 : E (L (Q (Q t))) := law_LE_nil n (Q (Q t))
  exact hE3
#print axioms sup_QQLE_GHMEWC

theorem sup_QQLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (Q t))) := by
  have hE3 : E (L (Q (Q t))) := law_LE_nil n (Q (Q t))
  exact hE3
#print axioms sup_QQLE_GHXOWC

theorem sup_QQLC_GHMEWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hC2 : C (Q (Q t)) := law_IC_HE n (Q (Q t)) hH2 hE2
  have hC3 : C (L (Q (Q t))) := law_LC_C n (Q (Q t)) hC2
  exact hC3
#print axioms sup_QQLC_GHMEWC

theorem sup_QQLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hC3 : C (L (Q (Q t))) := law_LC_O n (Q (Q t)) hO2
  exact hC3
#print axioms sup_QQLC_GHXOWC

theorem sup_QFFE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (F (F (Q t))) := by
  have hE3 : E (F (F (Q t))) := law_FE_nil n (F (Q t))
  exact hE3
#print axioms sup_QFFE_GHXRO

theorem sup_QFFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (F (Q t))) := by
  have hE3 : E (F (F (Q t))) := law_FE_nil n (F (Q t))
  exact hE3
#print axioms sup_QFFE_GHMEWC

theorem sup_QFFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (F (Q t))) := by
  have hE3 : E (F (F (Q t))) := law_FE_nil n (F (Q t))
  exact hE3
#print axioms sup_QFFE_GHXOWC

theorem sup_QFFC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (F (F (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (F (Q t)) := law_FC_O n (Q t) hO1
  have hC3 : C (F (F (Q t))) := law_FC_C n (F (Q t)) hC2
  exact hC3
#print axioms sup_QFFC_GHXRO

theorem sup_QFFC_GHMEWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hC1 : C (Q t) := law_IC_HE n (Q t) hH1 hE1
  have hC2 : C (F (Q t)) := law_FC_C n (Q t) hC1
  have hC3 : C (F (F (Q t))) := law_FC_C n (F (Q t)) hC2
  exact hC3
#print axioms sup_QFFC_GHMEWC

theorem sup_QFFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (F (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (F (Q t)) := law_FC_O n (Q t) hO1
  have hC3 : C (F (F (Q t))) := law_FC_C n (F (Q t)) hC2
  exact hC3
#print axioms sup_QFFC_GHXOWC

theorem bigPrime181457 : Prime 181457 := primeCert 181457 424 (by decide) (by decide) (by decide)

theorem sup_QFLE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (L (F (Q t))) := by
  have hE3 : E (L (F (Q t))) := law_LE_nil n (F (Q t))
  exact hE3
#print axioms sup_QFLE_GHXRO

theorem sup_QFLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (F (Q t))) := by
  have hE3 : E (L (F (Q t))) := law_LE_nil n (F (Q t))
  exact hE3
#print axioms sup_QFLE_GHMEWC

theorem sup_QFLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (F (Q t))) := by
  have hE3 : E (L (F (Q t))) := law_LE_nil n (F (Q t))
  exact hE3
#print axioms sup_QFLE_GHXOWC

theorem sup_QFLC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (L (F (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (F (Q t)) := law_FC_O n (Q t) hO1
  have hC3 : C (L (F (Q t))) := law_LC_C n (F (Q t)) hC2
  exact hC3
#print axioms sup_QFLC_GHXRO

theorem sup_QFLC_GHMEWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hC1 : C (Q t) := law_IC_HE n (Q t) hH1 hE1
  have hC2 : C (F (Q t)) := law_FC_C n (Q t) hC1
  have hC3 : C (L (F (Q t))) := law_LC_C n (F (Q t)) hC2
  exact hC3
#print axioms sup_QFLC_GHMEWC

theorem sup_QFLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (F (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (F (Q t)) := law_FC_O n (Q t) hO1
  have hC3 : C (L (F (Q t))) := law_LC_C n (F (Q t)) hC2
  exact hC3
#print axioms sup_QFLC_GHXOWC

theorem sup_QFE_nil (n t : B) : E (F (Q t)) := by
  have hE2 : E (F (Q t)) := law_FE_nil n (Q t)
  exact hE2
#print axioms sup_QFE_nil

theorem sup_QLFE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (F (L (Q t))) := by
  have hE3 : E (F (L (Q t))) := law_FE_nil n (L (Q t))
  exact hE3
#print axioms sup_QLFE_GHXRO

theorem sup_QLFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (L (Q t))) := by
  have hE3 : E (F (L (Q t))) := law_FE_nil n (L (Q t))
  exact hE3
#print axioms sup_QLFE_GHMEWC

theorem sup_QLFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (L (Q t))) := by
  have hE3 : E (F (L (Q t))) := law_FE_nil n (L (Q t))
  exact hE3
#print axioms sup_QLFE_GHXOWC

theorem sup_QLFC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (F (L (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (L (Q t)) := law_LC_O n (Q t) hO1
  have hC3 : C (F (L (Q t))) := law_FC_C n (L (Q t)) hC2
  exact hC3
#print axioms sup_QLFC_GHXRO

theorem sup_QLFC_GHMEWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hC1 : C (Q t) := law_IC_HE n (Q t) hH1 hE1
  have hC2 : C (L (Q t)) := law_LC_C n (Q t) hC1
  have hC3 : C (F (L (Q t))) := law_FC_C n (L (Q t)) hC2
  exact hC3
#print axioms sup_QLFC_GHMEWC

theorem sup_QLFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (L (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (L (Q t)) := law_LC_O n (Q t) hO1
  have hC3 : C (F (L (Q t))) := law_FC_C n (L (Q t)) hC2
  exact hC3
#print axioms sup_QLFC_GHXOWC

theorem sup_QLLE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (L (L (Q t))) := by
  have hE3 : E (L (L (Q t))) := law_LE_nil n (L (Q t))
  exact hE3
#print axioms sup_QLLE_GHXRO

theorem sup_QLLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (L (Q t))) := by
  have hE3 : E (L (L (Q t))) := law_LE_nil n (L (Q t))
  exact hE3
#print axioms sup_QLLE_GHMEWC

theorem sup_QLLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (L (Q t))) := by
  have hE3 : E (L (L (Q t))) := law_LE_nil n (L (Q t))
  exact hE3
#print axioms sup_QLLE_GHXOWC

theorem sup_QLLC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (L (L (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (L (Q t)) := law_LC_O n (Q t) hO1
  have hC3 : C (L (L (Q t))) := law_LC_C n (L (Q t)) hC2
  exact hC3
#print axioms sup_QLLC_GHXRO

theorem sup_QLLC_GHMEWC (n t : B) (hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hC1 : C (Q t) := law_IC_HE n (Q t) hH1 hE1
  have hC2 : C (L (Q t)) := law_LC_C n (Q t) hC1
  have hC3 : C (L (L (Q t))) := law_LC_C n (L (Q t)) hC2
  exact hC3
#print axioms sup_QLLC_GHMEWC

theorem sup_QLLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (L (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hC2 : C (L (Q t)) := law_LC_O n (Q t) hO1
  have hC3 : C (L (L (Q t))) := law_LC_C n (L (Q t)) hC2
  exact hC3
#print axioms sup_QLLC_GHXOWC

theorem sup_QLE_nil (n t : B) : E (L (Q t)) := by
  have hE2 : E (L (Q t)) := law_LE_nil n (Q t)
  exact hE2
#print axioms sup_QLE_nil

theorem sup_FSFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (S (F t))) := by
  have hE3 : E (F (S (F t))) := law_FE_nil n (S (F t))
  exact hE3
#print axioms sup_FSFE_GHXOWC

theorem sup_FSFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hC3 : C (F (S (F t))) := law_FC_O n (S (F t)) hO2
  exact hC3
#print axioms sup_FSFC_GHXOWC

theorem sup_FSLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (S (F t))) := by
  have hE3 : E (L (S (F t))) := law_LE_nil n (S (F t))
  exact hE3
#print axioms sup_FSLE_GHXOWC

theorem sup_FSLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hC3 : C (L (S (F t))) := law_LC_O n (S (F t)) hO2
  exact hC3
#print axioms sup_FSLC_GHXOWC

theorem sup_FSPO_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : O (P (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hO3 : O (P (S (F t))) := law_PO_O n (S (F t)) hO2
  exact hO3
#print axioms sup_FSPO_GHXOWC

theorem sup_FSPR_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : R (P (S (F t))) := by
  have hR3 : R (P (S (F t))) := law_PR_nil n (S (F t))
  exact hR3
#print axioms sup_FSPR_GHXOWC

theorem sup_FDFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (D (F t))) := by
  have hE3 : E (F (D (F t))) := law_FE_nil n (D (F t))
  exact hE3
#print axioms sup_FDFE_GHXOWC

theorem sup_FDFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (D (F t))) := by
  have hC2 : C (D (F t)) := law_DC_nil n (F t)
  have hC3 : C (F (D (F t))) := law_FC_C n (D (F t)) hC2
  exact hC3
#print axioms sup_FDFC_GHXOWC

theorem sup_FDLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (D (F t))) := by
  have hE3 : E (L (D (F t))) := law_LE_nil n (D (F t))
  exact hE3
#print axioms sup_FDLE_GHXOWC

theorem sup_FDLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (D (F t))) := by
  have hC2 : C (D (F t)) := law_DC_nil n (F t)
  have hC3 : C (L (D (F t))) := law_LC_C n (D (F t)) hC2
  exact hC3
#print axioms sup_FDLC_GHXOWC

theorem sup_FQFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (F t))) := by
  have hE3 : E (F (Q (F t))) := law_FE_nil n (Q (F t))
  exact hE3
#print axioms sup_FQFE_GHMEWC

theorem sup_FQFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (F t))) := by
  have hE3 : E (F (Q (F t))) := law_FE_nil n (Q (F t))
  exact hE3
#print axioms sup_FQFE_GHXOWC

theorem sup_FQFC_GHMEWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hC2 : C (Q (F t)) := law_IC_HE n (Q (F t)) hH2 hE2
  have hC3 : C (F (Q (F t))) := law_FC_C n (Q (F t)) hC2
  exact hC3
#print axioms sup_FQFC_GHMEWC

theorem sup_FQFC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hC2 : C (Q (F t)) := law_IC_HE n (Q (F t)) hH2 hE2
  have hC3 : C (F (Q (F t))) := law_FC_C n (Q (F t)) hC2
  exact hC3
#print axioms sup_FQFC_GHXOWC

theorem bigPrime293 : Prime 293 := primeCert 293 16 (by decide) (by decide) (by decide)

theorem sup_FQLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (F t))) := by
  have hE3 : E (L (Q (F t))) := law_LE_nil n (Q (F t))
  exact hE3
#print axioms sup_FQLE_GHMEWC

theorem sup_FQLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (F t))) := by
  have hE3 : E (L (Q (F t))) := law_LE_nil n (Q (F t))
  exact hE3
#print axioms sup_FQLE_GHXOWC

theorem sup_FQLC_GHMEWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hC2 : C (Q (F t)) := law_IC_HE n (Q (F t)) hH2 hE2
  have hC3 : C (L (Q (F t))) := law_LC_C n (Q (F t)) hC2
  exact hC3
#print axioms sup_FQLC_GHMEWC

theorem sup_FQLC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hC2 : C (Q (F t)) := law_IC_HE n (Q (F t)) hH2 hE2
  have hC3 : C (L (Q (F t))) := law_LC_C n (Q (F t)) hC2
  exact hC3
#print axioms sup_FQLC_GHXOWC

theorem sup_FFSO_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : O (S (F (F t))) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hO3 : O (S (F (F t))) := law_SO_E n (F (F t)) hE2
  exact hO3
#print axioms sup_FFSO_GHXOWC

theorem sup_FFDE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (D (F (F t))) := by
  have hE3 : E (D (F (F t))) := law_DE_nil n (F (F t))
  exact hE3
#print axioms sup_FFDE_GHXOWC

theorem sup_FFDC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (D (F (F t))) := by
  have hC3 : C (D (F (F t))) := law_DC_nil n (F (F t))
  exact hC3
#print axioms sup_FFDC_GHXOWC

theorem sup_FFQE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (Q (F (F t))) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (Q (F (F t))) := law_QE_E n (F (F t)) hE2
  exact hE3
#print axioms sup_FFQE_GHXOWC

theorem sup_FFQC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (Q (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (Q (F (F t))) := law_QE_E n (F (F t)) hE2
  have hC3 : C (Q (F (F t))) := law_IC_HE n (Q (F (F t))) hH3 hE3
  exact hC3
#print axioms sup_FFQC_GHXOWC

theorem sup_FFFE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (F (F (F t))) := by
  have hE3 : E (F (F (F t))) := law_FE_nil n (F (F t))
  exact hE3
#print axioms sup_FFFE_GHXRO

theorem sup_FFFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (F (F t))) := by
  have hE3 : E (F (F (F t))) := law_FE_nil n (F (F t))
  exact hE3
#print axioms sup_FFFE_GHMEWC

theorem sup_FFFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (F (F t))) := by
  have hE3 : E (F (F (F t))) := law_FE_nil n (F (F t))
  exact hE3
#print axioms sup_FFFE_GHXOWC

theorem sup_FFFC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (F (F (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms sup_FFFC_GHXRO

theorem sup_FFFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (F (F (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms sup_FFFC_GHMEWC

theorem sup_FFFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (F (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms sup_FFFC_GHXOWC

theorem sup_FFLE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (L (F (F t))) := by
  have hE3 : E (L (F (F t))) := law_LE_nil n (F (F t))
  exact hE3
#print axioms sup_FFLE_GHXRO

theorem sup_FFLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (F (F t))) := by
  have hE3 : E (L (F (F t))) := law_LE_nil n (F (F t))
  exact hE3
#print axioms sup_FFLE_GHMEWC

theorem sup_FFLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (F (F t))) := by
  have hE3 : E (L (F (F t))) := law_LE_nil n (F (F t))
  exact hE3
#print axioms sup_FFLE_GHXOWC

theorem sup_FFLC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (L (F (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms sup_FFLC_GHXRO

theorem sup_FFLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (L (F (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms sup_FFLC_GHMEWC

theorem sup_FFLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (F (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms sup_FFLC_GHXOWC

theorem sup_FFE_nil (n t : B) : E (F (F t)) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  exact hE2
#print axioms sup_FFE_nil

theorem sup_FFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (F t)) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  exact hE2
#print axioms sup_FFE_GHXOWC

theorem sup_FFPE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (P (F (F t))) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (P (F (F t))) := law_PE_E n (F (F t)) hE2
  exact hE3
#print axioms sup_FFPE_GHXOWC

theorem sup_FFPR_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : R (P (F (F t))) := by
  have hR3 : R (P (F (F t))) := law_PR_nil n (F (F t))
  exact hR3
#print axioms sup_FFPR_GHXOWC

theorem sup_FLSO_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : O (S (L (F t))) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hO3 : O (S (L (F t))) := law_SO_E n (L (F t)) hE2
  exact hO3
#print axioms sup_FLSO_GHXOWC

theorem sup_FLDE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (D (L (F t))) := by
  have hE3 : E (D (L (F t))) := law_DE_nil n (L (F t))
  exact hE3
#print axioms sup_FLDE_GHXOWC

theorem sup_FLDC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (D (L (F t))) := by
  have hC3 : C (D (L (F t))) := law_DC_nil n (L (F t))
  exact hC3
#print axioms sup_FLDC_GHXOWC

theorem sup_FLQE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (Q (L (F t))) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (Q (L (F t))) := law_QE_E n (L (F t)) hE2
  exact hE3
#print axioms sup_FLQE_GHXOWC

theorem sup_FLQC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (Q (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (Q (L (F t))) := law_QE_E n (L (F t)) hE2
  have hC3 : C (Q (L (F t))) := law_IC_HE n (Q (L (F t))) hH3 hE3
  exact hC3
#print axioms sup_FLQC_GHXOWC

theorem sup_FLFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (L (F t))) := by
  have hE3 : E (F (L (F t))) := law_FE_nil n (L (F t))
  exact hE3
#print axioms sup_FLFE_GHMEWC

theorem sup_FLFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (L (F t))) := by
  have hE3 : E (F (L (F t))) := law_FE_nil n (L (F t))
  exact hE3
#print axioms sup_FLFE_GHXOWC

theorem sup_FLFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (F (L (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms sup_FLFC_GHMEWC

theorem sup_FLFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (L (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms sup_FLFC_GHXOWC

theorem sup_FLLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (L (F t))) := by
  have hE3 : E (L (L (F t))) := law_LE_nil n (L (F t))
  exact hE3
#print axioms sup_FLLE_GHMEWC

theorem sup_FLLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (L (F t))) := by
  have hE3 : E (L (L (F t))) := law_LE_nil n (L (F t))
  exact hE3
#print axioms sup_FLLE_GHXOWC

theorem sup_FLLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (L (L (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms sup_FLLC_GHMEWC

theorem sup_FLLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (L (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms sup_FLLC_GHXOWC

theorem sup_FLE_nil (n t : B) : E (L (F t)) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  exact hE2
#print axioms sup_FLE_nil

theorem sup_FLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (F t)) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  exact hE2
#print axioms sup_FLE_GHXOWC

theorem sup_FLPE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (P (L (F t))) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (P (L (F t))) := law_PE_E n (L (F t)) hE2
  exact hE3
#print axioms sup_FLPE_GHXOWC

theorem sup_FLPR_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : R (P (L (F t))) := by
  have hR3 : R (P (L (F t))) := law_PR_nil n (L (F t))
  exact hR3
#print axioms sup_FLPR_GHXOWC

theorem sup_LSFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (S (L t))) := by
  have hE3 : E (F (S (L t))) := law_FE_nil n (S (L t))
  exact hE3
#print axioms sup_LSFE_GHXOWC

theorem sup_LSFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hC3 : C (F (S (L t))) := law_FC_O n (S (L t)) hO2
  exact hC3
#print axioms sup_LSFC_GHXOWC

theorem sup_LSLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (S (L t))) := by
  have hE3 : E (L (S (L t))) := law_LE_nil n (S (L t))
  exact hE3
#print axioms sup_LSLE_GHXOWC

theorem sup_LSLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hC3 : C (L (S (L t))) := law_LC_O n (S (L t)) hO2
  exact hC3
#print axioms sup_LSLC_GHXOWC

theorem sup_LDFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (D (L t))) := by
  have hE3 : E (F (D (L t))) := law_FE_nil n (D (L t))
  exact hE3
#print axioms sup_LDFE_GHXOWC

theorem sup_LDFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (D (L t))) := by
  have hC2 : C (D (L t)) := law_DC_nil n (L t)
  have hC3 : C (F (D (L t))) := law_FC_C n (D (L t)) hC2
  exact hC3
#print axioms sup_LDFC_GHXOWC

theorem bigPrime2521 : Prime 2521 := primeCert 2521 49 (by decide) (by decide) (by decide)

theorem sup_LDLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (D (L t))) := by
  have hE3 : E (L (D (L t))) := law_LE_nil n (D (L t))
  exact hE3
#print axioms sup_LDLE_GHXOWC

theorem sup_LDLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (D (L t))) := by
  have hC2 : C (D (L t)) := law_DC_nil n (L t)
  have hC3 : C (L (D (L t))) := law_LC_C n (D (L t)) hC2
  exact hC3
#print axioms sup_LDLC_GHXOWC

theorem sup_LQFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (L t))) := by
  have hE3 : E (F (Q (L t))) := law_FE_nil n (Q (L t))
  exact hE3
#print axioms sup_LQFE_GHMEWC

theorem sup_LQFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (Q (L t))) := by
  have hE3 : E (F (Q (L t))) := law_FE_nil n (Q (L t))
  exact hE3
#print axioms sup_LQFE_GHXOWC

theorem sup_LQFC_GHMEWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hC2 : C (Q (L t)) := law_IC_HE n (Q (L t)) hH2 hE2
  have hC3 : C (F (Q (L t))) := law_FC_C n (Q (L t)) hC2
  exact hC3
#print axioms sup_LQFC_GHMEWC

theorem sup_LQFC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hC2 : C (Q (L t)) := law_IC_HE n (Q (L t)) hH2 hE2
  have hC3 : C (F (Q (L t))) := law_FC_C n (Q (L t)) hC2
  exact hC3
#print axioms sup_LQFC_GHXOWC

theorem bigPrime73 : Prime 73 := primeCert 73 7 (by decide) (by decide) (by decide)

theorem sup_LQLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (L t))) := by
  have hE3 : E (L (Q (L t))) := law_LE_nil n (Q (L t))
  exact hE3
#print axioms sup_LQLE_GHMEWC

theorem sup_LQLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (Q (L t))) := by
  have hE3 : E (L (Q (L t))) := law_LE_nil n (Q (L t))
  exact hE3
#print axioms sup_LQLE_GHXOWC

theorem sup_LQLC_GHMEWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hC2 : C (Q (L t)) := law_IC_HE n (Q (L t)) hH2 hE2
  have hC3 : C (L (Q (L t))) := law_LC_C n (Q (L t)) hC2
  exact hC3
#print axioms sup_LQLC_GHMEWC

theorem sup_LQLC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hC2 : C (Q (L t)) := law_IC_HE n (Q (L t)) hH2 hE2
  have hC3 : C (L (Q (L t))) := law_LC_C n (Q (L t)) hC2
  exact hC3
#print axioms sup_LQLC_GHXOWC

theorem sup_LFSO_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : O (S (F (L t))) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hO3 : O (S (F (L t))) := law_SO_E n (F (L t)) hE2
  exact hO3
#print axioms sup_LFSO_GHXOWC

theorem sup_LFDE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (D (F (L t))) := by
  have hE3 : E (D (F (L t))) := law_DE_nil n (F (L t))
  exact hE3
#print axioms sup_LFDE_GHXOWC

theorem sup_LFDC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (D (F (L t))) := by
  have hC3 : C (D (F (L t))) := law_DC_nil n (F (L t))
  exact hC3
#print axioms sup_LFDC_GHXOWC

theorem sup_LFQE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (Q (F (L t))) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (Q (F (L t))) := law_QE_E n (F (L t)) hE2
  exact hE3
#print axioms sup_LFQE_GHXOWC

theorem sup_LFQC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (Q (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (Q (F (L t))) := law_QE_E n (F (L t)) hE2
  have hC3 : C (Q (F (L t))) := law_IC_HE n (Q (F (L t))) hH3 hE3
  exact hC3
#print axioms sup_LFQC_GHXOWC

theorem sup_LFFE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (F (F (L t))) := by
  have hE3 : E (F (F (L t))) := law_FE_nil n (F (L t))
  exact hE3
#print axioms sup_LFFE_GHXRO

theorem sup_LFFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (F (L t))) := by
  have hE3 : E (F (F (L t))) := law_FE_nil n (F (L t))
  exact hE3
#print axioms sup_LFFE_GHMEWC

theorem sup_LFFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (F (L t))) := by
  have hE3 : E (F (F (L t))) := law_FE_nil n (F (L t))
  exact hE3
#print axioms sup_LFFE_GHXOWC

theorem sup_LFFC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (F (F (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms sup_LFFC_GHXRO

theorem sup_LFFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (F (F (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms sup_LFFC_GHMEWC

theorem sup_LFFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (F (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms sup_LFFC_GHXOWC

theorem sup_LFLE_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (_hO0 : O t) : E (L (F (L t))) := by
  have hE3 : E (L (F (L t))) := law_LE_nil n (F (L t))
  exact hE3
#print axioms sup_LFLE_GHXRO

theorem sup_LFLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (F (L t))) := by
  have hE3 : E (L (F (L t))) := law_LE_nil n (F (L t))
  exact hE3
#print axioms sup_LFLE_GHMEWC

theorem sup_LFLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (F (L t))) := by
  have hE3 : E (L (F (L t))) := law_LE_nil n (F (L t))
  exact hE3
#print axioms sup_LFLE_GHXOWC

theorem sup_LFLC_GHXRO (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hR0 : R t) (hO0 : O t) : C (L (F (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms sup_LFLC_GHXRO

theorem sup_LFLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (L (F (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms sup_LFLC_GHMEWC

theorem sup_LFLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (F (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms sup_LFLC_GHXOWC

theorem sup_LFE_nil (n t : B) : E (F (L t)) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  exact hE2
#print axioms sup_LFE_nil

theorem sup_LFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (L t)) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  exact hE2
#print axioms sup_LFE_GHXOWC

theorem sup_LFPE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (P (F (L t))) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (P (F (L t))) := law_PE_E n (F (L t)) hE2
  exact hE3
#print axioms sup_LFPE_GHXOWC

theorem sup_LFPR_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : R (P (F (L t))) := by
  have hR3 : R (P (F (L t))) := law_PR_nil n (F (L t))
  exact hR3
#print axioms sup_LFPR_GHXOWC

theorem sup_LLSO_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : O (S (L (L t))) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hO3 : O (S (L (L t))) := law_SO_E n (L (L t)) hE2
  exact hO3
#print axioms sup_LLSO_GHXOWC

theorem sup_LLDE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (D (L (L t))) := by
  have hE3 : E (D (L (L t))) := law_DE_nil n (L (L t))
  exact hE3
#print axioms sup_LLDE_GHXOWC

theorem sup_LLDC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (D (L (L t))) := by
  have hC3 : C (D (L (L t))) := law_DC_nil n (L (L t))
  exact hC3
#print axioms sup_LLDC_GHXOWC

theorem sup_LLQE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (Q (L (L t))) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (Q (L (L t))) := law_QE_E n (L (L t)) hE2
  exact hE3
#print axioms sup_LLQE_GHXOWC

theorem sup_LLQC_GHXOWC (n t : B) (_hG0 : G n t) (hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (Q (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (Q (L (L t))) := law_QE_E n (L (L t)) hE2
  have hC3 : C (Q (L (L t))) := law_IC_HE n (Q (L (L t))) hH3 hE3
  exact hC3
#print axioms sup_LLQC_GHXOWC

theorem sup_LLFE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (F (L (L t))) := by
  have hE3 : E (F (L (L t))) := law_FE_nil n (L (L t))
  exact hE3
#print axioms sup_LLFE_GHMEWC

theorem sup_LLFE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (F (L (L t))) := by
  have hE3 : E (F (L (L t))) := law_FE_nil n (L (L t))
  exact hE3
#print axioms sup_LLFE_GHXOWC

theorem sup_LLFC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (F (L (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms sup_LLFC_GHMEWC

theorem sup_LLFC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (F (L (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms sup_LLFC_GHXOWC

theorem bigPrime13873 : Prime 13873 := primeCert 13873 116 (by decide) (by decide) (by decide)

theorem sup_LLLE_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (_hC0 : C t) : E (L (L (L t))) := by
  have hE3 : E (L (L (L t))) := law_LE_nil n (L (L t))
  exact hE3
#print axioms sup_LLLE_GHMEWC

theorem sup_LLLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (L (L t))) := by
  have hE3 : E (L (L (L t))) := law_LE_nil n (L (L t))
  exact hE3
#print axioms sup_LLLE_GHXOWC

theorem sup_LLLC_GHMEWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hM0 : M n t) (_hE0 : E t) (_hW0 : W t) (hC0 : C t) : C (L (L (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms sup_LLLC_GHMEWC

theorem sup_LLLC_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (hO0 : O t) (_hW0 : W t) (_hC0 : C t) : C (L (L (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms sup_LLLC_GHXOWC

theorem sup_LLE_nil (n t : B) : E (L (L t)) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  exact hE2
#print axioms sup_LLE_nil

theorem sup_LLE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (L (L t)) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  exact hE2
#print axioms sup_LLE_GHXOWC

theorem sup_LLPE_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : E (P (L (L t))) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (P (L (L t))) := law_PE_E n (L (L t)) hE2
  exact hE3
#print axioms sup_LLPE_GHXOWC

theorem sup_LLPR_GHXOWC (n t : B) (_hG0 : G n t) (_hH0 : H n t) (_hX0 : X n t) (_hO0 : O t) (_hW0 : W t) (_hC0 : C t) : R (P (L (L t))) := by
  have hR3 : R (P (L (L t))) := law_PR_nil n (L (L t))
  exact hR3
#print axioms sup_LLPR_GHXOWC

theorem contra_SQFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q (S t)))) := by
  intro h
  exact badX (sup_SQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQFX_GHXOWC

theorem contra_SQFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q (S t)))) := by
  intro h
  exact badR (sup_SQFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQFR_GHXOWC

theorem contra_SQFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q (S t)))) := by
  intro h
  exact badOdd (sup_SQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQFO_GHXOWC

theorem contra_SQFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (Q (S t)))) := by
  intro h
  exact blockedF (Q (S (⟨9, by decide⟩ : B))) bigPrime53 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQFW_GHXOWC

theorem contra_SQLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q (S t)))) := by
  intro h
  exact badX (sup_SQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQLX_GHXOWC

theorem contra_SQLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q (S t)))) := by
  intro h
  exact badR (sup_SQLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQLR_GHXOWC

theorem contra_SQLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q (S t)))) := by
  intro h
  exact badOdd (sup_SQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQLO_GHXOWC

theorem contra_SQLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (Q (S t)))) := by
  intro h
  exact blockedL (Q (S (⟨9, by decide⟩ : B))) bigPrime53 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SQLW_GHXOWC

theorem contra_SFFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F (S t)))) := by
  intro h
  exact badX (sup_SFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFFX_GHMEWC

theorem contra_SFFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F (S t)))) := by
  intro h
  exact badX (sup_SFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SFFX_GHXOWC

theorem contra_SFFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (F (S t)))) := by
  intro h
  exact badR (sup_SFFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFFR_GHMEWC

theorem contra_SFFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F (S t)))) := by
  intro h
  exact badR (sup_SFFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SFFR_GHXOWC

theorem contra_SFFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F (S t)))) := by
  intro h
  exact badOdd (sup_SFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFFO_GHMEWC

theorem contra_SFFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F (S t)))) := by
  intro h
  exact badOdd (sup_SFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SFFO_GHXOWC

theorem contra_SFFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (F (S t)))) := by
  intro h
  exact blockedF (F (S (⟨4, by decide⟩ : B))) bigPrime61 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFFW_GHMEWC

theorem contra_SFLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F (S t)))) := by
  intro h
  exact badX (sup_SFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFLX_GHMEWC

theorem contra_SFLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F (S t)))) := by
  intro h
  exact badX (sup_SFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SFLX_GHXOWC

theorem contra_SFLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (F (S t)))) := by
  intro h
  exact badR (sup_SFLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFLR_GHMEWC

theorem contra_SFLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F (S t)))) := by
  intro h
  exact badR (sup_SFLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SFLR_GHXOWC

theorem contra_SFLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F (S t)))) := by
  intro h
  exact badOdd (sup_SFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFLO_GHMEWC

theorem contra_SFLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F (S t)))) := by
  intro h
  exact badOdd (sup_SFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SFLO_GHXOWC

theorem contra_SFLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (F (S t)))) := by
  intro h
  exact blockedL (F (S (⟨4, by decide⟩ : B))) bigPrime61 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_SFLW_GHMEWC

theorem contra_SLFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L (S t)))) := by
  intro h
  exact badX (sup_SLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLFX_GHXOWC

theorem contra_SLFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L (S t)))) := by
  intro h
  exact badR (sup_SLFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLFR_GHXOWC

theorem contra_SLFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L (S t)))) := by
  intro h
  exact badOdd (sup_SLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLFO_GHXOWC

theorem contra_SLFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (L (S t)))) := by
  intro h
  exact blockedF (L (S (⟨9, by decide⟩ : B))) bigPrime1277 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLFW_GHXOWC

theorem contra_SLLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L (S t)))) := by
  intro h
  exact badX (sup_SLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLLX_GHXOWC

theorem contra_SLLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L (S t)))) := by
  intro h
  exact badR (sup_SLLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLLR_GHXOWC

theorem contra_SLLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L (S t)))) := by
  intro h
  exact badOdd (sup_SLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLLO_GHXOWC

theorem contra_SLLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (L (S t)))) := by
  intro h
  exact blockedL (L (S (⟨9, by decide⟩ : B))) bigPrime1277 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_SLLW_GHXOWC

theorem contra_SPDG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (D (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold G; decide : ¬ G (⟨130, by decide⟩ : B) (D (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPDG_GHEWC

theorem contra_SPQG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (Q (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold G; decide : ¬ G (⟨130, by decide⟩ : B) (Q (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPQG_GHEWC

theorem contra_SPQH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (Q (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold H; decide : ¬ H (⟨130, by decide⟩ : B) (Q (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPQH_GHEWC

theorem contra_SPFG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (F (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold G; decide : ¬ G (⟨130, by decide⟩ : B) (F (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPFG_GHEWC

theorem contra_SPFH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (F (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold H; decide : ¬ H (⟨130, by decide⟩ : B) (F (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPFH_GHEWC

theorem contra_SPLG_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → G n (L (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold G; decide : ¬ G (⟨130, by decide⟩ : B) (L (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPLG_GHEWC

theorem contra_SPLH_GHEWC : ¬ (∀ n t : B, G n t → H n t → E t → W t → C t → H n (L (P (S t)))) := by
  intro h
  have z := h (⟨130, by decide⟩ : B) (⟨144, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by unfold E; decide) ⟨12,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact (by unfold H; decide : ¬ H (⟨130, by decide⟩ : B) (L (P (S (⟨144, by decide⟩ : B))))) z
#print axioms contra_SPLH_GHEWC

theorem contra_DQFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q (D t)))) := by
  intro h
  exact badX (sup_DQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQFX_GHXOWC

theorem contra_DQFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q (D t)))) := by
  intro h
  exact badR (sup_DQFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQFR_GHXOWC

theorem contra_DQFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q (D t)))) := by
  intro h
  exact badOdd (sup_DQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQFO_GHXOWC

theorem contra_DQFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (Q (D t)))) := by
  intro h
  exact blockedF (Q (D (⟨9, by decide⟩ : B))) bigPrime163 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQFW_GHXOWC

theorem contra_DQLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q (D t)))) := by
  intro h
  exact badX (sup_DQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQLX_GHXOWC

theorem contra_DQLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q (D t)))) := by
  intro h
  exact badR (sup_DQLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQLR_GHXOWC

theorem contra_DQLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q (D t)))) := by
  intro h
  exact badOdd (sup_DQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQLO_GHXOWC

theorem contra_DQLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (Q (D t)))) := by
  intro h
  exact blockedL (Q (D (⟨9, by decide⟩ : B))) bigPrime163 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DQLW_GHXOWC

theorem contra_DFFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F (D t)))) := by
  intro h
  exact badX (sup_DFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFFX_GHXRO

theorem contra_DFFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F (D t)))) := by
  intro h
  exact badX (sup_DFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFFX_GHMEWC

theorem contra_DFFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F (D t)))) := by
  intro h
  exact badX (sup_DFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DFFX_GHXOWC

theorem contra_DFFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F (D t)))) := by
  intro h
  exact badR (sup_DFFC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFFR_GHXRO

theorem contra_DFFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (F (D t)))) := by
  intro h
  exact badR (sup_DFFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFFR_GHMEWC

theorem contra_DFFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F (D t)))) := by
  intro h
  exact badR (sup_DFFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DFFR_GHXOWC

theorem contra_DFFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F (D t)))) := by
  intro h
  exact badOdd (sup_DFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFFO_GHXRO

theorem contra_DFFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F (D t)))) := by
  intro h
  exact badOdd (sup_DFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFFO_GHMEWC

theorem contra_DFFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F (D t)))) := by
  intro h
  exact badOdd (sup_DFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DFFO_GHXOWC

theorem contra_DFFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F (D t)))) := by
  intro h
  exact blockedF (F (D (⟨3, by decide⟩ : B))) bigPrime367 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFFW_GHXRO

theorem contra_DFFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (F (D t)))) := by
  intro h
  exact blockedF (F (D (⟨4, by decide⟩ : B))) bigPrime20161 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFFW_GHMEWC

theorem contra_DFLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F (D t)))) := by
  intro h
  exact badX (sup_DFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFLX_GHXRO

theorem contra_DFLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F (D t)))) := by
  intro h
  exact badX (sup_DFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFLX_GHMEWC

theorem contra_DFLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F (D t)))) := by
  intro h
  exact badX (sup_DFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DFLX_GHXOWC

theorem contra_DFLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F (D t)))) := by
  intro h
  exact badR (sup_DFLC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFLR_GHXRO

theorem contra_DFLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (F (D t)))) := by
  intro h
  exact badR (sup_DFLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFLR_GHMEWC

theorem contra_DFLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F (D t)))) := by
  intro h
  exact badR (sup_DFLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DFLR_GHXOWC

theorem contra_DFLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F (D t)))) := by
  intro h
  exact badOdd (sup_DFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFLO_GHXRO

theorem contra_DFLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F (D t)))) := by
  intro h
  exact badOdd (sup_DFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFLO_GHMEWC

theorem contra_DFLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F (D t)))) := by
  intro h
  exact badOdd (sup_DFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DFLO_GHXOWC

theorem contra_DFLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F (D t)))) := by
  intro h
  exact blockedL (F (D (⟨3, by decide⟩ : B))) bigPrime367 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_DFLW_GHXRO

theorem contra_DFLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (F (D t)))) := by
  intro h
  exact blockedL (F (D (⟨4, by decide⟩ : B))) bigPrime20161 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DFLW_GHMEWC

theorem contra_DLFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L (D t)))) := by
  intro h
  exact badX (sup_DLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLFX_GHMEWC

theorem contra_DLFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L (D t)))) := by
  intro h
  exact badX (sup_DLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DLFX_GHXOWC

theorem contra_DLFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (L (D t)))) := by
  intro h
  exact badR (sup_DLFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLFR_GHMEWC

theorem contra_DLFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L (D t)))) := by
  intro h
  exact badR (sup_DLFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DLFR_GHXOWC

theorem contra_DLFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L (D t)))) := by
  intro h
  exact badOdd (sup_DLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLFO_GHMEWC

theorem contra_DLFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L (D t)))) := by
  intro h
  exact badOdd (sup_DLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DLFO_GHXOWC

theorem contra_DLFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (L (D t)))) := by
  intro h
  exact blockedF (L (D (⟨4, by decide⟩ : B))) bigPrime421 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLFW_GHMEWC

theorem contra_DLLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L (D t)))) := by
  intro h
  exact badX (sup_DLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLLX_GHMEWC

theorem contra_DLLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L (D t)))) := by
  intro h
  exact badX (sup_DLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DLLX_GHXOWC

theorem contra_DLLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (L (D t)))) := by
  intro h
  exact badR (sup_DLLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLLR_GHMEWC

theorem contra_DLLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L (D t)))) := by
  intro h
  exact badR (sup_DLLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DLLR_GHXOWC

theorem contra_DLLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L (D t)))) := by
  intro h
  exact badOdd (sup_DLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLLO_GHMEWC

theorem contra_DLLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L (D t)))) := by
  intro h
  exact badOdd (sup_DLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_DLLO_GHXOWC

theorem contra_DLLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (L (D t)))) := by
  intro h
  exact blockedL (L (D (⟨4, by decide⟩ : B))) bigPrime421 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_DLLW_GHMEWC

theorem contra_DPDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (P (D t)))) := by
  intro h
  let n := (S (D (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaD t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (⟨2, by decide⟩ : B)) stop
#print axioms contra_DPDG_GHMEWC

theorem contra_DPQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (P (D t)))) := by
  intro h
  let n := (S (Q (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaD t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (⟨2, by decide⟩ : B)) stop
#print axioms contra_DPQG_GHMEWC

theorem contra_QDFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D (Q t)))) := by
  intro h
  exact badX (sup_QDFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDFX_GHXOWC

theorem contra_QDFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D (Q t)))) := by
  intro h
  exact badR (sup_QDFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDFR_GHXOWC

theorem contra_QDFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D (Q t)))) := by
  intro h
  exact badOdd (sup_QDFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDFO_GHXOWC

theorem contra_QDFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (D (Q t)))) := by
  intro h
  exact blockedF (D (Q (⟨9, by decide⟩ : B))) bigPrime83 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDFW_GHXOWC

theorem contra_QDLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D (Q t)))) := by
  intro h
  exact badX (sup_QDLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDLX_GHXOWC

theorem contra_QDLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D (Q t)))) := by
  intro h
  exact badR (sup_QDLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDLR_GHXOWC

theorem contra_QDLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D (Q t)))) := by
  intro h
  exact badOdd (sup_QDLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDLO_GHXOWC

theorem contra_QDLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (D (Q t)))) := by
  intro h
  exact blockedL (D (Q (⟨9, by decide⟩ : B))) bigPrime83 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QDLW_GHXOWC

theorem contra_QQFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q (Q t)))) := by
  intro h
  exact badX (sup_QQFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQFX_GHMEWC

theorem contra_QQFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q (Q t)))) := by
  intro h
  exact badX (sup_QQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQFX_GHXOWC

theorem contra_QQFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q (Q t)))) := by
  intro h
  exact badR (sup_QQFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQFR_GHMEWC

theorem contra_QQFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q (Q t)))) := by
  intro h
  exact badR (sup_QQFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQFR_GHXOWC

theorem contra_QQFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q (Q t)))) := by
  intro h
  exact badOdd (sup_QQFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQFO_GHMEWC

theorem contra_QQFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q (Q t)))) := by
  intro h
  exact badOdd (sup_QQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQFO_GHXOWC

theorem contra_QQFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q (Q t)))) := by
  intro h
  exact blockedF (Q (Q (⟨4, by decide⟩ : B))) bigPrime131 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQFW_GHMEWC

theorem contra_QQFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (Q (Q t)))) := by
  intro h
  exact blockedF (Q (Q (⟨9, by decide⟩ : B))) bigPrime3299 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQFW_GHXOWC

theorem contra_QQLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q (Q t)))) := by
  intro h
  exact badX (sup_QQLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQLX_GHMEWC

theorem contra_QQLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q (Q t)))) := by
  intro h
  exact badX (sup_QQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQLX_GHXOWC

theorem contra_QQLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q (Q t)))) := by
  intro h
  exact badR (sup_QQLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQLR_GHMEWC

theorem contra_QQLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q (Q t)))) := by
  intro h
  exact badR (sup_QQLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQLR_GHXOWC

theorem contra_QQLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q (Q t)))) := by
  intro h
  exact badOdd (sup_QQLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQLO_GHMEWC

theorem contra_QQLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q (Q t)))) := by
  intro h
  exact badOdd (sup_QQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQLO_GHXOWC

theorem contra_QQLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q (Q t)))) := by
  intro h
  exact blockedL (Q (Q (⟨4, by decide⟩ : B))) bigPrime131 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QQLW_GHMEWC

theorem contra_QQLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (Q (Q t)))) := by
  intro h
  exact blockedL (Q (Q (⟨9, by decide⟩ : B))) bigPrime3299 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QQLW_GHXOWC

theorem contra_QFFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F (Q t)))) := by
  intro h
  exact badX (sup_QFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFFX_GHXRO

theorem contra_QFFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F (Q t)))) := by
  intro h
  exact badX (sup_QFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QFFX_GHMEWC

theorem contra_QFFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F (Q t)))) := by
  intro h
  exact badX (sup_QFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QFFX_GHXOWC

theorem contra_QFFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F (Q t)))) := by
  intro h
  exact badR (sup_QFFC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFFR_GHXRO

theorem contra_QFFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (F (Q t)))) := by
  intro h
  exact badR (sup_QFFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QFFR_GHMEWC

theorem contra_QFFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F (Q t)))) := by
  intro h
  exact badR (sup_QFFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QFFR_GHXOWC

theorem contra_QFFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F (Q t)))) := by
  intro h
  exact badOdd (sup_QFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFFO_GHXRO

theorem contra_QFFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F (Q t)))) := by
  intro h
  exact badOdd (sup_QFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QFFO_GHMEWC

theorem contra_QFFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F (Q t)))) := by
  intro h
  exact badOdd (sup_QFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QFFO_GHXOWC

theorem contra_QFFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F (Q t)))) := by
  intro h
  exact blockedF (F (Q (⟨3, by decide⟩ : B))) bigPrime181457 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFFW_GHXRO

theorem contra_QFLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F (Q t)))) := by
  intro h
  exact badX (sup_QFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFLX_GHXRO

theorem contra_QFLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F (Q t)))) := by
  intro h
  exact badX (sup_QFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QFLX_GHMEWC

theorem contra_QFLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F (Q t)))) := by
  intro h
  exact badX (sup_QFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QFLX_GHXOWC

theorem contra_QFLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F (Q t)))) := by
  intro h
  exact badR (sup_QFLC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFLR_GHXRO

theorem contra_QFLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (F (Q t)))) := by
  intro h
  exact badR (sup_QFLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QFLR_GHMEWC

theorem contra_QFLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F (Q t)))) := by
  intro h
  exact badR (sup_QFLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QFLR_GHXOWC

theorem contra_QFLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F (Q t)))) := by
  intro h
  exact badOdd (sup_QFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFLO_GHXRO

theorem contra_QFLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F (Q t)))) := by
  intro h
  exact badOdd (sup_QFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QFLO_GHMEWC

theorem contra_QFLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F (Q t)))) := by
  intro h
  exact badOdd (sup_QFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QFLO_GHXOWC

theorem contra_QFLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F (Q t)))) := by
  intro h
  exact blockedL (F (Q (⟨3, by decide⟩ : B))) bigPrime181457 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QFLW_GHXRO

theorem contra_QFPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_QFE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_QFPG_GHXOWC

theorem contra_QFPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_QFE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_QFPG_GHMEWC

theorem contra_QFPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_QFE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_QFPM_GHXOWC

theorem contra_QFPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_QFE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_QFPM_GHMEWC

theorem contra_QLSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (L (Q t)))) := by
  intro h
  have r := h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 2 at le; have z : d = 2 := (by omega); rw [z]; decide) (by unfold O; decide) ⟨3,by decide⟩ ⟨3,by decide,by decide,by decide⟩
  exact incompatible r ⟨1931,by decide,by decide,by decide⟩
#print axioms contra_QLSR_GHXOWC

theorem contra_QLFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (L (Q t)))) := by
  intro h
  exact badX (sup_QLFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLFX_GHXRO

theorem contra_QLFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L (Q t)))) := by
  intro h
  exact badX (sup_QLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QLFX_GHMEWC

theorem contra_QLFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L (Q t)))) := by
  intro h
  exact badX (sup_QLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QLFX_GHXOWC

theorem contra_QLFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (L (Q t)))) := by
  intro h
  exact badR (sup_QLFC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLFR_GHXRO

theorem contra_QLFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (L (Q t)))) := by
  intro h
  exact badR (sup_QLFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QLFR_GHMEWC

theorem contra_QLFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L (Q t)))) := by
  intro h
  exact badR (sup_QLFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QLFR_GHXOWC

theorem contra_QLFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (L (Q t)))) := by
  intro h
  exact badOdd (sup_QLFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLFO_GHXRO

theorem contra_QLFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L (Q t)))) := by
  intro h
  exact badOdd (sup_QLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QLFO_GHMEWC

theorem contra_QLFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L (Q t)))) := by
  intro h
  exact badOdd (sup_QLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QLFO_GHXOWC

theorem contra_QLFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (L (Q t)))) := by
  intro h
  exact blockedF (L (Q (⟨3, by decide⟩ : B))) bigPrime1277 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLFW_GHXRO

theorem contra_QLLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (L (Q t)))) := by
  intro h
  exact badX (sup_QLLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLLX_GHXRO

theorem contra_QLLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L (Q t)))) := by
  intro h
  exact badX (sup_QLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QLLX_GHMEWC

theorem contra_QLLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L (Q t)))) := by
  intro h
  exact badX (sup_QLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QLLX_GHXOWC

theorem contra_QLLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (L (Q t)))) := by
  intro h
  exact badR (sup_QLLC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLLR_GHXRO

theorem contra_QLLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (L (Q t)))) := by
  intro h
  exact badR (sup_QLLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QLLR_GHMEWC

theorem contra_QLLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L (Q t)))) := by
  intro h
  exact badR (sup_QLLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QLLR_GHXOWC

theorem contra_QLLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (L (Q t)))) := by
  intro h
  exact badOdd (sup_QLLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLLO_GHXRO

theorem contra_QLLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L (Q t)))) := by
  intro h
  exact badOdd (sup_QLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_QLLO_GHMEWC

theorem contra_QLLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L (Q t)))) := by
  intro h
  exact badOdd (sup_QLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_QLLO_GHXOWC

theorem contra_QLLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (L (Q t)))) := by
  intro h
  exact blockedL (L (Q (⟨3, by decide⟩ : B))) bigPrime1277 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_QLLW_GHXRO

theorem contra_QLPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_QLE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_QLPG_GHXOWC

theorem contra_QLPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_QLE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_QLPG_GHMEWC

theorem contra_QLPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_QLE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_QLPM_GHXOWC

theorem contra_QLPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L (Q t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_QLE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_QLPM_GHMEWC

theorem contra_QPDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (P (Q t)))) := by
  intro h
  let n := (S (D (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaQ t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (⟨2, by decide⟩ : B)) stop
#print axioms contra_QPDG_GHMEWC

theorem contra_QPQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (P (Q t)))) := by
  intro h
  let n := (S (Q (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaQ t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (⟨2, by decide⟩ : B)) stop
#print axioms contra_QPQG_GHMEWC

theorem contra_FSFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S (F t)))) := by
  intro h
  exact badX (sup_FSFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSFX_GHXOWC

theorem contra_FSFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S (F t)))) := by
  intro h
  exact badR (sup_FSFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSFR_GHXOWC

theorem contra_FSFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S (F t)))) := by
  intro h
  exact badOdd (sup_FSFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSFO_GHXOWC

theorem contra_FSFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S (F t)))) := by
  intro h
  exact blockedF (S (F (⟨9, by decide⟩ : B))) bigPrime181457 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSFW_GHXOWC

theorem contra_FSLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S (F t)))) := by
  intro h
  exact badX (sup_FSLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSLX_GHXOWC

theorem contra_FSLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S (F t)))) := by
  intro h
  exact badR (sup_FSLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSLR_GHXOWC

theorem contra_FSLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S (F t)))) := by
  intro h
  exact badOdd (sup_FSLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSLO_GHXOWC

theorem contra_FSLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S (F t)))) := by
  intro h
  exact blockedL (S (F (⟨9, by decide⟩ : B))) bigPrime181457 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSLW_GHXOWC

theorem contra_FSPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (S (F t)))) := by
  intro h
  exact badM (sup_FSPO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSPM_GHXOWC

theorem contra_FSPE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (P (S (F t)))) := by
  intro h
  exact badEven (sup_FSPO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSPE_GHXOWC

theorem contra_FSPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (S (F t)))) := by
  intro h
  exact badW (sup_FSPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSPW_GHXOWC

theorem contra_FSPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (S (F t)))) := by
  intro h
  exact badC (sup_FSPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FSPC_GHXOWC

theorem contra_FDFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D (F t)))) := by
  intro h
  exact badX (sup_FDFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FDFX_GHXOWC

theorem contra_FDFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D (F t)))) := by
  intro h
  exact badR (sup_FDFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FDFR_GHXOWC

theorem contra_FDFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D (F t)))) := by
  intro h
  exact badOdd (sup_FDFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FDFO_GHXOWC

theorem contra_FDLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D (F t)))) := by
  intro h
  exact badX (sup_FDLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FDLX_GHXOWC

theorem contra_FDLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D (F t)))) := by
  intro h
  exact badR (sup_FDLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FDLR_GHXOWC

theorem contra_FDLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D (F t)))) := by
  intro h
  exact badOdd (sup_FDLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FDLO_GHXOWC

theorem contra_FQFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q (F t)))) := by
  intro h
  exact badX (sup_FQFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQFX_GHMEWC

theorem contra_FQFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q (F t)))) := by
  intro h
  exact badX (sup_FQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FQFX_GHXOWC

theorem contra_FQFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q (F t)))) := by
  intro h
  exact badR (sup_FQFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQFR_GHMEWC

theorem contra_FQFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q (F t)))) := by
  intro h
  exact badR (sup_FQFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FQFR_GHXOWC

theorem contra_FQFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q (F t)))) := by
  intro h
  exact badOdd (sup_FQFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQFO_GHMEWC

theorem contra_FQFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q (F t)))) := by
  intro h
  exact badOdd (sup_FQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FQFO_GHXOWC

theorem contra_FQFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q (F t)))) := by
  intro h
  exact blockedF (Q (F (⟨4, by decide⟩ : B))) bigPrime293 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQFW_GHMEWC

theorem contra_FQLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q (F t)))) := by
  intro h
  exact badX (sup_FQLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQLX_GHMEWC

theorem contra_FQLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q (F t)))) := by
  intro h
  exact badX (sup_FQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FQLX_GHXOWC

theorem contra_FQLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q (F t)))) := by
  intro h
  exact badR (sup_FQLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQLR_GHMEWC

theorem contra_FQLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q (F t)))) := by
  intro h
  exact badR (sup_FQLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FQLR_GHXOWC

theorem contra_FQLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q (F t)))) := by
  intro h
  exact badOdd (sup_FQLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQLO_GHMEWC

theorem contra_FQLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q (F t)))) := by
  intro h
  exact badOdd (sup_FQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FQLO_GHXOWC

theorem contra_FQLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q (F t)))) := by
  intro h
  exact blockedL (Q (F (⟨4, by decide⟩ : B))) bigPrime293 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FQLW_GHMEWC

theorem contra_FFSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F (F t)))) := by
  intro h
  exact badM (sup_FFSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFSM_GHXOWC

theorem contra_FFSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F (F t)))) := by
  intro h
  exact badEven (sup_FFSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFSE_GHXOWC

theorem contra_FFDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F (F t)))) := by
  intro h
  exact badX (sup_FFDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFDX_GHXOWC

theorem contra_FFDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F (F t)))) := by
  intro h
  exact badR (sup_FFDC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFDR_GHXOWC

theorem contra_FFDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F (F t)))) := by
  intro h
  exact badOdd (sup_FFDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFDO_GHXOWC

theorem contra_FFQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F (F t)))) := by
  intro h
  exact badX (sup_FFQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFQX_GHXOWC

theorem contra_FFQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F (F t)))) := by
  intro h
  exact badR (sup_FFQC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFQR_GHXOWC

theorem contra_FFQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F (F t)))) := by
  intro h
  exact badOdd (sup_FFQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFQO_GHXOWC

theorem contra_FFFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F (F t)))) := by
  intro h
  exact badX (sup_FFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFFX_GHXRO

theorem contra_FFFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F (F t)))) := by
  intro h
  exact badX (sup_FFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FFFX_GHMEWC

theorem contra_FFFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F (F t)))) := by
  intro h
  exact badX (sup_FFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFFX_GHXOWC

theorem contra_FFFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F (F t)))) := by
  intro h
  exact badR (sup_FFFC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFFR_GHXRO

theorem contra_FFFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (F (F t)))) := by
  intro h
  exact badR (sup_FFFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FFFR_GHMEWC

theorem contra_FFFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F (F t)))) := by
  intro h
  exact badR (sup_FFFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFFR_GHXOWC

theorem contra_FFFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F (F t)))) := by
  intro h
  exact badOdd (sup_FFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFFO_GHXRO

theorem contra_FFFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F (F t)))) := by
  intro h
  exact badOdd (sup_FFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FFFO_GHMEWC

theorem contra_FFFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F (F t)))) := by
  intro h
  exact badOdd (sup_FFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFFO_GHXOWC

theorem contra_FFFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F (F t)))) := by
  intro h
  exact blockedF (F (F (⟨3, by decide⟩ : B))) bigPrime367 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFFW_GHXRO

theorem contra_FFLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F (F t)))) := by
  intro h
  exact badX (sup_FFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFLX_GHXRO

theorem contra_FFLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F (F t)))) := by
  intro h
  exact badX (sup_FFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FFLX_GHMEWC

theorem contra_FFLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F (F t)))) := by
  intro h
  exact badX (sup_FFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFLX_GHXOWC

theorem contra_FFLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F (F t)))) := by
  intro h
  exact badR (sup_FFLC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFLR_GHXRO

theorem contra_FFLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (F (F t)))) := by
  intro h
  exact badR (sup_FFLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FFLR_GHMEWC

theorem contra_FFLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F (F t)))) := by
  intro h
  exact badR (sup_FFLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFLR_GHXOWC

theorem contra_FFLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F (F t)))) := by
  intro h
  exact badOdd (sup_FFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFLO_GHXRO

theorem contra_FFLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F (F t)))) := by
  intro h
  exact badOdd (sup_FFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FFLO_GHMEWC

theorem contra_FFLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F (F t)))) := by
  intro h
  exact badOdd (sup_FFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFLO_GHXOWC

theorem contra_FFLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F (F t)))) := by
  intro h
  exact blockedL (F (F (⟨3, by decide⟩ : B))) bigPrime367 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_FFLW_GHXRO

theorem contra_FFPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_FFE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_FFPG_GHXOWC

theorem contra_FFPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_FFE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_FFPG_GHMEWC

theorem contra_FFPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (F (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (primeSmall _ (by decide) (by decide)) (by unfold O; decide)
  rw [back2 (sup_FFE_nil (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_FFPG_GHXRO

theorem contra_FFPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F (F t)))) := by
  intro h
  have z := h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9
  rw [back2 (sup_FFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)] at z
  exact Nat.lt_irrefl _ z
#print axioms contra_FFPH_GHXOWC

theorem contra_FFPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_FFE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_FFPM_GHXOWC

theorem contra_FFPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_FFE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_FFPM_GHMEWC

theorem contra_FFPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (F (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (primeSmall _ (by decide) (by decide)) (by unfold O; decide)
  rw [back2 (sup_FFE_nil (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_FFPM_GHXRO

theorem contra_FFPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F (F t)))) := by
  intro h
  exact badX (sup_FFPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFPX_GHXOWC

theorem contra_FFPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F (F t)))) := by
  intro h
  exact badOdd (sup_FFPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFPO_GHXOWC

theorem contra_FFPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F (F t)))) := by
  intro h
  exact badW (sup_FFPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFPW_GHXOWC

theorem contra_FFPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F (F t)))) := by
  intro h
  exact badC (sup_FFPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FFPC_GHXOWC

theorem contra_FLSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L (F t)))) := by
  intro h
  exact badM (sup_FLSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLSM_GHXOWC

theorem contra_FLSR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (S (L (F t)))) := by
  intro h
  have r := h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 2 at le; have z : d = 2 := (by omega); rw [z]; decide) (by unfold E; decide) ⟨2,by decide⟩ ⟨2,by decide,by decide,by decide⟩
  exact incompatible r ⟨6659,by decide,by decide,by decide⟩
#print axioms contra_FLSR_GHMEWC

theorem contra_FLSR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (S (L (F t)))) := by
  intro h
  have r := h (⟨2, by decide⟩ : B) (⟨5, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 2 at le; have z : d = 2 := (by omega); rw [z]; decide) (primeSmall _ (by decide) (by decide)) (by unfold O; decide)
  exact incompatible r ⟨127,by decide,by decide,by decide⟩
#print axioms contra_FLSR_GHXRO

theorem contra_FLSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L (F t)))) := by
  intro h
  exact badEven (sup_FLSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLSE_GHXOWC

theorem contra_FLDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L (F t)))) := by
  intro h
  exact badX (sup_FLDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLDX_GHXOWC

theorem contra_FLDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L (F t)))) := by
  intro h
  exact badR (sup_FLDC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLDR_GHXOWC

theorem contra_FLDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L (F t)))) := by
  intro h
  exact badOdd (sup_FLDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLDO_GHXOWC

theorem contra_FLQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L (F t)))) := by
  intro h
  exact badX (sup_FLQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLQX_GHXOWC

theorem contra_FLQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L (F t)))) := by
  intro h
  exact badR (sup_FLQC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLQR_GHXOWC

theorem contra_FLQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L (F t)))) := by
  intro h
  exact badOdd (sup_FLQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLQO_GHXOWC

theorem contra_FLFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L (F t)))) := by
  intro h
  exact badX (sup_FLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FLFX_GHMEWC

theorem contra_FLFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L (F t)))) := by
  intro h
  exact badX (sup_FLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLFX_GHXOWC

theorem contra_FLFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (L (F t)))) := by
  intro h
  exact badR (sup_FLFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FLFR_GHMEWC

theorem contra_FLFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L (F t)))) := by
  intro h
  exact badR (sup_FLFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLFR_GHXOWC

theorem contra_FLFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L (F t)))) := by
  intro h
  exact badOdd (sup_FLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FLFO_GHMEWC

theorem contra_FLFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L (F t)))) := by
  intro h
  exact badOdd (sup_FLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLFO_GHXOWC

theorem contra_FLLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L (F t)))) := by
  intro h
  exact badX (sup_FLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FLLX_GHMEWC

theorem contra_FLLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L (F t)))) := by
  intro h
  exact badX (sup_FLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLLX_GHXOWC

theorem contra_FLLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (L (F t)))) := by
  intro h
  exact badR (sup_FLLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FLLR_GHMEWC

theorem contra_FLLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L (F t)))) := by
  intro h
  exact badR (sup_FLLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLLR_GHXOWC

theorem contra_FLLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L (F t)))) := by
  intro h
  exact badOdd (sup_FLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_FLLO_GHMEWC

theorem contra_FLLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L (F t)))) := by
  intro h
  exact badOdd (sup_FLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLLO_GHXOWC

theorem contra_FLPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_FLE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_FLPG_GHXOWC

theorem contra_FLPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_FLE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_FLPG_GHMEWC

theorem contra_FLPG_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → G n (P (L (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (primeSmall _ (by decide) (by decide)) (by unfold O; decide)
  rw [back2 (sup_FLE_nil (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_FLPG_GHXRO

theorem contra_FLPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L (F t)))) := by
  intro h
  have z := h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9
  rw [back2 (sup_FLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)] at z
  exact Nat.lt_irrefl _ z
#print axioms contra_FLPH_GHXOWC

theorem contra_FLPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_FLE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_FLPM_GHXOWC

theorem contra_FLPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_FLE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_FLPM_GHMEWC

theorem contra_FLPM_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → M n (P (L (F t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (primeSmall _ (by decide) (by decide)) (by unfold O; decide)
  rw [back2 (sup_FLE_nil (⟨3, by decide⟩ : B) (⟨5, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_FLPM_GHXRO

theorem contra_FLPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L (F t)))) := by
  intro h
  exact badX (sup_FLPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLPX_GHXOWC

theorem contra_FLPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L (F t)))) := by
  intro h
  exact badOdd (sup_FLPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLPO_GHXOWC

theorem contra_FLPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L (F t)))) := by
  intro h
  exact badW (sup_FLPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLPW_GHXOWC

theorem contra_FLPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L (F t)))) := by
  intro h
  exact badC (sup_FLPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_FLPC_GHXOWC

theorem contra_FPDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (P (F t)))) := by
  intro h
  let n := (S (D (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaF t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (⟨2, by decide⟩ : B)) stop
#print axioms contra_FPDG_GHMEWC

theorem contra_FPQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (P (F t)))) := by
  intro h
  let n := (S (Q (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaF t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (⟨2, by decide⟩ : B)) stop
#print axioms contra_FPQG_GHMEWC

theorem contra_LSFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (S (L t)))) := by
  intro h
  exact badX (sup_LSFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSFX_GHXOWC

theorem contra_LSFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (S (L t)))) := by
  intro h
  exact badR (sup_LSFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSFR_GHXOWC

theorem contra_LSFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (S (L t)))) := by
  intro h
  exact badOdd (sup_LSFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSFO_GHXOWC

theorem contra_LSFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (S (L t)))) := by
  intro h
  exact blockedF (S (L (⟨9, by decide⟩ : B))) bigPrime1277 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSFW_GHXOWC

theorem contra_LSLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (S (L t)))) := by
  intro h
  exact badX (sup_LSLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSLX_GHXOWC

theorem contra_LSLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (S (L t)))) := by
  intro h
  exact badR (sup_LSLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSLR_GHXOWC

theorem contra_LSLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (S (L t)))) := by
  intro h
  exact badOdd (sup_LSLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSLO_GHXOWC

theorem contra_LSLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (S (L t)))) := by
  intro h
  exact blockedL (S (L (⟨9, by decide⟩ : B))) bigPrime1277 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LSLW_GHXOWC

theorem contra_LDFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (D (L t)))) := by
  intro h
  exact badX (sup_LDFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDFX_GHXOWC

theorem contra_LDFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (D (L t)))) := by
  intro h
  exact badR (sup_LDFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDFR_GHXOWC

theorem contra_LDFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (D (L t)))) := by
  intro h
  exact badOdd (sup_LDFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDFO_GHXOWC

theorem contra_LDFW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (F (D (L t)))) := by
  intro h
  exact blockedF (D (L (⟨9, by decide⟩ : B))) bigPrime2521 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDFW_GHXOWC

theorem contra_LDLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (D (L t)))) := by
  intro h
  exact badX (sup_LDLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDLX_GHXOWC

theorem contra_LDLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (D (L t)))) := by
  intro h
  exact badR (sup_LDLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDLR_GHXOWC

theorem contra_LDLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (D (L t)))) := by
  intro h
  exact badOdd (sup_LDLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDLO_GHXOWC

theorem contra_LDLW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (L (D (L t)))) := by
  intro h
  exact blockedL (D (L (⟨9, by decide⟩ : B))) bigPrime2521 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LDLW_GHXOWC

theorem contra_LQFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (Q (L t)))) := by
  intro h
  exact badX (sup_LQFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQFX_GHMEWC

theorem contra_LQFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (Q (L t)))) := by
  intro h
  exact badX (sup_LQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LQFX_GHXOWC

theorem contra_LQFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (Q (L t)))) := by
  intro h
  exact badR (sup_LQFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQFR_GHMEWC

theorem contra_LQFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (Q (L t)))) := by
  intro h
  exact badR (sup_LQFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LQFR_GHXOWC

theorem contra_LQFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (Q (L t)))) := by
  intro h
  exact badOdd (sup_LQFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQFO_GHMEWC

theorem contra_LQFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (Q (L t)))) := by
  intro h
  exact badOdd (sup_LQFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LQFO_GHXOWC

theorem contra_LQFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (Q (L t)))) := by
  intro h
  exact blockedF (Q (L (⟨4, by decide⟩ : B))) bigPrime73 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQFW_GHMEWC

theorem contra_LQLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (Q (L t)))) := by
  intro h
  exact badX (sup_LQLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQLX_GHMEWC

theorem contra_LQLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (Q (L t)))) := by
  intro h
  exact badX (sup_LQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LQLX_GHXOWC

theorem contra_LQLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (Q (L t)))) := by
  intro h
  exact badR (sup_LQLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQLR_GHMEWC

theorem contra_LQLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (Q (L t)))) := by
  intro h
  exact badR (sup_LQLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LQLR_GHXOWC

theorem contra_LQLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (Q (L t)))) := by
  intro h
  exact badOdd (sup_LQLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQLO_GHMEWC

theorem contra_LQLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (Q (L t)))) := by
  intro h
  exact badOdd (sup_LQLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LQLO_GHXOWC

theorem contra_LQLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (Q (L t)))) := by
  intro h
  exact blockedL (Q (L (⟨4, by decide⟩ : B))) bigPrime73 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LQLW_GHMEWC

theorem contra_LFSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (F (L t)))) := by
  intro h
  exact badM (sup_LFSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFSM_GHXOWC

theorem contra_LFSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (F (L t)))) := by
  intro h
  exact badEven (sup_LFSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFSE_GHXOWC

theorem contra_LFDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (F (L t)))) := by
  intro h
  exact badX (sup_LFDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFDX_GHXOWC

theorem contra_LFDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (F (L t)))) := by
  intro h
  exact badR (sup_LFDC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFDR_GHXOWC

theorem contra_LFDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (F (L t)))) := by
  intro h
  exact badOdd (sup_LFDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFDO_GHXOWC

theorem contra_LFQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (F (L t)))) := by
  intro h
  exact badX (sup_LFQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFQX_GHXOWC

theorem contra_LFQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (F (L t)))) := by
  intro h
  exact badR (sup_LFQC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFQR_GHXOWC

theorem contra_LFQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (F (L t)))) := by
  intro h
  exact badOdd (sup_LFQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFQO_GHXOWC

theorem contra_LFFX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (F (F (L t)))) := by
  intro h
  exact badX (sup_LFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFFX_GHXRO

theorem contra_LFFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (F (L t)))) := by
  intro h
  exact badX (sup_LFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LFFX_GHMEWC

theorem contra_LFFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (F (L t)))) := by
  intro h
  exact badX (sup_LFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFFX_GHXOWC

theorem contra_LFFR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (F (F (L t)))) := by
  intro h
  exact badR (sup_LFFC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFFR_GHXRO

theorem contra_LFFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (F (L t)))) := by
  intro h
  exact badR (sup_LFFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LFFR_GHMEWC

theorem contra_LFFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (F (L t)))) := by
  intro h
  exact badR (sup_LFFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFFR_GHXOWC

theorem contra_LFFO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (F (F (L t)))) := by
  intro h
  exact badOdd (sup_LFFE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFFO_GHXRO

theorem contra_LFFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (F (L t)))) := by
  intro h
  exact badOdd (sup_LFFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LFFO_GHMEWC

theorem contra_LFFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (F (L t)))) := by
  intro h
  exact badOdd (sup_LFFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFFO_GHXOWC

theorem contra_LFFW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (F (F (L t)))) := by
  intro h
  exact blockedF (F (L (⟨3, by decide⟩ : B))) bigPrime367 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFFW_GHXRO

theorem contra_LFLX_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → X n (L (F (L t)))) := by
  intro h
  exact badX (sup_LFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFLX_GHXRO

theorem contra_LFLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (F (L t)))) := by
  intro h
  exact badX (sup_LFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LFLX_GHMEWC

theorem contra_LFLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (F (L t)))) := by
  intro h
  exact badX (sup_LFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFLX_GHXOWC

theorem contra_LFLR_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → R (L (F (L t)))) := by
  intro h
  exact badR (sup_LFLC_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFLR_GHXRO

theorem contra_LFLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (F (L t)))) := by
  intro h
  exact badR (sup_LFLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LFLR_GHMEWC

theorem contra_LFLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (F (L t)))) := by
  intro h
  exact badR (sup_LFLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFLR_GHXOWC

theorem contra_LFLO_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → O (L (F (L t)))) := by
  intro h
  exact badOdd (sup_LFLE_GHXRO (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFLO_GHXRO

theorem contra_LFLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (F (L t)))) := by
  intro h
  exact badOdd (sup_LFLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LFLO_GHMEWC

theorem contra_LFLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (F (L t)))) := by
  intro h
  exact badOdd (sup_LFLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFLO_GHXOWC

theorem contra_LFLW_GHXRO : ¬ (∀ n t : B, G n t → H n t → X n t → R t → O t → W (L (F (L t)))) := by
  intro h
  exact blockedL (F (L (⟨3, by decide⟩ : B))) bigPrime367 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨3, by decide⟩ : B) at_G_2_3 at_H_2_3 at_X_2_3 at_R_2_3 at_O_2_3)
#print axioms contra_LFLW_GHXRO

theorem contra_LFPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (F (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_LFE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_LFPG_GHXOWC

theorem contra_LFPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (F (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_LFE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_LFPG_GHMEWC

theorem contra_LFPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (F (L t)))) := by
  intro h
  have z := h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9
  rw [back2 (sup_LFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)] at z
  exact Nat.lt_irrefl _ z
#print axioms contra_LFPH_GHXOWC

theorem contra_LFPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (F (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_LFE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_LFPM_GHXOWC

theorem contra_LFPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (F (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_LFE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_LFPM_GHMEWC

theorem contra_LFPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (F (L t)))) := by
  intro h
  exact badX (sup_LFPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFPX_GHXOWC

theorem contra_LFPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (F (L t)))) := by
  intro h
  exact badOdd (sup_LFPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFPO_GHXOWC

theorem contra_LFPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (F (L t)))) := by
  intro h
  exact badW (sup_LFPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFPW_GHXOWC

theorem contra_LFPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (F (L t)))) := by
  intro h
  exact badC (sup_LFPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LFPC_GHXOWC

theorem contra_LLSM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (S (L (L t)))) := by
  intro h
  exact badM (sup_LLSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLSM_GHXOWC

theorem contra_LLSE_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → E (S (L (L t)))) := by
  intro h
  exact badEven (sup_LLSO_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLSE_GHXOWC

theorem contra_LLDX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (D (L (L t)))) := by
  intro h
  exact badX (sup_LLDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLDX_GHXOWC

theorem contra_LLDR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (D (L (L t)))) := by
  intro h
  exact badR (sup_LLDC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLDR_GHXOWC

theorem contra_LLDO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (D (L (L t)))) := by
  intro h
  exact badOdd (sup_LLDE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLDO_GHXOWC

theorem contra_LLQX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (Q (L (L t)))) := by
  intro h
  exact badX (sup_LLQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLQX_GHXOWC

theorem contra_LLQR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (Q (L (L t)))) := by
  intro h
  exact badR (sup_LLQC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLQR_GHXOWC

theorem contra_LLQO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (Q (L (L t)))) := by
  intro h
  exact badOdd (sup_LLQE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLQO_GHXOWC

theorem contra_LLFX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (F (L (L t)))) := by
  intro h
  exact badX (sup_LLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLFX_GHMEWC

theorem contra_LLFX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (F (L (L t)))) := by
  intro h
  exact badX (sup_LLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLFX_GHXOWC

theorem contra_LLFR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (F (L (L t)))) := by
  intro h
  exact badR (sup_LLFC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLFR_GHMEWC

theorem contra_LLFR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (F (L (L t)))) := by
  intro h
  exact badR (sup_LLFC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLFR_GHXOWC

theorem contra_LLFO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (F (L (L t)))) := by
  intro h
  exact badOdd (sup_LLFE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLFO_GHMEWC

theorem contra_LLFO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (F (L (L t)))) := by
  intro h
  exact badOdd (sup_LLFE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLFO_GHXOWC

theorem contra_LLFW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (F (L (L t)))) := by
  intro h
  exact blockedF (L (L (⟨4, by decide⟩ : B))) bigPrime13873 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLFW_GHMEWC

theorem contra_LLLX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (L (L (L t)))) := by
  intro h
  exact badX (sup_LLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLLX_GHMEWC

theorem contra_LLLX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (L (L (L t)))) := by
  intro h
  exact badX (sup_LLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLLX_GHXOWC

theorem contra_LLLR_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → R (L (L (L t)))) := by
  intro h
  exact badR (sup_LLLC_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLLR_GHMEWC

theorem contra_LLLR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (L (L (L t)))) := by
  intro h
  exact badR (sup_LLLC_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLLR_GHXOWC

theorem contra_LLLO_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → O (L (L (L t)))) := by
  intro h
  exact badOdd (sup_LLLE_GHMEWC (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLLO_GHMEWC

theorem contra_LLLO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (L (L (L t)))) := by
  intro h
  exact badOdd (sup_LLLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLLO_GHXOWC

theorem contra_LLLW_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → W (L (L (L t)))) := by
  intro h
  exact blockedL (L (L (⟨4, by decide⟩ : B))) bigPrime13873 (by decide) (by decide) (h (⟨2, by decide⟩ : B) (⟨4, by decide⟩ : B) at_G_2_4 at_H_2_4 at_M_2_4 at_E_2_4 at_W_2_4 at_C_2_4)
#print axioms contra_LLLW_GHMEWC

theorem contra_LLPG_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → G n (P (L (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_LLE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_LLPG_GHXOWC

theorem contra_LLPG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (P (L (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_LLE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) z
#print axioms contra_LLPG_GHMEWC

theorem contra_LLPH_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → H n (P (L (L t)))) := by
  intro h
  have z := h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9
  rw [back2 (sup_LLE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)] at z
  exact Nat.lt_irrefl _ z
#print axioms contra_LLPH_GHXOWC

theorem contra_LLPM_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → M n (P (L (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold O; decide) ⟨5, by decide⟩ ⟨5,by decide,by decide,by decide⟩
  rw [back2 (sup_LLE_nil (⟨3, by decide⟩ : B) (⟨25, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_LLPM_GHXOWC

theorem contra_LLPM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (P (L (L t)))) := by
  intro h
  have z := h (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 3 at le; have z : d = 2 ∨ d = 3 := (by omega); rcases z with rfl | rfl <;> decide) (by unfold E; decide) ⟨6, by decide⟩ ⟨2,by decide,by decide,by decide⟩
  rw [back2 (sup_LLE_nil (⟨3, by decide⟩ : B) (⟨36, by decide⟩ : B))] at z
  exact (by decide : ¬ (3 : Nat) ≤ 2) (allLarge z)
#print axioms contra_LLPM_GHMEWC

theorem contra_LLPX_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → X n (P (L (L t)))) := by
  intro h
  exact badX (sup_LLPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLPX_GHXOWC

theorem contra_LLPO_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → O (P (L (L t)))) := by
  intro h
  exact badOdd (sup_LLPE_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLPO_GHXOWC

theorem contra_LLPW_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → W (P (L (L t)))) := by
  intro h
  exact badW (sup_LLPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLPW_GHXOWC

theorem contra_LLPC_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → C (P (L (L t)))) := by
  intro h
  exact badC (sup_LLPR_GHXOWC (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9) (h (⟨2, by decide⟩ : B) (⟨9, by decide⟩ : B) at_G_2_9 at_H_2_9 at_X_2_9 at_O_2_9 at_W_2_9 at_C_2_9)
#print axioms contra_LLPC_GHXOWC

theorem contra_LPDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (P (L t)))) := by
  intro h
  let n := (S (D (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaL t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (⟨2, by decide⟩ : B)) stop
#print axioms contra_LPDG_GHMEWC

theorem contra_LPQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (P (L t)))) := by
  intro h
  let n := (S (Q (⟨2, by decide⟩ : B)))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaL t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (⟨2, by decide⟩ : B)) stop
#print axioms contra_LPQG_GHMEWC

theorem contra_PSSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (S (P t)))) := by
  intro h
  let n := (S (S (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (S (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSSG_GHMEWC

theorem contra_PSDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (S (P t)))) := by
  intro h
  let n := (S (D (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSDG_GHMEWC

theorem contra_PSDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (S (P t)))) := by
  intro h
  let n := (S (D (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (D (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSDH_GHMEWC

theorem contra_PSQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (S (P t)))) := by
  intro h
  let n := (S (Q (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSQG_GHMEWC

theorem contra_PSQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (S (P t)))) := by
  intro h
  let n := (S (Q (S (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (Q (S (⟨3, by decide⟩ : B))) stop
#print axioms contra_PSQG_GHOWC

theorem contra_PSQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (S (P t)))) := by
  intro h
  let n := (S (Q (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (Q (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSQH_GHMEWC

theorem contra_PSQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (S (P t)))) := by
  intro h
  let n := (S (Q (S (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (Q (S (⟨3, by decide⟩ : B))) stop
#print axioms contra_PSQH_GHOWC

theorem contra_PSFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (S (P t)))) := by
  intro h
  let n := (S (F (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (F (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSFG_GHMEWC

theorem contra_PSFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (S (P t)))) := by
  intro h
  let n := (S (F (S (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (F (S (⟨3, by decide⟩ : B))) stop
#print axioms contra_PSFG_GHOWC

theorem contra_PSFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (S (P t)))) := by
  intro h
  let n := (S (F (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (F (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSFH_GHMEWC

theorem contra_PSFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (S (P t)))) := by
  intro h
  let n := (S (F (S (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (F (S (⟨3, by decide⟩ : B))) stop
#print axioms contra_PSFH_GHOWC

theorem contra_PSLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (S (P t)))) := by
  intro h
  let n := (S (L (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (L (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSLG_GHMEWC

theorem contra_PSLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (S (P t)))) := by
  intro h
  let n := (S (L (S (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (L (S (⟨3, by decide⟩ : B))) stop
#print axioms contra_PSLG_GHOWC

theorem contra_PSLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (S (P t)))) := by
  intro h
  let n := (S (L (S (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (L (S (⟨2, by decide⟩ : B))) stop
#print axioms contra_PSLH_GHMEWC

theorem contra_PSLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (S (P t)))) := by
  intro h
  let n := (S (L (S (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (L (S (⟨3, by decide⟩ : B))) stop
#print axioms contra_PSLH_GHOWC

theorem contra_PDSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (D (P t)))) := by
  intro h
  let n := (S (S (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (S (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDSG_GHMEWC

theorem contra_PDSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (D (P t)))) := by
  intro h
  let n := (S (S (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (S (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDSH_GHMEWC

theorem contra_PDSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (D (P t)))) := by
  intro h
  let n := (S (S (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondX (S (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDSX_GHMEWC

theorem contra_PDDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (D (P t)))) := by
  intro h
  let n := (S (D (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDDG_GHMEWC

theorem contra_PDDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (D (P t)))) := by
  intro h
  let n := (S (D (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (D (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDDG_GHOWC

theorem contra_PDDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (D (P t)))) := by
  intro h
  let n := (S (D (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (D (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDDH_GHMEWC

theorem contra_PDDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (D (P t)))) := by
  intro h
  let n := (S (D (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (D (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDDH_GHOWC

theorem contra_PDQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (D (P t)))) := by
  intro h
  let n := (S (Q (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDQG_GHMEWC

theorem contra_PDQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (D (P t)))) := by
  intro h
  let n := (S (Q (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (Q (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDQG_GHOWC

theorem contra_PDQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (D (P t)))) := by
  intro h
  let n := (S (Q (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (Q (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDQH_GHMEWC

theorem contra_PDQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (D (P t)))) := by
  intro h
  let n := (S (Q (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (Q (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDQH_GHOWC

theorem contra_PDFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (D (P t)))) := by
  intro h
  let n := (S (F (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (F (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDFG_GHMEWC

theorem contra_PDFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (D (P t)))) := by
  intro h
  let n := (S (F (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (F (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDFG_GHOWC

theorem contra_PDFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (D (P t)))) := by
  intro h
  let n := (S (F (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (F (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDFH_GHMEWC

theorem contra_PDFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (D (P t)))) := by
  intro h
  let n := (S (F (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (F (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDFH_GHOWC

theorem contra_PDFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (D (P t)))) := by
  intro h
  let n := (S (F (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondM (F (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDFM_GHMEWC

theorem contra_PDLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (D (P t)))) := by
  intro h
  let n := (S (L (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (L (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDLG_GHMEWC

theorem contra_PDLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (D (P t)))) := by
  intro h
  let n := (S (L (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (L (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDLG_GHOWC

theorem contra_PDLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (D (P t)))) := by
  intro h
  let n := (S (L (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (L (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDLH_GHMEWC

theorem contra_PDLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (D (P t)))) := by
  intro h
  let n := (S (L (D (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (L (D (⟨3, by decide⟩ : B))) stop
#print axioms contra_PDLH_GHOWC

theorem contra_PDLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (D (P t)))) := by
  intro h
  let n := (S (L (D (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondM (L (D (⟨2, by decide⟩ : B))) stop
#print axioms contra_PDLM_GHMEWC

theorem contra_PQSG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (S (Q (P t)))) := by
  intro h
  let n := (S (S (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (S (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQSG_GHMEWC

theorem contra_PQSG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (S (Q (P t)))) := by
  intro h
  let n := (S (S (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (S (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQSG_GHOWC

theorem contra_PQSH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (S (Q (P t)))) := by
  intro h
  let n := (S (S (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (S (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQSH_GHMEWC

theorem contra_PQSX_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → X n (S (Q (P t)))) := by
  intro h
  let n := (S (S (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondX (S (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQSX_GHMEWC

theorem contra_PQDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (Q (P t)))) := by
  intro h
  let n := (S (D (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQDG_GHMEWC

theorem contra_PQDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (Q (P t)))) := by
  intro h
  let n := (S (D (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (D (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQDG_GHOWC

theorem contra_PQDH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (D (Q (P t)))) := by
  intro h
  let n := (S (D (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (D (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQDH_GHMEWC

theorem contra_PQDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (Q (P t)))) := by
  intro h
  let n := (S (D (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (D (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQDH_GHOWC

theorem contra_PQQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (Q (P t)))) := by
  intro h
  let n := (S (Q (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQQG_GHMEWC

theorem contra_PQQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (Q (P t)))) := by
  intro h
  let n := (S (Q (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (Q (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQQG_GHOWC

theorem contra_PQQH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (Q (Q (P t)))) := by
  intro h
  let n := (S (Q (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (Q (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQQH_GHMEWC

theorem contra_PQQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (Q (P t)))) := by
  intro h
  let n := (S (Q (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (Q (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQQH_GHOWC

theorem contra_PQFG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (F (Q (P t)))) := by
  intro h
  let n := (S (F (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (F (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQFG_GHMEWC

theorem contra_PQFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (Q (P t)))) := by
  intro h
  let n := (S (F (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (F (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQFG_GHOWC

theorem contra_PQFH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (F (Q (P t)))) := by
  intro h
  let n := (S (F (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (F (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQFH_GHMEWC

theorem contra_PQFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (Q (P t)))) := by
  intro h
  let n := (S (F (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (F (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQFH_GHOWC

theorem contra_PQFM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (F (Q (P t)))) := by
  intro h
  let n := (S (F (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondM (F (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQFM_GHMEWC

theorem contra_PQFM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (F (Q (P t)))) := by
  intro h
  let n := (S (F (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondM (F (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQFM_GHOWC

theorem contra_PQLG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (L (Q (P t)))) := by
  intro h
  let n := (S (L (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (L (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQLG_GHMEWC

theorem contra_PQLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (Q (P t)))) := by
  intro h
  let n := (S (L (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (L (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQLG_GHOWC

theorem contra_PQLH_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → H n (L (Q (P t)))) := by
  intro h
  let n := (S (L (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondH (L (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQLH_GHMEWC

theorem contra_PQLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (Q (P t)))) := by
  intro h
  let n := (S (L (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (L (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQLH_GHOWC

theorem contra_PQLM_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → M n (L (Q (P t)))) := by
  intro h
  let n := (S (L (Q (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondM (L (Q (⟨2, by decide⟩ : B))) stop
#print axioms contra_PQLM_GHMEWC

theorem contra_PQLM_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → M n (L (Q (P t)))) := by
  intro h
  let n := (S (L (Q (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondM (L (Q (⟨3, by decide⟩ : B))) stop
#print axioms contra_PQLM_GHOWC

theorem contra_PFDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (F (P t)))) := by
  intro h
  let n := (S (D (F (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (F (⟨2, by decide⟩ : B))) stop
#print axioms contra_PFDG_GHMEWC

theorem contra_PFDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (F (P t)))) := by
  intro h
  let n := (S (D (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (D (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFDG_GHOWC

theorem contra_PFDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (F (P t)))) := by
  intro h
  let n := (S (D (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (D (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFDH_GHOWC

theorem contra_PFQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (F (P t)))) := by
  intro h
  let n := (S (Q (F (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (F (⟨2, by decide⟩ : B))) stop
#print axioms contra_PFQG_GHMEWC

theorem contra_PFQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (F (P t)))) := by
  intro h
  let n := (S (Q (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (Q (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFQG_GHOWC

theorem contra_PFQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (F (P t)))) := by
  intro h
  let n := (S (Q (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (Q (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFQH_GHOWC

theorem contra_PFFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (F (P t)))) := by
  intro h
  let n := (S (F (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (F (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFFG_GHOWC

theorem contra_PFFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (F (P t)))) := by
  intro h
  let n := (S (F (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (F (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFFH_GHOWC

theorem contra_PFLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (F (P t)))) := by
  intro h
  let n := (S (L (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (L (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFLG_GHOWC

theorem contra_PFLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (F (P t)))) := by
  intro h
  let n := (S (L (F (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (L (F (⟨3, by decide⟩ : B))) stop
#print axioms contra_PFLH_GHOWC

theorem contra_PLSR_GHXOWC : ¬ (∀ n t : B, G n t → H n t → X n t → O t → W t → C t → R (S (L (P t)))) := by
  intro h
  have r := h (⟨2, by decide⟩ : B) (⟨121, by decide⟩ : B) (by unfold G; decide) (by unfold H; decide) (by intro d hd le; change d ≤ 2 at le; have z : d = 2 := (by omega); rw [z]; decide) (by unfold O; decide) ⟨11,by decide⟩ ⟨11,by decide,by decide,by decide⟩
  exact incompatible r ⟨19,by decide,by decide,by decide⟩
#print axioms contra_PLSR_GHXOWC

theorem contra_PLDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (L (P t)))) := by
  intro h
  let n := (S (D (L (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (L (⟨2, by decide⟩ : B))) stop
#print axioms contra_PLDG_GHMEWC

theorem contra_PLDG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (D (L (P t)))) := by
  intro h
  let n := (S (D (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (D (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLDG_GHOWC

theorem contra_PLDH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (D (L (P t)))) := by
  intro h
  let n := (S (D (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (D (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLDH_GHOWC

theorem contra_PLQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (L (P t)))) := by
  intro h
  let n := (S (Q (L (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (L (⟨2, by decide⟩ : B))) stop
#print axioms contra_PLQG_GHMEWC

theorem contra_PLQG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (Q (L (P t)))) := by
  intro h
  let n := (S (Q (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (Q (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLQG_GHOWC

theorem contra_PLQH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (Q (L (P t)))) := by
  intro h
  let n := (S (Q (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (Q (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLQH_GHOWC

theorem contra_PLFG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (F (L (P t)))) := by
  intro h
  let n := (S (F (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (F (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLFG_GHOWC

theorem contra_PLFH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (F (L (P t)))) := by
  intro h
  let n := (S (F (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (F (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLFH_GHOWC

theorem contra_PLLG_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → G n (L (L (P t)))) := by
  intro h
  let n := (S (L (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondG (L (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLLG_GHOWC

theorem contra_PLLH_GHOWC : ¬ (∀ n t : B, G n t → H n t → O t → W t → C t → H n (L (L (P t)))) := by
  intro h
  let n := (S (L (L (⟨3, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aO, aW, aC, eq⟩ := oddInput n
  have stop := h n t aG aH aO aW aC
  rw [eq] at stop
  exact beyondH (L (L (⟨3, by decide⟩ : B))) stop
#print axioms contra_PLLH_GHOWC

theorem contra_PPDG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (D (P (P t)))) := by
  intro h
  let n := (S (D (P (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (D (P (⟨2, by decide⟩ : B))) stop
#print axioms contra_PPDG_GHMEWC

theorem contra_PPQG_GHMEWC : ¬ (∀ n t : B, G n t → H n t → M n t → E t → W t → C t → G n (Q (P (P t)))) := by
  intro h
  let n := (S (Q (P (⟨2, by decide⟩ : B))))
  obtain ⟨t, aG, aH, aM, aE, aW, aC⟩ := evenInput n
  have eq := viaI t aE
  have stop := h n t aG aH aM aE aW aC
  rw [eq] at stop
  exact beyondG (Q (P (⟨2, by decide⟩ : B))) stop
#print axioms contra_PPQG_GHMEWC

end ProofNodes
