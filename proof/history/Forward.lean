import Base
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem via_SSSG_G (n t : B) (hG0 : G n t) : G n (S (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  have hG3 : G n (S (S (S t))) := law_IG_H n (S (S (S t))) hH3
  exact hG3
#print axioms via_SSSG_G

theorem via_SSSG_H (n t : B) (hH0 : H n t) : G n (S (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  have hG3 : G n (S (S (S t))) := law_IG_H n (S (S (S t))) hH3
  exact hG3
#print axioms via_SSSG_H

theorem via_SSSG_M (n t : B) (hM0 : M n t) : G n (S (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  have hG3 : G n (S (S (S t))) := law_IG_H n (S (S (S t))) hH3
  exact hG3
#print axioms via_SSSG_M

theorem via_SSSG_X (n t : B) (hX0 : X n t) : G n (S (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  have hG3 : G n (S (S (S t))) := law_IG_H n (S (S (S t))) hH3
  exact hG3
#print axioms via_SSSG_X

theorem via_SSSH_G (n t : B) (hG0 : G n t) : H n (S (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSSH_G

theorem via_SSSH_H (n t : B) (hH0 : H n t) : H n (S (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSSH_H

theorem via_SSSH_M (n t : B) (hM0 : M n t) : H n (S (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSSH_M

theorem via_SSSH_X (n t : B) (hX0 : X n t) : H n (S (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (S (S (S t))) := law_SH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSSH_X

theorem via_SSSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (S (S t)) := add_SSM_GRE n t hG0 hR0 hE0
  have hX3 : X n (S (S (S t))) := law_SX_M n (S (S t)) hM2
  exact hX3
#print axioms via_SSSX_MR

theorem via_SSSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (S (S t))) := by
  have hM2 : M n (S (S t)) := add_SSM_GRE n t hG0 hR0 hE0
  have hX3 : X n (S (S (S t))) := law_SX_M n (S (S t)) hM2
  exact hX3
#print axioms via_SSSX_GRE

theorem via_SSSE_X (n t : B) (hX0 : X n t) : E (S (S (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hE3 : E (S (S (S t))) := law_SE_O n (S (S t)) hO2
  exact hE3
#print axioms via_SSSE_X

theorem via_SSSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (S (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hE3 : E (S (S (S t))) := law_SE_O n (S (S t)) hO2
  exact hE3
#print axioms via_SSSE_HR

theorem via_SSSE_O (n t : B) (hO0 : O t) : E (S (S (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hE3 : E (S (S (S t))) := law_SE_O n (S (S t)) hO2
  exact hE3
#print axioms via_SSSE_O

theorem via_SSSO_M (n t : B) (hM0 : M n t) : O (S (S (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  have hO3 : O (S (S (S t))) := law_SO_E n (S (S t)) hE2
  exact hO3
#print axioms via_SSSO_M

theorem via_SSSO_E (n t : B) (hE0 : E t) : O (S (S (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  have hO3 : O (S (S (S t))) := law_SO_E n (S (S t)) hE2
  exact hO3
#print axioms via_SSSO_E

theorem via_SSSC_X (n t : B) (hX0 : X n t) : C (S (S (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hC3 : C (S (S (S t))) := law_SC_O n (S (S t)) hO2
  exact hC3
#print axioms via_SSSC_X

theorem via_SSSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (S (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hC3 : C (S (S (S t))) := law_SC_O n (S (S t)) hO2
  exact hC3
#print axioms via_SSSC_HR

theorem via_SSSC_O (n t : B) (hO0 : O t) : C (S (S (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hC3 : C (S (S (S t))) := law_SC_O n (S (S t)) hO2
  exact hC3
#print axioms via_SSSC_O

theorem via_SSDG_G (n t : B) (hG0 : G n t) : G n (D (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  have hG3 : G n (D (S (S t))) := law_IG_H n (D (S (S t))) hH3
  exact hG3
#print axioms via_SSDG_G

theorem via_SSDG_H (n t : B) (hH0 : H n t) : G n (D (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  have hG3 : G n (D (S (S t))) := law_IG_H n (D (S (S t))) hH3
  exact hG3
#print axioms via_SSDG_H

theorem via_SSDG_M (n t : B) (hM0 : M n t) : G n (D (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  have hG3 : G n (D (S (S t))) := law_IG_H n (D (S (S t))) hH3
  exact hG3
#print axioms via_SSDG_M

theorem via_SSDG_X (n t : B) (hX0 : X n t) : G n (D (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  have hG3 : G n (D (S (S t))) := law_IG_H n (D (S (S t))) hH3
  exact hG3
#print axioms via_SSDG_X

theorem via_SSDH_G (n t : B) (hG0 : G n t) : H n (D (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSDH_G

theorem via_SSDH_H (n t : B) (hH0 : H n t) : H n (D (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSDH_H

theorem via_SSDH_M (n t : B) (hM0 : M n t) : H n (D (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSDH_M

theorem via_SSDH_X (n t : B) (hX0 : X n t) : H n (D (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (D (S (S t))) := law_DH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSDH_X

theorem via_SSDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (S (S t)) := add_SSM_GRE n t hG0 hR0 hE0
  have hM3 : M n (D (S (S t))) := law_DM_M n (S (S t)) hM2
  exact hM3
#print axioms via_SSDM_MR

theorem via_SSDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S (S t))) := by
  have hM2 : M n (S (S t)) := add_SSM_GRE n t hG0 hR0 hE0
  have hM3 : M n (D (S (S t))) := law_DM_M n (S (S t)) hM2
  exact hM3
#print axioms via_SSDM_GRE

theorem via_SSDE_nil (n t : B) : E (D (S (S t))) := by
  have hE3 : E (D (S (S t))) := law_DE_nil n (S (S t))
  exact hE3
#print axioms via_SSDE_nil

theorem via_SSDC_nil (n t : B) : C (D (S (S t))) := by
  have hC3 : C (D (S (S t))) := law_DC_nil n (S (S t))
  exact hC3
#print axioms via_SSDC_nil

theorem via_SSQG_G (n t : B) (hG0 : G n t) : G n (Q (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  have hG3 : G n (Q (S (S t))) := law_IG_H n (Q (S (S t))) hH3
  exact hG3
#print axioms via_SSQG_G

theorem via_SSQG_H (n t : B) (hH0 : H n t) : G n (Q (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  have hG3 : G n (Q (S (S t))) := law_IG_H n (Q (S (S t))) hH3
  exact hG3
#print axioms via_SSQG_H

theorem via_SSQG_M (n t : B) (hM0 : M n t) : G n (Q (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  have hG3 : G n (Q (S (S t))) := law_IG_H n (Q (S (S t))) hH3
  exact hG3
#print axioms via_SSQG_M

theorem via_SSQG_X (n t : B) (hX0 : X n t) : G n (Q (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  have hG3 : G n (Q (S (S t))) := law_IG_H n (Q (S (S t))) hH3
  exact hG3
#print axioms via_SSQG_X

theorem via_SSQH_G (n t : B) (hG0 : G n t) : H n (Q (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSQH_G

theorem via_SSQH_H (n t : B) (hH0 : H n t) : H n (Q (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSQH_H

theorem via_SSQH_M (n t : B) (hM0 : M n t) : H n (Q (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSQH_M

theorem via_SSQH_X (n t : B) (hX0 : X n t) : H n (Q (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hH3 : H n (Q (S (S t))) := law_QH_G n (S (S t)) hG2
  exact hH3
#print axioms via_SSQH_X

theorem via_SSQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (S (S t)) := add_SSM_GRE n t hG0 hR0 hE0
  have hM3 : M n (Q (S (S t))) := law_QM_M n (S (S t)) hM2
  exact hM3
#print axioms via_SSQM_MR

theorem via_SSQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (S (S t))) := by
  have hM2 : M n (S (S t)) := add_SSM_GRE n t hG0 hR0 hE0
  have hM3 : M n (Q (S (S t))) := law_QM_M n (S (S t)) hM2
  exact hM3
#print axioms via_SSQM_GRE

theorem via_SSQE_M (n t : B) (hM0 : M n t) : E (Q (S (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  have hE3 : E (Q (S (S t))) := law_QE_E n (S (S t)) hE2
  exact hE3
#print axioms via_SSQE_M

theorem via_SSQE_E (n t : B) (hE0 : E t) : E (Q (S (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  have hE3 : E (Q (S (S t))) := law_QE_E n (S (S t)) hE2
  exact hE3
#print axioms via_SSQE_E

theorem via_SSQO_X (n t : B) (hX0 : X n t) : O (Q (S (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hO3 : O (Q (S (S t))) := law_QO_O n (S (S t)) hO2
  exact hO3
#print axioms via_SSQO_X

theorem via_SSQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (S (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hO3 : O (Q (S (S t))) := law_QO_O n (S (S t)) hO2
  exact hO3
#print axioms via_SSQO_HR

theorem via_SSQO_O (n t : B) (hO0 : O t) : O (Q (S (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hO3 : O (Q (S (S t))) := law_QO_O n (S (S t)) hO2
  exact hO3
#print axioms via_SSQO_O

theorem via_SSQW_nil (n t : B) : W (Q (S (S t))) := by
  have hW3 : W (Q (S (S t))) := law_QW_nil n (S (S t))
  exact hW3
#print axioms via_SSQW_nil

theorem via_SSQC_nil (n t : B) : C (Q (S (S t))) := by
  have hW3 : W (Q (S (S t))) := law_QW_nil n (S (S t))
  have hC3 : C (Q (S (S t))) := law_IC_W n (Q (S (S t))) hW3
  exact hC3
#print axioms via_SSQC_nil

theorem via_SSFG_G (n t : B) (hG0 : G n t) : G n (F (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  have hG3 : G n (F (S (S t))) := law_IG_H n (F (S (S t))) hH3
  exact hG3
#print axioms via_SSFG_G

theorem via_SSFG_H (n t : B) (hH0 : H n t) : G n (F (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  have hG3 : G n (F (S (S t))) := law_IG_H n (F (S (S t))) hH3
  exact hG3
#print axioms via_SSFG_H

theorem via_SSFG_M (n t : B) (hM0 : M n t) : G n (F (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  have hG3 : G n (F (S (S t))) := law_IG_H n (F (S (S t))) hH3
  exact hG3
#print axioms via_SSFG_M

theorem via_SSFG_X (n t : B) (hX0 : X n t) : G n (F (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  have hG3 : G n (F (S (S t))) := law_IG_H n (F (S (S t))) hH3
  exact hG3
#print axioms via_SSFG_X

theorem via_SSFH_G (n t : B) (hG0 : G n t) : H n (F (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSFH_G

theorem via_SSFH_H (n t : B) (hH0 : H n t) : H n (F (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSFH_H

theorem via_SSFH_M (n t : B) (hM0 : M n t) : H n (F (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSFH_M

theorem via_SSFH_X (n t : B) (hX0 : X n t) : H n (F (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (F (S (S t))) := law_FH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSFH_X

theorem via_SSFM_G (n t : B) (hG0 : G n t) : M n (F (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (F (S (S t))) := law_FM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSFM_G

theorem via_SSFM_H (n t : B) (hH0 : H n t) : M n (F (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (F (S (S t))) := law_FM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSFM_H

theorem via_SSFM_M (n t : B) (hM0 : M n t) : M n (F (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (F (S (S t))) := law_FM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSFM_M

theorem via_SSFM_X (n t : B) (hX0 : X n t) : M n (F (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (F (S (S t))) := law_FM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSFM_X

theorem via_SSFE_nil (n t : B) : E (F (S (S t))) := by
  have hE3 : E (F (S (S t))) := law_FE_nil n (S (S t))
  exact hE3
#print axioms via_SSFE_nil

theorem via_SSFC_nil (n t : B) : C (F (S (S t))) := by
  have hC3 : C (F (S (S t))) := add_SFC_nil n (S t)
  exact hC3
#print axioms via_SSFC_nil

theorem via_SSLG_G (n t : B) (hG0 : G n t) : G n (L (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  have hG3 : G n (L (S (S t))) := law_IG_H n (L (S (S t))) hH3
  exact hG3
#print axioms via_SSLG_G

theorem via_SSLG_H (n t : B) (hH0 : H n t) : G n (L (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  have hG3 : G n (L (S (S t))) := law_IG_H n (L (S (S t))) hH3
  exact hG3
#print axioms via_SSLG_H

theorem via_SSLG_M (n t : B) (hM0 : M n t) : G n (L (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  have hG3 : G n (L (S (S t))) := law_IG_H n (L (S (S t))) hH3
  exact hG3
#print axioms via_SSLG_M

theorem via_SSLG_X (n t : B) (hX0 : X n t) : G n (L (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  have hG3 : G n (L (S (S t))) := law_IG_H n (L (S (S t))) hH3
  exact hG3
#print axioms via_SSLG_X

theorem via_SSLH_G (n t : B) (hG0 : G n t) : H n (L (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSLH_G

theorem via_SSLH_H (n t : B) (hH0 : H n t) : H n (L (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSLH_H

theorem via_SSLH_M (n t : B) (hM0 : M n t) : H n (L (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSLH_M

theorem via_SSLH_X (n t : B) (hX0 : X n t) : H n (L (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hH3 : H n (L (S (S t))) := law_LH_H n (S (S t)) hH2
  exact hH3
#print axioms via_SSLH_X

theorem via_SSLM_G (n t : B) (hG0 : G n t) : M n (L (S (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (L (S (S t))) := law_LM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSLM_G

theorem via_SSLM_H (n t : B) (hH0 : H n t) : M n (L (S (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (L (S (S t))) := law_LM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSLM_H

theorem via_SSLM_M (n t : B) (hM0 : M n t) : M n (L (S (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (L (S (S t))) := law_LM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSLM_M

theorem via_SSLM_X (n t : B) (hX0 : X n t) : M n (L (S (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (S (S t)) := law_SH_G n (S t) hG1
  have hG2 : G n (S (S t)) := law_IG_H n (S (S t)) hH2
  have hM3 : M n (L (S (S t))) := law_LM_G n (S (S t)) hG2
  exact hM3
#print axioms via_SSLM_X

theorem via_SSLE_nil (n t : B) : E (L (S (S t))) := by
  have hE3 : E (L (S (S t))) := law_LE_nil n (S (S t))
  exact hE3
#print axioms via_SSLE_nil

theorem via_SSLC_nil (n t : B) : C (L (S (S t))) := by
  have hC3 : C (L (S (S t))) := add_SLC_nil n (S t)
  exact hC3
#print axioms via_SSLC_nil

theorem via_SSPR_nil (n t : B) : R (P (S (S t))) := by
  have hR3 : R (P (S (S t))) := law_PR_nil n (S (S t))
  exact hR3
#print axioms via_SSPR_nil

theorem via_SSPE_M (n t : B) (hM0 : M n t) : E (P (S (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  have hE3 : E (P (S (S t))) := law_PE_E n (S (S t)) hE2
  exact hE3
#print axioms via_SSPE_M

theorem via_SSPE_E (n t : B) (hE0 : E t) : E (P (S (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hE2 : E (S (S t)) := law_SE_O n (S t) hO1
  have hE3 : E (P (S (S t))) := law_PE_E n (S (S t)) hE2
  exact hE3
#print axioms via_SSPE_E

theorem via_SSPO_X (n t : B) (hX0 : X n t) : O (P (S (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hO3 : O (P (S (S t))) := law_PO_O n (S (S t)) hO2
  exact hO3
#print axioms via_SSPO_X

theorem via_SSPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (S (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hO3 : O (P (S (S t))) := law_PO_O n (S (S t)) hO2
  exact hO3
#print axioms via_SSPO_HR

theorem via_SSPO_O (n t : B) (hO0 : O t) : O (P (S (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hO2 : O (S (S t)) := law_SO_E n (S t) hE1
  have hO3 : O (P (S (S t))) := law_PO_O n (S (S t)) hO2
  exact hO3
#print axioms via_SSPO_O

theorem via_SDSG_G (n t : B) (hG0 : G n t) : G n (S (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  have hG3 : G n (S (D (S t))) := law_IG_H n (S (D (S t))) hH3
  exact hG3
#print axioms via_SDSG_G

theorem via_SDSG_H (n t : B) (hH0 : H n t) : G n (S (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  have hG3 : G n (S (D (S t))) := law_IG_H n (S (D (S t))) hH3
  exact hG3
#print axioms via_SDSG_H

theorem via_SDSG_M (n t : B) (hM0 : M n t) : G n (S (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  have hG3 : G n (S (D (S t))) := law_IG_H n (S (D (S t))) hH3
  exact hG3
#print axioms via_SDSG_M

theorem via_SDSG_X (n t : B) (hX0 : X n t) : G n (S (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  have hG3 : G n (S (D (S t))) := law_IG_H n (S (D (S t))) hH3
  exact hG3
#print axioms via_SDSG_X

theorem via_SDSH_G (n t : B) (hG0 : G n t) : H n (S (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDSH_G

theorem via_SDSH_H (n t : B) (hH0 : H n t) : H n (S (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDSH_H

theorem via_SDSH_M (n t : B) (hM0 : M n t) : H n (S (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDSH_M

theorem via_SDSH_X (n t : B) (hX0 : X n t) : H n (S (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (S (D (S t))) := law_SH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDSH_X

theorem via_SDSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (D (S t)) := add_SDM_GRE n t hG0 hR0 hE0
  have hX3 : X n (S (D (S t))) := law_SX_M n (D (S t)) hM2
  exact hX3
#print axioms via_SDSX_MR

theorem via_SDSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (D (S t))) := by
  have hM2 : M n (D (S t)) := add_SDM_GRE n t hG0 hR0 hE0
  have hX3 : X n (S (D (S t))) := law_SX_M n (D (S t)) hM2
  exact hX3
#print axioms via_SDSX_GRE

theorem via_SDSO_nil (n t : B) : O (S (D (S t))) := by
  have hE2 : E (D (S t)) := law_DE_nil n (S t)
  have hO3 : O (S (D (S t))) := law_SO_E n (D (S t)) hE2
  exact hO3
#print axioms via_SDSO_nil

theorem via_SDDG_G (n t : B) (hG0 : G n t) : G n (D (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  have hG3 : G n (D (D (S t))) := law_IG_H n (D (D (S t))) hH3
  exact hG3
#print axioms via_SDDG_G

theorem via_SDDG_H (n t : B) (hH0 : H n t) : G n (D (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  have hG3 : G n (D (D (S t))) := law_IG_H n (D (D (S t))) hH3
  exact hG3
#print axioms via_SDDG_H

theorem via_SDDG_M (n t : B) (hM0 : M n t) : G n (D (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  have hG3 : G n (D (D (S t))) := law_IG_H n (D (D (S t))) hH3
  exact hG3
#print axioms via_SDDG_M

theorem via_SDDG_X (n t : B) (hX0 : X n t) : G n (D (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  have hG3 : G n (D (D (S t))) := law_IG_H n (D (D (S t))) hH3
  exact hG3
#print axioms via_SDDG_X

theorem via_SDDH_G (n t : B) (hG0 : G n t) : H n (D (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDDH_G

theorem via_SDDH_H (n t : B) (hH0 : H n t) : H n (D (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDDH_H

theorem via_SDDH_M (n t : B) (hM0 : M n t) : H n (D (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDDH_M

theorem via_SDDH_X (n t : B) (hX0 : X n t) : H n (D (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (D (D (S t))) := law_DH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDDH_X

theorem via_SDDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (D (S t)) := add_SDM_GRE n t hG0 hR0 hE0
  have hM3 : M n (D (D (S t))) := law_DM_M n (D (S t)) hM2
  exact hM3
#print axioms via_SDDM_MR

theorem via_SDDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (D (S t))) := by
  have hM2 : M n (D (S t)) := add_SDM_GRE n t hG0 hR0 hE0
  have hM3 : M n (D (D (S t))) := law_DM_M n (D (S t)) hM2
  exact hM3
#print axioms via_SDDM_GRE

theorem via_SDDE_nil (n t : B) : E (D (D (S t))) := by
  have hE3 : E (D (D (S t))) := law_DE_nil n (D (S t))
  exact hE3
#print axioms via_SDDE_nil

theorem via_SDDC_nil (n t : B) : C (D (D (S t))) := by
  have hC3 : C (D (D (S t))) := law_DC_nil n (D (S t))
  exact hC3
#print axioms via_SDDC_nil

theorem via_SDQG_G (n t : B) (hG0 : G n t) : G n (Q (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  have hG3 : G n (Q (D (S t))) := law_IG_H n (Q (D (S t))) hH3
  exact hG3
#print axioms via_SDQG_G

theorem via_SDQG_H (n t : B) (hH0 : H n t) : G n (Q (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  have hG3 : G n (Q (D (S t))) := law_IG_H n (Q (D (S t))) hH3
  exact hG3
#print axioms via_SDQG_H

theorem via_SDQG_M (n t : B) (hM0 : M n t) : G n (Q (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  have hG3 : G n (Q (D (S t))) := law_IG_H n (Q (D (S t))) hH3
  exact hG3
#print axioms via_SDQG_M

theorem via_SDQG_X (n t : B) (hX0 : X n t) : G n (Q (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  have hG3 : G n (Q (D (S t))) := law_IG_H n (Q (D (S t))) hH3
  exact hG3
#print axioms via_SDQG_X

theorem via_SDQH_G (n t : B) (hG0 : G n t) : H n (Q (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDQH_G

theorem via_SDQH_H (n t : B) (hH0 : H n t) : H n (Q (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDQH_H

theorem via_SDQH_M (n t : B) (hM0 : M n t) : H n (Q (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDQH_M

theorem via_SDQH_X (n t : B) (hX0 : X n t) : H n (Q (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hH3 : H n (Q (D (S t))) := law_QH_G n (D (S t)) hG2
  exact hH3
#print axioms via_SDQH_X

theorem via_SDQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (D (S t)) := add_SDM_GRE n t hG0 hR0 hE0
  have hM3 : M n (Q (D (S t))) := law_QM_M n (D (S t)) hM2
  exact hM3
#print axioms via_SDQM_MR

theorem via_SDQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (D (S t))) := by
  have hM2 : M n (D (S t)) := add_SDM_GRE n t hG0 hR0 hE0
  have hM3 : M n (Q (D (S t))) := law_QM_M n (D (S t)) hM2
  exact hM3
#print axioms via_SDQM_GRE

theorem via_SDQE_nil (n t : B) : E (Q (D (S t))) := by
  have hE2 : E (D (S t)) := law_DE_nil n (S t)
  have hE3 : E (Q (D (S t))) := law_QE_E n (D (S t)) hE2
  exact hE3
#print axioms via_SDQE_nil

theorem via_SDQW_nil (n t : B) : W (Q (D (S t))) := by
  have hW3 : W (Q (D (S t))) := law_QW_nil n (D (S t))
  exact hW3
#print axioms via_SDQW_nil

theorem via_SDQC_nil (n t : B) : C (Q (D (S t))) := by
  have hW3 : W (Q (D (S t))) := law_QW_nil n (D (S t))
  have hC3 : C (Q (D (S t))) := law_IC_W n (Q (D (S t))) hW3
  exact hC3
#print axioms via_SDQC_nil

theorem via_SDFG_G (n t : B) (hG0 : G n t) : G n (F (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  have hG3 : G n (F (D (S t))) := law_IG_H n (F (D (S t))) hH3
  exact hG3
#print axioms via_SDFG_G

theorem via_SDFG_H (n t : B) (hH0 : H n t) : G n (F (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  have hG3 : G n (F (D (S t))) := law_IG_H n (F (D (S t))) hH3
  exact hG3
#print axioms via_SDFG_H

theorem via_SDFG_M (n t : B) (hM0 : M n t) : G n (F (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  have hG3 : G n (F (D (S t))) := law_IG_H n (F (D (S t))) hH3
  exact hG3
#print axioms via_SDFG_M

theorem via_SDFG_X (n t : B) (hX0 : X n t) : G n (F (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  have hG3 : G n (F (D (S t))) := law_IG_H n (F (D (S t))) hH3
  exact hG3
#print axioms via_SDFG_X

theorem via_SDFH_G (n t : B) (hG0 : G n t) : H n (F (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDFH_G

theorem via_SDFH_H (n t : B) (hH0 : H n t) : H n (F (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDFH_H

theorem via_SDFH_M (n t : B) (hM0 : M n t) : H n (F (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDFH_M

theorem via_SDFH_X (n t : B) (hX0 : X n t) : H n (F (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (F (D (S t))) := law_FH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDFH_X

theorem via_SDFM_G (n t : B) (hG0 : G n t) : M n (F (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (F (D (S t))) := law_FM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDFM_G

theorem via_SDFM_H (n t : B) (hH0 : H n t) : M n (F (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (F (D (S t))) := law_FM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDFM_H

theorem via_SDFM_M (n t : B) (hM0 : M n t) : M n (F (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (F (D (S t))) := law_FM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDFM_M

theorem via_SDFM_X (n t : B) (hX0 : X n t) : M n (F (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (F (D (S t))) := law_FM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDFM_X

theorem via_SDFE_nil (n t : B) : E (F (D (S t))) := by
  have hE3 : E (F (D (S t))) := law_FE_nil n (D (S t))
  exact hE3
#print axioms via_SDFE_nil

theorem via_SDFC_nil (n t : B) : C (F (D (S t))) := by
  have hC2 : C (D (S t)) := law_DC_nil n (S t)
  have hC3 : C (F (D (S t))) := law_FC_C n (D (S t)) hC2
  exact hC3
#print axioms via_SDFC_nil

theorem via_SDLG_G (n t : B) (hG0 : G n t) : G n (L (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  have hG3 : G n (L (D (S t))) := law_IG_H n (L (D (S t))) hH3
  exact hG3
#print axioms via_SDLG_G

theorem via_SDLG_H (n t : B) (hH0 : H n t) : G n (L (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  have hG3 : G n (L (D (S t))) := law_IG_H n (L (D (S t))) hH3
  exact hG3
#print axioms via_SDLG_H

theorem via_SDLG_M (n t : B) (hM0 : M n t) : G n (L (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  have hG3 : G n (L (D (S t))) := law_IG_H n (L (D (S t))) hH3
  exact hG3
#print axioms via_SDLG_M

theorem via_SDLG_X (n t : B) (hX0 : X n t) : G n (L (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  have hG3 : G n (L (D (S t))) := law_IG_H n (L (D (S t))) hH3
  exact hG3
#print axioms via_SDLG_X

theorem via_SDLH_G (n t : B) (hG0 : G n t) : H n (L (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDLH_G

theorem via_SDLH_H (n t : B) (hH0 : H n t) : H n (L (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDLH_H

theorem via_SDLH_M (n t : B) (hM0 : M n t) : H n (L (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDLH_M

theorem via_SDLH_X (n t : B) (hX0 : X n t) : H n (L (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hH3 : H n (L (D (S t))) := law_LH_H n (D (S t)) hH2
  exact hH3
#print axioms via_SDLH_X

theorem via_SDLM_G (n t : B) (hG0 : G n t) : M n (L (D (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (L (D (S t))) := law_LM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDLM_G

theorem via_SDLM_H (n t : B) (hH0 : H n t) : M n (L (D (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (L (D (S t))) := law_LM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDLM_H

theorem via_SDLM_M (n t : B) (hM0 : M n t) : M n (L (D (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (L (D (S t))) := law_LM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDLM_M

theorem via_SDLM_X (n t : B) (hX0 : X n t) : M n (L (D (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (D (S t)) := law_DH_G n (S t) hG1
  have hG2 : G n (D (S t)) := law_IG_H n (D (S t)) hH2
  have hM3 : M n (L (D (S t))) := law_LM_G n (D (S t)) hG2
  exact hM3
#print axioms via_SDLM_X

theorem via_SDLE_nil (n t : B) : E (L (D (S t))) := by
  have hE3 : E (L (D (S t))) := law_LE_nil n (D (S t))
  exact hE3
#print axioms via_SDLE_nil

theorem via_SDLC_nil (n t : B) : C (L (D (S t))) := by
  have hC2 : C (D (S t)) := law_DC_nil n (S t)
  have hC3 : C (L (D (S t))) := law_LC_C n (D (S t)) hC2
  exact hC3
#print axioms via_SDLC_nil

theorem via_SDPR_nil (n t : B) : R (P (D (S t))) := by
  have hR3 : R (P (D (S t))) := law_PR_nil n (D (S t))
  exact hR3
#print axioms via_SDPR_nil

theorem via_SDPE_nil (n t : B) : E (P (D (S t))) := by
  have hE2 : E (D (S t)) := law_DE_nil n (S t)
  have hE3 : E (P (D (S t))) := law_PE_E n (D (S t)) hE2
  exact hE3
#print axioms via_SDPE_nil

theorem via_SQSG_G (n t : B) (hG0 : G n t) : G n (S (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  have hG3 : G n (S (Q (S t))) := law_IG_H n (S (Q (S t))) hH3
  exact hG3
#print axioms via_SQSG_G

theorem via_SQSG_H (n t : B) (hH0 : H n t) : G n (S (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  have hG3 : G n (S (Q (S t))) := law_IG_H n (S (Q (S t))) hH3
  exact hG3
#print axioms via_SQSG_H

theorem via_SQSG_M (n t : B) (hM0 : M n t) : G n (S (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  have hG3 : G n (S (Q (S t))) := law_IG_H n (S (Q (S t))) hH3
  exact hG3
#print axioms via_SQSG_M

theorem via_SQSG_X (n t : B) (hX0 : X n t) : G n (S (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  have hG3 : G n (S (Q (S t))) := law_IG_H n (S (Q (S t))) hH3
  exact hG3
#print axioms via_SQSG_X

theorem via_SQSH_G (n t : B) (hG0 : G n t) : H n (S (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQSH_G

theorem via_SQSH_H (n t : B) (hH0 : H n t) : H n (S (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQSH_H

theorem via_SQSH_M (n t : B) (hM0 : M n t) : H n (S (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQSH_M

theorem via_SQSH_X (n t : B) (hX0 : X n t) : H n (S (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (S (Q (S t))) := law_SH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQSH_X

theorem via_SQSE_M (n t : B) (hM0 : M n t) : E (S (Q (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hE3 : E (S (Q (S t))) := law_SE_O n (Q (S t)) hO2
  exact hE3
#print axioms via_SQSE_M

theorem via_SQSE_E (n t : B) (hE0 : E t) : E (S (Q (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hE3 : E (S (Q (S t))) := law_SE_O n (Q (S t)) hO2
  exact hE3
#print axioms via_SQSE_E

theorem via_SQSO_X (n t : B) (hX0 : X n t) : O (S (Q (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hO3 : O (S (Q (S t))) := law_SO_E n (Q (S t)) hE2
  exact hO3
#print axioms via_SQSO_X

theorem via_SQSO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (S (Q (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hO3 : O (S (Q (S t))) := law_SO_E n (Q (S t)) hE2
  exact hO3
#print axioms via_SQSO_HR

theorem via_SQSO_O (n t : B) (hO0 : O t) : O (S (Q (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hO3 : O (S (Q (S t))) := law_SO_E n (Q (S t)) hE2
  exact hO3
#print axioms via_SQSO_O

theorem via_SQSC_M (n t : B) (hM0 : M n t) : C (S (Q (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hC3 : C (S (Q (S t))) := law_SC_O n (Q (S t)) hO2
  exact hC3
#print axioms via_SQSC_M

theorem via_SQSC_E (n t : B) (hE0 : E t) : C (S (Q (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hC3 : C (S (Q (S t))) := law_SC_O n (Q (S t)) hO2
  exact hC3
#print axioms via_SQSC_E

theorem via_SQDG_G (n t : B) (hG0 : G n t) : G n (D (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  have hG3 : G n (D (Q (S t))) := law_IG_H n (D (Q (S t))) hH3
  exact hG3
#print axioms via_SQDG_G

theorem via_SQDG_H (n t : B) (hH0 : H n t) : G n (D (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  have hG3 : G n (D (Q (S t))) := law_IG_H n (D (Q (S t))) hH3
  exact hG3
#print axioms via_SQDG_H

theorem via_SQDG_M (n t : B) (hM0 : M n t) : G n (D (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  have hG3 : G n (D (Q (S t))) := law_IG_H n (D (Q (S t))) hH3
  exact hG3
#print axioms via_SQDG_M

theorem via_SQDG_X (n t : B) (hX0 : X n t) : G n (D (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  have hG3 : G n (D (Q (S t))) := law_IG_H n (D (Q (S t))) hH3
  exact hG3
#print axioms via_SQDG_X

theorem via_SQDH_G (n t : B) (hG0 : G n t) : H n (D (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQDH_G

theorem via_SQDH_H (n t : B) (hH0 : H n t) : H n (D (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQDH_H

theorem via_SQDH_M (n t : B) (hM0 : M n t) : H n (D (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQDH_M

theorem via_SQDH_X (n t : B) (hX0 : X n t) : H n (D (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (D (Q (S t))) := law_DH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQDH_X

theorem via_SQDE_nil (n t : B) : E (D (Q (S t))) := by
  have hE3 : E (D (Q (S t))) := law_DE_nil n (Q (S t))
  exact hE3
#print axioms via_SQDE_nil

theorem via_SQDC_nil (n t : B) : C (D (Q (S t))) := by
  have hC3 : C (D (Q (S t))) := law_DC_nil n (Q (S t))
  exact hC3
#print axioms via_SQDC_nil

theorem via_SQQG_G (n t : B) (hG0 : G n t) : G n (Q (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  have hG3 : G n (Q (Q (S t))) := law_IG_H n (Q (Q (S t))) hH3
  exact hG3
#print axioms via_SQQG_G

theorem via_SQQG_H (n t : B) (hH0 : H n t) : G n (Q (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  have hG3 : G n (Q (Q (S t))) := law_IG_H n (Q (Q (S t))) hH3
  exact hG3
#print axioms via_SQQG_H

theorem via_SQQG_M (n t : B) (hM0 : M n t) : G n (Q (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  have hG3 : G n (Q (Q (S t))) := law_IG_H n (Q (Q (S t))) hH3
  exact hG3
#print axioms via_SQQG_M

theorem via_SQQG_X (n t : B) (hX0 : X n t) : G n (Q (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  have hG3 : G n (Q (Q (S t))) := law_IG_H n (Q (Q (S t))) hH3
  exact hG3
#print axioms via_SQQG_X

theorem via_SQQH_G (n t : B) (hG0 : G n t) : H n (Q (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQQH_G

theorem via_SQQH_H (n t : B) (hH0 : H n t) : H n (Q (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQQH_H

theorem via_SQQH_M (n t : B) (hM0 : M n t) : H n (Q (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQQH_M

theorem via_SQQH_X (n t : B) (hX0 : X n t) : H n (Q (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hH3 : H n (Q (Q (S t))) := law_QH_G n (Q (S t)) hG2
  exact hH3
#print axioms via_SQQH_X

theorem via_SQQX_M (n t : B) (hM0 : M n t) : X n (Q (Q (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hX3 : X n (Q (Q (S t))) := law_QX_X n (Q (S t)) hX2
  exact hX3
#print axioms via_SQQX_M

theorem via_SQQX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (Q (Q (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hX3 : X n (Q (Q (S t))) := law_QX_X n (Q (S t)) hX2
  exact hX3
#print axioms via_SQQX_GRE

theorem via_SQQE_X (n t : B) (hX0 : X n t) : E (Q (Q (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hE3 : E (Q (Q (S t))) := law_QE_E n (Q (S t)) hE2
  exact hE3
#print axioms via_SQQE_X

theorem via_SQQE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (Q (Q (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hE3 : E (Q (Q (S t))) := law_QE_E n (Q (S t)) hE2
  exact hE3
#print axioms via_SQQE_HR

theorem via_SQQE_O (n t : B) (hO0 : O t) : E (Q (Q (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hE3 : E (Q (Q (S t))) := law_QE_E n (Q (S t)) hE2
  exact hE3
#print axioms via_SQQE_O

theorem via_SQQO_M (n t : B) (hM0 : M n t) : O (Q (Q (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hO3 : O (Q (Q (S t))) := law_QO_O n (Q (S t)) hO2
  exact hO3
#print axioms via_SQQO_M

theorem via_SQQO_E (n t : B) (hE0 : E t) : O (Q (Q (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hO3 : O (Q (Q (S t))) := law_QO_O n (Q (S t)) hO2
  exact hO3
#print axioms via_SQQO_E

theorem via_SQQW_nil (n t : B) : W (Q (Q (S t))) := by
  have hW3 : W (Q (Q (S t))) := law_QW_nil n (Q (S t))
  exact hW3
#print axioms via_SQQW_nil

theorem via_SQQC_nil (n t : B) : C (Q (Q (S t))) := by
  have hW3 : W (Q (Q (S t))) := law_QW_nil n (Q (S t))
  have hC3 : C (Q (Q (S t))) := law_IC_W n (Q (Q (S t))) hW3
  exact hC3
#print axioms via_SQQC_nil

theorem via_SQFG_G (n t : B) (hG0 : G n t) : G n (F (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  have hG3 : G n (F (Q (S t))) := law_IG_H n (F (Q (S t))) hH3
  exact hG3
#print axioms via_SQFG_G

theorem via_SQFG_H (n t : B) (hH0 : H n t) : G n (F (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  have hG3 : G n (F (Q (S t))) := law_IG_H n (F (Q (S t))) hH3
  exact hG3
#print axioms via_SQFG_H

theorem via_SQFG_M (n t : B) (hM0 : M n t) : G n (F (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  have hG3 : G n (F (Q (S t))) := law_IG_H n (F (Q (S t))) hH3
  exact hG3
#print axioms via_SQFG_M

theorem via_SQFG_X (n t : B) (hX0 : X n t) : G n (F (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  have hG3 : G n (F (Q (S t))) := law_IG_H n (F (Q (S t))) hH3
  exact hG3
#print axioms via_SQFG_X

theorem via_SQFH_G (n t : B) (hG0 : G n t) : H n (F (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQFH_G

theorem via_SQFH_H (n t : B) (hH0 : H n t) : H n (F (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQFH_H

theorem via_SQFH_M (n t : B) (hM0 : M n t) : H n (F (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQFH_M

theorem via_SQFH_X (n t : B) (hX0 : X n t) : H n (F (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (F (Q (S t))) := law_FH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQFH_X

theorem via_SQFM_G (n t : B) (hG0 : G n t) : M n (F (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (F (Q (S t))) := law_FM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQFM_G

theorem via_SQFM_H (n t : B) (hH0 : H n t) : M n (F (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (F (Q (S t))) := law_FM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQFM_H

theorem via_SQFM_M (n t : B) (hM0 : M n t) : M n (F (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (F (Q (S t))) := law_FM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQFM_M

theorem via_SQFM_X (n t : B) (hX0 : X n t) : M n (F (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (F (Q (S t))) := law_FM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQFM_X

theorem via_SQFE_nil (n t : B) : E (F (Q (S t))) := by
  have hE3 : E (F (Q (S t))) := law_FE_nil n (Q (S t))
  exact hE3
#print axioms via_SQFE_nil

theorem via_SQFC_nil (n t : B) : C (F (Q (S t))) := by
  have hW2 : W (Q (S t)) := law_QW_nil n (S t)
  have hC2 : C (Q (S t)) := law_IC_W n (Q (S t)) hW2
  have hC3 : C (F (Q (S t))) := law_FC_C n (Q (S t)) hC2
  exact hC3
#print axioms via_SQFC_nil

theorem via_SQLG_G (n t : B) (hG0 : G n t) : G n (L (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  have hG3 : G n (L (Q (S t))) := law_IG_H n (L (Q (S t))) hH3
  exact hG3
#print axioms via_SQLG_G

theorem via_SQLG_H (n t : B) (hH0 : H n t) : G n (L (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  have hG3 : G n (L (Q (S t))) := law_IG_H n (L (Q (S t))) hH3
  exact hG3
#print axioms via_SQLG_H

theorem via_SQLG_M (n t : B) (hM0 : M n t) : G n (L (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  have hG3 : G n (L (Q (S t))) := law_IG_H n (L (Q (S t))) hH3
  exact hG3
#print axioms via_SQLG_M

theorem via_SQLG_X (n t : B) (hX0 : X n t) : G n (L (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  have hG3 : G n (L (Q (S t))) := law_IG_H n (L (Q (S t))) hH3
  exact hG3
#print axioms via_SQLG_X

theorem via_SQLH_G (n t : B) (hG0 : G n t) : H n (L (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQLH_G

theorem via_SQLH_H (n t : B) (hH0 : H n t) : H n (L (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQLH_H

theorem via_SQLH_M (n t : B) (hM0 : M n t) : H n (L (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQLH_M

theorem via_SQLH_X (n t : B) (hX0 : X n t) : H n (L (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hH3 : H n (L (Q (S t))) := law_LH_H n (Q (S t)) hH2
  exact hH3
#print axioms via_SQLH_X

theorem via_SQLM_G (n t : B) (hG0 : G n t) : M n (L (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (L (Q (S t))) := law_LM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQLM_G

theorem via_SQLM_H (n t : B) (hH0 : H n t) : M n (L (Q (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (L (Q (S t))) := law_LM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQLM_H

theorem via_SQLM_M (n t : B) (hM0 : M n t) : M n (L (Q (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (L (Q (S t))) := law_LM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQLM_M

theorem via_SQLM_X (n t : B) (hX0 : X n t) : M n (L (Q (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hH2 : H n (Q (S t)) := law_QH_G n (S t) hG1
  have hG2 : G n (Q (S t)) := law_IG_H n (Q (S t)) hH2
  have hM3 : M n (L (Q (S t))) := law_LM_G n (Q (S t)) hG2
  exact hM3
#print axioms via_SQLM_X

theorem via_SQLE_nil (n t : B) : E (L (Q (S t))) := by
  have hE3 : E (L (Q (S t))) := law_LE_nil n (Q (S t))
  exact hE3
#print axioms via_SQLE_nil

theorem via_SQLC_nil (n t : B) : C (L (Q (S t))) := by
  have hW2 : W (Q (S t)) := law_QW_nil n (S t)
  have hC2 : C (Q (S t)) := law_IC_W n (Q (S t)) hW2
  have hC3 : C (L (Q (S t))) := law_LC_C n (Q (S t)) hC2
  exact hC3
#print axioms via_SQLC_nil

theorem via_SQPG_M (n t : B) (hM0 : M n t) : G n (P (Q (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hH3 : H n (P (Q (S t))) := law_PH_X n (Q (S t)) hX2
  have hG3 : G n (P (Q (S t))) := law_IG_H n (P (Q (S t))) hH3
  exact hG3
#print axioms via_SQPG_M

theorem via_SQPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (Q (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG3 : G n (P (Q (S t))) := add_QPG_GR n (S t) hG1 hR1
  exact hG3
#print axioms via_SQPG_GRE

theorem via_SQPH_M (n t : B) (hM0 : M n t) : H n (P (Q (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hH3 : H n (P (Q (S t))) := law_PH_X n (Q (S t)) hX2
  exact hH3
#print axioms via_SQPH_M

theorem via_SQPH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (P (Q (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hH3 : H n (P (Q (S t))) := law_PH_X n (Q (S t)) hX2
  exact hH3
#print axioms via_SQPH_GRE

theorem via_SQPX_M (n t : B) (hM0 : M n t) : X n (P (Q (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hH3 : H n (P (Q (S t))) := law_PH_X n (Q (S t)) hX2
  have hR3 : R (P (Q (S t))) := law_PR_nil n (Q (S t))
  have hX3 : X n (P (Q (S t))) := law_IX_HR n (P (Q (S t))) hH3 hR3
  exact hX3
#print axioms via_SQPX_M

theorem via_SQPX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (P (Q (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hX2 : X n (Q (S t)) := law_QX_X n (S t) hX1
  have hH3 : H n (P (Q (S t))) := law_PH_X n (Q (S t)) hX2
  have hR3 : R (P (Q (S t))) := law_PR_nil n (Q (S t))
  have hX3 : X n (P (Q (S t))) := law_IX_HR n (P (Q (S t))) hH3 hR3
  exact hX3
#print axioms via_SQPX_GRE

theorem via_SQPR_nil (n t : B) : R (P (Q (S t))) := by
  have hR3 : R (P (Q (S t))) := law_PR_nil n (Q (S t))
  exact hR3
#print axioms via_SQPR_nil

theorem via_SQPE_X (n t : B) (hX0 : X n t) : E (P (Q (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hE3 : E (P (Q (S t))) := law_PE_E n (Q (S t)) hE2
  exact hE3
#print axioms via_SQPE_X

theorem via_SQPE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (P (Q (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hE3 : E (P (Q (S t))) := law_PE_E n (Q (S t)) hE2
  exact hE3
#print axioms via_SQPE_HR

theorem via_SQPE_O (n t : B) (hO0 : O t) : E (P (Q (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (Q (S t)) := law_QE_E n (S t) hE1
  have hE3 : E (P (Q (S t))) := law_PE_E n (Q (S t)) hE2
  exact hE3
#print axioms via_SQPE_O

theorem via_SQPO_M (n t : B) (hM0 : M n t) : O (P (Q (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hO3 : O (P (Q (S t))) := law_PO_O n (Q (S t)) hO2
  exact hO3
#print axioms via_SQPO_M

theorem via_SQPO_E (n t : B) (hE0 : E t) : O (P (Q (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (Q (S t)) := law_QO_O n (S t) hO1
  have hO3 : O (P (Q (S t))) := law_PO_O n (Q (S t)) hO2
  exact hO3
#print axioms via_SQPO_E

theorem via_SFSG_G (n t : B) (hG0 : G n t) : G n (S (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  have hG3 : G n (S (F (S t))) := law_IG_H n (S (F (S t))) hH3
  exact hG3
#print axioms via_SFSG_G

theorem via_SFSG_H (n t : B) (hH0 : H n t) : G n (S (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  have hG3 : G n (S (F (S t))) := law_IG_H n (S (F (S t))) hH3
  exact hG3
#print axioms via_SFSG_H

theorem via_SFSG_M (n t : B) (hM0 : M n t) : G n (S (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  have hG3 : G n (S (F (S t))) := law_IG_H n (S (F (S t))) hH3
  exact hG3
#print axioms via_SFSG_M

theorem via_SFSG_X (n t : B) (hX0 : X n t) : G n (S (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  have hG3 : G n (S (F (S t))) := law_IG_H n (S (F (S t))) hH3
  exact hG3
#print axioms via_SFSG_X

theorem via_SFSH_G (n t : B) (hG0 : G n t) : H n (S (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFSH_G

theorem via_SFSH_H (n t : B) (hH0 : H n t) : H n (S (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFSH_H

theorem via_SFSH_M (n t : B) (hM0 : M n t) : H n (S (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFSH_M

theorem via_SFSH_X (n t : B) (hX0 : X n t) : H n (S (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (S (F (S t))) := law_SH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFSH_X

theorem via_SFSX_G (n t : B) (hG0 : G n t) : X n (S (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hX3 : X n (S (F (S t))) := law_SX_M n (F (S t)) hM2
  exact hX3
#print axioms via_SFSX_G

theorem via_SFSX_H (n t : B) (hH0 : H n t) : X n (S (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hX3 : X n (S (F (S t))) := law_SX_M n (F (S t)) hM2
  exact hX3
#print axioms via_SFSX_H

theorem via_SFSX_M (n t : B) (hM0 : M n t) : X n (S (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hX3 : X n (S (F (S t))) := law_SX_M n (F (S t)) hM2
  exact hX3
#print axioms via_SFSX_M

theorem via_SFSX_X (n t : B) (hX0 : X n t) : X n (S (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hX3 : X n (S (F (S t))) := law_SX_M n (F (S t)) hM2
  exact hX3
#print axioms via_SFSX_X

theorem via_SFSO_nil (n t : B) : O (S (F (S t))) := by
  have hE2 : E (F (S t)) := law_FE_nil n (S t)
  have hO3 : O (S (F (S t))) := law_SO_E n (F (S t)) hE2
  exact hO3
#print axioms via_SFSO_nil

theorem via_SFDG_G (n t : B) (hG0 : G n t) : G n (D (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  have hG3 : G n (D (F (S t))) := law_IG_H n (D (F (S t))) hH3
  exact hG3
#print axioms via_SFDG_G

theorem via_SFDG_H (n t : B) (hH0 : H n t) : G n (D (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  have hG3 : G n (D (F (S t))) := law_IG_H n (D (F (S t))) hH3
  exact hG3
#print axioms via_SFDG_H

theorem via_SFDG_M (n t : B) (hM0 : M n t) : G n (D (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  have hG3 : G n (D (F (S t))) := law_IG_H n (D (F (S t))) hH3
  exact hG3
#print axioms via_SFDG_M

theorem via_SFDG_X (n t : B) (hX0 : X n t) : G n (D (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  have hG3 : G n (D (F (S t))) := law_IG_H n (D (F (S t))) hH3
  exact hG3
#print axioms via_SFDG_X

theorem via_SFDH_G (n t : B) (hG0 : G n t) : H n (D (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFDH_G

theorem via_SFDH_H (n t : B) (hH0 : H n t) : H n (D (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFDH_H

theorem via_SFDH_M (n t : B) (hM0 : M n t) : H n (D (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFDH_M

theorem via_SFDH_X (n t : B) (hX0 : X n t) : H n (D (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (D (F (S t))) := law_DH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFDH_X

theorem via_SFDM_G (n t : B) (hG0 : G n t) : M n (D (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (D (F (S t))) := law_DM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFDM_G

theorem via_SFDM_H (n t : B) (hH0 : H n t) : M n (D (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (D (F (S t))) := law_DM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFDM_H

theorem via_SFDM_M (n t : B) (hM0 : M n t) : M n (D (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (D (F (S t))) := law_DM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFDM_M

theorem via_SFDM_X (n t : B) (hX0 : X n t) : M n (D (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (D (F (S t))) := law_DM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFDM_X

theorem via_SFDE_nil (n t : B) : E (D (F (S t))) := by
  have hE3 : E (D (F (S t))) := law_DE_nil n (F (S t))
  exact hE3
#print axioms via_SFDE_nil

theorem via_SFDC_nil (n t : B) : C (D (F (S t))) := by
  have hC3 : C (D (F (S t))) := law_DC_nil n (F (S t))
  exact hC3
#print axioms via_SFDC_nil

theorem via_SFQG_G (n t : B) (hG0 : G n t) : G n (Q (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  have hG3 : G n (Q (F (S t))) := law_IG_H n (Q (F (S t))) hH3
  exact hG3
#print axioms via_SFQG_G

theorem via_SFQG_H (n t : B) (hH0 : H n t) : G n (Q (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  have hG3 : G n (Q (F (S t))) := law_IG_H n (Q (F (S t))) hH3
  exact hG3
#print axioms via_SFQG_H

theorem via_SFQG_M (n t : B) (hM0 : M n t) : G n (Q (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  have hG3 : G n (Q (F (S t))) := law_IG_H n (Q (F (S t))) hH3
  exact hG3
#print axioms via_SFQG_M

theorem via_SFQG_X (n t : B) (hX0 : X n t) : G n (Q (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  have hG3 : G n (Q (F (S t))) := law_IG_H n (Q (F (S t))) hH3
  exact hG3
#print axioms via_SFQG_X

theorem via_SFQH_G (n t : B) (hG0 : G n t) : H n (Q (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFQH_G

theorem via_SFQH_H (n t : B) (hH0 : H n t) : H n (Q (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFQH_H

theorem via_SFQH_M (n t : B) (hM0 : M n t) : H n (Q (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFQH_M

theorem via_SFQH_X (n t : B) (hX0 : X n t) : H n (Q (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hH3 : H n (Q (F (S t))) := law_QH_G n (F (S t)) hG2
  exact hH3
#print axioms via_SFQH_X

theorem via_SFQM_G (n t : B) (hG0 : G n t) : M n (Q (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (Q (F (S t))) := law_QM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFQM_G

theorem via_SFQM_H (n t : B) (hH0 : H n t) : M n (Q (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (Q (F (S t))) := law_QM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFQM_H

theorem via_SFQM_M (n t : B) (hM0 : M n t) : M n (Q (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (Q (F (S t))) := law_QM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFQM_M

theorem via_SFQM_X (n t : B) (hX0 : X n t) : M n (Q (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (F (S t)) := law_FM_G n (S t) hG1
  have hM3 : M n (Q (F (S t))) := law_QM_M n (F (S t)) hM2
  exact hM3
#print axioms via_SFQM_X

theorem via_SFQE_nil (n t : B) : E (Q (F (S t))) := by
  have hE2 : E (F (S t)) := law_FE_nil n (S t)
  have hE3 : E (Q (F (S t))) := law_QE_E n (F (S t)) hE2
  exact hE3
#print axioms via_SFQE_nil

theorem via_SFQW_nil (n t : B) : W (Q (F (S t))) := by
  have hW3 : W (Q (F (S t))) := law_QW_nil n (F (S t))
  exact hW3
#print axioms via_SFQW_nil

theorem via_SFQC_nil (n t : B) : C (Q (F (S t))) := by
  have hW3 : W (Q (F (S t))) := law_QW_nil n (F (S t))
  have hC3 : C (Q (F (S t))) := law_IC_W n (Q (F (S t))) hW3
  exact hC3
#print axioms via_SFQC_nil

theorem via_SFFG_G (n t : B) (hG0 : G n t) : G n (F (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  have hG3 : G n (F (F (S t))) := law_IG_H n (F (F (S t))) hH3
  exact hG3
#print axioms via_SFFG_G

theorem via_SFFG_H (n t : B) (hH0 : H n t) : G n (F (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  have hG3 : G n (F (F (S t))) := law_IG_H n (F (F (S t))) hH3
  exact hG3
#print axioms via_SFFG_H

theorem via_SFFG_M (n t : B) (hM0 : M n t) : G n (F (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  have hG3 : G n (F (F (S t))) := law_IG_H n (F (F (S t))) hH3
  exact hG3
#print axioms via_SFFG_M

theorem via_SFFG_X (n t : B) (hX0 : X n t) : G n (F (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  have hG3 : G n (F (F (S t))) := law_IG_H n (F (F (S t))) hH3
  exact hG3
#print axioms via_SFFG_X

theorem via_SFFH_G (n t : B) (hG0 : G n t) : H n (F (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFFH_G

theorem via_SFFH_H (n t : B) (hH0 : H n t) : H n (F (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFFH_H

theorem via_SFFH_M (n t : B) (hM0 : M n t) : H n (F (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFFH_M

theorem via_SFFH_X (n t : B) (hX0 : X n t) : H n (F (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (F (F (S t))) := law_FH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFFH_X

theorem via_SFFM_G (n t : B) (hG0 : G n t) : M n (F (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (F (F (S t))) := law_FM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFFM_G

theorem via_SFFM_H (n t : B) (hH0 : H n t) : M n (F (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (F (F (S t))) := law_FM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFFM_H

theorem via_SFFM_M (n t : B) (hM0 : M n t) : M n (F (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (F (F (S t))) := law_FM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFFM_M

theorem via_SFFM_X (n t : B) (hX0 : X n t) : M n (F (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (F (F (S t))) := law_FM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFFM_X

theorem via_SFFE_nil (n t : B) : E (F (F (S t))) := by
  have hE3 : E (F (F (S t))) := law_FE_nil n (F (S t))
  exact hE3
#print axioms via_SFFE_nil

theorem via_SFFC_nil (n t : B) : C (F (F (S t))) := by
  have hC2 : C (F (S t)) := add_SFC_nil n t
  have hC3 : C (F (F (S t))) := law_FC_C n (F (S t)) hC2
  exact hC3
#print axioms via_SFFC_nil

theorem via_SFLG_G (n t : B) (hG0 : G n t) : G n (L (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  have hG3 : G n (L (F (S t))) := law_IG_H n (L (F (S t))) hH3
  exact hG3
#print axioms via_SFLG_G

theorem via_SFLG_H (n t : B) (hH0 : H n t) : G n (L (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  have hG3 : G n (L (F (S t))) := law_IG_H n (L (F (S t))) hH3
  exact hG3
#print axioms via_SFLG_H

theorem via_SFLG_M (n t : B) (hM0 : M n t) : G n (L (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  have hG3 : G n (L (F (S t))) := law_IG_H n (L (F (S t))) hH3
  exact hG3
#print axioms via_SFLG_M

theorem via_SFLG_X (n t : B) (hX0 : X n t) : G n (L (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  have hG3 : G n (L (F (S t))) := law_IG_H n (L (F (S t))) hH3
  exact hG3
#print axioms via_SFLG_X

theorem via_SFLH_G (n t : B) (hG0 : G n t) : H n (L (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFLH_G

theorem via_SFLH_H (n t : B) (hH0 : H n t) : H n (L (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFLH_H

theorem via_SFLH_M (n t : B) (hM0 : M n t) : H n (L (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFLH_M

theorem via_SFLH_X (n t : B) (hX0 : X n t) : H n (L (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hH3 : H n (L (F (S t))) := law_LH_H n (F (S t)) hH2
  exact hH3
#print axioms via_SFLH_X

theorem via_SFLM_G (n t : B) (hG0 : G n t) : M n (L (F (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (L (F (S t))) := law_LM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFLM_G

theorem via_SFLM_H (n t : B) (hH0 : H n t) : M n (L (F (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (L (F (S t))) := law_LM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFLM_H

theorem via_SFLM_M (n t : B) (hM0 : M n t) : M n (L (F (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (L (F (S t))) := law_LM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFLM_M

theorem via_SFLM_X (n t : B) (hX0 : X n t) : M n (L (F (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (F (S t)) := law_FH_H n (S t) hH1
  have hG2 : G n (F (S t)) := law_IG_H n (F (S t)) hH2
  have hM3 : M n (L (F (S t))) := law_LM_G n (F (S t)) hG2
  exact hM3
#print axioms via_SFLM_X

theorem via_SFLE_nil (n t : B) : E (L (F (S t))) := by
  have hE3 : E (L (F (S t))) := law_LE_nil n (F (S t))
  exact hE3
#print axioms via_SFLE_nil

theorem via_SFLC_nil (n t : B) : C (L (F (S t))) := by
  have hC2 : C (F (S t)) := add_SFC_nil n t
  have hC3 : C (L (F (S t))) := law_LC_C n (F (S t)) hC2
  exact hC3
#print axioms via_SFLC_nil

theorem via_SFPR_nil (n t : B) : R (P (F (S t))) := by
  have hR3 : R (P (F (S t))) := law_PR_nil n (F (S t))
  exact hR3
#print axioms via_SFPR_nil

theorem via_SFPE_nil (n t : B) : E (P (F (S t))) := by
  have hE2 : E (F (S t)) := law_FE_nil n (S t)
  have hE3 : E (P (F (S t))) := law_PE_E n (F (S t)) hE2
  exact hE3
#print axioms via_SFPE_nil

theorem via_SLSG_G (n t : B) (hG0 : G n t) : G n (S (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  have hG3 : G n (S (L (S t))) := law_IG_H n (S (L (S t))) hH3
  exact hG3
#print axioms via_SLSG_G

theorem via_SLSG_H (n t : B) (hH0 : H n t) : G n (S (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  have hG3 : G n (S (L (S t))) := law_IG_H n (S (L (S t))) hH3
  exact hG3
#print axioms via_SLSG_H

theorem via_SLSG_M (n t : B) (hM0 : M n t) : G n (S (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  have hG3 : G n (S (L (S t))) := law_IG_H n (S (L (S t))) hH3
  exact hG3
#print axioms via_SLSG_M

theorem via_SLSG_X (n t : B) (hX0 : X n t) : G n (S (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  have hG3 : G n (S (L (S t))) := law_IG_H n (S (L (S t))) hH3
  exact hG3
#print axioms via_SLSG_X

theorem via_SLSH_G (n t : B) (hG0 : G n t) : H n (S (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLSH_G

theorem via_SLSH_H (n t : B) (hH0 : H n t) : H n (S (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLSH_H

theorem via_SLSH_M (n t : B) (hM0 : M n t) : H n (S (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLSH_M

theorem via_SLSH_X (n t : B) (hX0 : X n t) : H n (S (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (S (L (S t))) := law_SH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLSH_X

theorem via_SLSX_G (n t : B) (hG0 : G n t) : X n (S (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hX3 : X n (S (L (S t))) := law_SX_M n (L (S t)) hM2
  exact hX3
#print axioms via_SLSX_G

theorem via_SLSX_H (n t : B) (hH0 : H n t) : X n (S (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hX3 : X n (S (L (S t))) := law_SX_M n (L (S t)) hM2
  exact hX3
#print axioms via_SLSX_H

theorem via_SLSX_M (n t : B) (hM0 : M n t) : X n (S (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hX3 : X n (S (L (S t))) := law_SX_M n (L (S t)) hM2
  exact hX3
#print axioms via_SLSX_M

theorem via_SLSX_X (n t : B) (hX0 : X n t) : X n (S (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hX3 : X n (S (L (S t))) := law_SX_M n (L (S t)) hM2
  exact hX3
#print axioms via_SLSX_X

theorem via_SLSO_nil (n t : B) : O (S (L (S t))) := by
  have hE2 : E (L (S t)) := law_LE_nil n (S t)
  have hO3 : O (S (L (S t))) := law_SO_E n (L (S t)) hE2
  exact hO3
#print axioms via_SLSO_nil

theorem via_SLDG_G (n t : B) (hG0 : G n t) : G n (D (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  have hG3 : G n (D (L (S t))) := law_IG_H n (D (L (S t))) hH3
  exact hG3
#print axioms via_SLDG_G

theorem via_SLDG_H (n t : B) (hH0 : H n t) : G n (D (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  have hG3 : G n (D (L (S t))) := law_IG_H n (D (L (S t))) hH3
  exact hG3
#print axioms via_SLDG_H

theorem via_SLDG_M (n t : B) (hM0 : M n t) : G n (D (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  have hG3 : G n (D (L (S t))) := law_IG_H n (D (L (S t))) hH3
  exact hG3
#print axioms via_SLDG_M

theorem via_SLDG_X (n t : B) (hX0 : X n t) : G n (D (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  have hG3 : G n (D (L (S t))) := law_IG_H n (D (L (S t))) hH3
  exact hG3
#print axioms via_SLDG_X

theorem via_SLDH_G (n t : B) (hG0 : G n t) : H n (D (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLDH_G

theorem via_SLDH_H (n t : B) (hH0 : H n t) : H n (D (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLDH_H

theorem via_SLDH_M (n t : B) (hM0 : M n t) : H n (D (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLDH_M

theorem via_SLDH_X (n t : B) (hX0 : X n t) : H n (D (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (D (L (S t))) := law_DH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLDH_X

theorem via_SLDM_G (n t : B) (hG0 : G n t) : M n (D (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (D (L (S t))) := law_DM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLDM_G

theorem via_SLDM_H (n t : B) (hH0 : H n t) : M n (D (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (D (L (S t))) := law_DM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLDM_H

theorem via_SLDM_M (n t : B) (hM0 : M n t) : M n (D (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (D (L (S t))) := law_DM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLDM_M

theorem via_SLDM_X (n t : B) (hX0 : X n t) : M n (D (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (D (L (S t))) := law_DM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLDM_X

theorem via_SLDE_nil (n t : B) : E (D (L (S t))) := by
  have hE3 : E (D (L (S t))) := law_DE_nil n (L (S t))
  exact hE3
#print axioms via_SLDE_nil

theorem via_SLDC_nil (n t : B) : C (D (L (S t))) := by
  have hC3 : C (D (L (S t))) := law_DC_nil n (L (S t))
  exact hC3
#print axioms via_SLDC_nil

theorem via_SLQG_G (n t : B) (hG0 : G n t) : G n (Q (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  have hG3 : G n (Q (L (S t))) := law_IG_H n (Q (L (S t))) hH3
  exact hG3
#print axioms via_SLQG_G

theorem via_SLQG_H (n t : B) (hH0 : H n t) : G n (Q (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  have hG3 : G n (Q (L (S t))) := law_IG_H n (Q (L (S t))) hH3
  exact hG3
#print axioms via_SLQG_H

theorem via_SLQG_M (n t : B) (hM0 : M n t) : G n (Q (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  have hG3 : G n (Q (L (S t))) := law_IG_H n (Q (L (S t))) hH3
  exact hG3
#print axioms via_SLQG_M

theorem via_SLQG_X (n t : B) (hX0 : X n t) : G n (Q (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  have hG3 : G n (Q (L (S t))) := law_IG_H n (Q (L (S t))) hH3
  exact hG3
#print axioms via_SLQG_X

theorem via_SLQH_G (n t : B) (hG0 : G n t) : H n (Q (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLQH_G

theorem via_SLQH_H (n t : B) (hH0 : H n t) : H n (Q (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLQH_H

theorem via_SLQH_M (n t : B) (hM0 : M n t) : H n (Q (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLQH_M

theorem via_SLQH_X (n t : B) (hX0 : X n t) : H n (Q (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hH3 : H n (Q (L (S t))) := law_QH_G n (L (S t)) hG2
  exact hH3
#print axioms via_SLQH_X

theorem via_SLQM_G (n t : B) (hG0 : G n t) : M n (Q (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (Q (L (S t))) := law_QM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLQM_G

theorem via_SLQM_H (n t : B) (hH0 : H n t) : M n (Q (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (Q (L (S t))) := law_QM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLQM_H

theorem via_SLQM_M (n t : B) (hM0 : M n t) : M n (Q (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (Q (L (S t))) := law_QM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLQM_M

theorem via_SLQM_X (n t : B) (hX0 : X n t) : M n (Q (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hM2 : M n (L (S t)) := law_LM_G n (S t) hG1
  have hM3 : M n (Q (L (S t))) := law_QM_M n (L (S t)) hM2
  exact hM3
#print axioms via_SLQM_X

theorem via_SLQE_nil (n t : B) : E (Q (L (S t))) := by
  have hE2 : E (L (S t)) := law_LE_nil n (S t)
  have hE3 : E (Q (L (S t))) := law_QE_E n (L (S t)) hE2
  exact hE3
#print axioms via_SLQE_nil

theorem via_SLQW_nil (n t : B) : W (Q (L (S t))) := by
  have hW3 : W (Q (L (S t))) := law_QW_nil n (L (S t))
  exact hW3
#print axioms via_SLQW_nil

theorem via_SLQC_nil (n t : B) : C (Q (L (S t))) := by
  have hW3 : W (Q (L (S t))) := law_QW_nil n (L (S t))
  have hC3 : C (Q (L (S t))) := law_IC_W n (Q (L (S t))) hW3
  exact hC3
#print axioms via_SLQC_nil

theorem via_SLFG_G (n t : B) (hG0 : G n t) : G n (F (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  have hG3 : G n (F (L (S t))) := law_IG_H n (F (L (S t))) hH3
  exact hG3
#print axioms via_SLFG_G

theorem via_SLFG_H (n t : B) (hH0 : H n t) : G n (F (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  have hG3 : G n (F (L (S t))) := law_IG_H n (F (L (S t))) hH3
  exact hG3
#print axioms via_SLFG_H

theorem via_SLFG_M (n t : B) (hM0 : M n t) : G n (F (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  have hG3 : G n (F (L (S t))) := law_IG_H n (F (L (S t))) hH3
  exact hG3
#print axioms via_SLFG_M

theorem via_SLFG_X (n t : B) (hX0 : X n t) : G n (F (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  have hG3 : G n (F (L (S t))) := law_IG_H n (F (L (S t))) hH3
  exact hG3
#print axioms via_SLFG_X

theorem via_SLFH_G (n t : B) (hG0 : G n t) : H n (F (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLFH_G

theorem via_SLFH_H (n t : B) (hH0 : H n t) : H n (F (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLFH_H

theorem via_SLFH_M (n t : B) (hM0 : M n t) : H n (F (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLFH_M

theorem via_SLFH_X (n t : B) (hX0 : X n t) : H n (F (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (F (L (S t))) := law_FH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLFH_X

theorem via_SLFM_G (n t : B) (hG0 : G n t) : M n (F (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (F (L (S t))) := law_FM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLFM_G

theorem via_SLFM_H (n t : B) (hH0 : H n t) : M n (F (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (F (L (S t))) := law_FM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLFM_H

theorem via_SLFM_M (n t : B) (hM0 : M n t) : M n (F (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (F (L (S t))) := law_FM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLFM_M

theorem via_SLFM_X (n t : B) (hX0 : X n t) : M n (F (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (F (L (S t))) := law_FM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLFM_X

theorem via_SLFE_nil (n t : B) : E (F (L (S t))) := by
  have hE3 : E (F (L (S t))) := law_FE_nil n (L (S t))
  exact hE3
#print axioms via_SLFE_nil

theorem via_SLFC_nil (n t : B) : C (F (L (S t))) := by
  have hC2 : C (L (S t)) := add_SLC_nil n t
  have hC3 : C (F (L (S t))) := law_FC_C n (L (S t)) hC2
  exact hC3
#print axioms via_SLFC_nil

theorem via_SLLG_G (n t : B) (hG0 : G n t) : G n (L (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  have hG3 : G n (L (L (S t))) := law_IG_H n (L (L (S t))) hH3
  exact hG3
#print axioms via_SLLG_G

theorem via_SLLG_H (n t : B) (hH0 : H n t) : G n (L (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  have hG3 : G n (L (L (S t))) := law_IG_H n (L (L (S t))) hH3
  exact hG3
#print axioms via_SLLG_H

theorem via_SLLG_M (n t : B) (hM0 : M n t) : G n (L (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  have hG3 : G n (L (L (S t))) := law_IG_H n (L (L (S t))) hH3
  exact hG3
#print axioms via_SLLG_M

theorem via_SLLG_X (n t : B) (hX0 : X n t) : G n (L (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  have hG3 : G n (L (L (S t))) := law_IG_H n (L (L (S t))) hH3
  exact hG3
#print axioms via_SLLG_X

theorem via_SLLH_G (n t : B) (hG0 : G n t) : H n (L (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLLH_G

theorem via_SLLH_H (n t : B) (hH0 : H n t) : H n (L (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLLH_H

theorem via_SLLH_M (n t : B) (hM0 : M n t) : H n (L (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLLH_M

theorem via_SLLH_X (n t : B) (hX0 : X n t) : H n (L (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hH3 : H n (L (L (S t))) := law_LH_H n (L (S t)) hH2
  exact hH3
#print axioms via_SLLH_X

theorem via_SLLM_G (n t : B) (hG0 : G n t) : M n (L (L (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (L (L (S t))) := law_LM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLLM_G

theorem via_SLLM_H (n t : B) (hH0 : H n t) : M n (L (L (S t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (L (L (S t))) := law_LM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLLM_H

theorem via_SLLM_M (n t : B) (hM0 : M n t) : M n (L (L (S t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (L (L (S t))) := law_LM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLLM_M

theorem via_SLLM_X (n t : B) (hX0 : X n t) : M n (L (L (S t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hH2 : H n (L (S t)) := law_LH_H n (S t) hH1
  have hG2 : G n (L (S t)) := law_IG_H n (L (S t)) hH2
  have hM3 : M n (L (L (S t))) := law_LM_G n (L (S t)) hG2
  exact hM3
#print axioms via_SLLM_X

theorem via_SLLE_nil (n t : B) : E (L (L (S t))) := by
  have hE3 : E (L (L (S t))) := law_LE_nil n (L (S t))
  exact hE3
#print axioms via_SLLE_nil

theorem via_SLLC_nil (n t : B) : C (L (L (S t))) := by
  have hC2 : C (L (S t)) := add_SLC_nil n t
  have hC3 : C (L (L (S t))) := law_LC_C n (L (S t)) hC2
  exact hC3
#print axioms via_SLLC_nil

theorem via_SLPR_nil (n t : B) : R (P (L (S t))) := by
  have hR3 : R (P (L (S t))) := law_PR_nil n (L (S t))
  exact hR3
#print axioms via_SLPR_nil

theorem via_SLPE_nil (n t : B) : E (P (L (S t))) := by
  have hE2 : E (L (S t)) := law_LE_nil n (S t)
  have hE3 : E (P (L (S t))) := law_PE_E n (L (S t)) hE2
  exact hE3
#print axioms via_SLPE_nil

theorem via_SPSG_M (n t : B) (hM0 : M n t) : G n (S (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hH3 : H n (S (P (S t))) := law_SH_G n (P (S t)) hG2
  have hG3 : G n (S (P (S t))) := law_IG_H n (S (P (S t))) hH3
  exact hG3
#print axioms via_SPSG_M

theorem via_SPSG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (S (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hH3 : H n (S (P (S t))) := law_SH_G n (P (S t)) hG2
  have hG3 : G n (S (P (S t))) := law_IG_H n (S (P (S t))) hH3
  exact hG3
#print axioms via_SPSG_GRE

theorem via_SPSH_M (n t : B) (hM0 : M n t) : H n (S (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hH3 : H n (S (P (S t))) := law_SH_G n (P (S t)) hG2
  exact hH3
#print axioms via_SPSH_M

theorem via_SPSH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (S (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hH3 : H n (S (P (S t))) := law_SH_G n (P (S t)) hG2
  exact hH3
#print axioms via_SPSH_GRE

theorem via_SPSR_X (n t : B) (hX0 : X n t) : R (S (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (S (P (S t))) := law_SR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPSR_X

theorem via_SPSR_HR (n t : B) (hH0 : H n t) (hR0 : R t) : R (S (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (S (P (S t))) := law_SR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPSR_HR

theorem via_SPSR_O (n t : B) (hO0 : O t) : R (S (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (S (P (S t))) := law_SR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPSR_O

theorem via_SPSE_M (n t : B) (hM0 : M n t) : E (S (P (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hE3 : E (S (P (S t))) := law_SE_O n (P (S t)) hO2
  exact hE3
#print axioms via_SPSE_M

theorem via_SPSE_E (n t : B) (hE0 : E t) : E (S (P (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hE3 : E (S (P (S t))) := law_SE_O n (P (S t)) hO2
  exact hE3
#print axioms via_SPSE_E

theorem via_SPSO_X (n t : B) (hX0 : X n t) : O (S (P (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hO3 : O (S (P (S t))) := law_SO_E n (P (S t)) hE2
  exact hO3
#print axioms via_SPSO_X

theorem via_SPSO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (S (P (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hO3 : O (S (P (S t))) := law_SO_E n (P (S t)) hE2
  exact hO3
#print axioms via_SPSO_HR

theorem via_SPSO_O (n t : B) (hO0 : O t) : O (S (P (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hO3 : O (S (P (S t))) := law_SO_E n (P (S t)) hE2
  exact hO3
#print axioms via_SPSO_O

theorem via_SPSC_M (n t : B) (hM0 : M n t) : C (S (P (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hC3 : C (S (P (S t))) := law_SC_O n (P (S t)) hO2
  exact hC3
#print axioms via_SPSC_M

theorem via_SPSC_E (n t : B) (hE0 : E t) : C (S (P (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hC3 : C (S (P (S t))) := law_SC_O n (P (S t)) hO2
  exact hC3
#print axioms via_SPSC_E

theorem via_SPDG_M (n t : B) (hM0 : M n t) : G n (D (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hH3 : H n (D (P (S t))) := law_DH_G n (P (S t)) hG2
  have hG3 : G n (D (P (S t))) := law_IG_H n (D (P (S t))) hH3
  exact hG3
#print axioms via_SPDG_M

theorem via_SPDG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (D (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hH3 : H n (D (P (S t))) := law_DH_G n (P (S t)) hG2
  have hG3 : G n (D (P (S t))) := law_IG_H n (D (P (S t))) hH3
  exact hG3
#print axioms via_SPDG_GRE

theorem via_SPDH_M (n t : B) (hM0 : M n t) : H n (D (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hH3 : H n (D (P (S t))) := law_DH_G n (P (S t)) hG2
  exact hH3
#print axioms via_SPDH_M

theorem via_SPDH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (D (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hH3 : H n (D (P (S t))) := law_DH_G n (P (S t)) hG2
  exact hH3
#print axioms via_SPDH_GRE

theorem via_SPDE_nil (n t : B) : E (D (P (S t))) := by
  have hE3 : E (D (P (S t))) := law_DE_nil n (P (S t))
  exact hE3
#print axioms via_SPDE_nil

theorem via_SPDW_X (n t : B) (hX0 : X n t) : W (D (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hW3 : W (D (P (S t))) := law_DW_RE n (P (S t)) hR2 hE2
  exact hW3
#print axioms via_SPDW_X

theorem via_SPDW_HR (n t : B) (hH0 : H n t) (hR0 : R t) : W (D (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hW3 : W (D (P (S t))) := law_DW_RE n (P (S t)) hR2 hE2
  exact hW3
#print axioms via_SPDW_HR

theorem via_SPDW_O (n t : B) (hO0 : O t) : W (D (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hW3 : W (D (P (S t))) := law_DW_RE n (P (S t)) hR2 hE2
  exact hW3
#print axioms via_SPDW_O

theorem via_SPDC_nil (n t : B) : C (D (P (S t))) := by
  have hC3 : C (D (P (S t))) := law_DC_nil n (P (S t))
  exact hC3
#print axioms via_SPDC_nil

theorem via_SPQG_M (n t : B) (hM0 : M n t) : G n (Q (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hH3 : H n (Q (P (S t))) := law_QH_G n (P (S t)) hG2
  have hG3 : G n (Q (P (S t))) := law_IG_H n (Q (P (S t))) hH3
  exact hG3
#print axioms via_SPQG_M

theorem via_SPQG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (Q (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hH3 : H n (Q (P (S t))) := law_QH_G n (P (S t)) hG2
  have hG3 : G n (Q (P (S t))) := law_IG_H n (Q (P (S t))) hH3
  exact hG3
#print axioms via_SPQG_GRE

theorem via_SPQH_M (n t : B) (hM0 : M n t) : H n (Q (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hH3 : H n (Q (P (S t))) := law_QH_G n (P (S t)) hG2
  exact hH3
#print axioms via_SPQH_M

theorem via_SPQH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (Q (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hH3 : H n (Q (P (S t))) := law_QH_G n (P (S t)) hG2
  exact hH3
#print axioms via_SPQH_GRE

theorem via_SPQX_M (n t : B) (hM0 : M n t) : X n (Q (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  have hX3 : X n (Q (P (S t))) := law_QX_X n (P (S t)) hX2
  exact hX3
#print axioms via_SPQX_M

theorem via_SPQX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (Q (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  have hX3 : X n (Q (P (S t))) := law_QX_X n (P (S t)) hX2
  exact hX3
#print axioms via_SPQX_GRE

theorem via_SPQE_X (n t : B) (hX0 : X n t) : E (Q (P (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hE3 : E (Q (P (S t))) := law_QE_E n (P (S t)) hE2
  exact hE3
#print axioms via_SPQE_X

theorem via_SPQE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (Q (P (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hE3 : E (Q (P (S t))) := law_QE_E n (P (S t)) hE2
  exact hE3
#print axioms via_SPQE_HR

theorem via_SPQE_O (n t : B) (hO0 : O t) : E (Q (P (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hE3 : E (Q (P (S t))) := law_QE_E n (P (S t)) hE2
  exact hE3
#print axioms via_SPQE_O

theorem via_SPQO_M (n t : B) (hM0 : M n t) : O (Q (P (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hO3 : O (Q (P (S t))) := law_QO_O n (P (S t)) hO2
  exact hO3
#print axioms via_SPQO_M

theorem via_SPQO_E (n t : B) (hE0 : E t) : O (Q (P (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hO3 : O (Q (P (S t))) := law_QO_O n (P (S t)) hO2
  exact hO3
#print axioms via_SPQO_E

theorem via_SPQW_nil (n t : B) : W (Q (P (S t))) := by
  have hW3 : W (Q (P (S t))) := law_QW_nil n (P (S t))
  exact hW3
#print axioms via_SPQW_nil

theorem via_SPQC_nil (n t : B) : C (Q (P (S t))) := by
  have hW3 : W (Q (P (S t))) := law_QW_nil n (P (S t))
  have hC3 : C (Q (P (S t))) := law_IC_W n (Q (P (S t))) hW3
  exact hC3
#print axioms via_SPQC_nil

theorem via_SPFG_M (n t : B) (hM0 : M n t) : G n (F (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (F (P (S t))) := law_FH_H n (P (S t)) hH2
  have hG3 : G n (F (P (S t))) := law_IG_H n (F (P (S t))) hH3
  exact hG3
#print axioms via_SPFG_M

theorem via_SPFG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (F (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (F (P (S t))) := law_FH_H n (P (S t)) hH2
  have hG3 : G n (F (P (S t))) := law_IG_H n (F (P (S t))) hH3
  exact hG3
#print axioms via_SPFG_GRE

theorem via_SPFH_M (n t : B) (hM0 : M n t) : H n (F (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (F (P (S t))) := law_FH_H n (P (S t)) hH2
  exact hH3
#print axioms via_SPFH_M

theorem via_SPFH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (F (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (F (P (S t))) := law_FH_H n (P (S t)) hH2
  exact hH3
#print axioms via_SPFH_GRE

theorem via_SPFM_M (n t : B) (hM0 : M n t) : M n (F (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hM3 : M n (F (P (S t))) := law_FM_G n (P (S t)) hG2
  exact hM3
#print axioms via_SPFM_M

theorem via_SPFM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (F (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hM3 : M n (F (P (S t))) := law_FM_G n (P (S t)) hG2
  exact hM3
#print axioms via_SPFM_GRE

theorem via_SPFR_X (n t : B) (hX0 : X n t) : R (F (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (F (P (S t))) := law_FR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPFR_X

theorem via_SPFR_HR (n t : B) (hH0 : H n t) (hR0 : R t) : R (F (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (F (P (S t))) := law_FR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPFR_HR

theorem via_SPFR_O (n t : B) (hO0 : O t) : R (F (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (F (P (S t))) := law_FR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPFR_O

theorem via_SPFE_nil (n t : B) : E (F (P (S t))) := by
  have hE3 : E (F (P (S t))) := law_FE_nil n (P (S t))
  exact hE3
#print axioms via_SPFE_nil

theorem via_SPFC_M (n t : B) (hM0 : M n t) : C (F (P (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hC3 : C (F (P (S t))) := law_FC_O n (P (S t)) hO2
  exact hC3
#print axioms via_SPFC_M

theorem via_SPFC_E (n t : B) (hE0 : E t) : C (F (P (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hC3 : C (F (P (S t))) := law_FC_O n (P (S t)) hO2
  exact hC3
#print axioms via_SPFC_E

theorem via_SPLG_M (n t : B) (hM0 : M n t) : G n (L (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (L (P (S t))) := law_LH_H n (P (S t)) hH2
  have hG3 : G n (L (P (S t))) := law_IG_H n (L (P (S t))) hH3
  exact hG3
#print axioms via_SPLG_M

theorem via_SPLG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (L (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (L (P (S t))) := law_LH_H n (P (S t)) hH2
  have hG3 : G n (L (P (S t))) := law_IG_H n (L (P (S t))) hH3
  exact hG3
#print axioms via_SPLG_GRE

theorem via_SPLH_M (n t : B) (hM0 : M n t) : H n (L (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (L (P (S t))) := law_LH_H n (P (S t)) hH2
  exact hH3
#print axioms via_SPLH_M

theorem via_SPLH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (L (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hH3 : H n (L (P (S t))) := law_LH_H n (P (S t)) hH2
  exact hH3
#print axioms via_SPLH_GRE

theorem via_SPLM_M (n t : B) (hM0 : M n t) : M n (L (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hM3 : M n (L (P (S t))) := law_LM_G n (P (S t)) hG2
  exact hM3
#print axioms via_SPLM_M

theorem via_SPLM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (L (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hM3 : M n (L (P (S t))) := law_LM_G n (P (S t)) hG2
  exact hM3
#print axioms via_SPLM_GRE

theorem via_SPLR_X (n t : B) (hX0 : X n t) : R (L (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (L (P (S t))) := law_LR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPLR_X

theorem via_SPLR_HR (n t : B) (hH0 : H n t) (hR0 : R t) : R (L (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (L (P (S t))) := law_LR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPLR_HR

theorem via_SPLR_O (n t : B) (hO0 : O t) : R (L (P (S t))) := by
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hR3 : R (L (P (S t))) := law_LR_RE n (P (S t)) hR2 hE2
  exact hR3
#print axioms via_SPLR_O

theorem via_SPLE_nil (n t : B) : E (L (P (S t))) := by
  have hE3 : E (L (P (S t))) := law_LE_nil n (P (S t))
  exact hE3
#print axioms via_SPLE_nil

theorem via_SPLC_M (n t : B) (hM0 : M n t) : C (L (P (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hC3 : C (L (P (S t))) := law_LC_O n (P (S t)) hO2
  exact hC3
#print axioms via_SPLC_M

theorem via_SPLC_E (n t : B) (hE0 : E t) : C (L (P (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hC3 : C (L (P (S t))) := law_LC_O n (P (S t)) hO2
  exact hC3
#print axioms via_SPLC_E

theorem via_SPPG_M (n t : B) (hM0 : M n t) : G n (P (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hG2 : G n (P (S t)) := law_IG_H n (P (S t)) hH2
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hG3 : G n (P (P (S t))) := law_PG_GR n (P (S t)) hG2 hR2
  exact hG3
#print axioms via_SPPG_M

theorem via_SPPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (P (S t))) := by
  have hH1 : H n (S t) := law_SH_G n t hG0
  have hG1 : G n (S t) := law_IG_H n (S t) hH1
  have hR1 : R (S t) := law_SR_RE n t hR0 hE0
  have hG2 : G n (P (S t)) := law_PG_GR n (S t) hG1 hR1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hG3 : G n (P (P (S t))) := law_PG_GR n (P (S t)) hG2 hR2
  exact hG3
#print axioms via_SPPG_GRE

theorem via_SPPH_M (n t : B) (hM0 : M n t) : H n (P (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  have hH3 : H n (P (P (S t))) := law_PH_X n (P (S t)) hX2
  exact hH3
#print axioms via_SPPH_M

theorem via_SPPH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (P (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  have hH3 : H n (P (P (S t))) := law_PH_X n (P (S t)) hX2
  exact hH3
#print axioms via_SPPH_GRE

theorem via_SPPX_M (n t : B) (hM0 : M n t) : X n (P (P (S t))) := by
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  have hH3 : H n (P (P (S t))) := law_PH_X n (P (S t)) hX2
  have hR3 : R (P (P (S t))) := law_PR_nil n (P (S t))
  have hX3 : X n (P (P (S t))) := law_IX_HR n (P (P (S t))) hH3 hR3
  exact hX3
#print axioms via_SPPX_M

theorem via_SPPX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (P (P (S t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hX1 : X n (S t) := law_SX_M n t hM0
  have hH2 : H n (P (S t)) := law_PH_X n (S t) hX1
  have hR2 : R (P (S t)) := law_PR_nil n (S t)
  have hX2 : X n (P (S t)) := law_IX_HR n (P (S t)) hH2 hR2
  have hH3 : H n (P (P (S t))) := law_PH_X n (P (S t)) hX2
  have hR3 : R (P (P (S t))) := law_PR_nil n (P (S t))
  have hX3 : X n (P (P (S t))) := law_IX_HR n (P (P (S t))) hH3 hR3
  exact hX3
#print axioms via_SPPX_GRE

theorem via_SPPR_nil (n t : B) : R (P (P (S t))) := by
  have hR3 : R (P (P (S t))) := law_PR_nil n (P (S t))
  exact hR3
#print axioms via_SPPR_nil

theorem via_SPPE_X (n t : B) (hX0 : X n t) : E (P (P (S t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hE3 : E (P (P (S t))) := law_PE_E n (P (S t)) hE2
  exact hE3
#print axioms via_SPPE_X

theorem via_SPPE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (P (P (S t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hE3 : E (P (P (S t))) := law_PE_E n (P (S t)) hE2
  exact hE3
#print axioms via_SPPE_HR

theorem via_SPPE_O (n t : B) (hO0 : O t) : E (P (P (S t))) := by
  have hE1 : E (S t) := law_SE_O n t hO0
  have hE2 : E (P (S t)) := law_PE_E n (S t) hE1
  have hE3 : E (P (P (S t))) := law_PE_E n (P (S t)) hE2
  exact hE3
#print axioms via_SPPE_O

theorem via_SPPO_M (n t : B) (hM0 : M n t) : O (P (P (S t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hO3 : O (P (P (S t))) := law_PO_O n (P (S t)) hO2
  exact hO3
#print axioms via_SPPO_M

theorem via_SPPO_E (n t : B) (hE0 : E t) : O (P (P (S t))) := by
  have hO1 : O (S t) := law_SO_E n t hE0
  have hO2 : O (P (S t)) := law_PO_O n (S t) hO1
  have hO3 : O (P (P (S t))) := law_PO_O n (P (S t)) hO2
  exact hO3
#print axioms via_SPPO_E

theorem via_DSSG_G (n t : B) (hG0 : G n t) : G n (S (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  have hG3 : G n (S (S (D t))) := law_IG_H n (S (S (D t))) hH3
  exact hG3
#print axioms via_DSSG_G

theorem via_DSSG_H (n t : B) (hH0 : H n t) : G n (S (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  have hG3 : G n (S (S (D t))) := law_IG_H n (S (S (D t))) hH3
  exact hG3
#print axioms via_DSSG_H

theorem via_DSSG_M (n t : B) (hM0 : M n t) : G n (S (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  have hG3 : G n (S (S (D t))) := law_IG_H n (S (S (D t))) hH3
  exact hG3
#print axioms via_DSSG_M

theorem via_DSSG_X (n t : B) (hX0 : X n t) : G n (S (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  have hG3 : G n (S (S (D t))) := law_IG_H n (S (S (D t))) hH3
  exact hG3
#print axioms via_DSSG_X

theorem via_DSSH_G (n t : B) (hG0 : G n t) : H n (S (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSSH_G

theorem via_DSSH_H (n t : B) (hH0 : H n t) : H n (S (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSSH_H

theorem via_DSSH_M (n t : B) (hM0 : M n t) : H n (S (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSSH_M

theorem via_DSSH_X (n t : B) (hX0 : X n t) : H n (S (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (S (S (D t))) := law_SH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSSH_X

theorem via_DSSE_nil (n t : B) : E (S (S (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  have hE3 : E (S (S (D t))) := law_SE_O n (S (D t)) hO2
  exact hE3
#print axioms via_DSSE_nil

theorem via_DSSC_nil (n t : B) : C (S (S (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  have hC3 : C (S (S (D t))) := law_SC_O n (S (D t)) hO2
  exact hC3
#print axioms via_DSSC_nil

theorem via_DSDG_G (n t : B) (hG0 : G n t) : G n (D (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  have hG3 : G n (D (S (D t))) := law_IG_H n (D (S (D t))) hH3
  exact hG3
#print axioms via_DSDG_G

theorem via_DSDG_H (n t : B) (hH0 : H n t) : G n (D (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  have hG3 : G n (D (S (D t))) := law_IG_H n (D (S (D t))) hH3
  exact hG3
#print axioms via_DSDG_H

theorem via_DSDG_M (n t : B) (hM0 : M n t) : G n (D (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  have hG3 : G n (D (S (D t))) := law_IG_H n (D (S (D t))) hH3
  exact hG3
#print axioms via_DSDG_M

theorem via_DSDG_X (n t : B) (hX0 : X n t) : G n (D (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  have hG3 : G n (D (S (D t))) := law_IG_H n (D (S (D t))) hH3
  exact hG3
#print axioms via_DSDG_X

theorem via_DSDH_G (n t : B) (hG0 : G n t) : H n (D (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSDH_G

theorem via_DSDH_H (n t : B) (hH0 : H n t) : H n (D (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSDH_H

theorem via_DSDH_M (n t : B) (hM0 : M n t) : H n (D (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSDH_M

theorem via_DSDH_X (n t : B) (hX0 : X n t) : H n (D (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (D (S (D t))) := law_DH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSDH_X

theorem via_DSDE_nil (n t : B) : E (D (S (D t))) := by
  have hE3 : E (D (S (D t))) := law_DE_nil n (S (D t))
  exact hE3
#print axioms via_DSDE_nil

theorem via_DSDC_nil (n t : B) : C (D (S (D t))) := by
  have hC3 : C (D (S (D t))) := law_DC_nil n (S (D t))
  exact hC3
#print axioms via_DSDC_nil

theorem via_DSQG_G (n t : B) (hG0 : G n t) : G n (Q (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  have hG3 : G n (Q (S (D t))) := law_IG_H n (Q (S (D t))) hH3
  exact hG3
#print axioms via_DSQG_G

theorem via_DSQG_H (n t : B) (hH0 : H n t) : G n (Q (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  have hG3 : G n (Q (S (D t))) := law_IG_H n (Q (S (D t))) hH3
  exact hG3
#print axioms via_DSQG_H

theorem via_DSQG_M (n t : B) (hM0 : M n t) : G n (Q (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  have hG3 : G n (Q (S (D t))) := law_IG_H n (Q (S (D t))) hH3
  exact hG3
#print axioms via_DSQG_M

theorem via_DSQG_X (n t : B) (hX0 : X n t) : G n (Q (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  have hG3 : G n (Q (S (D t))) := law_IG_H n (Q (S (D t))) hH3
  exact hG3
#print axioms via_DSQG_X

theorem via_DSQH_G (n t : B) (hG0 : G n t) : H n (Q (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSQH_G

theorem via_DSQH_H (n t : B) (hH0 : H n t) : H n (Q (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSQH_H

theorem via_DSQH_M (n t : B) (hM0 : M n t) : H n (Q (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSQH_M

theorem via_DSQH_X (n t : B) (hX0 : X n t) : H n (Q (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hH3 : H n (Q (S (D t))) := law_QH_G n (S (D t)) hG2
  exact hH3
#print axioms via_DSQH_X

theorem via_DSQX_M (n t : B) (hM0 : M n t) : X n (Q (S (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hX3 : X n (Q (S (D t))) := law_QX_X n (S (D t)) hX2
  exact hX3
#print axioms via_DSQX_M

theorem via_DSQX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (Q (S (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hX3 : X n (Q (S (D t))) := law_QX_X n (S (D t)) hX2
  exact hX3
#print axioms via_DSQX_GRE

theorem via_DSQO_nil (n t : B) : O (Q (S (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  have hO3 : O (Q (S (D t))) := law_QO_O n (S (D t)) hO2
  exact hO3
#print axioms via_DSQO_nil

theorem via_DSQW_nil (n t : B) : W (Q (S (D t))) := by
  have hW3 : W (Q (S (D t))) := law_QW_nil n (S (D t))
  exact hW3
#print axioms via_DSQW_nil

theorem via_DSQC_nil (n t : B) : C (Q (S (D t))) := by
  have hW3 : W (Q (S (D t))) := law_QW_nil n (S (D t))
  have hC3 : C (Q (S (D t))) := law_IC_W n (Q (S (D t))) hW3
  exact hC3
#print axioms via_DSQC_nil

theorem via_DSFG_G (n t : B) (hG0 : G n t) : G n (F (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  have hG3 : G n (F (S (D t))) := law_IG_H n (F (S (D t))) hH3
  exact hG3
#print axioms via_DSFG_G

theorem via_DSFG_H (n t : B) (hH0 : H n t) : G n (F (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  have hG3 : G n (F (S (D t))) := law_IG_H n (F (S (D t))) hH3
  exact hG3
#print axioms via_DSFG_H

theorem via_DSFG_M (n t : B) (hM0 : M n t) : G n (F (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  have hG3 : G n (F (S (D t))) := law_IG_H n (F (S (D t))) hH3
  exact hG3
#print axioms via_DSFG_M

theorem via_DSFG_X (n t : B) (hX0 : X n t) : G n (F (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  have hG3 : G n (F (S (D t))) := law_IG_H n (F (S (D t))) hH3
  exact hG3
#print axioms via_DSFG_X

theorem via_DSFH_G (n t : B) (hG0 : G n t) : H n (F (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSFH_G

theorem via_DSFH_H (n t : B) (hH0 : H n t) : H n (F (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSFH_H

theorem via_DSFH_M (n t : B) (hM0 : M n t) : H n (F (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSFH_M

theorem via_DSFH_X (n t : B) (hX0 : X n t) : H n (F (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (F (S (D t))) := law_FH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSFH_X

theorem via_DSFM_G (n t : B) (hG0 : G n t) : M n (F (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (F (S (D t))) := law_FM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSFM_G

theorem via_DSFM_H (n t : B) (hH0 : H n t) : M n (F (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (F (S (D t))) := law_FM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSFM_H

theorem via_DSFM_M (n t : B) (hM0 : M n t) : M n (F (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (F (S (D t))) := law_FM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSFM_M

theorem via_DSFM_X (n t : B) (hX0 : X n t) : M n (F (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (F (S (D t))) := law_FM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSFM_X

theorem via_DSFE_nil (n t : B) : E (F (S (D t))) := by
  have hE3 : E (F (S (D t))) := law_FE_nil n (S (D t))
  exact hE3
#print axioms via_DSFE_nil

theorem via_DSFC_nil (n t : B) : C (F (S (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  have hC3 : C (F (S (D t))) := law_FC_O n (S (D t)) hO2
  exact hC3
#print axioms via_DSFC_nil

theorem via_DSLG_G (n t : B) (hG0 : G n t) : G n (L (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  have hG3 : G n (L (S (D t))) := law_IG_H n (L (S (D t))) hH3
  exact hG3
#print axioms via_DSLG_G

theorem via_DSLG_H (n t : B) (hH0 : H n t) : G n (L (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  have hG3 : G n (L (S (D t))) := law_IG_H n (L (S (D t))) hH3
  exact hG3
#print axioms via_DSLG_H

theorem via_DSLG_M (n t : B) (hM0 : M n t) : G n (L (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  have hG3 : G n (L (S (D t))) := law_IG_H n (L (S (D t))) hH3
  exact hG3
#print axioms via_DSLG_M

theorem via_DSLG_X (n t : B) (hX0 : X n t) : G n (L (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  have hG3 : G n (L (S (D t))) := law_IG_H n (L (S (D t))) hH3
  exact hG3
#print axioms via_DSLG_X

theorem via_DSLH_G (n t : B) (hG0 : G n t) : H n (L (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSLH_G

theorem via_DSLH_H (n t : B) (hH0 : H n t) : H n (L (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSLH_H

theorem via_DSLH_M (n t : B) (hM0 : M n t) : H n (L (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSLH_M

theorem via_DSLH_X (n t : B) (hX0 : X n t) : H n (L (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hH3 : H n (L (S (D t))) := law_LH_H n (S (D t)) hH2
  exact hH3
#print axioms via_DSLH_X

theorem via_DSLM_G (n t : B) (hG0 : G n t) : M n (L (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (L (S (D t))) := law_LM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSLM_G

theorem via_DSLM_H (n t : B) (hH0 : H n t) : M n (L (S (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (L (S (D t))) := law_LM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSLM_H

theorem via_DSLM_M (n t : B) (hM0 : M n t) : M n (L (S (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (L (S (D t))) := law_LM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSLM_M

theorem via_DSLM_X (n t : B) (hX0 : X n t) : M n (L (S (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hM3 : M n (L (S (D t))) := law_LM_G n (S (D t)) hG2
  exact hM3
#print axioms via_DSLM_X

theorem via_DSLE_nil (n t : B) : E (L (S (D t))) := by
  have hE3 : E (L (S (D t))) := law_LE_nil n (S (D t))
  exact hE3
#print axioms via_DSLE_nil

theorem via_DSLC_nil (n t : B) : C (L (S (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  have hC3 : C (L (S (D t))) := law_LC_O n (S (D t)) hO2
  exact hC3
#print axioms via_DSLC_nil

theorem via_DSPG_M (n t : B) (hM0 : M n t) : G n (P (S (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hH3 : H n (P (S (D t))) := law_PH_X n (S (D t)) hX2
  have hG3 : G n (P (S (D t))) := law_IG_H n (P (S (D t))) hH3
  exact hG3
#print axioms via_DSPG_M

theorem via_DSPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (S (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (S (D t)) := law_SH_G n (D t) hG1
  have hG2 : G n (S (D t)) := law_IG_H n (S (D t)) hH2
  have hR2 : R (S (D t)) := add_DSR_RE n t hR0 hE0
  have hG3 : G n (P (S (D t))) := law_PG_GR n (S (D t)) hG2 hR2
  exact hG3
#print axioms via_DSPG_GRE

theorem via_DSPH_M (n t : B) (hM0 : M n t) : H n (P (S (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hH3 : H n (P (S (D t))) := law_PH_X n (S (D t)) hX2
  exact hH3
#print axioms via_DSPH_M

theorem via_DSPH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (P (S (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hH3 : H n (P (S (D t))) := law_PH_X n (S (D t)) hX2
  exact hH3
#print axioms via_DSPH_GRE

theorem via_DSPX_M (n t : B) (hM0 : M n t) : X n (P (S (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hH3 : H n (P (S (D t))) := law_PH_X n (S (D t)) hX2
  have hR3 : R (P (S (D t))) := law_PR_nil n (S (D t))
  have hX3 : X n (P (S (D t))) := law_IX_HR n (P (S (D t))) hH3 hR3
  exact hX3
#print axioms via_DSPX_M

theorem via_DSPX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (P (S (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hX2 : X n (S (D t)) := law_SX_M n (D t) hM1
  have hH3 : H n (P (S (D t))) := law_PH_X n (S (D t)) hX2
  have hR3 : R (P (S (D t))) := law_PR_nil n (S (D t))
  have hX3 : X n (P (S (D t))) := law_IX_HR n (P (S (D t))) hH3 hR3
  exact hX3
#print axioms via_DSPX_GRE

theorem via_DSPR_nil (n t : B) : R (P (S (D t))) := by
  have hR3 : R (P (S (D t))) := law_PR_nil n (S (D t))
  exact hR3
#print axioms via_DSPR_nil

theorem via_DSPO_nil (n t : B) : O (P (S (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hO2 : O (S (D t)) := law_SO_E n (D t) hE1
  have hO3 : O (P (S (D t))) := law_PO_O n (S (D t)) hO2
  exact hO3
#print axioms via_DSPO_nil

theorem via_DDSG_G (n t : B) (hG0 : G n t) : G n (S (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  have hG3 : G n (S (D (D t))) := law_IG_H n (S (D (D t))) hH3
  exact hG3
#print axioms via_DDSG_G

theorem via_DDSG_H (n t : B) (hH0 : H n t) : G n (S (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  have hG3 : G n (S (D (D t))) := law_IG_H n (S (D (D t))) hH3
  exact hG3
#print axioms via_DDSG_H

theorem via_DDSG_M (n t : B) (hM0 : M n t) : G n (S (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  have hG3 : G n (S (D (D t))) := law_IG_H n (S (D (D t))) hH3
  exact hG3
#print axioms via_DDSG_M

theorem via_DDSG_X (n t : B) (hX0 : X n t) : G n (S (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  have hG3 : G n (S (D (D t))) := law_IG_H n (S (D (D t))) hH3
  exact hG3
#print axioms via_DDSG_X

theorem via_DDSH_G (n t : B) (hG0 : G n t) : H n (S (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDSH_G

theorem via_DDSH_H (n t : B) (hH0 : H n t) : H n (S (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDSH_H

theorem via_DDSH_M (n t : B) (hM0 : M n t) : H n (S (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDSH_M

theorem via_DDSH_X (n t : B) (hX0 : X n t) : H n (S (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (S (D (D t))) := law_SH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDSH_X

theorem via_DDSX_M (n t : B) (hM0 : M n t) : X n (S (D (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  have hX3 : X n (S (D (D t))) := law_SX_M n (D (D t)) hM2
  exact hX3
#print axioms via_DDSX_M

theorem via_DDSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (D (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  have hX3 : X n (S (D (D t))) := law_SX_M n (D (D t)) hM2
  exact hX3
#print axioms via_DDSX_GRE

theorem via_DDSO_nil (n t : B) : O (S (D (D t))) := by
  have hE2 : E (D (D t)) := law_DE_nil n (D t)
  have hO3 : O (S (D (D t))) := law_SO_E n (D (D t)) hE2
  exact hO3
#print axioms via_DDSO_nil

theorem via_DDDG_G (n t : B) (hG0 : G n t) : G n (D (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  have hG3 : G n (D (D (D t))) := law_IG_H n (D (D (D t))) hH3
  exact hG3
#print axioms via_DDDG_G

theorem via_DDDG_H (n t : B) (hH0 : H n t) : G n (D (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  have hG3 : G n (D (D (D t))) := law_IG_H n (D (D (D t))) hH3
  exact hG3
#print axioms via_DDDG_H

theorem via_DDDG_M (n t : B) (hM0 : M n t) : G n (D (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  have hG3 : G n (D (D (D t))) := law_IG_H n (D (D (D t))) hH3
  exact hG3
#print axioms via_DDDG_M

theorem via_DDDG_X (n t : B) (hX0 : X n t) : G n (D (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  have hG3 : G n (D (D (D t))) := law_IG_H n (D (D (D t))) hH3
  exact hG3
#print axioms via_DDDG_X

theorem via_DDDH_G (n t : B) (hG0 : G n t) : H n (D (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDDH_G

theorem via_DDDH_H (n t : B) (hH0 : H n t) : H n (D (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDDH_H

theorem via_DDDH_M (n t : B) (hM0 : M n t) : H n (D (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDDH_M

theorem via_DDDH_X (n t : B) (hX0 : X n t) : H n (D (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (D (D (D t))) := law_DH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDDH_X

theorem via_DDDM_M (n t : B) (hM0 : M n t) : M n (D (D (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  have hM3 : M n (D (D (D t))) := law_DM_M n (D (D t)) hM2
  exact hM3
#print axioms via_DDDM_M

theorem via_DDDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (D (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  have hM3 : M n (D (D (D t))) := law_DM_M n (D (D t)) hM2
  exact hM3
#print axioms via_DDDM_GRE

theorem via_DDDE_nil (n t : B) : E (D (D (D t))) := by
  have hE3 : E (D (D (D t))) := law_DE_nil n (D (D t))
  exact hE3
#print axioms via_DDDE_nil

theorem via_DDDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (D (D t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hW1 : W (D t) := law_DW_RE n t hR0 hE0
  have hW3 : W (D (D (D t))) := add_DDW_W n (D t) hW1
  exact hW3
#print axioms via_DDDW_MR

theorem via_DDDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (D (D t))) := by
  have hW1 : W (D t) := law_DW_RE n t hR0 hE0
  have hW3 : W (D (D (D t))) := add_DDW_W n (D t) hW1
  exact hW3
#print axioms via_DDDW_RE

theorem via_DDDC_nil (n t : B) : C (D (D (D t))) := by
  have hC3 : C (D (D (D t))) := law_DC_nil n (D (D t))
  exact hC3
#print axioms via_DDDC_nil

theorem via_DDQG_G (n t : B) (hG0 : G n t) : G n (Q (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  have hG3 : G n (Q (D (D t))) := law_IG_H n (Q (D (D t))) hH3
  exact hG3
#print axioms via_DDQG_G

theorem via_DDQG_H (n t : B) (hH0 : H n t) : G n (Q (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  have hG3 : G n (Q (D (D t))) := law_IG_H n (Q (D (D t))) hH3
  exact hG3
#print axioms via_DDQG_H

theorem via_DDQG_M (n t : B) (hM0 : M n t) : G n (Q (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  have hG3 : G n (Q (D (D t))) := law_IG_H n (Q (D (D t))) hH3
  exact hG3
#print axioms via_DDQG_M

theorem via_DDQG_X (n t : B) (hX0 : X n t) : G n (Q (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  have hG3 : G n (Q (D (D t))) := law_IG_H n (Q (D (D t))) hH3
  exact hG3
#print axioms via_DDQG_X

theorem via_DDQH_G (n t : B) (hG0 : G n t) : H n (Q (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDQH_G

theorem via_DDQH_H (n t : B) (hH0 : H n t) : H n (Q (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDQH_H

theorem via_DDQH_M (n t : B) (hM0 : M n t) : H n (Q (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDQH_M

theorem via_DDQH_X (n t : B) (hX0 : X n t) : H n (Q (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hH3 : H n (Q (D (D t))) := law_QH_G n (D (D t)) hG2
  exact hH3
#print axioms via_DDQH_X

theorem via_DDQM_M (n t : B) (hM0 : M n t) : M n (Q (D (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  have hM3 : M n (Q (D (D t))) := law_QM_M n (D (D t)) hM2
  exact hM3
#print axioms via_DDQM_M

theorem via_DDQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (D (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (D (D t)) := law_DM_M n (D t) hM1
  have hM3 : M n (Q (D (D t))) := law_QM_M n (D (D t)) hM2
  exact hM3
#print axioms via_DDQM_GRE

theorem via_DDQE_nil (n t : B) : E (Q (D (D t))) := by
  have hE2 : E (D (D t)) := law_DE_nil n (D t)
  have hE3 : E (Q (D (D t))) := law_QE_E n (D (D t)) hE2
  exact hE3
#print axioms via_DDQE_nil

theorem via_DDQW_nil (n t : B) : W (Q (D (D t))) := by
  have hW3 : W (Q (D (D t))) := law_QW_nil n (D (D t))
  exact hW3
#print axioms via_DDQW_nil

theorem via_DDQC_nil (n t : B) : C (Q (D (D t))) := by
  have hW3 : W (Q (D (D t))) := law_QW_nil n (D (D t))
  have hC3 : C (Q (D (D t))) := law_IC_W n (Q (D (D t))) hW3
  exact hC3
#print axioms via_DDQC_nil

theorem via_DDFG_G (n t : B) (hG0 : G n t) : G n (F (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  have hG3 : G n (F (D (D t))) := law_IG_H n (F (D (D t))) hH3
  exact hG3
#print axioms via_DDFG_G

theorem via_DDFG_H (n t : B) (hH0 : H n t) : G n (F (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  have hG3 : G n (F (D (D t))) := law_IG_H n (F (D (D t))) hH3
  exact hG3
#print axioms via_DDFG_H

theorem via_DDFG_M (n t : B) (hM0 : M n t) : G n (F (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  have hG3 : G n (F (D (D t))) := law_IG_H n (F (D (D t))) hH3
  exact hG3
#print axioms via_DDFG_M

theorem via_DDFG_X (n t : B) (hX0 : X n t) : G n (F (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  have hG3 : G n (F (D (D t))) := law_IG_H n (F (D (D t))) hH3
  exact hG3
#print axioms via_DDFG_X

theorem via_DDFH_G (n t : B) (hG0 : G n t) : H n (F (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDFH_G

theorem via_DDFH_H (n t : B) (hH0 : H n t) : H n (F (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDFH_H

theorem via_DDFH_M (n t : B) (hM0 : M n t) : H n (F (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDFH_M

theorem via_DDFH_X (n t : B) (hX0 : X n t) : H n (F (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (F (D (D t))) := law_FH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDFH_X

theorem via_DDFM_G (n t : B) (hG0 : G n t) : M n (F (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (F (D (D t))) := law_FM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDFM_G

theorem via_DDFM_H (n t : B) (hH0 : H n t) : M n (F (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (F (D (D t))) := law_FM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDFM_H

theorem via_DDFM_M (n t : B) (hM0 : M n t) : M n (F (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (F (D (D t))) := law_FM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDFM_M

theorem via_DDFM_X (n t : B) (hX0 : X n t) : M n (F (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (F (D (D t))) := law_FM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDFM_X

theorem via_DDFE_nil (n t : B) : E (F (D (D t))) := by
  have hE3 : E (F (D (D t))) := law_FE_nil n (D (D t))
  exact hE3
#print axioms via_DDFE_nil

theorem via_DDFC_nil (n t : B) : C (F (D (D t))) := by
  have hC2 : C (D (D t)) := law_DC_nil n (D t)
  have hC3 : C (F (D (D t))) := law_FC_C n (D (D t)) hC2
  exact hC3
#print axioms via_DDFC_nil

theorem via_DDLG_G (n t : B) (hG0 : G n t) : G n (L (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  have hG3 : G n (L (D (D t))) := law_IG_H n (L (D (D t))) hH3
  exact hG3
#print axioms via_DDLG_G

theorem via_DDLG_H (n t : B) (hH0 : H n t) : G n (L (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  have hG3 : G n (L (D (D t))) := law_IG_H n (L (D (D t))) hH3
  exact hG3
#print axioms via_DDLG_H

theorem via_DDLG_M (n t : B) (hM0 : M n t) : G n (L (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  have hG3 : G n (L (D (D t))) := law_IG_H n (L (D (D t))) hH3
  exact hG3
#print axioms via_DDLG_M

theorem via_DDLG_X (n t : B) (hX0 : X n t) : G n (L (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  have hG3 : G n (L (D (D t))) := law_IG_H n (L (D (D t))) hH3
  exact hG3
#print axioms via_DDLG_X

theorem via_DDLH_G (n t : B) (hG0 : G n t) : H n (L (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDLH_G

theorem via_DDLH_H (n t : B) (hH0 : H n t) : H n (L (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDLH_H

theorem via_DDLH_M (n t : B) (hM0 : M n t) : H n (L (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDLH_M

theorem via_DDLH_X (n t : B) (hX0 : X n t) : H n (L (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hH3 : H n (L (D (D t))) := law_LH_H n (D (D t)) hH2
  exact hH3
#print axioms via_DDLH_X

theorem via_DDLM_G (n t : B) (hG0 : G n t) : M n (L (D (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (L (D (D t))) := law_LM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDLM_G

theorem via_DDLM_H (n t : B) (hH0 : H n t) : M n (L (D (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (L (D (D t))) := law_LM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDLM_H

theorem via_DDLM_M (n t : B) (hM0 : M n t) : M n (L (D (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (L (D (D t))) := law_LM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDLM_M

theorem via_DDLM_X (n t : B) (hX0 : X n t) : M n (L (D (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (D (D t)) := law_DH_G n (D t) hG1
  have hG2 : G n (D (D t)) := law_IG_H n (D (D t)) hH2
  have hM3 : M n (L (D (D t))) := law_LM_G n (D (D t)) hG2
  exact hM3
#print axioms via_DDLM_X

theorem via_DDLE_nil (n t : B) : E (L (D (D t))) := by
  have hE3 : E (L (D (D t))) := law_LE_nil n (D (D t))
  exact hE3
#print axioms via_DDLE_nil

theorem via_DDLC_nil (n t : B) : C (L (D (D t))) := by
  have hC2 : C (D (D t)) := law_DC_nil n (D t)
  have hC3 : C (L (D (D t))) := law_LC_C n (D (D t)) hC2
  exact hC3
#print axioms via_DDLC_nil

theorem via_DDPR_nil (n t : B) : R (P (D (D t))) := by
  have hR3 : R (P (D (D t))) := law_PR_nil n (D (D t))
  exact hR3
#print axioms via_DDPR_nil

theorem via_DDPE_nil (n t : B) : E (P (D (D t))) := by
  have hE2 : E (D (D t)) := law_DE_nil n (D t)
  have hE3 : E (P (D (D t))) := law_PE_E n (D (D t)) hE2
  exact hE3
#print axioms via_DDPE_nil

theorem via_DQSG_G (n t : B) (hG0 : G n t) : G n (S (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  have hG3 : G n (S (Q (D t))) := law_IG_H n (S (Q (D t))) hH3
  exact hG3
#print axioms via_DQSG_G

theorem via_DQSG_H (n t : B) (hH0 : H n t) : G n (S (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  have hG3 : G n (S (Q (D t))) := law_IG_H n (S (Q (D t))) hH3
  exact hG3
#print axioms via_DQSG_H

theorem via_DQSG_M (n t : B) (hM0 : M n t) : G n (S (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  have hG3 : G n (S (Q (D t))) := law_IG_H n (S (Q (D t))) hH3
  exact hG3
#print axioms via_DQSG_M

theorem via_DQSG_X (n t : B) (hX0 : X n t) : G n (S (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  have hG3 : G n (S (Q (D t))) := law_IG_H n (S (Q (D t))) hH3
  exact hG3
#print axioms via_DQSG_X

theorem via_DQSH_G (n t : B) (hG0 : G n t) : H n (S (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQSH_G

theorem via_DQSH_H (n t : B) (hH0 : H n t) : H n (S (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQSH_H

theorem via_DQSH_M (n t : B) (hM0 : M n t) : H n (S (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQSH_M

theorem via_DQSH_X (n t : B) (hX0 : X n t) : H n (S (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (S (Q (D t))) := law_SH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQSH_X

theorem via_DQSX_M (n t : B) (hM0 : M n t) : X n (S (Q (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  have hX3 : X n (S (Q (D t))) := law_SX_M n (Q (D t)) hM2
  exact hX3
#print axioms via_DQSX_M

theorem via_DQSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (Q (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  have hX3 : X n (S (Q (D t))) := law_SX_M n (Q (D t)) hM2
  exact hX3
#print axioms via_DQSX_GRE

theorem via_DQSO_nil (n t : B) : O (S (Q (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (Q (D t)) := law_QE_E n (D t) hE1
  have hO3 : O (S (Q (D t))) := law_SO_E n (Q (D t)) hE2
  exact hO3
#print axioms via_DQSO_nil

theorem via_DQDG_G (n t : B) (hG0 : G n t) : G n (D (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  have hG3 : G n (D (Q (D t))) := law_IG_H n (D (Q (D t))) hH3
  exact hG3
#print axioms via_DQDG_G

theorem via_DQDG_H (n t : B) (hH0 : H n t) : G n (D (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  have hG3 : G n (D (Q (D t))) := law_IG_H n (D (Q (D t))) hH3
  exact hG3
#print axioms via_DQDG_H

theorem via_DQDG_M (n t : B) (hM0 : M n t) : G n (D (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  have hG3 : G n (D (Q (D t))) := law_IG_H n (D (Q (D t))) hH3
  exact hG3
#print axioms via_DQDG_M

theorem via_DQDG_X (n t : B) (hX0 : X n t) : G n (D (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  have hG3 : G n (D (Q (D t))) := law_IG_H n (D (Q (D t))) hH3
  exact hG3
#print axioms via_DQDG_X

theorem via_DQDH_G (n t : B) (hG0 : G n t) : H n (D (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQDH_G

theorem via_DQDH_H (n t : B) (hH0 : H n t) : H n (D (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQDH_H

theorem via_DQDH_M (n t : B) (hM0 : M n t) : H n (D (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQDH_M

theorem via_DQDH_X (n t : B) (hX0 : X n t) : H n (D (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (D (Q (D t))) := law_DH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQDH_X

theorem via_DQDM_M (n t : B) (hM0 : M n t) : M n (D (Q (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  have hM3 : M n (D (Q (D t))) := law_DM_M n (Q (D t)) hM2
  exact hM3
#print axioms via_DQDM_M

theorem via_DQDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (Q (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  have hM3 : M n (D (Q (D t))) := law_DM_M n (Q (D t)) hM2
  exact hM3
#print axioms via_DQDM_GRE

theorem via_DQDE_nil (n t : B) : E (D (Q (D t))) := by
  have hE3 : E (D (Q (D t))) := law_DE_nil n (Q (D t))
  exact hE3
#print axioms via_DQDE_nil

theorem via_DQDC_nil (n t : B) : C (D (Q (D t))) := by
  have hC3 : C (D (Q (D t))) := law_DC_nil n (Q (D t))
  exact hC3
#print axioms via_DQDC_nil

theorem via_DQQG_G (n t : B) (hG0 : G n t) : G n (Q (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  have hG3 : G n (Q (Q (D t))) := law_IG_H n (Q (Q (D t))) hH3
  exact hG3
#print axioms via_DQQG_G

theorem via_DQQG_H (n t : B) (hH0 : H n t) : G n (Q (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  have hG3 : G n (Q (Q (D t))) := law_IG_H n (Q (Q (D t))) hH3
  exact hG3
#print axioms via_DQQG_H

theorem via_DQQG_M (n t : B) (hM0 : M n t) : G n (Q (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  have hG3 : G n (Q (Q (D t))) := law_IG_H n (Q (Q (D t))) hH3
  exact hG3
#print axioms via_DQQG_M

theorem via_DQQG_X (n t : B) (hX0 : X n t) : G n (Q (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  have hG3 : G n (Q (Q (D t))) := law_IG_H n (Q (Q (D t))) hH3
  exact hG3
#print axioms via_DQQG_X

theorem via_DQQH_G (n t : B) (hG0 : G n t) : H n (Q (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQQH_G

theorem via_DQQH_H (n t : B) (hH0 : H n t) : H n (Q (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQQH_H

theorem via_DQQH_M (n t : B) (hM0 : M n t) : H n (Q (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQQH_M

theorem via_DQQH_X (n t : B) (hX0 : X n t) : H n (Q (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hH3 : H n (Q (Q (D t))) := law_QH_G n (Q (D t)) hG2
  exact hH3
#print axioms via_DQQH_X

theorem via_DQQM_M (n t : B) (hM0 : M n t) : M n (Q (Q (D t))) := by
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  have hM3 : M n (Q (Q (D t))) := law_QM_M n (Q (D t)) hM2
  exact hM3
#print axioms via_DQQM_M

theorem via_DQQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (Q (D t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (D t) := law_DM_M n t hM0
  have hM2 : M n (Q (D t)) := law_QM_M n (D t) hM1
  have hM3 : M n (Q (Q (D t))) := law_QM_M n (Q (D t)) hM2
  exact hM3
#print axioms via_DQQM_GRE

theorem via_DQQE_nil (n t : B) : E (Q (Q (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (Q (D t)) := law_QE_E n (D t) hE1
  have hE3 : E (Q (Q (D t))) := law_QE_E n (Q (D t)) hE2
  exact hE3
#print axioms via_DQQE_nil

theorem via_DQQW_nil (n t : B) : W (Q (Q (D t))) := by
  have hW3 : W (Q (Q (D t))) := law_QW_nil n (Q (D t))
  exact hW3
#print axioms via_DQQW_nil

theorem via_DQQC_nil (n t : B) : C (Q (Q (D t))) := by
  have hW3 : W (Q (Q (D t))) := law_QW_nil n (Q (D t))
  have hC3 : C (Q (Q (D t))) := law_IC_W n (Q (Q (D t))) hW3
  exact hC3
#print axioms via_DQQC_nil

theorem via_DQFG_G (n t : B) (hG0 : G n t) : G n (F (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  have hG3 : G n (F (Q (D t))) := law_IG_H n (F (Q (D t))) hH3
  exact hG3
#print axioms via_DQFG_G

theorem via_DQFG_H (n t : B) (hH0 : H n t) : G n (F (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  have hG3 : G n (F (Q (D t))) := law_IG_H n (F (Q (D t))) hH3
  exact hG3
#print axioms via_DQFG_H

theorem via_DQFG_M (n t : B) (hM0 : M n t) : G n (F (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  have hG3 : G n (F (Q (D t))) := law_IG_H n (F (Q (D t))) hH3
  exact hG3
#print axioms via_DQFG_M

theorem via_DQFG_X (n t : B) (hX0 : X n t) : G n (F (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  have hG3 : G n (F (Q (D t))) := law_IG_H n (F (Q (D t))) hH3
  exact hG3
#print axioms via_DQFG_X

theorem via_DQFH_G (n t : B) (hG0 : G n t) : H n (F (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQFH_G

theorem via_DQFH_H (n t : B) (hH0 : H n t) : H n (F (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQFH_H

theorem via_DQFH_M (n t : B) (hM0 : M n t) : H n (F (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQFH_M

theorem via_DQFH_X (n t : B) (hX0 : X n t) : H n (F (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (F (Q (D t))) := law_FH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQFH_X

theorem via_DQFM_G (n t : B) (hG0 : G n t) : M n (F (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (F (Q (D t))) := law_FM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQFM_G

theorem via_DQFM_H (n t : B) (hH0 : H n t) : M n (F (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (F (Q (D t))) := law_FM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQFM_H

theorem via_DQFM_M (n t : B) (hM0 : M n t) : M n (F (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (F (Q (D t))) := law_FM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQFM_M

theorem via_DQFM_X (n t : B) (hX0 : X n t) : M n (F (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (F (Q (D t))) := law_FM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQFM_X

theorem via_DQFE_nil (n t : B) : E (F (Q (D t))) := by
  have hE3 : E (F (Q (D t))) := law_FE_nil n (Q (D t))
  exact hE3
#print axioms via_DQFE_nil

theorem via_DQFC_nil (n t : B) : C (F (Q (D t))) := by
  have hW2 : W (Q (D t)) := law_QW_nil n (D t)
  have hC2 : C (Q (D t)) := law_IC_W n (Q (D t)) hW2
  have hC3 : C (F (Q (D t))) := law_FC_C n (Q (D t)) hC2
  exact hC3
#print axioms via_DQFC_nil

theorem via_DQLG_G (n t : B) (hG0 : G n t) : G n (L (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  have hG3 : G n (L (Q (D t))) := law_IG_H n (L (Q (D t))) hH3
  exact hG3
#print axioms via_DQLG_G

theorem via_DQLG_H (n t : B) (hH0 : H n t) : G n (L (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  have hG3 : G n (L (Q (D t))) := law_IG_H n (L (Q (D t))) hH3
  exact hG3
#print axioms via_DQLG_H

theorem via_DQLG_M (n t : B) (hM0 : M n t) : G n (L (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  have hG3 : G n (L (Q (D t))) := law_IG_H n (L (Q (D t))) hH3
  exact hG3
#print axioms via_DQLG_M

theorem via_DQLG_X (n t : B) (hX0 : X n t) : G n (L (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  have hG3 : G n (L (Q (D t))) := law_IG_H n (L (Q (D t))) hH3
  exact hG3
#print axioms via_DQLG_X

theorem via_DQLH_G (n t : B) (hG0 : G n t) : H n (L (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQLH_G

theorem via_DQLH_H (n t : B) (hH0 : H n t) : H n (L (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQLH_H

theorem via_DQLH_M (n t : B) (hM0 : M n t) : H n (L (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQLH_M

theorem via_DQLH_X (n t : B) (hX0 : X n t) : H n (L (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hH3 : H n (L (Q (D t))) := law_LH_H n (Q (D t)) hH2
  exact hH3
#print axioms via_DQLH_X

theorem via_DQLM_G (n t : B) (hG0 : G n t) : M n (L (Q (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (L (Q (D t))) := law_LM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQLM_G

theorem via_DQLM_H (n t : B) (hH0 : H n t) : M n (L (Q (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (L (Q (D t))) := law_LM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQLM_H

theorem via_DQLM_M (n t : B) (hM0 : M n t) : M n (L (Q (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (L (Q (D t))) := law_LM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQLM_M

theorem via_DQLM_X (n t : B) (hX0 : X n t) : M n (L (Q (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hH2 : H n (Q (D t)) := law_QH_G n (D t) hG1
  have hG2 : G n (Q (D t)) := law_IG_H n (Q (D t)) hH2
  have hM3 : M n (L (Q (D t))) := law_LM_G n (Q (D t)) hG2
  exact hM3
#print axioms via_DQLM_X

theorem via_DQLE_nil (n t : B) : E (L (Q (D t))) := by
  have hE3 : E (L (Q (D t))) := law_LE_nil n (Q (D t))
  exact hE3
#print axioms via_DQLE_nil

theorem via_DQLC_nil (n t : B) : C (L (Q (D t))) := by
  have hW2 : W (Q (D t)) := law_QW_nil n (D t)
  have hC2 : C (Q (D t)) := law_IC_W n (Q (D t)) hW2
  have hC3 : C (L (Q (D t))) := law_LC_C n (Q (D t)) hC2
  exact hC3
#print axioms via_DQLC_nil

theorem via_DQPR_nil (n t : B) : R (P (Q (D t))) := by
  have hR3 : R (P (Q (D t))) := law_PR_nil n (Q (D t))
  exact hR3
#print axioms via_DQPR_nil

theorem via_DQPE_nil (n t : B) : E (P (Q (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (Q (D t)) := law_QE_E n (D t) hE1
  have hE3 : E (P (Q (D t))) := law_PE_E n (Q (D t)) hE2
  exact hE3
#print axioms via_DQPE_nil

theorem via_DFSG_G (n t : B) (hG0 : G n t) : G n (S (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  have hG3 : G n (S (F (D t))) := law_IG_H n (S (F (D t))) hH3
  exact hG3
#print axioms via_DFSG_G

theorem via_DFSG_H (n t : B) (hH0 : H n t) : G n (S (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  have hG3 : G n (S (F (D t))) := law_IG_H n (S (F (D t))) hH3
  exact hG3
#print axioms via_DFSG_H

theorem via_DFSG_M (n t : B) (hM0 : M n t) : G n (S (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  have hG3 : G n (S (F (D t))) := law_IG_H n (S (F (D t))) hH3
  exact hG3
#print axioms via_DFSG_M

theorem via_DFSG_X (n t : B) (hX0 : X n t) : G n (S (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  have hG3 : G n (S (F (D t))) := law_IG_H n (S (F (D t))) hH3
  exact hG3
#print axioms via_DFSG_X

theorem via_DFSH_G (n t : B) (hG0 : G n t) : H n (S (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFSH_G

theorem via_DFSH_H (n t : B) (hH0 : H n t) : H n (S (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFSH_H

theorem via_DFSH_M (n t : B) (hM0 : M n t) : H n (S (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFSH_M

theorem via_DFSH_X (n t : B) (hX0 : X n t) : H n (S (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (S (F (D t))) := law_SH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFSH_X

theorem via_DFSX_G (n t : B) (hG0 : G n t) : X n (S (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hX3 : X n (S (F (D t))) := law_SX_M n (F (D t)) hM2
  exact hX3
#print axioms via_DFSX_G

theorem via_DFSX_H (n t : B) (hH0 : H n t) : X n (S (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hX3 : X n (S (F (D t))) := law_SX_M n (F (D t)) hM2
  exact hX3
#print axioms via_DFSX_H

theorem via_DFSX_M (n t : B) (hM0 : M n t) : X n (S (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hX3 : X n (S (F (D t))) := law_SX_M n (F (D t)) hM2
  exact hX3
#print axioms via_DFSX_M

theorem via_DFSX_X (n t : B) (hX0 : X n t) : X n (S (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hX3 : X n (S (F (D t))) := law_SX_M n (F (D t)) hM2
  exact hX3
#print axioms via_DFSX_X

theorem via_DFSO_nil (n t : B) : O (S (F (D t))) := by
  have hE2 : E (F (D t)) := law_FE_nil n (D t)
  have hO3 : O (S (F (D t))) := law_SO_E n (F (D t)) hE2
  exact hO3
#print axioms via_DFSO_nil

theorem via_DFDG_G (n t : B) (hG0 : G n t) : G n (D (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  have hG3 : G n (D (F (D t))) := law_IG_H n (D (F (D t))) hH3
  exact hG3
#print axioms via_DFDG_G

theorem via_DFDG_H (n t : B) (hH0 : H n t) : G n (D (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  have hG3 : G n (D (F (D t))) := law_IG_H n (D (F (D t))) hH3
  exact hG3
#print axioms via_DFDG_H

theorem via_DFDG_M (n t : B) (hM0 : M n t) : G n (D (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  have hG3 : G n (D (F (D t))) := law_IG_H n (D (F (D t))) hH3
  exact hG3
#print axioms via_DFDG_M

theorem via_DFDG_X (n t : B) (hX0 : X n t) : G n (D (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  have hG3 : G n (D (F (D t))) := law_IG_H n (D (F (D t))) hH3
  exact hG3
#print axioms via_DFDG_X

theorem via_DFDH_G (n t : B) (hG0 : G n t) : H n (D (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFDH_G

theorem via_DFDH_H (n t : B) (hH0 : H n t) : H n (D (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFDH_H

theorem via_DFDH_M (n t : B) (hM0 : M n t) : H n (D (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFDH_M

theorem via_DFDH_X (n t : B) (hX0 : X n t) : H n (D (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (D (F (D t))) := law_DH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFDH_X

theorem via_DFDM_G (n t : B) (hG0 : G n t) : M n (D (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (D (F (D t))) := law_DM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFDM_G

theorem via_DFDM_H (n t : B) (hH0 : H n t) : M n (D (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (D (F (D t))) := law_DM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFDM_H

theorem via_DFDM_M (n t : B) (hM0 : M n t) : M n (D (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (D (F (D t))) := law_DM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFDM_M

theorem via_DFDM_X (n t : B) (hX0 : X n t) : M n (D (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (D (F (D t))) := law_DM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFDM_X

theorem via_DFDE_nil (n t : B) : E (D (F (D t))) := by
  have hE3 : E (D (F (D t))) := law_DE_nil n (F (D t))
  exact hE3
#print axioms via_DFDE_nil

theorem via_DFDC_nil (n t : B) : C (D (F (D t))) := by
  have hC3 : C (D (F (D t))) := law_DC_nil n (F (D t))
  exact hC3
#print axioms via_DFDC_nil

theorem via_DFQG_G (n t : B) (hG0 : G n t) : G n (Q (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  have hG3 : G n (Q (F (D t))) := law_IG_H n (Q (F (D t))) hH3
  exact hG3
#print axioms via_DFQG_G

theorem via_DFQG_H (n t : B) (hH0 : H n t) : G n (Q (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  have hG3 : G n (Q (F (D t))) := law_IG_H n (Q (F (D t))) hH3
  exact hG3
#print axioms via_DFQG_H

theorem via_DFQG_M (n t : B) (hM0 : M n t) : G n (Q (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  have hG3 : G n (Q (F (D t))) := law_IG_H n (Q (F (D t))) hH3
  exact hG3
#print axioms via_DFQG_M

theorem via_DFQG_X (n t : B) (hX0 : X n t) : G n (Q (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  have hG3 : G n (Q (F (D t))) := law_IG_H n (Q (F (D t))) hH3
  exact hG3
#print axioms via_DFQG_X

theorem via_DFQH_G (n t : B) (hG0 : G n t) : H n (Q (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFQH_G

theorem via_DFQH_H (n t : B) (hH0 : H n t) : H n (Q (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFQH_H

theorem via_DFQH_M (n t : B) (hM0 : M n t) : H n (Q (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFQH_M

theorem via_DFQH_X (n t : B) (hX0 : X n t) : H n (Q (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hH3 : H n (Q (F (D t))) := law_QH_G n (F (D t)) hG2
  exact hH3
#print axioms via_DFQH_X

theorem via_DFQM_G (n t : B) (hG0 : G n t) : M n (Q (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (Q (F (D t))) := law_QM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFQM_G

theorem via_DFQM_H (n t : B) (hH0 : H n t) : M n (Q (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (Q (F (D t))) := law_QM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFQM_H

theorem via_DFQM_M (n t : B) (hM0 : M n t) : M n (Q (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (Q (F (D t))) := law_QM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFQM_M

theorem via_DFQM_X (n t : B) (hX0 : X n t) : M n (Q (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (F (D t)) := law_FM_G n (D t) hG1
  have hM3 : M n (Q (F (D t))) := law_QM_M n (F (D t)) hM2
  exact hM3
#print axioms via_DFQM_X

theorem via_DFQE_nil (n t : B) : E (Q (F (D t))) := by
  have hE2 : E (F (D t)) := law_FE_nil n (D t)
  have hE3 : E (Q (F (D t))) := law_QE_E n (F (D t)) hE2
  exact hE3
#print axioms via_DFQE_nil

theorem via_DFQW_nil (n t : B) : W (Q (F (D t))) := by
  have hW3 : W (Q (F (D t))) := law_QW_nil n (F (D t))
  exact hW3
#print axioms via_DFQW_nil

theorem via_DFQC_nil (n t : B) : C (Q (F (D t))) := by
  have hW3 : W (Q (F (D t))) := law_QW_nil n (F (D t))
  have hC3 : C (Q (F (D t))) := law_IC_W n (Q (F (D t))) hW3
  exact hC3
#print axioms via_DFQC_nil

theorem via_DFFG_G (n t : B) (hG0 : G n t) : G n (F (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  have hG3 : G n (F (F (D t))) := law_IG_H n (F (F (D t))) hH3
  exact hG3
#print axioms via_DFFG_G

theorem via_DFFG_H (n t : B) (hH0 : H n t) : G n (F (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  have hG3 : G n (F (F (D t))) := law_IG_H n (F (F (D t))) hH3
  exact hG3
#print axioms via_DFFG_H

theorem via_DFFG_M (n t : B) (hM0 : M n t) : G n (F (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  have hG3 : G n (F (F (D t))) := law_IG_H n (F (F (D t))) hH3
  exact hG3
#print axioms via_DFFG_M

theorem via_DFFG_X (n t : B) (hX0 : X n t) : G n (F (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  have hG3 : G n (F (F (D t))) := law_IG_H n (F (F (D t))) hH3
  exact hG3
#print axioms via_DFFG_X

theorem via_DFFH_G (n t : B) (hG0 : G n t) : H n (F (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFFH_G

theorem via_DFFH_H (n t : B) (hH0 : H n t) : H n (F (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFFH_H

theorem via_DFFH_M (n t : B) (hM0 : M n t) : H n (F (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFFH_M

theorem via_DFFH_X (n t : B) (hX0 : X n t) : H n (F (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (F (F (D t))) := law_FH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFFH_X

theorem via_DFFM_G (n t : B) (hG0 : G n t) : M n (F (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (F (F (D t))) := law_FM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFFM_G

theorem via_DFFM_H (n t : B) (hH0 : H n t) : M n (F (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (F (F (D t))) := law_FM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFFM_H

theorem via_DFFM_M (n t : B) (hM0 : M n t) : M n (F (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (F (F (D t))) := law_FM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFFM_M

theorem via_DFFM_X (n t : B) (hX0 : X n t) : M n (F (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (F (F (D t))) := law_FM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFFM_X

theorem via_DFFE_nil (n t : B) : E (F (F (D t))) := by
  have hE3 : E (F (F (D t))) := law_FE_nil n (F (D t))
  exact hE3
#print axioms via_DFFE_nil

theorem via_DFFC_nil (n t : B) : C (F (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (F (F (D t))) := law_FC_C n (F (D t)) hC2
  exact hC3
#print axioms via_DFFC_nil

theorem via_DFLG_G (n t : B) (hG0 : G n t) : G n (L (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  have hG3 : G n (L (F (D t))) := law_IG_H n (L (F (D t))) hH3
  exact hG3
#print axioms via_DFLG_G

theorem via_DFLG_H (n t : B) (hH0 : H n t) : G n (L (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  have hG3 : G n (L (F (D t))) := law_IG_H n (L (F (D t))) hH3
  exact hG3
#print axioms via_DFLG_H

theorem via_DFLG_M (n t : B) (hM0 : M n t) : G n (L (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  have hG3 : G n (L (F (D t))) := law_IG_H n (L (F (D t))) hH3
  exact hG3
#print axioms via_DFLG_M

theorem via_DFLG_X (n t : B) (hX0 : X n t) : G n (L (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  have hG3 : G n (L (F (D t))) := law_IG_H n (L (F (D t))) hH3
  exact hG3
#print axioms via_DFLG_X

theorem via_DFLH_G (n t : B) (hG0 : G n t) : H n (L (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFLH_G

theorem via_DFLH_H (n t : B) (hH0 : H n t) : H n (L (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFLH_H

theorem via_DFLH_M (n t : B) (hM0 : M n t) : H n (L (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFLH_M

theorem via_DFLH_X (n t : B) (hX0 : X n t) : H n (L (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hH3 : H n (L (F (D t))) := law_LH_H n (F (D t)) hH2
  exact hH3
#print axioms via_DFLH_X

theorem via_DFLM_G (n t : B) (hG0 : G n t) : M n (L (F (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (L (F (D t))) := law_LM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFLM_G

theorem via_DFLM_H (n t : B) (hH0 : H n t) : M n (L (F (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (L (F (D t))) := law_LM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFLM_H

theorem via_DFLM_M (n t : B) (hM0 : M n t) : M n (L (F (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (L (F (D t))) := law_LM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFLM_M

theorem via_DFLM_X (n t : B) (hX0 : X n t) : M n (L (F (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (F (D t)) := law_FH_H n (D t) hH1
  have hG2 : G n (F (D t)) := law_IG_H n (F (D t)) hH2
  have hM3 : M n (L (F (D t))) := law_LM_G n (F (D t)) hG2
  exact hM3
#print axioms via_DFLM_X

theorem via_DFLE_nil (n t : B) : E (L (F (D t))) := by
  have hE3 : E (L (F (D t))) := law_LE_nil n (F (D t))
  exact hE3
#print axioms via_DFLE_nil

theorem via_DFLC_nil (n t : B) : C (L (F (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (F (D t)) := law_FC_C n (D t) hC1
  have hC3 : C (L (F (D t))) := law_LC_C n (F (D t)) hC2
  exact hC3
#print axioms via_DFLC_nil

theorem via_DFPR_nil (n t : B) : R (P (F (D t))) := by
  have hR3 : R (P (F (D t))) := law_PR_nil n (F (D t))
  exact hR3
#print axioms via_DFPR_nil

theorem via_DFPE_nil (n t : B) : E (P (F (D t))) := by
  have hE2 : E (F (D t)) := law_FE_nil n (D t)
  have hE3 : E (P (F (D t))) := law_PE_E n (F (D t)) hE2
  exact hE3
#print axioms via_DFPE_nil

theorem via_DLSG_G (n t : B) (hG0 : G n t) : G n (S (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  have hG3 : G n (S (L (D t))) := law_IG_H n (S (L (D t))) hH3
  exact hG3
#print axioms via_DLSG_G

theorem via_DLSG_H (n t : B) (hH0 : H n t) : G n (S (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  have hG3 : G n (S (L (D t))) := law_IG_H n (S (L (D t))) hH3
  exact hG3
#print axioms via_DLSG_H

theorem via_DLSG_M (n t : B) (hM0 : M n t) : G n (S (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  have hG3 : G n (S (L (D t))) := law_IG_H n (S (L (D t))) hH3
  exact hG3
#print axioms via_DLSG_M

theorem via_DLSG_X (n t : B) (hX0 : X n t) : G n (S (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  have hG3 : G n (S (L (D t))) := law_IG_H n (S (L (D t))) hH3
  exact hG3
#print axioms via_DLSG_X

theorem via_DLSH_G (n t : B) (hG0 : G n t) : H n (S (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLSH_G

theorem via_DLSH_H (n t : B) (hH0 : H n t) : H n (S (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLSH_H

theorem via_DLSH_M (n t : B) (hM0 : M n t) : H n (S (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLSH_M

theorem via_DLSH_X (n t : B) (hX0 : X n t) : H n (S (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (S (L (D t))) := law_SH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLSH_X

theorem via_DLSX_G (n t : B) (hG0 : G n t) : X n (S (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hX3 : X n (S (L (D t))) := law_SX_M n (L (D t)) hM2
  exact hX3
#print axioms via_DLSX_G

theorem via_DLSX_H (n t : B) (hH0 : H n t) : X n (S (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hX3 : X n (S (L (D t))) := law_SX_M n (L (D t)) hM2
  exact hX3
#print axioms via_DLSX_H

theorem via_DLSX_M (n t : B) (hM0 : M n t) : X n (S (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hX3 : X n (S (L (D t))) := law_SX_M n (L (D t)) hM2
  exact hX3
#print axioms via_DLSX_M

theorem via_DLSX_X (n t : B) (hX0 : X n t) : X n (S (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hX3 : X n (S (L (D t))) := law_SX_M n (L (D t)) hM2
  exact hX3
#print axioms via_DLSX_X

theorem via_DLSO_nil (n t : B) : O (S (L (D t))) := by
  have hE2 : E (L (D t)) := law_LE_nil n (D t)
  have hO3 : O (S (L (D t))) := law_SO_E n (L (D t)) hE2
  exact hO3
#print axioms via_DLSO_nil

theorem via_DLDG_G (n t : B) (hG0 : G n t) : G n (D (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  have hG3 : G n (D (L (D t))) := law_IG_H n (D (L (D t))) hH3
  exact hG3
#print axioms via_DLDG_G

theorem via_DLDG_H (n t : B) (hH0 : H n t) : G n (D (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  have hG3 : G n (D (L (D t))) := law_IG_H n (D (L (D t))) hH3
  exact hG3
#print axioms via_DLDG_H

theorem via_DLDG_M (n t : B) (hM0 : M n t) : G n (D (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  have hG3 : G n (D (L (D t))) := law_IG_H n (D (L (D t))) hH3
  exact hG3
#print axioms via_DLDG_M

theorem via_DLDG_X (n t : B) (hX0 : X n t) : G n (D (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  have hG3 : G n (D (L (D t))) := law_IG_H n (D (L (D t))) hH3
  exact hG3
#print axioms via_DLDG_X

theorem via_DLDH_G (n t : B) (hG0 : G n t) : H n (D (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLDH_G

theorem via_DLDH_H (n t : B) (hH0 : H n t) : H n (D (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLDH_H

theorem via_DLDH_M (n t : B) (hM0 : M n t) : H n (D (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLDH_M

theorem via_DLDH_X (n t : B) (hX0 : X n t) : H n (D (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (D (L (D t))) := law_DH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLDH_X

theorem via_DLDM_G (n t : B) (hG0 : G n t) : M n (D (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (D (L (D t))) := law_DM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLDM_G

theorem via_DLDM_H (n t : B) (hH0 : H n t) : M n (D (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (D (L (D t))) := law_DM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLDM_H

theorem via_DLDM_M (n t : B) (hM0 : M n t) : M n (D (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (D (L (D t))) := law_DM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLDM_M

theorem via_DLDM_X (n t : B) (hX0 : X n t) : M n (D (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (D (L (D t))) := law_DM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLDM_X

theorem via_DLDE_nil (n t : B) : E (D (L (D t))) := by
  have hE3 : E (D (L (D t))) := law_DE_nil n (L (D t))
  exact hE3
#print axioms via_DLDE_nil

theorem via_DLDC_nil (n t : B) : C (D (L (D t))) := by
  have hC3 : C (D (L (D t))) := law_DC_nil n (L (D t))
  exact hC3
#print axioms via_DLDC_nil

theorem via_DLQG_G (n t : B) (hG0 : G n t) : G n (Q (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  have hG3 : G n (Q (L (D t))) := law_IG_H n (Q (L (D t))) hH3
  exact hG3
#print axioms via_DLQG_G

theorem via_DLQG_H (n t : B) (hH0 : H n t) : G n (Q (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  have hG3 : G n (Q (L (D t))) := law_IG_H n (Q (L (D t))) hH3
  exact hG3
#print axioms via_DLQG_H

theorem via_DLQG_M (n t : B) (hM0 : M n t) : G n (Q (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  have hG3 : G n (Q (L (D t))) := law_IG_H n (Q (L (D t))) hH3
  exact hG3
#print axioms via_DLQG_M

theorem via_DLQG_X (n t : B) (hX0 : X n t) : G n (Q (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  have hG3 : G n (Q (L (D t))) := law_IG_H n (Q (L (D t))) hH3
  exact hG3
#print axioms via_DLQG_X

theorem via_DLQH_G (n t : B) (hG0 : G n t) : H n (Q (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLQH_G

theorem via_DLQH_H (n t : B) (hH0 : H n t) : H n (Q (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLQH_H

theorem via_DLQH_M (n t : B) (hM0 : M n t) : H n (Q (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLQH_M

theorem via_DLQH_X (n t : B) (hX0 : X n t) : H n (Q (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hH3 : H n (Q (L (D t))) := law_QH_G n (L (D t)) hG2
  exact hH3
#print axioms via_DLQH_X

theorem via_DLQM_G (n t : B) (hG0 : G n t) : M n (Q (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (Q (L (D t))) := law_QM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLQM_G

theorem via_DLQM_H (n t : B) (hH0 : H n t) : M n (Q (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (Q (L (D t))) := law_QM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLQM_H

theorem via_DLQM_M (n t : B) (hM0 : M n t) : M n (Q (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (Q (L (D t))) := law_QM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLQM_M

theorem via_DLQM_X (n t : B) (hX0 : X n t) : M n (Q (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hG1 : G n (D t) := law_IG_H n (D t) hH1
  have hM2 : M n (L (D t)) := law_LM_G n (D t) hG1
  have hM3 : M n (Q (L (D t))) := law_QM_M n (L (D t)) hM2
  exact hM3
#print axioms via_DLQM_X

theorem via_DLQE_nil (n t : B) : E (Q (L (D t))) := by
  have hE2 : E (L (D t)) := law_LE_nil n (D t)
  have hE3 : E (Q (L (D t))) := law_QE_E n (L (D t)) hE2
  exact hE3
#print axioms via_DLQE_nil

theorem via_DLQW_nil (n t : B) : W (Q (L (D t))) := by
  have hW3 : W (Q (L (D t))) := law_QW_nil n (L (D t))
  exact hW3
#print axioms via_DLQW_nil

theorem via_DLQC_nil (n t : B) : C (Q (L (D t))) := by
  have hW3 : W (Q (L (D t))) := law_QW_nil n (L (D t))
  have hC3 : C (Q (L (D t))) := law_IC_W n (Q (L (D t))) hW3
  exact hC3
#print axioms via_DLQC_nil

theorem via_DLFG_G (n t : B) (hG0 : G n t) : G n (F (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  have hG3 : G n (F (L (D t))) := law_IG_H n (F (L (D t))) hH3
  exact hG3
#print axioms via_DLFG_G

theorem via_DLFG_H (n t : B) (hH0 : H n t) : G n (F (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  have hG3 : G n (F (L (D t))) := law_IG_H n (F (L (D t))) hH3
  exact hG3
#print axioms via_DLFG_H

theorem via_DLFG_M (n t : B) (hM0 : M n t) : G n (F (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  have hG3 : G n (F (L (D t))) := law_IG_H n (F (L (D t))) hH3
  exact hG3
#print axioms via_DLFG_M

theorem via_DLFG_X (n t : B) (hX0 : X n t) : G n (F (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  have hG3 : G n (F (L (D t))) := law_IG_H n (F (L (D t))) hH3
  exact hG3
#print axioms via_DLFG_X

theorem via_DLFH_G (n t : B) (hG0 : G n t) : H n (F (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLFH_G

theorem via_DLFH_H (n t : B) (hH0 : H n t) : H n (F (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLFH_H

theorem via_DLFH_M (n t : B) (hM0 : M n t) : H n (F (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLFH_M

theorem via_DLFH_X (n t : B) (hX0 : X n t) : H n (F (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (F (L (D t))) := law_FH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLFH_X

theorem via_DLFM_G (n t : B) (hG0 : G n t) : M n (F (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (F (L (D t))) := law_FM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLFM_G

theorem via_DLFM_H (n t : B) (hH0 : H n t) : M n (F (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (F (L (D t))) := law_FM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLFM_H

theorem via_DLFM_M (n t : B) (hM0 : M n t) : M n (F (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (F (L (D t))) := law_FM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLFM_M

theorem via_DLFM_X (n t : B) (hX0 : X n t) : M n (F (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (F (L (D t))) := law_FM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLFM_X

theorem via_DLFE_nil (n t : B) : E (F (L (D t))) := by
  have hE3 : E (F (L (D t))) := law_FE_nil n (L (D t))
  exact hE3
#print axioms via_DLFE_nil

theorem via_DLFC_nil (n t : B) : C (F (L (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  have hC3 : C (F (L (D t))) := law_FC_C n (L (D t)) hC2
  exact hC3
#print axioms via_DLFC_nil

theorem via_DLLG_G (n t : B) (hG0 : G n t) : G n (L (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  have hG3 : G n (L (L (D t))) := law_IG_H n (L (L (D t))) hH3
  exact hG3
#print axioms via_DLLG_G

theorem via_DLLG_H (n t : B) (hH0 : H n t) : G n (L (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  have hG3 : G n (L (L (D t))) := law_IG_H n (L (L (D t))) hH3
  exact hG3
#print axioms via_DLLG_H

theorem via_DLLG_M (n t : B) (hM0 : M n t) : G n (L (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  have hG3 : G n (L (L (D t))) := law_IG_H n (L (L (D t))) hH3
  exact hG3
#print axioms via_DLLG_M

theorem via_DLLG_X (n t : B) (hX0 : X n t) : G n (L (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  have hG3 : G n (L (L (D t))) := law_IG_H n (L (L (D t))) hH3
  exact hG3
#print axioms via_DLLG_X

theorem via_DLLH_G (n t : B) (hG0 : G n t) : H n (L (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLLH_G

theorem via_DLLH_H (n t : B) (hH0 : H n t) : H n (L (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLLH_H

theorem via_DLLH_M (n t : B) (hM0 : M n t) : H n (L (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLLH_M

theorem via_DLLH_X (n t : B) (hX0 : X n t) : H n (L (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hH3 : H n (L (L (D t))) := law_LH_H n (L (D t)) hH2
  exact hH3
#print axioms via_DLLH_X

theorem via_DLLM_G (n t : B) (hG0 : G n t) : M n (L (L (D t))) := by
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (L (L (D t))) := law_LM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLLM_G

theorem via_DLLM_H (n t : B) (hH0 : H n t) : M n (L (L (D t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (L (L (D t))) := law_LM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLLM_H

theorem via_DLLM_M (n t : B) (hM0 : M n t) : M n (L (L (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (L (L (D t))) := law_LM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLLM_M

theorem via_DLLM_X (n t : B) (hX0 : X n t) : M n (L (L (D t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (D t) := law_DH_G n t hG0
  have hH2 : H n (L (D t)) := law_LH_H n (D t) hH1
  have hG2 : G n (L (D t)) := law_IG_H n (L (D t)) hH2
  have hM3 : M n (L (L (D t))) := law_LM_G n (L (D t)) hG2
  exact hM3
#print axioms via_DLLM_X

theorem via_DLLE_nil (n t : B) : E (L (L (D t))) := by
  have hE3 : E (L (L (D t))) := law_LE_nil n (L (D t))
  exact hE3
#print axioms via_DLLE_nil

theorem via_DLLC_nil (n t : B) : C (L (L (D t))) := by
  have hC1 : C (D t) := law_DC_nil n t
  have hC2 : C (L (D t)) := law_LC_C n (D t) hC1
  have hC3 : C (L (L (D t))) := law_LC_C n (L (D t)) hC2
  exact hC3
#print axioms via_DLLC_nil

theorem via_DLPR_nil (n t : B) : R (P (L (D t))) := by
  have hR3 : R (P (L (D t))) := law_PR_nil n (L (D t))
  exact hR3
#print axioms via_DLPR_nil

theorem via_DLPE_nil (n t : B) : E (P (L (D t))) := by
  have hE2 : E (L (D t)) := law_LE_nil n (D t)
  have hE3 : E (P (L (D t))) := law_PE_E n (L (D t)) hE2
  exact hE3
#print axioms via_DLPE_nil

theorem via_DPSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (S (P (D t))) := law_SH_G n (P (D t)) hG2
  have hG3 : G n (S (P (D t))) := law_IG_H n (S (P (D t))) hH3
  exact hG3
#print axioms via_DPSG_MR

theorem via_DPSG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (S (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (S (P (D t))) := law_SH_G n (P (D t)) hG2
  have hG3 : G n (S (P (D t))) := law_IG_H n (S (P (D t))) hH3
  exact hG3
#print axioms via_DPSG_GRE

theorem via_DPSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (S (P (D t))) := law_SH_G n (P (D t)) hG2
  exact hH3
#print axioms via_DPSH_MR

theorem via_DPSH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (S (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (S (P (D t))) := law_SH_G n (P (D t)) hG2
  exact hH3
#print axioms via_DPSH_GRE

theorem via_DPSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hX3 : X n (S (P (D t))) := law_SX_M n (P (D t)) hM2
  exact hX3
#print axioms via_DPSX_MR

theorem via_DPSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hX3 : X n (S (P (D t))) := law_SX_M n (P (D t)) hM2
  exact hX3
#print axioms via_DPSX_GRE

theorem via_DPSR_nil (n t : B) : R (S (P (D t))) := by
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hR3 : R (S (P (D t))) := law_SR_RE n (P (D t)) hR2 hE2
  exact hR3
#print axioms via_DPSR_nil

theorem via_DPSO_nil (n t : B) : O (S (P (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hO3 : O (S (P (D t))) := law_SO_E n (P (D t)) hE2
  exact hO3
#print axioms via_DPSO_nil

theorem via_DPDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (D (P (D t))) := law_DH_G n (P (D t)) hG2
  have hG3 : G n (D (P (D t))) := law_IG_H n (D (P (D t))) hH3
  exact hG3
#print axioms via_DPDG_MR

theorem via_DPDG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (D (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (D (P (D t))) := law_DH_G n (P (D t)) hG2
  have hG3 : G n (D (P (D t))) := law_IG_H n (D (P (D t))) hH3
  exact hG3
#print axioms via_DPDG_GRE

theorem via_DPDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (D (P (D t))) := law_DH_G n (P (D t)) hG2
  exact hH3
#print axioms via_DPDH_MR

theorem via_DPDH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (D (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (D (P (D t))) := law_DH_G n (P (D t)) hG2
  exact hH3
#print axioms via_DPDH_GRE

theorem via_DPDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hM3 : M n (D (P (D t))) := law_DM_M n (P (D t)) hM2
  exact hM3
#print axioms via_DPDM_MR

theorem via_DPDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hM3 : M n (D (P (D t))) := law_DM_M n (P (D t)) hM2
  exact hM3
#print axioms via_DPDM_GRE

theorem via_DPDE_nil (n t : B) : E (D (P (D t))) := by
  have hE3 : E (D (P (D t))) := law_DE_nil n (P (D t))
  exact hE3
#print axioms via_DPDE_nil

theorem via_DPDW_nil (n t : B) : W (D (P (D t))) := by
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hW3 : W (D (P (D t))) := law_DW_RE n (P (D t)) hR2 hE2
  exact hW3
#print axioms via_DPDW_nil

theorem via_DPDC_nil (n t : B) : C (D (P (D t))) := by
  have hC3 : C (D (P (D t))) := law_DC_nil n (P (D t))
  exact hC3
#print axioms via_DPDC_nil

theorem via_DPQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (Q (P (D t))) := law_QH_G n (P (D t)) hG2
  have hG3 : G n (Q (P (D t))) := law_IG_H n (Q (P (D t))) hH3
  exact hG3
#print axioms via_DPQG_MR

theorem via_DPQG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (Q (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (Q (P (D t))) := law_QH_G n (P (D t)) hG2
  have hG3 : G n (Q (P (D t))) := law_IG_H n (Q (P (D t))) hH3
  exact hG3
#print axioms via_DPQG_GRE

theorem via_DPQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (Q (P (D t))) := law_QH_G n (P (D t)) hG2
  exact hH3
#print axioms via_DPQH_MR

theorem via_DPQH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (Q (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hH3 : H n (Q (P (D t))) := law_QH_G n (P (D t)) hG2
  exact hH3
#print axioms via_DPQH_GRE

theorem via_DPQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hM3 : M n (Q (P (D t))) := law_QM_M n (P (D t)) hM2
  exact hM3
#print axioms via_DPQM_MR

theorem via_DPQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hM3 : M n (Q (P (D t))) := law_QM_M n (P (D t)) hM2
  exact hM3
#print axioms via_DPQM_GRE

theorem via_DPQE_nil (n t : B) : E (Q (P (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hE3 : E (Q (P (D t))) := law_QE_E n (P (D t)) hE2
  exact hE3
#print axioms via_DPQE_nil

theorem via_DPQW_nil (n t : B) : W (Q (P (D t))) := by
  have hW3 : W (Q (P (D t))) := law_QW_nil n (P (D t))
  exact hW3
#print axioms via_DPQW_nil

theorem via_DPQC_nil (n t : B) : C (Q (P (D t))) := by
  have hW3 : W (Q (P (D t))) := law_QW_nil n (P (D t))
  have hC3 : C (Q (P (D t))) := law_IC_W n (Q (P (D t))) hW3
  exact hC3
#print axioms via_DPQC_nil

theorem via_DPFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (F (P (D t))) := law_FM_G n (P (D t)) hG2
  have hG3 : G n (F (P (D t))) := law_IG_M n (F (P (D t))) hM3
  exact hG3
#print axioms via_DPFG_MR

theorem via_DPFG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (F (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (F (P (D t))) := law_FM_G n (P (D t)) hG2
  have hG3 : G n (F (P (D t))) := law_IG_M n (F (P (D t))) hM3
  exact hG3
#print axioms via_DPFG_GRE

theorem via_DPFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (F (P (D t))) := law_FM_G n (P (D t)) hG2
  exact hM3
#print axioms via_DPFM_MR

theorem via_DPFM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (F (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (F (P (D t))) := law_FM_G n (P (D t)) hG2
  exact hM3
#print axioms via_DPFM_GRE

theorem via_DPFR_nil (n t : B) : R (F (P (D t))) := by
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hR3 : R (F (P (D t))) := law_FR_RE n (P (D t)) hR2 hE2
  exact hR3
#print axioms via_DPFR_nil

theorem via_DPFE_nil (n t : B) : E (F (P (D t))) := by
  have hE3 : E (F (P (D t))) := law_FE_nil n (P (D t))
  exact hE3
#print axioms via_DPFE_nil

theorem via_DPLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (L (P (D t))) := law_LM_G n (P (D t)) hG2
  have hG3 : G n (L (P (D t))) := law_IG_M n (L (P (D t))) hM3
  exact hG3
#print axioms via_DPLG_MR

theorem via_DPLG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (L (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (L (P (D t))) := law_LM_G n (P (D t)) hG2
  have hG3 : G n (L (P (D t))) := law_IG_M n (L (P (D t))) hM3
  exact hG3
#print axioms via_DPLG_GRE

theorem via_DPLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (L (P (D t))) := law_LM_G n (P (D t)) hG2
  exact hM3
#print axioms via_DPLM_MR

theorem via_DPLM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (L (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hM3 : M n (L (P (D t))) := law_LM_G n (P (D t)) hG2
  exact hM3
#print axioms via_DPLM_GRE

theorem via_DPLR_nil (n t : B) : R (L (P (D t))) := by
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hR3 : R (L (P (D t))) := law_LR_RE n (P (D t)) hR2 hE2
  exact hR3
#print axioms via_DPLR_nil

theorem via_DPLE_nil (n t : B) : E (L (P (D t))) := by
  have hE3 : E (L (P (D t))) := law_LE_nil n (P (D t))
  exact hE3
#print axioms via_DPLE_nil

theorem via_DPPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hG3 : G n (P (P (D t))) := law_PG_GR n (P (D t)) hG2 hR2
  exact hG3
#print axioms via_DPPG_MR

theorem via_DPPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hG3 : G n (P (P (D t))) := law_PG_GR n (P (D t)) hG2 hR2
  exact hG3
#print axioms via_DPPG_GRE

theorem via_DPPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (P (D t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hE0 : E t := law_IE_M n t hM0
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hG3 : G n (P (P (D t))) := law_PG_GR n (P (D t)) hG2 hR2
  have hR3 : R (P (P (D t))) := law_PR_nil n (P (D t))
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hE3 : E (P (P (D t))) := law_PE_E n (P (D t)) hE2
  have hM3 : M n (P (P (D t))) := law_IM_GRE n (P (P (D t))) hG3 hR3 hE3
  exact hM3
#print axioms via_DPPM_MR

theorem via_DPPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (P (D t))) := by
  have hM2 : M n (P (D t)) := add_DPM_GRE n t hG0 hR0 hE0
  have hG2 : G n (P (D t)) := law_IG_M n (P (D t)) hM2
  have hR2 : R (P (D t)) := law_PR_nil n (D t)
  have hG3 : G n (P (P (D t))) := law_PG_GR n (P (D t)) hG2 hR2
  have hR3 : R (P (P (D t))) := law_PR_nil n (P (D t))
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hE3 : E (P (P (D t))) := law_PE_E n (P (D t)) hE2
  have hM3 : M n (P (P (D t))) := law_IM_GRE n (P (P (D t))) hG3 hR3 hE3
  exact hM3
#print axioms via_DPPM_GRE

theorem via_DPPR_nil (n t : B) : R (P (P (D t))) := by
  have hR3 : R (P (P (D t))) := law_PR_nil n (P (D t))
  exact hR3
#print axioms via_DPPR_nil

theorem via_DPPE_nil (n t : B) : E (P (P (D t))) := by
  have hE1 : E (D t) := law_DE_nil n t
  have hE2 : E (P (D t)) := law_PE_E n (D t) hE1
  have hE3 : E (P (P (D t))) := law_PE_E n (P (D t)) hE2
  exact hE3
#print axioms via_DPPE_nil

theorem via_QSSG_G (n t : B) (hG0 : G n t) : G n (S (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  have hG3 : G n (S (S (Q t))) := law_IG_H n (S (S (Q t))) hH3
  exact hG3
#print axioms via_QSSG_G

theorem via_QSSG_H (n t : B) (hH0 : H n t) : G n (S (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  have hG3 : G n (S (S (Q t))) := law_IG_H n (S (S (Q t))) hH3
  exact hG3
#print axioms via_QSSG_H

theorem via_QSSG_M (n t : B) (hM0 : M n t) : G n (S (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  have hG3 : G n (S (S (Q t))) := law_IG_H n (S (S (Q t))) hH3
  exact hG3
#print axioms via_QSSG_M

theorem via_QSSG_X (n t : B) (hX0 : X n t) : G n (S (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  have hG3 : G n (S (S (Q t))) := law_IG_H n (S (S (Q t))) hH3
  exact hG3
#print axioms via_QSSG_X

theorem via_QSSH_G (n t : B) (hG0 : G n t) : H n (S (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSSH_G

theorem via_QSSH_H (n t : B) (hH0 : H n t) : H n (S (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSSH_H

theorem via_QSSH_M (n t : B) (hM0 : M n t) : H n (S (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSSH_M

theorem via_QSSH_X (n t : B) (hX0 : X n t) : H n (S (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (S (S (Q t))) := law_SH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSSH_X

theorem via_QSSE_M (n t : B) (hM0 : M n t) : E (S (S (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hE3 : E (S (S (Q t))) := law_SE_O n (S (Q t)) hO2
  exact hE3
#print axioms via_QSSE_M

theorem via_QSSE_E (n t : B) (hE0 : E t) : E (S (S (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hE3 : E (S (S (Q t))) := law_SE_O n (S (Q t)) hO2
  exact hE3
#print axioms via_QSSE_E

theorem via_QSSO_X (n t : B) (hX0 : X n t) : O (S (S (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hO3 : O (S (S (Q t))) := law_SO_E n (S (Q t)) hE2
  exact hO3
#print axioms via_QSSO_X

theorem via_QSSO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (S (S (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hO3 : O (S (S (Q t))) := law_SO_E n (S (Q t)) hE2
  exact hO3
#print axioms via_QSSO_HR

theorem via_QSSO_O (n t : B) (hO0 : O t) : O (S (S (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hO3 : O (S (S (Q t))) := law_SO_E n (S (Q t)) hE2
  exact hO3
#print axioms via_QSSO_O

theorem via_QSSC_M (n t : B) (hM0 : M n t) : C (S (S (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hC3 : C (S (S (Q t))) := law_SC_O n (S (Q t)) hO2
  exact hC3
#print axioms via_QSSC_M

theorem via_QSSC_E (n t : B) (hE0 : E t) : C (S (S (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hC3 : C (S (S (Q t))) := law_SC_O n (S (Q t)) hO2
  exact hC3
#print axioms via_QSSC_E

theorem via_QSDG_G (n t : B) (hG0 : G n t) : G n (D (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  have hG3 : G n (D (S (Q t))) := law_IG_H n (D (S (Q t))) hH3
  exact hG3
#print axioms via_QSDG_G

theorem via_QSDG_H (n t : B) (hH0 : H n t) : G n (D (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  have hG3 : G n (D (S (Q t))) := law_IG_H n (D (S (Q t))) hH3
  exact hG3
#print axioms via_QSDG_H

theorem via_QSDG_M (n t : B) (hM0 : M n t) : G n (D (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  have hG3 : G n (D (S (Q t))) := law_IG_H n (D (S (Q t))) hH3
  exact hG3
#print axioms via_QSDG_M

theorem via_QSDG_X (n t : B) (hX0 : X n t) : G n (D (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  have hG3 : G n (D (S (Q t))) := law_IG_H n (D (S (Q t))) hH3
  exact hG3
#print axioms via_QSDG_X

theorem via_QSDH_G (n t : B) (hG0 : G n t) : H n (D (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSDH_G

theorem via_QSDH_H (n t : B) (hH0 : H n t) : H n (D (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSDH_H

theorem via_QSDH_M (n t : B) (hM0 : M n t) : H n (D (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSDH_M

theorem via_QSDH_X (n t : B) (hX0 : X n t) : H n (D (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (D (S (Q t))) := law_DH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSDH_X

theorem via_QSDE_nil (n t : B) : E (D (S (Q t))) := by
  have hE3 : E (D (S (Q t))) := law_DE_nil n (S (Q t))
  exact hE3
#print axioms via_QSDE_nil

theorem via_QSDC_nil (n t : B) : C (D (S (Q t))) := by
  have hC3 : C (D (S (Q t))) := law_DC_nil n (S (Q t))
  exact hC3
#print axioms via_QSDC_nil

theorem via_QSQG_G (n t : B) (hG0 : G n t) : G n (Q (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  have hG3 : G n (Q (S (Q t))) := law_IG_H n (Q (S (Q t))) hH3
  exact hG3
#print axioms via_QSQG_G

theorem via_QSQG_H (n t : B) (hH0 : H n t) : G n (Q (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  have hG3 : G n (Q (S (Q t))) := law_IG_H n (Q (S (Q t))) hH3
  exact hG3
#print axioms via_QSQG_H

theorem via_QSQG_M (n t : B) (hM0 : M n t) : G n (Q (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  have hG3 : G n (Q (S (Q t))) := law_IG_H n (Q (S (Q t))) hH3
  exact hG3
#print axioms via_QSQG_M

theorem via_QSQG_X (n t : B) (hX0 : X n t) : G n (Q (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  have hG3 : G n (Q (S (Q t))) := law_IG_H n (Q (S (Q t))) hH3
  exact hG3
#print axioms via_QSQG_X

theorem via_QSQH_G (n t : B) (hG0 : G n t) : H n (Q (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSQH_G

theorem via_QSQH_H (n t : B) (hH0 : H n t) : H n (Q (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSQH_H

theorem via_QSQH_M (n t : B) (hM0 : M n t) : H n (Q (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSQH_M

theorem via_QSQH_X (n t : B) (hX0 : X n t) : H n (Q (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hH3 : H n (Q (S (Q t))) := law_QH_G n (S (Q t)) hG2
  exact hH3
#print axioms via_QSQH_X

theorem via_QSQX_M (n t : B) (hM0 : M n t) : X n (Q (S (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hX3 : X n (Q (S (Q t))) := law_QX_X n (S (Q t)) hX2
  exact hX3
#print axioms via_QSQX_M

theorem via_QSQX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (Q (S (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hX3 : X n (Q (S (Q t))) := law_QX_X n (S (Q t)) hX2
  exact hX3
#print axioms via_QSQX_GRE

theorem via_QSQE_X (n t : B) (hX0 : X n t) : E (Q (S (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hE3 : E (Q (S (Q t))) := law_QE_E n (S (Q t)) hE2
  exact hE3
#print axioms via_QSQE_X

theorem via_QSQE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (Q (S (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hE3 : E (Q (S (Q t))) := law_QE_E n (S (Q t)) hE2
  exact hE3
#print axioms via_QSQE_HR

theorem via_QSQE_O (n t : B) (hO0 : O t) : E (Q (S (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hE3 : E (Q (S (Q t))) := law_QE_E n (S (Q t)) hE2
  exact hE3
#print axioms via_QSQE_O

theorem via_QSQO_M (n t : B) (hM0 : M n t) : O (Q (S (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hO3 : O (Q (S (Q t))) := law_QO_O n (S (Q t)) hO2
  exact hO3
#print axioms via_QSQO_M

theorem via_QSQO_E (n t : B) (hE0 : E t) : O (Q (S (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hO3 : O (Q (S (Q t))) := law_QO_O n (S (Q t)) hO2
  exact hO3
#print axioms via_QSQO_E

theorem via_QSQW_nil (n t : B) : W (Q (S (Q t))) := by
  have hW3 : W (Q (S (Q t))) := law_QW_nil n (S (Q t))
  exact hW3
#print axioms via_QSQW_nil

theorem via_QSQC_nil (n t : B) : C (Q (S (Q t))) := by
  have hW3 : W (Q (S (Q t))) := law_QW_nil n (S (Q t))
  have hC3 : C (Q (S (Q t))) := law_IC_W n (Q (S (Q t))) hW3
  exact hC3
#print axioms via_QSQC_nil

theorem via_QSFG_G (n t : B) (hG0 : G n t) : G n (F (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  have hG3 : G n (F (S (Q t))) := law_IG_H n (F (S (Q t))) hH3
  exact hG3
#print axioms via_QSFG_G

theorem via_QSFG_H (n t : B) (hH0 : H n t) : G n (F (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  have hG3 : G n (F (S (Q t))) := law_IG_H n (F (S (Q t))) hH3
  exact hG3
#print axioms via_QSFG_H

theorem via_QSFG_M (n t : B) (hM0 : M n t) : G n (F (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  have hG3 : G n (F (S (Q t))) := law_IG_H n (F (S (Q t))) hH3
  exact hG3
#print axioms via_QSFG_M

theorem via_QSFG_X (n t : B) (hX0 : X n t) : G n (F (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  have hG3 : G n (F (S (Q t))) := law_IG_H n (F (S (Q t))) hH3
  exact hG3
#print axioms via_QSFG_X

theorem via_QSFH_G (n t : B) (hG0 : G n t) : H n (F (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSFH_G

theorem via_QSFH_H (n t : B) (hH0 : H n t) : H n (F (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSFH_H

theorem via_QSFH_M (n t : B) (hM0 : M n t) : H n (F (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSFH_M

theorem via_QSFH_X (n t : B) (hX0 : X n t) : H n (F (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (F (S (Q t))) := law_FH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSFH_X

theorem via_QSFM_G (n t : B) (hG0 : G n t) : M n (F (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (F (S (Q t))) := law_FM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSFM_G

theorem via_QSFM_H (n t : B) (hH0 : H n t) : M n (F (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (F (S (Q t))) := law_FM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSFM_H

theorem via_QSFM_M (n t : B) (hM0 : M n t) : M n (F (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (F (S (Q t))) := law_FM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSFM_M

theorem via_QSFM_X (n t : B) (hX0 : X n t) : M n (F (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (F (S (Q t))) := law_FM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSFM_X

theorem via_QSFE_nil (n t : B) : E (F (S (Q t))) := by
  have hE3 : E (F (S (Q t))) := law_FE_nil n (S (Q t))
  exact hE3
#print axioms via_QSFE_nil

theorem via_QSFC_nil (n t : B) : C (F (S (Q t))) := by
  have hC3 : C (F (S (Q t))) := add_SFC_nil n (Q t)
  exact hC3
#print axioms via_QSFC_nil

theorem via_QSLG_G (n t : B) (hG0 : G n t) : G n (L (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  have hG3 : G n (L (S (Q t))) := law_IG_H n (L (S (Q t))) hH3
  exact hG3
#print axioms via_QSLG_G

theorem via_QSLG_H (n t : B) (hH0 : H n t) : G n (L (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  have hG3 : G n (L (S (Q t))) := law_IG_H n (L (S (Q t))) hH3
  exact hG3
#print axioms via_QSLG_H

theorem via_QSLG_M (n t : B) (hM0 : M n t) : G n (L (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  have hG3 : G n (L (S (Q t))) := law_IG_H n (L (S (Q t))) hH3
  exact hG3
#print axioms via_QSLG_M

theorem via_QSLG_X (n t : B) (hX0 : X n t) : G n (L (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  have hG3 : G n (L (S (Q t))) := law_IG_H n (L (S (Q t))) hH3
  exact hG3
#print axioms via_QSLG_X

theorem via_QSLH_G (n t : B) (hG0 : G n t) : H n (L (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSLH_G

theorem via_QSLH_H (n t : B) (hH0 : H n t) : H n (L (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSLH_H

theorem via_QSLH_M (n t : B) (hM0 : M n t) : H n (L (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSLH_M

theorem via_QSLH_X (n t : B) (hX0 : X n t) : H n (L (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hH3 : H n (L (S (Q t))) := law_LH_H n (S (Q t)) hH2
  exact hH3
#print axioms via_QSLH_X

theorem via_QSLM_G (n t : B) (hG0 : G n t) : M n (L (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (L (S (Q t))) := law_LM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSLM_G

theorem via_QSLM_H (n t : B) (hH0 : H n t) : M n (L (S (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (L (S (Q t))) := law_LM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSLM_H

theorem via_QSLM_M (n t : B) (hM0 : M n t) : M n (L (S (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (L (S (Q t))) := law_LM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSLM_M

theorem via_QSLM_X (n t : B) (hX0 : X n t) : M n (L (S (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hM3 : M n (L (S (Q t))) := law_LM_G n (S (Q t)) hG2
  exact hM3
#print axioms via_QSLM_X

theorem via_QSLE_nil (n t : B) : E (L (S (Q t))) := by
  have hE3 : E (L (S (Q t))) := law_LE_nil n (S (Q t))
  exact hE3
#print axioms via_QSLE_nil

theorem via_QSLC_nil (n t : B) : C (L (S (Q t))) := by
  have hC3 : C (L (S (Q t))) := add_SLC_nil n (Q t)
  exact hC3
#print axioms via_QSLC_nil

theorem via_QSPG_M (n t : B) (hM0 : M n t) : G n (P (S (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hH3 : H n (P (S (Q t))) := law_PH_X n (S (Q t)) hX2
  have hG3 : G n (P (S (Q t))) := law_IG_H n (P (S (Q t))) hH3
  exact hG3
#print axioms via_QSPG_M

theorem via_QSPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (S (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (S (Q t)) := law_SH_G n (Q t) hG1
  have hG2 : G n (S (Q t)) := law_IG_H n (S (Q t)) hH2
  have hR2 : R (S (Q t)) := add_QSR_RE n t hR0 hE0
  have hG3 : G n (P (S (Q t))) := law_PG_GR n (S (Q t)) hG2 hR2
  exact hG3
#print axioms via_QSPG_GRE

theorem via_QSPH_M (n t : B) (hM0 : M n t) : H n (P (S (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hH3 : H n (P (S (Q t))) := law_PH_X n (S (Q t)) hX2
  exact hH3
#print axioms via_QSPH_M

theorem via_QSPH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (P (S (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hH3 : H n (P (S (Q t))) := law_PH_X n (S (Q t)) hX2
  exact hH3
#print axioms via_QSPH_GRE

theorem via_QSPX_M (n t : B) (hM0 : M n t) : X n (P (S (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hH3 : H n (P (S (Q t))) := law_PH_X n (S (Q t)) hX2
  have hR3 : R (P (S (Q t))) := law_PR_nil n (S (Q t))
  have hX3 : X n (P (S (Q t))) := law_IX_HR n (P (S (Q t))) hH3 hR3
  exact hX3
#print axioms via_QSPX_M

theorem via_QSPX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (P (S (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hX2 : X n (S (Q t)) := law_SX_M n (Q t) hM1
  have hH3 : H n (P (S (Q t))) := law_PH_X n (S (Q t)) hX2
  have hR3 : R (P (S (Q t))) := law_PR_nil n (S (Q t))
  have hX3 : X n (P (S (Q t))) := law_IX_HR n (P (S (Q t))) hH3 hR3
  exact hX3
#print axioms via_QSPX_GRE

theorem via_QSPR_nil (n t : B) : R (P (S (Q t))) := by
  have hR3 : R (P (S (Q t))) := law_PR_nil n (S (Q t))
  exact hR3
#print axioms via_QSPR_nil

theorem via_QSPE_X (n t : B) (hX0 : X n t) : E (P (S (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hE3 : E (P (S (Q t))) := law_PE_E n (S (Q t)) hE2
  exact hE3
#print axioms via_QSPE_X

theorem via_QSPE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (P (S (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hE3 : E (P (S (Q t))) := law_PE_E n (S (Q t)) hE2
  exact hE3
#print axioms via_QSPE_HR

theorem via_QSPE_O (n t : B) (hO0 : O t) : E (P (S (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hE2 : E (S (Q t)) := law_SE_O n (Q t) hO1
  have hE3 : E (P (S (Q t))) := law_PE_E n (S (Q t)) hE2
  exact hE3
#print axioms via_QSPE_O

theorem via_QSPO_M (n t : B) (hM0 : M n t) : O (P (S (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hO3 : O (P (S (Q t))) := law_PO_O n (S (Q t)) hO2
  exact hO3
#print axioms via_QSPO_M

theorem via_QSPO_E (n t : B) (hE0 : E t) : O (P (S (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hO2 : O (S (Q t)) := law_SO_E n (Q t) hE1
  have hO3 : O (P (S (Q t))) := law_PO_O n (S (Q t)) hO2
  exact hO3
#print axioms via_QSPO_E

theorem via_QDSG_G (n t : B) (hG0 : G n t) : G n (S (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  have hG3 : G n (S (D (Q t))) := law_IG_H n (S (D (Q t))) hH3
  exact hG3
#print axioms via_QDSG_G

theorem via_QDSG_H (n t : B) (hH0 : H n t) : G n (S (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  have hG3 : G n (S (D (Q t))) := law_IG_H n (S (D (Q t))) hH3
  exact hG3
#print axioms via_QDSG_H

theorem via_QDSG_M (n t : B) (hM0 : M n t) : G n (S (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  have hG3 : G n (S (D (Q t))) := law_IG_H n (S (D (Q t))) hH3
  exact hG3
#print axioms via_QDSG_M

theorem via_QDSG_X (n t : B) (hX0 : X n t) : G n (S (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  have hG3 : G n (S (D (Q t))) := law_IG_H n (S (D (Q t))) hH3
  exact hG3
#print axioms via_QDSG_X

theorem via_QDSH_G (n t : B) (hG0 : G n t) : H n (S (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDSH_G

theorem via_QDSH_H (n t : B) (hH0 : H n t) : H n (S (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDSH_H

theorem via_QDSH_M (n t : B) (hM0 : M n t) : H n (S (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDSH_M

theorem via_QDSH_X (n t : B) (hX0 : X n t) : H n (S (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (S (D (Q t))) := law_SH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDSH_X

theorem via_QDSX_M (n t : B) (hM0 : M n t) : X n (S (D (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  have hX3 : X n (S (D (Q t))) := law_SX_M n (D (Q t)) hM2
  exact hX3
#print axioms via_QDSX_M

theorem via_QDSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (D (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  have hX3 : X n (S (D (Q t))) := law_SX_M n (D (Q t)) hM2
  exact hX3
#print axioms via_QDSX_GRE

theorem via_QDSO_nil (n t : B) : O (S (D (Q t))) := by
  have hE2 : E (D (Q t)) := law_DE_nil n (Q t)
  have hO3 : O (S (D (Q t))) := law_SO_E n (D (Q t)) hE2
  exact hO3
#print axioms via_QDSO_nil

theorem via_QDDG_G (n t : B) (hG0 : G n t) : G n (D (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  have hG3 : G n (D (D (Q t))) := law_IG_H n (D (D (Q t))) hH3
  exact hG3
#print axioms via_QDDG_G

theorem via_QDDG_H (n t : B) (hH0 : H n t) : G n (D (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  have hG3 : G n (D (D (Q t))) := law_IG_H n (D (D (Q t))) hH3
  exact hG3
#print axioms via_QDDG_H

theorem via_QDDG_M (n t : B) (hM0 : M n t) : G n (D (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  have hG3 : G n (D (D (Q t))) := law_IG_H n (D (D (Q t))) hH3
  exact hG3
#print axioms via_QDDG_M

theorem via_QDDG_X (n t : B) (hX0 : X n t) : G n (D (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  have hG3 : G n (D (D (Q t))) := law_IG_H n (D (D (Q t))) hH3
  exact hG3
#print axioms via_QDDG_X

theorem via_QDDH_G (n t : B) (hG0 : G n t) : H n (D (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDDH_G

theorem via_QDDH_H (n t : B) (hH0 : H n t) : H n (D (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDDH_H

theorem via_QDDH_M (n t : B) (hM0 : M n t) : H n (D (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDDH_M

theorem via_QDDH_X (n t : B) (hX0 : X n t) : H n (D (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (D (D (Q t))) := law_DH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDDH_X

theorem via_QDDM_M (n t : B) (hM0 : M n t) : M n (D (D (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  have hM3 : M n (D (D (Q t))) := law_DM_M n (D (Q t)) hM2
  exact hM3
#print axioms via_QDDM_M

theorem via_QDDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (D (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  have hM3 : M n (D (D (Q t))) := law_DM_M n (D (Q t)) hM2
  exact hM3
#print axioms via_QDDM_GRE

theorem via_QDDE_nil (n t : B) : E (D (D (Q t))) := by
  have hE3 : E (D (D (Q t))) := law_DE_nil n (D (Q t))
  exact hE3
#print axioms via_QDDE_nil

theorem via_QDDW_nil (n t : B) : W (D (D (Q t))) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hW3 : W (D (D (Q t))) := add_DDW_W n (Q t) hW1
  exact hW3
#print axioms via_QDDW_nil

theorem via_QDDC_nil (n t : B) : C (D (D (Q t))) := by
  have hC3 : C (D (D (Q t))) := law_DC_nil n (D (Q t))
  exact hC3
#print axioms via_QDDC_nil

theorem via_QDQG_G (n t : B) (hG0 : G n t) : G n (Q (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  have hG3 : G n (Q (D (Q t))) := law_IG_H n (Q (D (Q t))) hH3
  exact hG3
#print axioms via_QDQG_G

theorem via_QDQG_H (n t : B) (hH0 : H n t) : G n (Q (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  have hG3 : G n (Q (D (Q t))) := law_IG_H n (Q (D (Q t))) hH3
  exact hG3
#print axioms via_QDQG_H

theorem via_QDQG_M (n t : B) (hM0 : M n t) : G n (Q (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  have hG3 : G n (Q (D (Q t))) := law_IG_H n (Q (D (Q t))) hH3
  exact hG3
#print axioms via_QDQG_M

theorem via_QDQG_X (n t : B) (hX0 : X n t) : G n (Q (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  have hG3 : G n (Q (D (Q t))) := law_IG_H n (Q (D (Q t))) hH3
  exact hG3
#print axioms via_QDQG_X

theorem via_QDQH_G (n t : B) (hG0 : G n t) : H n (Q (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDQH_G

theorem via_QDQH_H (n t : B) (hH0 : H n t) : H n (Q (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDQH_H

theorem via_QDQH_M (n t : B) (hM0 : M n t) : H n (Q (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDQH_M

theorem via_QDQH_X (n t : B) (hX0 : X n t) : H n (Q (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hH3 : H n (Q (D (Q t))) := law_QH_G n (D (Q t)) hG2
  exact hH3
#print axioms via_QDQH_X

theorem via_QDQM_M (n t : B) (hM0 : M n t) : M n (Q (D (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  have hM3 : M n (Q (D (Q t))) := law_QM_M n (D (Q t)) hM2
  exact hM3
#print axioms via_QDQM_M

theorem via_QDQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (D (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (D (Q t)) := law_DM_M n (Q t) hM1
  have hM3 : M n (Q (D (Q t))) := law_QM_M n (D (Q t)) hM2
  exact hM3
#print axioms via_QDQM_GRE

theorem via_QDQE_nil (n t : B) : E (Q (D (Q t))) := by
  have hE2 : E (D (Q t)) := law_DE_nil n (Q t)
  have hE3 : E (Q (D (Q t))) := law_QE_E n (D (Q t)) hE2
  exact hE3
#print axioms via_QDQE_nil

theorem via_QDQW_nil (n t : B) : W (Q (D (Q t))) := by
  have hW3 : W (Q (D (Q t))) := law_QW_nil n (D (Q t))
  exact hW3
#print axioms via_QDQW_nil

theorem via_QDQC_nil (n t : B) : C (Q (D (Q t))) := by
  have hW3 : W (Q (D (Q t))) := law_QW_nil n (D (Q t))
  have hC3 : C (Q (D (Q t))) := law_IC_W n (Q (D (Q t))) hW3
  exact hC3
#print axioms via_QDQC_nil

theorem via_QDFG_G (n t : B) (hG0 : G n t) : G n (F (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  have hG3 : G n (F (D (Q t))) := law_IG_H n (F (D (Q t))) hH3
  exact hG3
#print axioms via_QDFG_G

theorem via_QDFG_H (n t : B) (hH0 : H n t) : G n (F (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  have hG3 : G n (F (D (Q t))) := law_IG_H n (F (D (Q t))) hH3
  exact hG3
#print axioms via_QDFG_H

theorem via_QDFG_M (n t : B) (hM0 : M n t) : G n (F (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  have hG3 : G n (F (D (Q t))) := law_IG_H n (F (D (Q t))) hH3
  exact hG3
#print axioms via_QDFG_M

theorem via_QDFG_X (n t : B) (hX0 : X n t) : G n (F (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  have hG3 : G n (F (D (Q t))) := law_IG_H n (F (D (Q t))) hH3
  exact hG3
#print axioms via_QDFG_X

theorem via_QDFH_G (n t : B) (hG0 : G n t) : H n (F (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDFH_G

theorem via_QDFH_H (n t : B) (hH0 : H n t) : H n (F (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDFH_H

theorem via_QDFH_M (n t : B) (hM0 : M n t) : H n (F (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDFH_M

theorem via_QDFH_X (n t : B) (hX0 : X n t) : H n (F (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (F (D (Q t))) := law_FH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDFH_X

theorem via_QDFM_G (n t : B) (hG0 : G n t) : M n (F (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (F (D (Q t))) := law_FM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDFM_G

theorem via_QDFM_H (n t : B) (hH0 : H n t) : M n (F (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (F (D (Q t))) := law_FM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDFM_H

theorem via_QDFM_M (n t : B) (hM0 : M n t) : M n (F (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (F (D (Q t))) := law_FM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDFM_M

theorem via_QDFM_X (n t : B) (hX0 : X n t) : M n (F (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (F (D (Q t))) := law_FM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDFM_X

theorem via_QDFE_nil (n t : B) : E (F (D (Q t))) := by
  have hE3 : E (F (D (Q t))) := law_FE_nil n (D (Q t))
  exact hE3
#print axioms via_QDFE_nil

theorem via_QDFC_nil (n t : B) : C (F (D (Q t))) := by
  have hC2 : C (D (Q t)) := law_DC_nil n (Q t)
  have hC3 : C (F (D (Q t))) := law_FC_C n (D (Q t)) hC2
  exact hC3
#print axioms via_QDFC_nil

theorem via_QDLG_G (n t : B) (hG0 : G n t) : G n (L (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  have hG3 : G n (L (D (Q t))) := law_IG_H n (L (D (Q t))) hH3
  exact hG3
#print axioms via_QDLG_G

theorem via_QDLG_H (n t : B) (hH0 : H n t) : G n (L (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  have hG3 : G n (L (D (Q t))) := law_IG_H n (L (D (Q t))) hH3
  exact hG3
#print axioms via_QDLG_H

theorem via_QDLG_M (n t : B) (hM0 : M n t) : G n (L (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  have hG3 : G n (L (D (Q t))) := law_IG_H n (L (D (Q t))) hH3
  exact hG3
#print axioms via_QDLG_M

theorem via_QDLG_X (n t : B) (hX0 : X n t) : G n (L (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  have hG3 : G n (L (D (Q t))) := law_IG_H n (L (D (Q t))) hH3
  exact hG3
#print axioms via_QDLG_X

theorem via_QDLH_G (n t : B) (hG0 : G n t) : H n (L (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDLH_G

theorem via_QDLH_H (n t : B) (hH0 : H n t) : H n (L (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDLH_H

theorem via_QDLH_M (n t : B) (hM0 : M n t) : H n (L (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDLH_M

theorem via_QDLH_X (n t : B) (hX0 : X n t) : H n (L (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hH3 : H n (L (D (Q t))) := law_LH_H n (D (Q t)) hH2
  exact hH3
#print axioms via_QDLH_X

theorem via_QDLM_G (n t : B) (hG0 : G n t) : M n (L (D (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (L (D (Q t))) := law_LM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDLM_G

theorem via_QDLM_H (n t : B) (hH0 : H n t) : M n (L (D (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (L (D (Q t))) := law_LM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDLM_H

theorem via_QDLM_M (n t : B) (hM0 : M n t) : M n (L (D (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (L (D (Q t))) := law_LM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDLM_M

theorem via_QDLM_X (n t : B) (hX0 : X n t) : M n (L (D (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (D (Q t)) := law_DH_G n (Q t) hG1
  have hG2 : G n (D (Q t)) := law_IG_H n (D (Q t)) hH2
  have hM3 : M n (L (D (Q t))) := law_LM_G n (D (Q t)) hG2
  exact hM3
#print axioms via_QDLM_X

theorem via_QDLE_nil (n t : B) : E (L (D (Q t))) := by
  have hE3 : E (L (D (Q t))) := law_LE_nil n (D (Q t))
  exact hE3
#print axioms via_QDLE_nil

theorem via_QDLC_nil (n t : B) : C (L (D (Q t))) := by
  have hC2 : C (D (Q t)) := law_DC_nil n (Q t)
  have hC3 : C (L (D (Q t))) := law_LC_C n (D (Q t)) hC2
  exact hC3
#print axioms via_QDLC_nil

theorem via_QDPR_nil (n t : B) : R (P (D (Q t))) := by
  have hR3 : R (P (D (Q t))) := law_PR_nil n (D (Q t))
  exact hR3
#print axioms via_QDPR_nil

theorem via_QDPE_nil (n t : B) : E (P (D (Q t))) := by
  have hE2 : E (D (Q t)) := law_DE_nil n (Q t)
  have hE3 : E (P (D (Q t))) := law_PE_E n (D (Q t)) hE2
  exact hE3
#print axioms via_QDPE_nil

theorem via_QQSG_G (n t : B) (hG0 : G n t) : G n (S (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  have hG3 : G n (S (Q (Q t))) := law_IG_H n (S (Q (Q t))) hH3
  exact hG3
#print axioms via_QQSG_G

theorem via_QQSG_H (n t : B) (hH0 : H n t) : G n (S (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  have hG3 : G n (S (Q (Q t))) := law_IG_H n (S (Q (Q t))) hH3
  exact hG3
#print axioms via_QQSG_H

theorem via_QQSG_M (n t : B) (hM0 : M n t) : G n (S (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  have hG3 : G n (S (Q (Q t))) := law_IG_H n (S (Q (Q t))) hH3
  exact hG3
#print axioms via_QQSG_M

theorem via_QQSG_X (n t : B) (hX0 : X n t) : G n (S (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  have hG3 : G n (S (Q (Q t))) := law_IG_H n (S (Q (Q t))) hH3
  exact hG3
#print axioms via_QQSG_X

theorem via_QQSH_G (n t : B) (hG0 : G n t) : H n (S (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQSH_G

theorem via_QQSH_H (n t : B) (hH0 : H n t) : H n (S (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQSH_H

theorem via_QQSH_M (n t : B) (hM0 : M n t) : H n (S (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQSH_M

theorem via_QQSH_X (n t : B) (hX0 : X n t) : H n (S (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (S (Q (Q t))) := law_SH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQSH_X

theorem via_QQSX_M (n t : B) (hM0 : M n t) : X n (S (Q (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  have hX3 : X n (S (Q (Q t))) := law_SX_M n (Q (Q t)) hM2
  exact hX3
#print axioms via_QQSX_M

theorem via_QQSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (Q (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  have hX3 : X n (S (Q (Q t))) := law_SX_M n (Q (Q t)) hM2
  exact hX3
#print axioms via_QQSX_GRE

theorem via_QQSE_X (n t : B) (hX0 : X n t) : E (S (Q (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hE3 : E (S (Q (Q t))) := law_SE_O n (Q (Q t)) hO2
  exact hE3
#print axioms via_QQSE_X

theorem via_QQSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hE3 : E (S (Q (Q t))) := law_SE_O n (Q (Q t)) hO2
  exact hE3
#print axioms via_QQSE_HR

theorem via_QQSE_O (n t : B) (hO0 : O t) : E (S (Q (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hE3 : E (S (Q (Q t))) := law_SE_O n (Q (Q t)) hO2
  exact hE3
#print axioms via_QQSE_O

theorem via_QQSO_M (n t : B) (hM0 : M n t) : O (S (Q (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hO3 : O (S (Q (Q t))) := law_SO_E n (Q (Q t)) hE2
  exact hO3
#print axioms via_QQSO_M

theorem via_QQSO_E (n t : B) (hE0 : E t) : O (S (Q (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hO3 : O (S (Q (Q t))) := law_SO_E n (Q (Q t)) hE2
  exact hO3
#print axioms via_QQSO_E

theorem via_QQSC_X (n t : B) (hX0 : X n t) : C (S (Q (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hC3 : C (S (Q (Q t))) := law_SC_O n (Q (Q t)) hO2
  exact hC3
#print axioms via_QQSC_X

theorem via_QQSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hC3 : C (S (Q (Q t))) := law_SC_O n (Q (Q t)) hO2
  exact hC3
#print axioms via_QQSC_HR

theorem via_QQSC_O (n t : B) (hO0 : O t) : C (S (Q (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hC3 : C (S (Q (Q t))) := law_SC_O n (Q (Q t)) hO2
  exact hC3
#print axioms via_QQSC_O

theorem via_QQDG_G (n t : B) (hG0 : G n t) : G n (D (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  have hG3 : G n (D (Q (Q t))) := law_IG_H n (D (Q (Q t))) hH3
  exact hG3
#print axioms via_QQDG_G

theorem via_QQDG_H (n t : B) (hH0 : H n t) : G n (D (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  have hG3 : G n (D (Q (Q t))) := law_IG_H n (D (Q (Q t))) hH3
  exact hG3
#print axioms via_QQDG_H

theorem via_QQDG_M (n t : B) (hM0 : M n t) : G n (D (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  have hG3 : G n (D (Q (Q t))) := law_IG_H n (D (Q (Q t))) hH3
  exact hG3
#print axioms via_QQDG_M

theorem via_QQDG_X (n t : B) (hX0 : X n t) : G n (D (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  have hG3 : G n (D (Q (Q t))) := law_IG_H n (D (Q (Q t))) hH3
  exact hG3
#print axioms via_QQDG_X

theorem via_QQDH_G (n t : B) (hG0 : G n t) : H n (D (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQDH_G

theorem via_QQDH_H (n t : B) (hH0 : H n t) : H n (D (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQDH_H

theorem via_QQDH_M (n t : B) (hM0 : M n t) : H n (D (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQDH_M

theorem via_QQDH_X (n t : B) (hX0 : X n t) : H n (D (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (D (Q (Q t))) := law_DH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQDH_X

theorem via_QQDM_M (n t : B) (hM0 : M n t) : M n (D (Q (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  have hM3 : M n (D (Q (Q t))) := law_DM_M n (Q (Q t)) hM2
  exact hM3
#print axioms via_QQDM_M

theorem via_QQDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (Q (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  have hM3 : M n (D (Q (Q t))) := law_DM_M n (Q (Q t)) hM2
  exact hM3
#print axioms via_QQDM_GRE

theorem via_QQDE_nil (n t : B) : E (D (Q (Q t))) := by
  have hE3 : E (D (Q (Q t))) := law_DE_nil n (Q (Q t))
  exact hE3
#print axioms via_QQDE_nil

theorem via_QQDC_nil (n t : B) : C (D (Q (Q t))) := by
  have hC3 : C (D (Q (Q t))) := law_DC_nil n (Q (Q t))
  exact hC3
#print axioms via_QQDC_nil

theorem via_QQQG_G (n t : B) (hG0 : G n t) : G n (Q (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  have hG3 : G n (Q (Q (Q t))) := law_IG_H n (Q (Q (Q t))) hH3
  exact hG3
#print axioms via_QQQG_G

theorem via_QQQG_H (n t : B) (hH0 : H n t) : G n (Q (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  have hG3 : G n (Q (Q (Q t))) := law_IG_H n (Q (Q (Q t))) hH3
  exact hG3
#print axioms via_QQQG_H

theorem via_QQQG_M (n t : B) (hM0 : M n t) : G n (Q (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  have hG3 : G n (Q (Q (Q t))) := law_IG_H n (Q (Q (Q t))) hH3
  exact hG3
#print axioms via_QQQG_M

theorem via_QQQG_X (n t : B) (hX0 : X n t) : G n (Q (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  have hG3 : G n (Q (Q (Q t))) := law_IG_H n (Q (Q (Q t))) hH3
  exact hG3
#print axioms via_QQQG_X

theorem via_QQQH_G (n t : B) (hG0 : G n t) : H n (Q (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQQH_G

theorem via_QQQH_H (n t : B) (hH0 : H n t) : H n (Q (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQQH_H

theorem via_QQQH_M (n t : B) (hM0 : M n t) : H n (Q (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQQH_M

theorem via_QQQH_X (n t : B) (hX0 : X n t) : H n (Q (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hH3 : H n (Q (Q (Q t))) := law_QH_G n (Q (Q t)) hG2
  exact hH3
#print axioms via_QQQH_X

theorem via_QQQM_M (n t : B) (hM0 : M n t) : M n (Q (Q (Q t))) := by
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  have hM3 : M n (Q (Q (Q t))) := law_QM_M n (Q (Q t)) hM2
  exact hM3
#print axioms via_QQQM_M

theorem via_QQQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (Q (Q t))) := by
  have hM0 : M n t := law_IM_GRE n t hG0 hR0 hE0
  have hM1 : M n (Q t) := law_QM_M n t hM0
  have hM2 : M n (Q (Q t)) := law_QM_M n (Q t) hM1
  have hM3 : M n (Q (Q (Q t))) := law_QM_M n (Q (Q t)) hM2
  exact hM3
#print axioms via_QQQM_GRE

theorem via_QQQX_X (n t : B) (hX0 : X n t) : X n (Q (Q (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hX3 : X n (Q (Q (Q t))) := law_QX_X n (Q (Q t)) hX2
  exact hX3
#print axioms via_QQQX_X

theorem via_QQQX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hX3 : X n (Q (Q (Q t))) := law_QX_X n (Q (Q t)) hX2
  exact hX3
#print axioms via_QQQX_HR

theorem via_QQQE_M (n t : B) (hM0 : M n t) : E (Q (Q (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hE3 : E (Q (Q (Q t))) := law_QE_E n (Q (Q t)) hE2
  exact hE3
#print axioms via_QQQE_M

theorem via_QQQE_E (n t : B) (hE0 : E t) : E (Q (Q (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hE3 : E (Q (Q (Q t))) := law_QE_E n (Q (Q t)) hE2
  exact hE3
#print axioms via_QQQE_E

theorem via_QQQO_X (n t : B) (hX0 : X n t) : O (Q (Q (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hO3 : O (Q (Q (Q t))) := law_QO_O n (Q (Q t)) hO2
  exact hO3
#print axioms via_QQQO_X

theorem via_QQQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hO3 : O (Q (Q (Q t))) := law_QO_O n (Q (Q t)) hO2
  exact hO3
#print axioms via_QQQO_HR

theorem via_QQQO_O (n t : B) (hO0 : O t) : O (Q (Q (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hO3 : O (Q (Q (Q t))) := law_QO_O n (Q (Q t)) hO2
  exact hO3
#print axioms via_QQQO_O

theorem via_QQQW_nil (n t : B) : W (Q (Q (Q t))) := by
  have hW3 : W (Q (Q (Q t))) := law_QW_nil n (Q (Q t))
  exact hW3
#print axioms via_QQQW_nil

theorem via_QQQC_nil (n t : B) : C (Q (Q (Q t))) := by
  have hW3 : W (Q (Q (Q t))) := law_QW_nil n (Q (Q t))
  have hC3 : C (Q (Q (Q t))) := law_IC_W n (Q (Q (Q t))) hW3
  exact hC3
#print axioms via_QQQC_nil

theorem via_QQFG_G (n t : B) (hG0 : G n t) : G n (F (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  have hG3 : G n (F (Q (Q t))) := law_IG_H n (F (Q (Q t))) hH3
  exact hG3
#print axioms via_QQFG_G

theorem via_QQFG_H (n t : B) (hH0 : H n t) : G n (F (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  have hG3 : G n (F (Q (Q t))) := law_IG_H n (F (Q (Q t))) hH3
  exact hG3
#print axioms via_QQFG_H

theorem via_QQFG_M (n t : B) (hM0 : M n t) : G n (F (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  have hG3 : G n (F (Q (Q t))) := law_IG_H n (F (Q (Q t))) hH3
  exact hG3
#print axioms via_QQFG_M

theorem via_QQFG_X (n t : B) (hX0 : X n t) : G n (F (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  have hG3 : G n (F (Q (Q t))) := law_IG_H n (F (Q (Q t))) hH3
  exact hG3
#print axioms via_QQFG_X

theorem via_QQFH_G (n t : B) (hG0 : G n t) : H n (F (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQFH_G

theorem via_QQFH_H (n t : B) (hH0 : H n t) : H n (F (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQFH_H

theorem via_QQFH_M (n t : B) (hM0 : M n t) : H n (F (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQFH_M

theorem via_QQFH_X (n t : B) (hX0 : X n t) : H n (F (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (F (Q (Q t))) := law_FH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQFH_X

theorem via_QQFM_G (n t : B) (hG0 : G n t) : M n (F (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (F (Q (Q t))) := law_FM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQFM_G

theorem via_QQFM_H (n t : B) (hH0 : H n t) : M n (F (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (F (Q (Q t))) := law_FM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQFM_H

theorem via_QQFM_M (n t : B) (hM0 : M n t) : M n (F (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (F (Q (Q t))) := law_FM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQFM_M

theorem via_QQFM_X (n t : B) (hX0 : X n t) : M n (F (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (F (Q (Q t))) := law_FM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQFM_X

theorem via_QQFE_nil (n t : B) : E (F (Q (Q t))) := by
  have hE3 : E (F (Q (Q t))) := law_FE_nil n (Q (Q t))
  exact hE3
#print axioms via_QQFE_nil

theorem via_QQFC_nil (n t : B) : C (F (Q (Q t))) := by
  have hW2 : W (Q (Q t)) := law_QW_nil n (Q t)
  have hC2 : C (Q (Q t)) := law_IC_W n (Q (Q t)) hW2
  have hC3 : C (F (Q (Q t))) := law_FC_C n (Q (Q t)) hC2
  exact hC3
#print axioms via_QQFC_nil

theorem via_QQLG_G (n t : B) (hG0 : G n t) : G n (L (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  have hG3 : G n (L (Q (Q t))) := law_IG_H n (L (Q (Q t))) hH3
  exact hG3
#print axioms via_QQLG_G

theorem via_QQLG_H (n t : B) (hH0 : H n t) : G n (L (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  have hG3 : G n (L (Q (Q t))) := law_IG_H n (L (Q (Q t))) hH3
  exact hG3
#print axioms via_QQLG_H

theorem via_QQLG_M (n t : B) (hM0 : M n t) : G n (L (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  have hG3 : G n (L (Q (Q t))) := law_IG_H n (L (Q (Q t))) hH3
  exact hG3
#print axioms via_QQLG_M

theorem via_QQLG_X (n t : B) (hX0 : X n t) : G n (L (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  have hG3 : G n (L (Q (Q t))) := law_IG_H n (L (Q (Q t))) hH3
  exact hG3
#print axioms via_QQLG_X

theorem via_QQLH_G (n t : B) (hG0 : G n t) : H n (L (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQLH_G

theorem via_QQLH_H (n t : B) (hH0 : H n t) : H n (L (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQLH_H

theorem via_QQLH_M (n t : B) (hM0 : M n t) : H n (L (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQLH_M

theorem via_QQLH_X (n t : B) (hX0 : X n t) : H n (L (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hH3 : H n (L (Q (Q t))) := law_LH_H n (Q (Q t)) hH2
  exact hH3
#print axioms via_QQLH_X

theorem via_QQLM_G (n t : B) (hG0 : G n t) : M n (L (Q (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (L (Q (Q t))) := law_LM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQLM_G

theorem via_QQLM_H (n t : B) (hH0 : H n t) : M n (L (Q (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (L (Q (Q t))) := law_LM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQLM_H

theorem via_QQLM_M (n t : B) (hM0 : M n t) : M n (L (Q (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (L (Q (Q t))) := law_LM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQLM_M

theorem via_QQLM_X (n t : B) (hX0 : X n t) : M n (L (Q (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hH2 : H n (Q (Q t)) := law_QH_G n (Q t) hG1
  have hG2 : G n (Q (Q t)) := law_IG_H n (Q (Q t)) hH2
  have hM3 : M n (L (Q (Q t))) := law_LM_G n (Q (Q t)) hG2
  exact hM3
#print axioms via_QQLM_X

theorem via_QQLE_nil (n t : B) : E (L (Q (Q t))) := by
  have hE3 : E (L (Q (Q t))) := law_LE_nil n (Q (Q t))
  exact hE3
#print axioms via_QQLE_nil

theorem via_QQLC_nil (n t : B) : C (L (Q (Q t))) := by
  have hW2 : W (Q (Q t)) := law_QW_nil n (Q t)
  have hC2 : C (Q (Q t)) := law_IC_W n (Q (Q t)) hW2
  have hC3 : C (L (Q (Q t))) := law_LC_C n (Q (Q t)) hC2
  exact hC3
#print axioms via_QQLC_nil

theorem via_QQPG_X (n t : B) (hX0 : X n t) : G n (P (Q (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hH3 : H n (P (Q (Q t))) := law_PH_X n (Q (Q t)) hX2
  have hG3 : G n (P (Q (Q t))) := law_IG_H n (P (Q (Q t))) hH3
  exact hG3
#print axioms via_QQPG_X

theorem via_QQPG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hH3 : H n (P (Q (Q t))) := law_PH_X n (Q (Q t)) hX2
  have hG3 : G n (P (Q (Q t))) := law_IG_H n (P (Q (Q t))) hH3
  exact hG3
#print axioms via_QQPG_HR

theorem via_QQPH_X (n t : B) (hX0 : X n t) : H n (P (Q (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hH3 : H n (P (Q (Q t))) := law_PH_X n (Q (Q t)) hX2
  exact hH3
#print axioms via_QQPH_X

theorem via_QQPH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hH3 : H n (P (Q (Q t))) := law_PH_X n (Q (Q t)) hX2
  exact hH3
#print axioms via_QQPH_HR

theorem via_QQPX_X (n t : B) (hX0 : X n t) : X n (P (Q (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hH3 : H n (P (Q (Q t))) := law_PH_X n (Q (Q t)) hX2
  have hR3 : R (P (Q (Q t))) := law_PR_nil n (Q (Q t))
  have hX3 : X n (P (Q (Q t))) := law_IX_HR n (P (Q (Q t))) hH3 hR3
  exact hX3
#print axioms via_QQPX_X

theorem via_QQPX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hX2 : X n (Q (Q t)) := law_QX_X n (Q t) hX1
  have hH3 : H n (P (Q (Q t))) := law_PH_X n (Q (Q t)) hX2
  have hR3 : R (P (Q (Q t))) := law_PR_nil n (Q (Q t))
  have hX3 : X n (P (Q (Q t))) := law_IX_HR n (P (Q (Q t))) hH3 hR3
  exact hX3
#print axioms via_QQPX_HR

theorem via_QQPR_nil (n t : B) : R (P (Q (Q t))) := by
  have hR3 : R (P (Q (Q t))) := law_PR_nil n (Q (Q t))
  exact hR3
#print axioms via_QQPR_nil

theorem via_QQPE_M (n t : B) (hM0 : M n t) : E (P (Q (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hE3 : E (P (Q (Q t))) := law_PE_E n (Q (Q t)) hE2
  exact hE3
#print axioms via_QQPE_M

theorem via_QQPE_E (n t : B) (hE0 : E t) : E (P (Q (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (Q (Q t)) := law_QE_E n (Q t) hE1
  have hE3 : E (P (Q (Q t))) := law_PE_E n (Q (Q t)) hE2
  exact hE3
#print axioms via_QQPE_E

theorem via_QQPO_X (n t : B) (hX0 : X n t) : O (P (Q (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hO3 : O (P (Q (Q t))) := law_PO_O n (Q (Q t)) hO2
  exact hO3
#print axioms via_QQPO_X

theorem via_QQPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (Q (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hO3 : O (P (Q (Q t))) := law_PO_O n (Q (Q t)) hO2
  exact hO3
#print axioms via_QQPO_HR

theorem via_QQPO_O (n t : B) (hO0 : O t) : O (P (Q (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (Q (Q t)) := law_QO_O n (Q t) hO1
  have hO3 : O (P (Q (Q t))) := law_PO_O n (Q (Q t)) hO2
  exact hO3
#print axioms via_QQPO_O

theorem via_QFSG_G (n t : B) (hG0 : G n t) : G n (S (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  have hG3 : G n (S (F (Q t))) := law_IG_H n (S (F (Q t))) hH3
  exact hG3
#print axioms via_QFSG_G

theorem via_QFSG_H (n t : B) (hH0 : H n t) : G n (S (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  have hG3 : G n (S (F (Q t))) := law_IG_H n (S (F (Q t))) hH3
  exact hG3
#print axioms via_QFSG_H

theorem via_QFSG_M (n t : B) (hM0 : M n t) : G n (S (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  have hG3 : G n (S (F (Q t))) := law_IG_H n (S (F (Q t))) hH3
  exact hG3
#print axioms via_QFSG_M

theorem via_QFSG_X (n t : B) (hX0 : X n t) : G n (S (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  have hG3 : G n (S (F (Q t))) := law_IG_H n (S (F (Q t))) hH3
  exact hG3
#print axioms via_QFSG_X

theorem via_QFSH_G (n t : B) (hG0 : G n t) : H n (S (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFSH_G

theorem via_QFSH_H (n t : B) (hH0 : H n t) : H n (S (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFSH_H

theorem via_QFSH_M (n t : B) (hM0 : M n t) : H n (S (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFSH_M

theorem via_QFSH_X (n t : B) (hX0 : X n t) : H n (S (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (S (F (Q t))) := law_SH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFSH_X

theorem via_QFSX_G (n t : B) (hG0 : G n t) : X n (S (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hX3 : X n (S (F (Q t))) := law_SX_M n (F (Q t)) hM2
  exact hX3
#print axioms via_QFSX_G

theorem via_QFSX_H (n t : B) (hH0 : H n t) : X n (S (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hX3 : X n (S (F (Q t))) := law_SX_M n (F (Q t)) hM2
  exact hX3
#print axioms via_QFSX_H

theorem via_QFSX_M (n t : B) (hM0 : M n t) : X n (S (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hX3 : X n (S (F (Q t))) := law_SX_M n (F (Q t)) hM2
  exact hX3
#print axioms via_QFSX_M

theorem via_QFSX_X (n t : B) (hX0 : X n t) : X n (S (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hX3 : X n (S (F (Q t))) := law_SX_M n (F (Q t)) hM2
  exact hX3
#print axioms via_QFSX_X

theorem via_QFSO_nil (n t : B) : O (S (F (Q t))) := by
  have hE2 : E (F (Q t)) := law_FE_nil n (Q t)
  have hO3 : O (S (F (Q t))) := law_SO_E n (F (Q t)) hE2
  exact hO3
#print axioms via_QFSO_nil

theorem via_QFDG_G (n t : B) (hG0 : G n t) : G n (D (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  have hG3 : G n (D (F (Q t))) := law_IG_H n (D (F (Q t))) hH3
  exact hG3
#print axioms via_QFDG_G

theorem via_QFDG_H (n t : B) (hH0 : H n t) : G n (D (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  have hG3 : G n (D (F (Q t))) := law_IG_H n (D (F (Q t))) hH3
  exact hG3
#print axioms via_QFDG_H

theorem via_QFDG_M (n t : B) (hM0 : M n t) : G n (D (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  have hG3 : G n (D (F (Q t))) := law_IG_H n (D (F (Q t))) hH3
  exact hG3
#print axioms via_QFDG_M

theorem via_QFDG_X (n t : B) (hX0 : X n t) : G n (D (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  have hG3 : G n (D (F (Q t))) := law_IG_H n (D (F (Q t))) hH3
  exact hG3
#print axioms via_QFDG_X

theorem via_QFDH_G (n t : B) (hG0 : G n t) : H n (D (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFDH_G

theorem via_QFDH_H (n t : B) (hH0 : H n t) : H n (D (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFDH_H

theorem via_QFDH_M (n t : B) (hM0 : M n t) : H n (D (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFDH_M

theorem via_QFDH_X (n t : B) (hX0 : X n t) : H n (D (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (D (F (Q t))) := law_DH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFDH_X

theorem via_QFDM_G (n t : B) (hG0 : G n t) : M n (D (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (D (F (Q t))) := law_DM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFDM_G

theorem via_QFDM_H (n t : B) (hH0 : H n t) : M n (D (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (D (F (Q t))) := law_DM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFDM_H

theorem via_QFDM_M (n t : B) (hM0 : M n t) : M n (D (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (D (F (Q t))) := law_DM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFDM_M

theorem via_QFDM_X (n t : B) (hX0 : X n t) : M n (D (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (D (F (Q t))) := law_DM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFDM_X

theorem via_QFDE_nil (n t : B) : E (D (F (Q t))) := by
  have hE3 : E (D (F (Q t))) := law_DE_nil n (F (Q t))
  exact hE3
#print axioms via_QFDE_nil

theorem via_QFDC_nil (n t : B) : C (D (F (Q t))) := by
  have hC3 : C (D (F (Q t))) := law_DC_nil n (F (Q t))
  exact hC3
#print axioms via_QFDC_nil

theorem via_QFQG_G (n t : B) (hG0 : G n t) : G n (Q (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  have hG3 : G n (Q (F (Q t))) := law_IG_H n (Q (F (Q t))) hH3
  exact hG3
#print axioms via_QFQG_G

theorem via_QFQG_H (n t : B) (hH0 : H n t) : G n (Q (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  have hG3 : G n (Q (F (Q t))) := law_IG_H n (Q (F (Q t))) hH3
  exact hG3
#print axioms via_QFQG_H

theorem via_QFQG_M (n t : B) (hM0 : M n t) : G n (Q (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  have hG3 : G n (Q (F (Q t))) := law_IG_H n (Q (F (Q t))) hH3
  exact hG3
#print axioms via_QFQG_M

theorem via_QFQG_X (n t : B) (hX0 : X n t) : G n (Q (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  have hG3 : G n (Q (F (Q t))) := law_IG_H n (Q (F (Q t))) hH3
  exact hG3
#print axioms via_QFQG_X

theorem via_QFQH_G (n t : B) (hG0 : G n t) : H n (Q (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFQH_G

theorem via_QFQH_H (n t : B) (hH0 : H n t) : H n (Q (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFQH_H

theorem via_QFQH_M (n t : B) (hM0 : M n t) : H n (Q (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFQH_M

theorem via_QFQH_X (n t : B) (hX0 : X n t) : H n (Q (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hH3 : H n (Q (F (Q t))) := law_QH_G n (F (Q t)) hG2
  exact hH3
#print axioms via_QFQH_X

theorem via_QFQM_G (n t : B) (hG0 : G n t) : M n (Q (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (Q (F (Q t))) := law_QM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFQM_G

theorem via_QFQM_H (n t : B) (hH0 : H n t) : M n (Q (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (Q (F (Q t))) := law_QM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFQM_H

theorem via_QFQM_M (n t : B) (hM0 : M n t) : M n (Q (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (Q (F (Q t))) := law_QM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFQM_M

theorem via_QFQM_X (n t : B) (hX0 : X n t) : M n (Q (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (F (Q t)) := law_FM_G n (Q t) hG1
  have hM3 : M n (Q (F (Q t))) := law_QM_M n (F (Q t)) hM2
  exact hM3
#print axioms via_QFQM_X

theorem via_QFQE_nil (n t : B) : E (Q (F (Q t))) := by
  have hE2 : E (F (Q t)) := law_FE_nil n (Q t)
  have hE3 : E (Q (F (Q t))) := law_QE_E n (F (Q t)) hE2
  exact hE3
#print axioms via_QFQE_nil

theorem via_QFQW_nil (n t : B) : W (Q (F (Q t))) := by
  have hW3 : W (Q (F (Q t))) := law_QW_nil n (F (Q t))
  exact hW3
#print axioms via_QFQW_nil

theorem via_QFQC_nil (n t : B) : C (Q (F (Q t))) := by
  have hW3 : W (Q (F (Q t))) := law_QW_nil n (F (Q t))
  have hC3 : C (Q (F (Q t))) := law_IC_W n (Q (F (Q t))) hW3
  exact hC3
#print axioms via_QFQC_nil

theorem via_QFFG_G (n t : B) (hG0 : G n t) : G n (F (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  have hG3 : G n (F (F (Q t))) := law_IG_H n (F (F (Q t))) hH3
  exact hG3
#print axioms via_QFFG_G

theorem via_QFFG_H (n t : B) (hH0 : H n t) : G n (F (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  have hG3 : G n (F (F (Q t))) := law_IG_H n (F (F (Q t))) hH3
  exact hG3
#print axioms via_QFFG_H

theorem via_QFFG_M (n t : B) (hM0 : M n t) : G n (F (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  have hG3 : G n (F (F (Q t))) := law_IG_H n (F (F (Q t))) hH3
  exact hG3
#print axioms via_QFFG_M

theorem via_QFFG_X (n t : B) (hX0 : X n t) : G n (F (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  have hG3 : G n (F (F (Q t))) := law_IG_H n (F (F (Q t))) hH3
  exact hG3
#print axioms via_QFFG_X

theorem via_QFFH_G (n t : B) (hG0 : G n t) : H n (F (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFFH_G

theorem via_QFFH_H (n t : B) (hH0 : H n t) : H n (F (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFFH_H

theorem via_QFFH_M (n t : B) (hM0 : M n t) : H n (F (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFFH_M

theorem via_QFFH_X (n t : B) (hX0 : X n t) : H n (F (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (F (F (Q t))) := law_FH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFFH_X

theorem via_QFFM_G (n t : B) (hG0 : G n t) : M n (F (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (F (F (Q t))) := law_FM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFFM_G

theorem via_QFFM_H (n t : B) (hH0 : H n t) : M n (F (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (F (F (Q t))) := law_FM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFFM_H

theorem via_QFFM_M (n t : B) (hM0 : M n t) : M n (F (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (F (F (Q t))) := law_FM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFFM_M

theorem via_QFFM_X (n t : B) (hX0 : X n t) : M n (F (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (F (F (Q t))) := law_FM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFFM_X

theorem via_QFFE_nil (n t : B) : E (F (F (Q t))) := by
  have hE3 : E (F (F (Q t))) := law_FE_nil n (F (Q t))
  exact hE3
#print axioms via_QFFE_nil

theorem via_QFFC_nil (n t : B) : C (F (F (Q t))) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hC1 : C (Q t) := law_IC_W n (Q t) hW1
  have hC2 : C (F (Q t)) := law_FC_C n (Q t) hC1
  have hC3 : C (F (F (Q t))) := law_FC_C n (F (Q t)) hC2
  exact hC3
#print axioms via_QFFC_nil

theorem via_QFLG_G (n t : B) (hG0 : G n t) : G n (L (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  have hG3 : G n (L (F (Q t))) := law_IG_H n (L (F (Q t))) hH3
  exact hG3
#print axioms via_QFLG_G

theorem via_QFLG_H (n t : B) (hH0 : H n t) : G n (L (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  have hG3 : G n (L (F (Q t))) := law_IG_H n (L (F (Q t))) hH3
  exact hG3
#print axioms via_QFLG_H

theorem via_QFLG_M (n t : B) (hM0 : M n t) : G n (L (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  have hG3 : G n (L (F (Q t))) := law_IG_H n (L (F (Q t))) hH3
  exact hG3
#print axioms via_QFLG_M

theorem via_QFLG_X (n t : B) (hX0 : X n t) : G n (L (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  have hG3 : G n (L (F (Q t))) := law_IG_H n (L (F (Q t))) hH3
  exact hG3
#print axioms via_QFLG_X

theorem via_QFLH_G (n t : B) (hG0 : G n t) : H n (L (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFLH_G

theorem via_QFLH_H (n t : B) (hH0 : H n t) : H n (L (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFLH_H

theorem via_QFLH_M (n t : B) (hM0 : M n t) : H n (L (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFLH_M

theorem via_QFLH_X (n t : B) (hX0 : X n t) : H n (L (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hH3 : H n (L (F (Q t))) := law_LH_H n (F (Q t)) hH2
  exact hH3
#print axioms via_QFLH_X

theorem via_QFLM_G (n t : B) (hG0 : G n t) : M n (L (F (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (L (F (Q t))) := law_LM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFLM_G

theorem via_QFLM_H (n t : B) (hH0 : H n t) : M n (L (F (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (L (F (Q t))) := law_LM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFLM_H

theorem via_QFLM_M (n t : B) (hM0 : M n t) : M n (L (F (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (L (F (Q t))) := law_LM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFLM_M

theorem via_QFLM_X (n t : B) (hX0 : X n t) : M n (L (F (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (F (Q t)) := law_FH_H n (Q t) hH1
  have hG2 : G n (F (Q t)) := law_IG_H n (F (Q t)) hH2
  have hM3 : M n (L (F (Q t))) := law_LM_G n (F (Q t)) hG2
  exact hM3
#print axioms via_QFLM_X

theorem via_QFLE_nil (n t : B) : E (L (F (Q t))) := by
  have hE3 : E (L (F (Q t))) := law_LE_nil n (F (Q t))
  exact hE3
#print axioms via_QFLE_nil

theorem via_QFLC_nil (n t : B) : C (L (F (Q t))) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hC1 : C (Q t) := law_IC_W n (Q t) hW1
  have hC2 : C (F (Q t)) := law_FC_C n (Q t) hC1
  have hC3 : C (L (F (Q t))) := law_LC_C n (F (Q t)) hC2
  exact hC3
#print axioms via_QFLC_nil

theorem via_QFPR_nil (n t : B) : R (P (F (Q t))) := by
  have hR3 : R (P (F (Q t))) := law_PR_nil n (F (Q t))
  exact hR3
#print axioms via_QFPR_nil

theorem via_QFPE_nil (n t : B) : E (P (F (Q t))) := by
  have hE2 : E (F (Q t)) := law_FE_nil n (Q t)
  have hE3 : E (P (F (Q t))) := law_PE_E n (F (Q t)) hE2
  exact hE3
#print axioms via_QFPE_nil

theorem via_QLSG_G (n t : B) (hG0 : G n t) : G n (S (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  have hG3 : G n (S (L (Q t))) := law_IG_H n (S (L (Q t))) hH3
  exact hG3
#print axioms via_QLSG_G

theorem via_QLSG_H (n t : B) (hH0 : H n t) : G n (S (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  have hG3 : G n (S (L (Q t))) := law_IG_H n (S (L (Q t))) hH3
  exact hG3
#print axioms via_QLSG_H

theorem via_QLSG_M (n t : B) (hM0 : M n t) : G n (S (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  have hG3 : G n (S (L (Q t))) := law_IG_H n (S (L (Q t))) hH3
  exact hG3
#print axioms via_QLSG_M

theorem via_QLSG_X (n t : B) (hX0 : X n t) : G n (S (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  have hG3 : G n (S (L (Q t))) := law_IG_H n (S (L (Q t))) hH3
  exact hG3
#print axioms via_QLSG_X

theorem via_QLSH_G (n t : B) (hG0 : G n t) : H n (S (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLSH_G

theorem via_QLSH_H (n t : B) (hH0 : H n t) : H n (S (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLSH_H

theorem via_QLSH_M (n t : B) (hM0 : M n t) : H n (S (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLSH_M

theorem via_QLSH_X (n t : B) (hX0 : X n t) : H n (S (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (S (L (Q t))) := law_SH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLSH_X

theorem via_QLSX_G (n t : B) (hG0 : G n t) : X n (S (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hX3 : X n (S (L (Q t))) := law_SX_M n (L (Q t)) hM2
  exact hX3
#print axioms via_QLSX_G

theorem via_QLSX_H (n t : B) (hH0 : H n t) : X n (S (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hX3 : X n (S (L (Q t))) := law_SX_M n (L (Q t)) hM2
  exact hX3
#print axioms via_QLSX_H

theorem via_QLSX_M (n t : B) (hM0 : M n t) : X n (S (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hX3 : X n (S (L (Q t))) := law_SX_M n (L (Q t)) hM2
  exact hX3
#print axioms via_QLSX_M

theorem via_QLSX_X (n t : B) (hX0 : X n t) : X n (S (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hX3 : X n (S (L (Q t))) := law_SX_M n (L (Q t)) hM2
  exact hX3
#print axioms via_QLSX_X

theorem via_QLSO_nil (n t : B) : O (S (L (Q t))) := by
  have hE2 : E (L (Q t)) := law_LE_nil n (Q t)
  have hO3 : O (S (L (Q t))) := law_SO_E n (L (Q t)) hE2
  exact hO3
#print axioms via_QLSO_nil

theorem via_QLDG_G (n t : B) (hG0 : G n t) : G n (D (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  have hG3 : G n (D (L (Q t))) := law_IG_H n (D (L (Q t))) hH3
  exact hG3
#print axioms via_QLDG_G

theorem via_QLDG_H (n t : B) (hH0 : H n t) : G n (D (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  have hG3 : G n (D (L (Q t))) := law_IG_H n (D (L (Q t))) hH3
  exact hG3
#print axioms via_QLDG_H

theorem via_QLDG_M (n t : B) (hM0 : M n t) : G n (D (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  have hG3 : G n (D (L (Q t))) := law_IG_H n (D (L (Q t))) hH3
  exact hG3
#print axioms via_QLDG_M

theorem via_QLDG_X (n t : B) (hX0 : X n t) : G n (D (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  have hG3 : G n (D (L (Q t))) := law_IG_H n (D (L (Q t))) hH3
  exact hG3
#print axioms via_QLDG_X

theorem via_QLDH_G (n t : B) (hG0 : G n t) : H n (D (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLDH_G

theorem via_QLDH_H (n t : B) (hH0 : H n t) : H n (D (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLDH_H

theorem via_QLDH_M (n t : B) (hM0 : M n t) : H n (D (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLDH_M

theorem via_QLDH_X (n t : B) (hX0 : X n t) : H n (D (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (D (L (Q t))) := law_DH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLDH_X

theorem via_QLDM_G (n t : B) (hG0 : G n t) : M n (D (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (D (L (Q t))) := law_DM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLDM_G

theorem via_QLDM_H (n t : B) (hH0 : H n t) : M n (D (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (D (L (Q t))) := law_DM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLDM_H

theorem via_QLDM_M (n t : B) (hM0 : M n t) : M n (D (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (D (L (Q t))) := law_DM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLDM_M

theorem via_QLDM_X (n t : B) (hX0 : X n t) : M n (D (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (D (L (Q t))) := law_DM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLDM_X

theorem via_QLDE_nil (n t : B) : E (D (L (Q t))) := by
  have hE3 : E (D (L (Q t))) := law_DE_nil n (L (Q t))
  exact hE3
#print axioms via_QLDE_nil

theorem via_QLDC_nil (n t : B) : C (D (L (Q t))) := by
  have hC3 : C (D (L (Q t))) := law_DC_nil n (L (Q t))
  exact hC3
#print axioms via_QLDC_nil

theorem via_QLQG_G (n t : B) (hG0 : G n t) : G n (Q (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  have hG3 : G n (Q (L (Q t))) := law_IG_H n (Q (L (Q t))) hH3
  exact hG3
#print axioms via_QLQG_G

theorem via_QLQG_H (n t : B) (hH0 : H n t) : G n (Q (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  have hG3 : G n (Q (L (Q t))) := law_IG_H n (Q (L (Q t))) hH3
  exact hG3
#print axioms via_QLQG_H

theorem via_QLQG_M (n t : B) (hM0 : M n t) : G n (Q (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  have hG3 : G n (Q (L (Q t))) := law_IG_H n (Q (L (Q t))) hH3
  exact hG3
#print axioms via_QLQG_M

theorem via_QLQG_X (n t : B) (hX0 : X n t) : G n (Q (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  have hG3 : G n (Q (L (Q t))) := law_IG_H n (Q (L (Q t))) hH3
  exact hG3
#print axioms via_QLQG_X

theorem via_QLQH_G (n t : B) (hG0 : G n t) : H n (Q (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLQH_G

theorem via_QLQH_H (n t : B) (hH0 : H n t) : H n (Q (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLQH_H

theorem via_QLQH_M (n t : B) (hM0 : M n t) : H n (Q (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLQH_M

theorem via_QLQH_X (n t : B) (hX0 : X n t) : H n (Q (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hH3 : H n (Q (L (Q t))) := law_QH_G n (L (Q t)) hG2
  exact hH3
#print axioms via_QLQH_X

theorem via_QLQM_G (n t : B) (hG0 : G n t) : M n (Q (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (Q (L (Q t))) := law_QM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLQM_G

theorem via_QLQM_H (n t : B) (hH0 : H n t) : M n (Q (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (Q (L (Q t))) := law_QM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLQM_H

theorem via_QLQM_M (n t : B) (hM0 : M n t) : M n (Q (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (Q (L (Q t))) := law_QM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLQM_M

theorem via_QLQM_X (n t : B) (hX0 : X n t) : M n (Q (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hG1 : G n (Q t) := law_IG_H n (Q t) hH1
  have hM2 : M n (L (Q t)) := law_LM_G n (Q t) hG1
  have hM3 : M n (Q (L (Q t))) := law_QM_M n (L (Q t)) hM2
  exact hM3
#print axioms via_QLQM_X

theorem via_QLQE_nil (n t : B) : E (Q (L (Q t))) := by
  have hE2 : E (L (Q t)) := law_LE_nil n (Q t)
  have hE3 : E (Q (L (Q t))) := law_QE_E n (L (Q t)) hE2
  exact hE3
#print axioms via_QLQE_nil

theorem via_QLQW_nil (n t : B) : W (Q (L (Q t))) := by
  have hW3 : W (Q (L (Q t))) := law_QW_nil n (L (Q t))
  exact hW3
#print axioms via_QLQW_nil

theorem via_QLQC_nil (n t : B) : C (Q (L (Q t))) := by
  have hW3 : W (Q (L (Q t))) := law_QW_nil n (L (Q t))
  have hC3 : C (Q (L (Q t))) := law_IC_W n (Q (L (Q t))) hW3
  exact hC3
#print axioms via_QLQC_nil

theorem via_QLFG_G (n t : B) (hG0 : G n t) : G n (F (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  have hG3 : G n (F (L (Q t))) := law_IG_H n (F (L (Q t))) hH3
  exact hG3
#print axioms via_QLFG_G

theorem via_QLFG_H (n t : B) (hH0 : H n t) : G n (F (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  have hG3 : G n (F (L (Q t))) := law_IG_H n (F (L (Q t))) hH3
  exact hG3
#print axioms via_QLFG_H

theorem via_QLFG_M (n t : B) (hM0 : M n t) : G n (F (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  have hG3 : G n (F (L (Q t))) := law_IG_H n (F (L (Q t))) hH3
  exact hG3
#print axioms via_QLFG_M

theorem via_QLFG_X (n t : B) (hX0 : X n t) : G n (F (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  have hG3 : G n (F (L (Q t))) := law_IG_H n (F (L (Q t))) hH3
  exact hG3
#print axioms via_QLFG_X

theorem via_QLFH_G (n t : B) (hG0 : G n t) : H n (F (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLFH_G

theorem via_QLFH_H (n t : B) (hH0 : H n t) : H n (F (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLFH_H

theorem via_QLFH_M (n t : B) (hM0 : M n t) : H n (F (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLFH_M

theorem via_QLFH_X (n t : B) (hX0 : X n t) : H n (F (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (F (L (Q t))) := law_FH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLFH_X

theorem via_QLFM_G (n t : B) (hG0 : G n t) : M n (F (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (F (L (Q t))) := law_FM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLFM_G

theorem via_QLFM_H (n t : B) (hH0 : H n t) : M n (F (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (F (L (Q t))) := law_FM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLFM_H

theorem via_QLFM_M (n t : B) (hM0 : M n t) : M n (F (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (F (L (Q t))) := law_FM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLFM_M

theorem via_QLFM_X (n t : B) (hX0 : X n t) : M n (F (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (F (L (Q t))) := law_FM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLFM_X

theorem via_QLFE_nil (n t : B) : E (F (L (Q t))) := by
  have hE3 : E (F (L (Q t))) := law_FE_nil n (L (Q t))
  exact hE3
#print axioms via_QLFE_nil

theorem via_QLFC_nil (n t : B) : C (F (L (Q t))) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hC1 : C (Q t) := law_IC_W n (Q t) hW1
  have hC2 : C (L (Q t)) := law_LC_C n (Q t) hC1
  have hC3 : C (F (L (Q t))) := law_FC_C n (L (Q t)) hC2
  exact hC3
#print axioms via_QLFC_nil

theorem via_QLLG_G (n t : B) (hG0 : G n t) : G n (L (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  have hG3 : G n (L (L (Q t))) := law_IG_H n (L (L (Q t))) hH3
  exact hG3
#print axioms via_QLLG_G

theorem via_QLLG_H (n t : B) (hH0 : H n t) : G n (L (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  have hG3 : G n (L (L (Q t))) := law_IG_H n (L (L (Q t))) hH3
  exact hG3
#print axioms via_QLLG_H

theorem via_QLLG_M (n t : B) (hM0 : M n t) : G n (L (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  have hG3 : G n (L (L (Q t))) := law_IG_H n (L (L (Q t))) hH3
  exact hG3
#print axioms via_QLLG_M

theorem via_QLLG_X (n t : B) (hX0 : X n t) : G n (L (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  have hG3 : G n (L (L (Q t))) := law_IG_H n (L (L (Q t))) hH3
  exact hG3
#print axioms via_QLLG_X

theorem via_QLLH_G (n t : B) (hG0 : G n t) : H n (L (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLLH_G

theorem via_QLLH_H (n t : B) (hH0 : H n t) : H n (L (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLLH_H

theorem via_QLLH_M (n t : B) (hM0 : M n t) : H n (L (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLLH_M

theorem via_QLLH_X (n t : B) (hX0 : X n t) : H n (L (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hH3 : H n (L (L (Q t))) := law_LH_H n (L (Q t)) hH2
  exact hH3
#print axioms via_QLLH_X

theorem via_QLLM_G (n t : B) (hG0 : G n t) : M n (L (L (Q t))) := by
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (L (L (Q t))) := law_LM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLLM_G

theorem via_QLLM_H (n t : B) (hH0 : H n t) : M n (L (L (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (L (L (Q t))) := law_LM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLLM_H

theorem via_QLLM_M (n t : B) (hM0 : M n t) : M n (L (L (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (L (L (Q t))) := law_LM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLLM_M

theorem via_QLLM_X (n t : B) (hX0 : X n t) : M n (L (L (Q t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hH1 : H n (Q t) := law_QH_G n t hG0
  have hH2 : H n (L (Q t)) := law_LH_H n (Q t) hH1
  have hG2 : G n (L (Q t)) := law_IG_H n (L (Q t)) hH2
  have hM3 : M n (L (L (Q t))) := law_LM_G n (L (Q t)) hG2
  exact hM3
#print axioms via_QLLM_X

theorem via_QLLE_nil (n t : B) : E (L (L (Q t))) := by
  have hE3 : E (L (L (Q t))) := law_LE_nil n (L (Q t))
  exact hE3
#print axioms via_QLLE_nil

theorem via_QLLC_nil (n t : B) : C (L (L (Q t))) := by
  have hW1 : W (Q t) := law_QW_nil n t
  have hC1 : C (Q t) := law_IC_W n (Q t) hW1
  have hC2 : C (L (Q t)) := law_LC_C n (Q t) hC1
  have hC3 : C (L (L (Q t))) := law_LC_C n (L (Q t)) hC2
  exact hC3
#print axioms via_QLLC_nil

theorem via_QLPR_nil (n t : B) : R (P (L (Q t))) := by
  have hR3 : R (P (L (Q t))) := law_PR_nil n (L (Q t))
  exact hR3
#print axioms via_QLPR_nil

theorem via_QLPE_nil (n t : B) : E (P (L (Q t))) := by
  have hE2 : E (L (Q t)) := law_LE_nil n (Q t)
  have hE3 : E (P (L (Q t))) := law_PE_E n (L (Q t)) hE2
  exact hE3
#print axioms via_QLPE_nil

theorem via_QPSG_X (n t : B) (hX0 : X n t) : G n (S (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  have hG3 : G n (S (P (Q t))) := law_IG_H n (S (P (Q t))) hH3
  exact hG3
#print axioms via_QPSG_X

theorem via_QPSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  have hG3 : G n (S (P (Q t))) := law_IG_H n (S (P (Q t))) hH3
  exact hG3
#print axioms via_QPSG_GR

theorem via_QPSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  have hG3 : G n (S (P (Q t))) := law_IG_H n (S (P (Q t))) hH3
  exact hG3
#print axioms via_QPSG_HR

theorem via_QPSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  have hG3 : G n (S (P (Q t))) := law_IG_H n (S (P (Q t))) hH3
  exact hG3
#print axioms via_QPSG_MR

theorem via_QPSH_X (n t : B) (hX0 : X n t) : H n (S (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPSH_X

theorem via_QPSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPSH_GR

theorem via_QPSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPSH_HR

theorem via_QPSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (S (P (Q t))) := law_SH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPSH_MR

theorem via_QPSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hM2 : M n (P (Q t)) := law_IM_GRE n (P (Q t)) hG2 hR2 hE2
  have hX3 : X n (S (P (Q t))) := law_SX_M n (P (Q t)) hM2
  exact hX3
#print axioms via_QPSX_MR

theorem via_QPSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hM2 : M n (P (Q t)) := law_IM_GRE n (P (Q t)) hG2 hR2 hE2
  have hX3 : X n (S (P (Q t))) := law_SX_M n (P (Q t)) hM2
  exact hX3
#print axioms via_QPSX_GRE

theorem via_QPSR_M (n t : B) (hM0 : M n t) : R (S (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hR3 : R (S (P (Q t))) := law_SR_RE n (P (Q t)) hR2 hE2
  exact hR3
#print axioms via_QPSR_M

theorem via_QPSR_E (n t : B) (hE0 : E t) : R (S (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hR3 : R (S (P (Q t))) := law_SR_RE n (P (Q t)) hR2 hE2
  exact hR3
#print axioms via_QPSR_E

theorem via_QPSE_X (n t : B) (hX0 : X n t) : E (S (P (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hE3 : E (S (P (Q t))) := law_SE_O n (P (Q t)) hO2
  exact hE3
#print axioms via_QPSE_X

theorem via_QPSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hE3 : E (S (P (Q t))) := law_SE_O n (P (Q t)) hO2
  exact hE3
#print axioms via_QPSE_HR

theorem via_QPSE_O (n t : B) (hO0 : O t) : E (S (P (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hE3 : E (S (P (Q t))) := law_SE_O n (P (Q t)) hO2
  exact hE3
#print axioms via_QPSE_O

theorem via_QPSO_M (n t : B) (hM0 : M n t) : O (S (P (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hO3 : O (S (P (Q t))) := law_SO_E n (P (Q t)) hE2
  exact hO3
#print axioms via_QPSO_M

theorem via_QPSO_E (n t : B) (hE0 : E t) : O (S (P (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hO3 : O (S (P (Q t))) := law_SO_E n (P (Q t)) hE2
  exact hO3
#print axioms via_QPSO_E

theorem via_QPSC_X (n t : B) (hX0 : X n t) : C (S (P (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (S (P (Q t))) := law_SC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPSC_X

theorem via_QPSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (S (P (Q t))) := law_SC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPSC_HR

theorem via_QPSC_O (n t : B) (hO0 : O t) : C (S (P (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (S (P (Q t))) := law_SC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPSC_O

theorem via_QPDG_X (n t : B) (hX0 : X n t) : G n (D (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  have hG3 : G n (D (P (Q t))) := law_IG_H n (D (P (Q t))) hH3
  exact hG3
#print axioms via_QPDG_X

theorem via_QPDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  have hG3 : G n (D (P (Q t))) := law_IG_H n (D (P (Q t))) hH3
  exact hG3
#print axioms via_QPDG_GR

theorem via_QPDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  have hG3 : G n (D (P (Q t))) := law_IG_H n (D (P (Q t))) hH3
  exact hG3
#print axioms via_QPDG_HR

theorem via_QPDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  have hG3 : G n (D (P (Q t))) := law_IG_H n (D (P (Q t))) hH3
  exact hG3
#print axioms via_QPDG_MR

theorem via_QPDH_X (n t : B) (hX0 : X n t) : H n (D (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPDH_X

theorem via_QPDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPDH_GR

theorem via_QPDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPDH_HR

theorem via_QPDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (D (P (Q t))) := law_DH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPDH_MR

theorem via_QPDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hM2 : M n (P (Q t)) := law_IM_GRE n (P (Q t)) hG2 hR2 hE2
  have hM3 : M n (D (P (Q t))) := law_DM_M n (P (Q t)) hM2
  exact hM3
#print axioms via_QPDM_MR

theorem via_QPDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hM2 : M n (P (Q t)) := law_IM_GRE n (P (Q t)) hG2 hR2 hE2
  have hM3 : M n (D (P (Q t))) := law_DM_M n (P (Q t)) hM2
  exact hM3
#print axioms via_QPDM_GRE

theorem via_QPDE_nil (n t : B) : E (D (P (Q t))) := by
  have hE3 : E (D (P (Q t))) := law_DE_nil n (P (Q t))
  exact hE3
#print axioms via_QPDE_nil

theorem via_QPDW_M (n t : B) (hM0 : M n t) : W (D (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hW3 : W (D (P (Q t))) := law_DW_RE n (P (Q t)) hR2 hE2
  exact hW3
#print axioms via_QPDW_M

theorem via_QPDW_E (n t : B) (hE0 : E t) : W (D (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hW3 : W (D (P (Q t))) := law_DW_RE n (P (Q t)) hR2 hE2
  exact hW3
#print axioms via_QPDW_E

theorem via_QPDC_nil (n t : B) : C (D (P (Q t))) := by
  have hC3 : C (D (P (Q t))) := law_DC_nil n (P (Q t))
  exact hC3
#print axioms via_QPDC_nil

theorem via_QPQG_X (n t : B) (hX0 : X n t) : G n (Q (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  have hG3 : G n (Q (P (Q t))) := law_IG_H n (Q (P (Q t))) hH3
  exact hG3
#print axioms via_QPQG_X

theorem via_QPQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  have hG3 : G n (Q (P (Q t))) := law_IG_H n (Q (P (Q t))) hH3
  exact hG3
#print axioms via_QPQG_GR

theorem via_QPQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  have hG3 : G n (Q (P (Q t))) := law_IG_H n (Q (P (Q t))) hH3
  exact hG3
#print axioms via_QPQG_HR

theorem via_QPQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  have hG3 : G n (Q (P (Q t))) := law_IG_H n (Q (P (Q t))) hH3
  exact hG3
#print axioms via_QPQG_MR

theorem via_QPQH_X (n t : B) (hX0 : X n t) : H n (Q (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPQH_X

theorem via_QPQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPQH_GR

theorem via_QPQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPQH_HR

theorem via_QPQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hH3 : H n (Q (P (Q t))) := law_QH_G n (P (Q t)) hG2
  exact hH3
#print axioms via_QPQH_MR

theorem via_QPQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hM2 : M n (P (Q t)) := law_IM_GRE n (P (Q t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (Q t))) := law_QM_M n (P (Q t)) hM2
  exact hM3
#print axioms via_QPQM_MR

theorem via_QPQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hM2 : M n (P (Q t)) := law_IM_GRE n (P (Q t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (Q t))) := law_QM_M n (P (Q t)) hM2
  exact hM3
#print axioms via_QPQM_GRE

theorem via_QPQX_X (n t : B) (hX0 : X n t) : X n (Q (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  have hX3 : X n (Q (P (Q t))) := law_QX_X n (P (Q t)) hX2
  exact hX3
#print axioms via_QPQX_X

theorem via_QPQX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  have hX3 : X n (Q (P (Q t))) := law_QX_X n (P (Q t)) hX2
  exact hX3
#print axioms via_QPQX_HR

theorem via_QPQE_M (n t : B) (hM0 : M n t) : E (Q (P (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hE3 : E (Q (P (Q t))) := law_QE_E n (P (Q t)) hE2
  exact hE3
#print axioms via_QPQE_M

theorem via_QPQE_E (n t : B) (hE0 : E t) : E (Q (P (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hE3 : E (Q (P (Q t))) := law_QE_E n (P (Q t)) hE2
  exact hE3
#print axioms via_QPQE_E

theorem via_QPQO_X (n t : B) (hX0 : X n t) : O (Q (P (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hO3 : O (Q (P (Q t))) := law_QO_O n (P (Q t)) hO2
  exact hO3
#print axioms via_QPQO_X

theorem via_QPQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hO3 : O (Q (P (Q t))) := law_QO_O n (P (Q t)) hO2
  exact hO3
#print axioms via_QPQO_HR

theorem via_QPQO_O (n t : B) (hO0 : O t) : O (Q (P (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hO3 : O (Q (P (Q t))) := law_QO_O n (P (Q t)) hO2
  exact hO3
#print axioms via_QPQO_O

theorem via_QPQW_nil (n t : B) : W (Q (P (Q t))) := by
  have hW3 : W (Q (P (Q t))) := law_QW_nil n (P (Q t))
  exact hW3
#print axioms via_QPQW_nil

theorem via_QPQC_nil (n t : B) : C (Q (P (Q t))) := by
  have hW3 : W (Q (P (Q t))) := law_QW_nil n (P (Q t))
  have hC3 : C (Q (P (Q t))) := law_IC_W n (Q (P (Q t))) hW3
  exact hC3
#print axioms via_QPQC_nil

theorem via_QPFG_X (n t : B) (hX0 : X n t) : G n (F (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (F (P (Q t))) := law_FH_H n (P (Q t)) hH2
  have hG3 : G n (F (P (Q t))) := law_IG_H n (F (P (Q t))) hH3
  exact hG3
#print axioms via_QPFG_X

theorem via_QPFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  have hG3 : G n (F (P (Q t))) := law_IG_M n (F (P (Q t))) hM3
  exact hG3
#print axioms via_QPFG_GR

theorem via_QPFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (F (P (Q t))) := law_FH_H n (P (Q t)) hH2
  have hG3 : G n (F (P (Q t))) := law_IG_H n (F (P (Q t))) hH3
  exact hG3
#print axioms via_QPFG_HR

theorem via_QPFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  have hG3 : G n (F (P (Q t))) := law_IG_M n (F (P (Q t))) hM3
  exact hG3
#print axioms via_QPFG_MR

theorem via_QPFH_X (n t : B) (hX0 : X n t) : H n (F (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (F (P (Q t))) := law_FH_H n (P (Q t)) hH2
  exact hH3
#print axioms via_QPFH_X

theorem via_QPFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (F (P (Q t))) := law_FH_H n (P (Q t)) hH2
  exact hH3
#print axioms via_QPFH_HR

theorem via_QPFH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (F (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (F (P (Q t))) := law_FC_O n (P (Q t)) hO2
  have hH3 : H n (F (P (Q t))) := law_IH_MC n (F (P (Q t))) hM3 hC3
  exact hH3
#print axioms via_QPFH_GRO

theorem via_QPFM_X (n t : B) (hX0 : X n t) : M n (F (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPFM_X

theorem via_QPFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPFM_GR

theorem via_QPFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPFM_HR

theorem via_QPFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (F (P (Q t))) := law_FM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPFM_MR

theorem via_QPFR_M (n t : B) (hM0 : M n t) : R (F (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hR3 : R (F (P (Q t))) := law_FR_RE n (P (Q t)) hR2 hE2
  exact hR3
#print axioms via_QPFR_M

theorem via_QPFR_E (n t : B) (hE0 : E t) : R (F (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hR3 : R (F (P (Q t))) := law_FR_RE n (P (Q t)) hR2 hE2
  exact hR3
#print axioms via_QPFR_E

theorem via_QPFE_nil (n t : B) : E (F (P (Q t))) := by
  have hE3 : E (F (P (Q t))) := law_FE_nil n (P (Q t))
  exact hE3
#print axioms via_QPFE_nil

theorem via_QPFC_X (n t : B) (hX0 : X n t) : C (F (P (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (F (P (Q t))) := law_FC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPFC_X

theorem via_QPFC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (F (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (F (P (Q t))) := law_FC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPFC_HR

theorem via_QPFC_O (n t : B) (hO0 : O t) : C (F (P (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (F (P (Q t))) := law_FC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPFC_O

theorem via_QPLG_X (n t : B) (hX0 : X n t) : G n (L (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (L (P (Q t))) := law_LH_H n (P (Q t)) hH2
  have hG3 : G n (L (P (Q t))) := law_IG_H n (L (P (Q t))) hH3
  exact hG3
#print axioms via_QPLG_X

theorem via_QPLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  have hG3 : G n (L (P (Q t))) := law_IG_M n (L (P (Q t))) hM3
  exact hG3
#print axioms via_QPLG_GR

theorem via_QPLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (L (P (Q t))) := law_LH_H n (P (Q t)) hH2
  have hG3 : G n (L (P (Q t))) := law_IG_H n (L (P (Q t))) hH3
  exact hG3
#print axioms via_QPLG_HR

theorem via_QPLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  have hG3 : G n (L (P (Q t))) := law_IG_M n (L (P (Q t))) hM3
  exact hG3
#print axioms via_QPLG_MR

theorem via_QPLH_X (n t : B) (hX0 : X n t) : H n (L (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (L (P (Q t))) := law_LH_H n (P (Q t)) hH2
  exact hH3
#print axioms via_QPLH_X

theorem via_QPLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hH3 : H n (L (P (Q t))) := law_LH_H n (P (Q t)) hH2
  exact hH3
#print axioms via_QPLH_HR

theorem via_QPLH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (L (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (L (P (Q t))) := law_LC_O n (P (Q t)) hO2
  have hH3 : H n (L (P (Q t))) := law_IH_MC n (L (P (Q t))) hM3 hC3
  exact hH3
#print axioms via_QPLH_GRO

theorem via_QPLM_X (n t : B) (hX0 : X n t) : M n (L (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPLM_X

theorem via_QPLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPLM_GR

theorem via_QPLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPLM_HR

theorem via_QPLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hM3 : M n (L (P (Q t))) := law_LM_G n (P (Q t)) hG2
  exact hM3
#print axioms via_QPLM_MR

theorem via_QPLR_M (n t : B) (hM0 : M n t) : R (L (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hR3 : R (L (P (Q t))) := law_LR_RE n (P (Q t)) hR2 hE2
  exact hR3
#print axioms via_QPLR_M

theorem via_QPLR_E (n t : B) (hE0 : E t) : R (L (P (Q t))) := by
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hR3 : R (L (P (Q t))) := law_LR_RE n (P (Q t)) hR2 hE2
  exact hR3
#print axioms via_QPLR_E

theorem via_QPLE_nil (n t : B) : E (L (P (Q t))) := by
  have hE3 : E (L (P (Q t))) := law_LE_nil n (P (Q t))
  exact hE3
#print axioms via_QPLE_nil

theorem via_QPLC_X (n t : B) (hX0 : X n t) : C (L (P (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (L (P (Q t))) := law_LC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPLC_X

theorem via_QPLC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (L (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (L (P (Q t))) := law_LC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPLC_HR

theorem via_QPLC_O (n t : B) (hO0 : O t) : C (L (P (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hC3 : C (L (P (Q t))) := law_LC_O n (P (Q t)) hO2
  exact hC3
#print axioms via_QPLC_O

theorem via_QPPG_X (n t : B) (hX0 : X n t) : G n (P (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hG2 : G n (P (Q t)) := law_IG_H n (P (Q t)) hH2
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hG3 : G n (P (P (Q t))) := law_PG_GR n (P (Q t)) hG2 hR2
  exact hG3
#print axioms via_QPPG_X

theorem via_QPPG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (P (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hG3 : G n (P (P (Q t))) := law_PG_GR n (P (Q t)) hG2 hR2
  exact hG3
#print axioms via_QPPG_GR

theorem via_QPPG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P (P (Q t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hG3 : G n (P (P (Q t))) := law_PG_GR n (P (Q t)) hG2 hR2
  exact hG3
#print axioms via_QPPG_HR

theorem via_QPPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hG3 : G n (P (P (Q t))) := law_PG_GR n (P (Q t)) hG2 hR2
  exact hG3
#print axioms via_QPPG_MR

theorem via_QPPH_X (n t : B) (hX0 : X n t) : H n (P (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  have hH3 : H n (P (P (Q t))) := law_PH_X n (P (Q t)) hX2
  exact hH3
#print axioms via_QPPH_X

theorem via_QPPH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  have hH3 : H n (P (P (Q t))) := law_PH_X n (P (Q t)) hX2
  exact hH3
#print axioms via_QPPH_HR

theorem via_QPPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (P (Q t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hG3 : G n (P (P (Q t))) := law_PG_GR n (P (Q t)) hG2 hR2
  have hR3 : R (P (P (Q t))) := law_PR_nil n (P (Q t))
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hE3 : E (P (P (Q t))) := law_PE_E n (P (Q t)) hE2
  have hM3 : M n (P (P (Q t))) := law_IM_GRE n (P (P (Q t))) hG3 hR3 hE3
  exact hM3
#print axioms via_QPPM_MR

theorem via_QPPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (P (Q t))) := by
  have hG2 : G n (P (Q t)) := add_QPG_GR n t hG0 hR0
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hG3 : G n (P (P (Q t))) := law_PG_GR n (P (Q t)) hG2 hR2
  have hR3 : R (P (P (Q t))) := law_PR_nil n (P (Q t))
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hE3 : E (P (P (Q t))) := law_PE_E n (P (Q t)) hE2
  have hM3 : M n (P (P (Q t))) := law_IM_GRE n (P (P (Q t))) hG3 hR3 hE3
  exact hM3
#print axioms via_QPPM_GRE

theorem via_QPPX_X (n t : B) (hX0 : X n t) : X n (P (P (Q t))) := by
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  have hH3 : H n (P (P (Q t))) := law_PH_X n (P (Q t)) hX2
  have hR3 : R (P (P (Q t))) := law_PR_nil n (P (Q t))
  have hX3 : X n (P (P (Q t))) := law_IX_HR n (P (P (Q t))) hH3 hR3
  exact hX3
#print axioms via_QPPX_X

theorem via_QPPX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hX1 : X n (Q t) := law_QX_X n t hX0
  have hH2 : H n (P (Q t)) := law_PH_X n (Q t) hX1
  have hR2 : R (P (Q t)) := law_PR_nil n (Q t)
  have hX2 : X n (P (Q t)) := law_IX_HR n (P (Q t)) hH2 hR2
  have hH3 : H n (P (P (Q t))) := law_PH_X n (P (Q t)) hX2
  have hR3 : R (P (P (Q t))) := law_PR_nil n (P (Q t))
  have hX3 : X n (P (P (Q t))) := law_IX_HR n (P (P (Q t))) hH3 hR3
  exact hX3
#print axioms via_QPPX_HR

theorem via_QPPR_nil (n t : B) : R (P (P (Q t))) := by
  have hR3 : R (P (P (Q t))) := law_PR_nil n (P (Q t))
  exact hR3
#print axioms via_QPPR_nil

theorem via_QPPE_M (n t : B) (hM0 : M n t) : E (P (P (Q t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hE3 : E (P (P (Q t))) := law_PE_E n (P (Q t)) hE2
  exact hE3
#print axioms via_QPPE_M

theorem via_QPPE_E (n t : B) (hE0 : E t) : E (P (P (Q t))) := by
  have hE1 : E (Q t) := law_QE_E n t hE0
  have hE2 : E (P (Q t)) := law_PE_E n (Q t) hE1
  have hE3 : E (P (P (Q t))) := law_PE_E n (P (Q t)) hE2
  exact hE3
#print axioms via_QPPE_E

theorem via_QPPO_X (n t : B) (hX0 : X n t) : O (P (P (Q t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hO3 : O (P (P (Q t))) := law_PO_O n (P (Q t)) hO2
  exact hO3
#print axioms via_QPPO_X

theorem via_QPPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (P (Q t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hO3 : O (P (P (Q t))) := law_PO_O n (P (Q t)) hO2
  exact hO3
#print axioms via_QPPO_HR

theorem via_QPPO_O (n t : B) (hO0 : O t) : O (P (P (Q t))) := by
  have hO1 : O (Q t) := law_QO_O n t hO0
  have hO2 : O (P (Q t)) := law_PO_O n (Q t) hO1
  have hO3 : O (P (P (Q t))) := law_PO_O n (P (Q t)) hO2
  exact hO3
#print axioms via_QPPO_O

theorem via_FSSG_G (n t : B) (hG0 : G n t) : G n (S (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  have hG3 : G n (S (S (F t))) := law_IG_H n (S (S (F t))) hH3
  exact hG3
#print axioms via_FSSG_G

theorem via_FSSG_H (n t : B) (hH0 : H n t) : G n (S (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  have hG3 : G n (S (S (F t))) := law_IG_H n (S (S (F t))) hH3
  exact hG3
#print axioms via_FSSG_H

theorem via_FSSG_M (n t : B) (hM0 : M n t) : G n (S (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  have hG3 : G n (S (S (F t))) := law_IG_H n (S (S (F t))) hH3
  exact hG3
#print axioms via_FSSG_M

theorem via_FSSG_X (n t : B) (hX0 : X n t) : G n (S (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  have hG3 : G n (S (S (F t))) := law_IG_H n (S (S (F t))) hH3
  exact hG3
#print axioms via_FSSG_X

theorem via_FSSH_G (n t : B) (hG0 : G n t) : H n (S (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSSH_G

theorem via_FSSH_H (n t : B) (hH0 : H n t) : H n (S (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSSH_H

theorem via_FSSH_M (n t : B) (hM0 : M n t) : H n (S (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSSH_M

theorem via_FSSH_X (n t : B) (hX0 : X n t) : H n (S (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (S (S (F t))) := law_SH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSSH_X

theorem via_FSSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (S (S (F t))) := add_SSM_GRE n (F t) hG1 hR1 hE1
  exact hM3
#print axioms via_FSSM_MR

theorem via_FSSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (S (S (F t))) := add_SSM_GRE n (F t) hG1 hR1 hE1
  exact hM3
#print axioms via_FSSM_GRE

theorem via_FSSE_nil (n t : B) : E (S (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hE3 : E (S (S (F t))) := law_SE_O n (S (F t)) hO2
  exact hE3
#print axioms via_FSSE_nil

theorem via_FSSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (S (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hW3 : W (S (S (F t))) := add_SSW_RE n (F t) hR1 hE1
  exact hW3
#print axioms via_FSSW_MR

theorem via_FSSW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (S (S (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hW3 : W (S (S (F t))) := add_SSW_RE n (F t) hR1 hE1
  exact hW3
#print axioms via_FSSW_RE

theorem via_FSSC_nil (n t : B) : C (S (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hC3 : C (S (S (F t))) := law_SC_O n (S (F t)) hO2
  exact hC3
#print axioms via_FSSC_nil

theorem via_FSDG_G (n t : B) (hG0 : G n t) : G n (D (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  have hG3 : G n (D (S (F t))) := law_IG_H n (D (S (F t))) hH3
  exact hG3
#print axioms via_FSDG_G

theorem via_FSDG_H (n t : B) (hH0 : H n t) : G n (D (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  have hG3 : G n (D (S (F t))) := law_IG_H n (D (S (F t))) hH3
  exact hG3
#print axioms via_FSDG_H

theorem via_FSDG_M (n t : B) (hM0 : M n t) : G n (D (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  have hG3 : G n (D (S (F t))) := law_IG_H n (D (S (F t))) hH3
  exact hG3
#print axioms via_FSDG_M

theorem via_FSDG_X (n t : B) (hX0 : X n t) : G n (D (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  have hG3 : G n (D (S (F t))) := law_IG_H n (D (S (F t))) hH3
  exact hG3
#print axioms via_FSDG_X

theorem via_FSDH_G (n t : B) (hG0 : G n t) : H n (D (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSDH_G

theorem via_FSDH_H (n t : B) (hH0 : H n t) : H n (D (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSDH_H

theorem via_FSDH_M (n t : B) (hM0 : M n t) : H n (D (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSDH_M

theorem via_FSDH_X (n t : B) (hX0 : X n t) : H n (D (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (D (S (F t))) := law_DH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSDH_X

theorem via_FSDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (D (S (F t))) := add_SDM_GRE n (F t) hG1 hR1 hE1
  exact hM3
#print axioms via_FSDM_MR

theorem via_FSDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (D (S (F t))) := add_SDM_GRE n (F t) hG1 hR1 hE1
  exact hM3
#print axioms via_FSDM_GRE

theorem via_FSDE_nil (n t : B) : E (D (S (F t))) := by
  have hE3 : E (D (S (F t))) := law_DE_nil n (S (F t))
  exact hE3
#print axioms via_FSDE_nil

theorem via_FSDC_nil (n t : B) : C (D (S (F t))) := by
  have hC3 : C (D (S (F t))) := law_DC_nil n (S (F t))
  exact hC3
#print axioms via_FSDC_nil

theorem via_FSQG_G (n t : B) (hG0 : G n t) : G n (Q (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  have hG3 : G n (Q (S (F t))) := law_IG_H n (Q (S (F t))) hH3
  exact hG3
#print axioms via_FSQG_G

theorem via_FSQG_H (n t : B) (hH0 : H n t) : G n (Q (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  have hG3 : G n (Q (S (F t))) := law_IG_H n (Q (S (F t))) hH3
  exact hG3
#print axioms via_FSQG_H

theorem via_FSQG_M (n t : B) (hM0 : M n t) : G n (Q (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  have hG3 : G n (Q (S (F t))) := law_IG_H n (Q (S (F t))) hH3
  exact hG3
#print axioms via_FSQG_M

theorem via_FSQG_X (n t : B) (hX0 : X n t) : G n (Q (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  have hG3 : G n (Q (S (F t))) := law_IG_H n (Q (S (F t))) hH3
  exact hG3
#print axioms via_FSQG_X

theorem via_FSQH_G (n t : B) (hG0 : G n t) : H n (Q (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSQH_G

theorem via_FSQH_H (n t : B) (hH0 : H n t) : H n (Q (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSQH_H

theorem via_FSQH_M (n t : B) (hM0 : M n t) : H n (Q (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSQH_M

theorem via_FSQH_X (n t : B) (hX0 : X n t) : H n (Q (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hH3 : H n (Q (S (F t))) := law_QH_G n (S (F t)) hG2
  exact hH3
#print axioms via_FSQH_X

theorem via_FSQX_G (n t : B) (hG0 : G n t) : X n (Q (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hX3 : X n (Q (S (F t))) := law_QX_X n (S (F t)) hX2
  exact hX3
#print axioms via_FSQX_G

theorem via_FSQX_H (n t : B) (hH0 : H n t) : X n (Q (S (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hX3 : X n (Q (S (F t))) := law_QX_X n (S (F t)) hX2
  exact hX3
#print axioms via_FSQX_H

theorem via_FSQX_M (n t : B) (hM0 : M n t) : X n (Q (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hX3 : X n (Q (S (F t))) := law_QX_X n (S (F t)) hX2
  exact hX3
#print axioms via_FSQX_M

theorem via_FSQX_X (n t : B) (hX0 : X n t) : X n (Q (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hX3 : X n (Q (S (F t))) := law_QX_X n (S (F t)) hX2
  exact hX3
#print axioms via_FSQX_X

theorem via_FSQO_nil (n t : B) : O (Q (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hO3 : O (Q (S (F t))) := law_QO_O n (S (F t)) hO2
  exact hO3
#print axioms via_FSQO_nil

theorem via_FSQW_nil (n t : B) : W (Q (S (F t))) := by
  have hW3 : W (Q (S (F t))) := law_QW_nil n (S (F t))
  exact hW3
#print axioms via_FSQW_nil

theorem via_FSQC_nil (n t : B) : C (Q (S (F t))) := by
  have hW3 : W (Q (S (F t))) := law_QW_nil n (S (F t))
  have hC3 : C (Q (S (F t))) := law_IC_W n (Q (S (F t))) hW3
  exact hC3
#print axioms via_FSQC_nil

theorem via_FSFG_G (n t : B) (hG0 : G n t) : G n (F (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  have hG3 : G n (F (S (F t))) := law_IG_H n (F (S (F t))) hH3
  exact hG3
#print axioms via_FSFG_G

theorem via_FSFG_H (n t : B) (hH0 : H n t) : G n (F (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  have hG3 : G n (F (S (F t))) := law_IG_H n (F (S (F t))) hH3
  exact hG3
#print axioms via_FSFG_H

theorem via_FSFG_M (n t : B) (hM0 : M n t) : G n (F (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  have hG3 : G n (F (S (F t))) := law_IG_H n (F (S (F t))) hH3
  exact hG3
#print axioms via_FSFG_M

theorem via_FSFG_X (n t : B) (hX0 : X n t) : G n (F (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  have hG3 : G n (F (S (F t))) := law_IG_H n (F (S (F t))) hH3
  exact hG3
#print axioms via_FSFG_X

theorem via_FSFH_G (n t : B) (hG0 : G n t) : H n (F (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSFH_G

theorem via_FSFH_H (n t : B) (hH0 : H n t) : H n (F (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSFH_H

theorem via_FSFH_M (n t : B) (hM0 : M n t) : H n (F (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSFH_M

theorem via_FSFH_X (n t : B) (hX0 : X n t) : H n (F (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (F (S (F t))) := law_FH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSFH_X

theorem via_FSFM_G (n t : B) (hG0 : G n t) : M n (F (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (F (S (F t))) := law_FM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSFM_G

theorem via_FSFM_H (n t : B) (hH0 : H n t) : M n (F (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (F (S (F t))) := law_FM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSFM_H

theorem via_FSFM_M (n t : B) (hM0 : M n t) : M n (F (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (F (S (F t))) := law_FM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSFM_M

theorem via_FSFM_X (n t : B) (hX0 : X n t) : M n (F (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (F (S (F t))) := law_FM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSFM_X

theorem via_FSFE_nil (n t : B) : E (F (S (F t))) := by
  have hE3 : E (F (S (F t))) := law_FE_nil n (S (F t))
  exact hE3
#print axioms via_FSFE_nil

theorem via_FSFC_nil (n t : B) : C (F (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hC3 : C (F (S (F t))) := law_FC_O n (S (F t)) hO2
  exact hC3
#print axioms via_FSFC_nil

theorem via_FSLG_G (n t : B) (hG0 : G n t) : G n (L (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  have hG3 : G n (L (S (F t))) := law_IG_H n (L (S (F t))) hH3
  exact hG3
#print axioms via_FSLG_G

theorem via_FSLG_H (n t : B) (hH0 : H n t) : G n (L (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  have hG3 : G n (L (S (F t))) := law_IG_H n (L (S (F t))) hH3
  exact hG3
#print axioms via_FSLG_H

theorem via_FSLG_M (n t : B) (hM0 : M n t) : G n (L (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  have hG3 : G n (L (S (F t))) := law_IG_H n (L (S (F t))) hH3
  exact hG3
#print axioms via_FSLG_M

theorem via_FSLG_X (n t : B) (hX0 : X n t) : G n (L (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  have hG3 : G n (L (S (F t))) := law_IG_H n (L (S (F t))) hH3
  exact hG3
#print axioms via_FSLG_X

theorem via_FSLH_G (n t : B) (hG0 : G n t) : H n (L (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSLH_G

theorem via_FSLH_H (n t : B) (hH0 : H n t) : H n (L (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSLH_H

theorem via_FSLH_M (n t : B) (hM0 : M n t) : H n (L (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSLH_M

theorem via_FSLH_X (n t : B) (hX0 : X n t) : H n (L (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hH3 : H n (L (S (F t))) := law_LH_H n (S (F t)) hH2
  exact hH3
#print axioms via_FSLH_X

theorem via_FSLM_G (n t : B) (hG0 : G n t) : M n (L (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (L (S (F t))) := law_LM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSLM_G

theorem via_FSLM_H (n t : B) (hH0 : H n t) : M n (L (S (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (L (S (F t))) := law_LM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSLM_H

theorem via_FSLM_M (n t : B) (hM0 : M n t) : M n (L (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (L (S (F t))) := law_LM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSLM_M

theorem via_FSLM_X (n t : B) (hX0 : X n t) : M n (L (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (S (F t)) := law_SH_G n (F t) hG1
  have hG2 : G n (S (F t)) := law_IG_H n (S (F t)) hH2
  have hM3 : M n (L (S (F t))) := law_LM_G n (S (F t)) hG2
  exact hM3
#print axioms via_FSLM_X

theorem via_FSLE_nil (n t : B) : E (L (S (F t))) := by
  have hE3 : E (L (S (F t))) := law_LE_nil n (S (F t))
  exact hE3
#print axioms via_FSLE_nil

theorem via_FSLC_nil (n t : B) : C (L (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hC3 : C (L (S (F t))) := law_LC_O n (S (F t)) hO2
  exact hC3
#print axioms via_FSLC_nil

theorem via_FSPG_G (n t : B) (hG0 : G n t) : G n (P (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hG3 : G n (P (S (F t))) := law_IG_H n (P (S (F t))) hH3
  exact hG3
#print axioms via_FSPG_G

theorem via_FSPG_H (n t : B) (hH0 : H n t) : G n (P (S (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hG3 : G n (P (S (F t))) := law_IG_H n (P (S (F t))) hH3
  exact hG3
#print axioms via_FSPG_H

theorem via_FSPG_M (n t : B) (hM0 : M n t) : G n (P (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hG3 : G n (P (S (F t))) := law_IG_H n (P (S (F t))) hH3
  exact hG3
#print axioms via_FSPG_M

theorem via_FSPG_X (n t : B) (hX0 : X n t) : G n (P (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hG3 : G n (P (S (F t))) := law_IG_H n (P (S (F t))) hH3
  exact hG3
#print axioms via_FSPG_X

theorem via_FSPH_G (n t : B) (hG0 : G n t) : H n (P (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  exact hH3
#print axioms via_FSPH_G

theorem via_FSPH_H (n t : B) (hH0 : H n t) : H n (P (S (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  exact hH3
#print axioms via_FSPH_H

theorem via_FSPH_M (n t : B) (hM0 : M n t) : H n (P (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  exact hH3
#print axioms via_FSPH_M

theorem via_FSPH_X (n t : B) (hX0 : X n t) : H n (P (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  exact hH3
#print axioms via_FSPH_X

theorem via_FSPX_G (n t : B) (hG0 : G n t) : X n (P (S (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hR3 : R (P (S (F t))) := law_PR_nil n (S (F t))
  have hX3 : X n (P (S (F t))) := law_IX_HR n (P (S (F t))) hH3 hR3
  exact hX3
#print axioms via_FSPX_G

theorem via_FSPX_H (n t : B) (hH0 : H n t) : X n (P (S (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hR3 : R (P (S (F t))) := law_PR_nil n (S (F t))
  have hX3 : X n (P (S (F t))) := law_IX_HR n (P (S (F t))) hH3 hR3
  exact hX3
#print axioms via_FSPX_H

theorem via_FSPX_M (n t : B) (hM0 : M n t) : X n (P (S (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hR3 : R (P (S (F t))) := law_PR_nil n (S (F t))
  have hX3 : X n (P (S (F t))) := law_IX_HR n (P (S (F t))) hH3 hR3
  exact hX3
#print axioms via_FSPX_M

theorem via_FSPX_X (n t : B) (hX0 : X n t) : X n (P (S (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hX2 : X n (S (F t)) := law_SX_M n (F t) hM1
  have hH3 : H n (P (S (F t))) := law_PH_X n (S (F t)) hX2
  have hR3 : R (P (S (F t))) := law_PR_nil n (S (F t))
  have hX3 : X n (P (S (F t))) := law_IX_HR n (P (S (F t))) hH3 hR3
  exact hX3
#print axioms via_FSPX_X

theorem via_FSPR_nil (n t : B) : R (P (S (F t))) := by
  have hR3 : R (P (S (F t))) := law_PR_nil n (S (F t))
  exact hR3
#print axioms via_FSPR_nil

theorem via_FSPO_nil (n t : B) : O (P (S (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hO2 : O (S (F t)) := law_SO_E n (F t) hE1
  have hO3 : O (P (S (F t))) := law_PO_O n (S (F t)) hO2
  exact hO3
#print axioms via_FSPO_nil

theorem via_FDSG_G (n t : B) (hG0 : G n t) : G n (S (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  have hG3 : G n (S (D (F t))) := law_IG_H n (S (D (F t))) hH3
  exact hG3
#print axioms via_FDSG_G

theorem via_FDSG_H (n t : B) (hH0 : H n t) : G n (S (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  have hG3 : G n (S (D (F t))) := law_IG_H n (S (D (F t))) hH3
  exact hG3
#print axioms via_FDSG_H

theorem via_FDSG_M (n t : B) (hM0 : M n t) : G n (S (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  have hG3 : G n (S (D (F t))) := law_IG_H n (S (D (F t))) hH3
  exact hG3
#print axioms via_FDSG_M

theorem via_FDSG_X (n t : B) (hX0 : X n t) : G n (S (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  have hG3 : G n (S (D (F t))) := law_IG_H n (S (D (F t))) hH3
  exact hG3
#print axioms via_FDSG_X

theorem via_FDSH_G (n t : B) (hG0 : G n t) : H n (S (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDSH_G

theorem via_FDSH_H (n t : B) (hH0 : H n t) : H n (S (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDSH_H

theorem via_FDSH_M (n t : B) (hM0 : M n t) : H n (S (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDSH_M

theorem via_FDSH_X (n t : B) (hX0 : X n t) : H n (S (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (S (D (F t))) := law_SH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDSH_X

theorem via_FDSX_G (n t : B) (hG0 : G n t) : X n (S (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hX3 : X n (S (D (F t))) := law_SX_M n (D (F t)) hM2
  exact hX3
#print axioms via_FDSX_G

theorem via_FDSX_H (n t : B) (hH0 : H n t) : X n (S (D (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hX3 : X n (S (D (F t))) := law_SX_M n (D (F t)) hM2
  exact hX3
#print axioms via_FDSX_H

theorem via_FDSX_M (n t : B) (hM0 : M n t) : X n (S (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hX3 : X n (S (D (F t))) := law_SX_M n (D (F t)) hM2
  exact hX3
#print axioms via_FDSX_M

theorem via_FDSX_X (n t : B) (hX0 : X n t) : X n (S (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hX3 : X n (S (D (F t))) := law_SX_M n (D (F t)) hM2
  exact hX3
#print axioms via_FDSX_X

theorem via_FDSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (D (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR3 : R (S (D (F t))) := add_DSR_RE n (F t) hR1 hE1
  exact hR3
#print axioms via_FDSR_MR

theorem via_FDSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (D (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR3 : R (S (D (F t))) := add_DSR_RE n (F t) hR1 hE1
  exact hR3
#print axioms via_FDSR_RE

theorem via_FDSO_nil (n t : B) : O (S (D (F t))) := by
  have hE2 : E (D (F t)) := law_DE_nil n (F t)
  have hO3 : O (S (D (F t))) := law_SO_E n (D (F t)) hE2
  exact hO3
#print axioms via_FDSO_nil

theorem via_FDDG_G (n t : B) (hG0 : G n t) : G n (D (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  have hG3 : G n (D (D (F t))) := law_IG_H n (D (D (F t))) hH3
  exact hG3
#print axioms via_FDDG_G

theorem via_FDDG_H (n t : B) (hH0 : H n t) : G n (D (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  have hG3 : G n (D (D (F t))) := law_IG_H n (D (D (F t))) hH3
  exact hG3
#print axioms via_FDDG_H

theorem via_FDDG_M (n t : B) (hM0 : M n t) : G n (D (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  have hG3 : G n (D (D (F t))) := law_IG_H n (D (D (F t))) hH3
  exact hG3
#print axioms via_FDDG_M

theorem via_FDDG_X (n t : B) (hX0 : X n t) : G n (D (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  have hG3 : G n (D (D (F t))) := law_IG_H n (D (D (F t))) hH3
  exact hG3
#print axioms via_FDDG_X

theorem via_FDDH_G (n t : B) (hG0 : G n t) : H n (D (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDDH_G

theorem via_FDDH_H (n t : B) (hH0 : H n t) : H n (D (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDDH_H

theorem via_FDDH_M (n t : B) (hM0 : M n t) : H n (D (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDDH_M

theorem via_FDDH_X (n t : B) (hX0 : X n t) : H n (D (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (D (D (F t))) := law_DH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDDH_X

theorem via_FDDM_G (n t : B) (hG0 : G n t) : M n (D (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (D (D (F t))) := law_DM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDDM_G

theorem via_FDDM_H (n t : B) (hH0 : H n t) : M n (D (D (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (D (D (F t))) := law_DM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDDM_H

theorem via_FDDM_M (n t : B) (hM0 : M n t) : M n (D (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (D (D (F t))) := law_DM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDDM_M

theorem via_FDDM_X (n t : B) (hX0 : X n t) : M n (D (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (D (D (F t))) := law_DM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDDM_X

theorem via_FDDE_nil (n t : B) : E (D (D (F t))) := by
  have hE3 : E (D (D (F t))) := law_DE_nil n (D (F t))
  exact hE3
#print axioms via_FDDE_nil

theorem via_FDDC_nil (n t : B) : C (D (D (F t))) := by
  have hC3 : C (D (D (F t))) := law_DC_nil n (D (F t))
  exact hC3
#print axioms via_FDDC_nil

theorem via_FDQG_G (n t : B) (hG0 : G n t) : G n (Q (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  have hG3 : G n (Q (D (F t))) := law_IG_H n (Q (D (F t))) hH3
  exact hG3
#print axioms via_FDQG_G

theorem via_FDQG_H (n t : B) (hH0 : H n t) : G n (Q (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  have hG3 : G n (Q (D (F t))) := law_IG_H n (Q (D (F t))) hH3
  exact hG3
#print axioms via_FDQG_H

theorem via_FDQG_M (n t : B) (hM0 : M n t) : G n (Q (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  have hG3 : G n (Q (D (F t))) := law_IG_H n (Q (D (F t))) hH3
  exact hG3
#print axioms via_FDQG_M

theorem via_FDQG_X (n t : B) (hX0 : X n t) : G n (Q (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  have hG3 : G n (Q (D (F t))) := law_IG_H n (Q (D (F t))) hH3
  exact hG3
#print axioms via_FDQG_X

theorem via_FDQH_G (n t : B) (hG0 : G n t) : H n (Q (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDQH_G

theorem via_FDQH_H (n t : B) (hH0 : H n t) : H n (Q (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDQH_H

theorem via_FDQH_M (n t : B) (hM0 : M n t) : H n (Q (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDQH_M

theorem via_FDQH_X (n t : B) (hX0 : X n t) : H n (Q (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hH3 : H n (Q (D (F t))) := law_QH_G n (D (F t)) hG2
  exact hH3
#print axioms via_FDQH_X

theorem via_FDQM_G (n t : B) (hG0 : G n t) : M n (Q (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (Q (D (F t))) := law_QM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDQM_G

theorem via_FDQM_H (n t : B) (hH0 : H n t) : M n (Q (D (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (Q (D (F t))) := law_QM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDQM_H

theorem via_FDQM_M (n t : B) (hM0 : M n t) : M n (Q (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (Q (D (F t))) := law_QM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDQM_M

theorem via_FDQM_X (n t : B) (hX0 : X n t) : M n (Q (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (D (F t)) := law_DM_M n (F t) hM1
  have hM3 : M n (Q (D (F t))) := law_QM_M n (D (F t)) hM2
  exact hM3
#print axioms via_FDQM_X

theorem via_FDQE_nil (n t : B) : E (Q (D (F t))) := by
  have hE2 : E (D (F t)) := law_DE_nil n (F t)
  have hE3 : E (Q (D (F t))) := law_QE_E n (D (F t)) hE2
  exact hE3
#print axioms via_FDQE_nil

theorem via_FDQW_nil (n t : B) : W (Q (D (F t))) := by
  have hW3 : W (Q (D (F t))) := law_QW_nil n (D (F t))
  exact hW3
#print axioms via_FDQW_nil

theorem via_FDQC_nil (n t : B) : C (Q (D (F t))) := by
  have hW3 : W (Q (D (F t))) := law_QW_nil n (D (F t))
  have hC3 : C (Q (D (F t))) := law_IC_W n (Q (D (F t))) hW3
  exact hC3
#print axioms via_FDQC_nil

theorem via_FDFG_G (n t : B) (hG0 : G n t) : G n (F (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  have hG3 : G n (F (D (F t))) := law_IG_H n (F (D (F t))) hH3
  exact hG3
#print axioms via_FDFG_G

theorem via_FDFG_H (n t : B) (hH0 : H n t) : G n (F (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  have hG3 : G n (F (D (F t))) := law_IG_H n (F (D (F t))) hH3
  exact hG3
#print axioms via_FDFG_H

theorem via_FDFG_M (n t : B) (hM0 : M n t) : G n (F (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  have hG3 : G n (F (D (F t))) := law_IG_H n (F (D (F t))) hH3
  exact hG3
#print axioms via_FDFG_M

theorem via_FDFG_X (n t : B) (hX0 : X n t) : G n (F (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  have hG3 : G n (F (D (F t))) := law_IG_H n (F (D (F t))) hH3
  exact hG3
#print axioms via_FDFG_X

theorem via_FDFH_G (n t : B) (hG0 : G n t) : H n (F (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDFH_G

theorem via_FDFH_H (n t : B) (hH0 : H n t) : H n (F (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDFH_H

theorem via_FDFH_M (n t : B) (hM0 : M n t) : H n (F (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDFH_M

theorem via_FDFH_X (n t : B) (hX0 : X n t) : H n (F (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (F (D (F t))) := law_FH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDFH_X

theorem via_FDFM_G (n t : B) (hG0 : G n t) : M n (F (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (F (D (F t))) := law_FM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDFM_G

theorem via_FDFM_H (n t : B) (hH0 : H n t) : M n (F (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (F (D (F t))) := law_FM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDFM_H

theorem via_FDFM_M (n t : B) (hM0 : M n t) : M n (F (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (F (D (F t))) := law_FM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDFM_M

theorem via_FDFM_X (n t : B) (hX0 : X n t) : M n (F (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (F (D (F t))) := law_FM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDFM_X

theorem via_FDFE_nil (n t : B) : E (F (D (F t))) := by
  have hE3 : E (F (D (F t))) := law_FE_nil n (D (F t))
  exact hE3
#print axioms via_FDFE_nil

theorem via_FDFC_nil (n t : B) : C (F (D (F t))) := by
  have hC2 : C (D (F t)) := law_DC_nil n (F t)
  have hC3 : C (F (D (F t))) := law_FC_C n (D (F t)) hC2
  exact hC3
#print axioms via_FDFC_nil

theorem via_FDLG_G (n t : B) (hG0 : G n t) : G n (L (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  have hG3 : G n (L (D (F t))) := law_IG_H n (L (D (F t))) hH3
  exact hG3
#print axioms via_FDLG_G

theorem via_FDLG_H (n t : B) (hH0 : H n t) : G n (L (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  have hG3 : G n (L (D (F t))) := law_IG_H n (L (D (F t))) hH3
  exact hG3
#print axioms via_FDLG_H

theorem via_FDLG_M (n t : B) (hM0 : M n t) : G n (L (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  have hG3 : G n (L (D (F t))) := law_IG_H n (L (D (F t))) hH3
  exact hG3
#print axioms via_FDLG_M

theorem via_FDLG_X (n t : B) (hX0 : X n t) : G n (L (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  have hG3 : G n (L (D (F t))) := law_IG_H n (L (D (F t))) hH3
  exact hG3
#print axioms via_FDLG_X

theorem via_FDLH_G (n t : B) (hG0 : G n t) : H n (L (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDLH_G

theorem via_FDLH_H (n t : B) (hH0 : H n t) : H n (L (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDLH_H

theorem via_FDLH_M (n t : B) (hM0 : M n t) : H n (L (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDLH_M

theorem via_FDLH_X (n t : B) (hX0 : X n t) : H n (L (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hH3 : H n (L (D (F t))) := law_LH_H n (D (F t)) hH2
  exact hH3
#print axioms via_FDLH_X

theorem via_FDLM_G (n t : B) (hG0 : G n t) : M n (L (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (L (D (F t))) := law_LM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDLM_G

theorem via_FDLM_H (n t : B) (hH0 : H n t) : M n (L (D (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (L (D (F t))) := law_LM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDLM_H

theorem via_FDLM_M (n t : B) (hM0 : M n t) : M n (L (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (L (D (F t))) := law_LM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDLM_M

theorem via_FDLM_X (n t : B) (hX0 : X n t) : M n (L (D (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (D (F t)) := law_DH_G n (F t) hG1
  have hG2 : G n (D (F t)) := law_IG_H n (D (F t)) hH2
  have hM3 : M n (L (D (F t))) := law_LM_G n (D (F t)) hG2
  exact hM3
#print axioms via_FDLM_X

theorem via_FDLE_nil (n t : B) : E (L (D (F t))) := by
  have hE3 : E (L (D (F t))) := law_LE_nil n (D (F t))
  exact hE3
#print axioms via_FDLE_nil

theorem via_FDLC_nil (n t : B) : C (L (D (F t))) := by
  have hC2 : C (D (F t)) := law_DC_nil n (F t)
  have hC3 : C (L (D (F t))) := law_LC_C n (D (F t)) hC2
  exact hC3
#print axioms via_FDLC_nil

theorem via_FDPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (P (D (F t))) := add_DPM_GRE n (F t) hG1 hR1 hE1
  have hG3 : G n (P (D (F t))) := law_IG_M n (P (D (F t))) hM3
  exact hG3
#print axioms via_FDPG_MR

theorem via_FDPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (P (D (F t))) := add_DPM_GRE n (F t) hG1 hR1 hE1
  have hG3 : G n (P (D (F t))) := law_IG_M n (P (D (F t))) hM3
  exact hG3
#print axioms via_FDPG_GRE

theorem via_FDPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (D (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (P (D (F t))) := add_DPM_GRE n (F t) hG1 hR1 hE1
  exact hM3
#print axioms via_FDPM_MR

theorem via_FDPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hM3 : M n (P (D (F t))) := add_DPM_GRE n (F t) hG1 hR1 hE1
  exact hM3
#print axioms via_FDPM_GRE

theorem via_FDPR_nil (n t : B) : R (P (D (F t))) := by
  have hR3 : R (P (D (F t))) := law_PR_nil n (D (F t))
  exact hR3
#print axioms via_FDPR_nil

theorem via_FDPE_nil (n t : B) : E (P (D (F t))) := by
  have hE2 : E (D (F t)) := law_DE_nil n (F t)
  have hE3 : E (P (D (F t))) := law_PE_E n (D (F t)) hE2
  exact hE3
#print axioms via_FDPE_nil

theorem via_FQSG_G (n t : B) (hG0 : G n t) : G n (S (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  have hG3 : G n (S (Q (F t))) := law_IG_H n (S (Q (F t))) hH3
  exact hG3
#print axioms via_FQSG_G

theorem via_FQSG_H (n t : B) (hH0 : H n t) : G n (S (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  have hG3 : G n (S (Q (F t))) := law_IG_H n (S (Q (F t))) hH3
  exact hG3
#print axioms via_FQSG_H

theorem via_FQSG_M (n t : B) (hM0 : M n t) : G n (S (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  have hG3 : G n (S (Q (F t))) := law_IG_H n (S (Q (F t))) hH3
  exact hG3
#print axioms via_FQSG_M

theorem via_FQSG_X (n t : B) (hX0 : X n t) : G n (S (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  have hG3 : G n (S (Q (F t))) := law_IG_H n (S (Q (F t))) hH3
  exact hG3
#print axioms via_FQSG_X

theorem via_FQSH_G (n t : B) (hG0 : G n t) : H n (S (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQSH_G

theorem via_FQSH_H (n t : B) (hH0 : H n t) : H n (S (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQSH_H

theorem via_FQSH_M (n t : B) (hM0 : M n t) : H n (S (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQSH_M

theorem via_FQSH_X (n t : B) (hX0 : X n t) : H n (S (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (S (Q (F t))) := law_SH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQSH_X

theorem via_FQSX_G (n t : B) (hG0 : G n t) : X n (S (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hX3 : X n (S (Q (F t))) := law_SX_M n (Q (F t)) hM2
  exact hX3
#print axioms via_FQSX_G

theorem via_FQSX_H (n t : B) (hH0 : H n t) : X n (S (Q (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hX3 : X n (S (Q (F t))) := law_SX_M n (Q (F t)) hM2
  exact hX3
#print axioms via_FQSX_H

theorem via_FQSX_M (n t : B) (hM0 : M n t) : X n (S (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hX3 : X n (S (Q (F t))) := law_SX_M n (Q (F t)) hM2
  exact hX3
#print axioms via_FQSX_M

theorem via_FQSX_X (n t : B) (hX0 : X n t) : X n (S (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hX3 : X n (S (Q (F t))) := law_SX_M n (Q (F t)) hM2
  exact hX3
#print axioms via_FQSX_X

theorem via_FQSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (Q (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR3 : R (S (Q (F t))) := add_QSR_RE n (F t) hR1 hE1
  exact hR3
#print axioms via_FQSR_MR

theorem via_FQSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (Q (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR3 : R (S (Q (F t))) := add_QSR_RE n (F t) hR1 hE1
  exact hR3
#print axioms via_FQSR_RE

theorem via_FQSO_nil (n t : B) : O (S (Q (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hO3 : O (S (Q (F t))) := law_SO_E n (Q (F t)) hE2
  exact hO3
#print axioms via_FQSO_nil

theorem via_FQDG_G (n t : B) (hG0 : G n t) : G n (D (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  have hG3 : G n (D (Q (F t))) := law_IG_H n (D (Q (F t))) hH3
  exact hG3
#print axioms via_FQDG_G

theorem via_FQDG_H (n t : B) (hH0 : H n t) : G n (D (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  have hG3 : G n (D (Q (F t))) := law_IG_H n (D (Q (F t))) hH3
  exact hG3
#print axioms via_FQDG_H

theorem via_FQDG_M (n t : B) (hM0 : M n t) : G n (D (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  have hG3 : G n (D (Q (F t))) := law_IG_H n (D (Q (F t))) hH3
  exact hG3
#print axioms via_FQDG_M

theorem via_FQDG_X (n t : B) (hX0 : X n t) : G n (D (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  have hG3 : G n (D (Q (F t))) := law_IG_H n (D (Q (F t))) hH3
  exact hG3
#print axioms via_FQDG_X

theorem via_FQDH_G (n t : B) (hG0 : G n t) : H n (D (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQDH_G

theorem via_FQDH_H (n t : B) (hH0 : H n t) : H n (D (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQDH_H

theorem via_FQDH_M (n t : B) (hM0 : M n t) : H n (D (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQDH_M

theorem via_FQDH_X (n t : B) (hX0 : X n t) : H n (D (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (D (Q (F t))) := law_DH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQDH_X

theorem via_FQDM_G (n t : B) (hG0 : G n t) : M n (D (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (D (Q (F t))) := law_DM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQDM_G

theorem via_FQDM_H (n t : B) (hH0 : H n t) : M n (D (Q (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (D (Q (F t))) := law_DM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQDM_H

theorem via_FQDM_M (n t : B) (hM0 : M n t) : M n (D (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (D (Q (F t))) := law_DM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQDM_M

theorem via_FQDM_X (n t : B) (hX0 : X n t) : M n (D (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (D (Q (F t))) := law_DM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQDM_X

theorem via_FQDE_nil (n t : B) : E (D (Q (F t))) := by
  have hE3 : E (D (Q (F t))) := law_DE_nil n (Q (F t))
  exact hE3
#print axioms via_FQDE_nil

theorem via_FQDC_nil (n t : B) : C (D (Q (F t))) := by
  have hC3 : C (D (Q (F t))) := law_DC_nil n (Q (F t))
  exact hC3
#print axioms via_FQDC_nil

theorem via_FQQG_G (n t : B) (hG0 : G n t) : G n (Q (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  have hG3 : G n (Q (Q (F t))) := law_IG_H n (Q (Q (F t))) hH3
  exact hG3
#print axioms via_FQQG_G

theorem via_FQQG_H (n t : B) (hH0 : H n t) : G n (Q (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  have hG3 : G n (Q (Q (F t))) := law_IG_H n (Q (Q (F t))) hH3
  exact hG3
#print axioms via_FQQG_H

theorem via_FQQG_M (n t : B) (hM0 : M n t) : G n (Q (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  have hG3 : G n (Q (Q (F t))) := law_IG_H n (Q (Q (F t))) hH3
  exact hG3
#print axioms via_FQQG_M

theorem via_FQQG_X (n t : B) (hX0 : X n t) : G n (Q (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  have hG3 : G n (Q (Q (F t))) := law_IG_H n (Q (Q (F t))) hH3
  exact hG3
#print axioms via_FQQG_X

theorem via_FQQH_G (n t : B) (hG0 : G n t) : H n (Q (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQQH_G

theorem via_FQQH_H (n t : B) (hH0 : H n t) : H n (Q (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQQH_H

theorem via_FQQH_M (n t : B) (hM0 : M n t) : H n (Q (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQQH_M

theorem via_FQQH_X (n t : B) (hX0 : X n t) : H n (Q (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hH3 : H n (Q (Q (F t))) := law_QH_G n (Q (F t)) hG2
  exact hH3
#print axioms via_FQQH_X

theorem via_FQQM_G (n t : B) (hG0 : G n t) : M n (Q (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (Q (Q (F t))) := law_QM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQQM_G

theorem via_FQQM_H (n t : B) (hH0 : H n t) : M n (Q (Q (F t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (Q (Q (F t))) := law_QM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQQM_H

theorem via_FQQM_M (n t : B) (hM0 : M n t) : M n (Q (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (Q (Q (F t))) := law_QM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQQM_M

theorem via_FQQM_X (n t : B) (hX0 : X n t) : M n (Q (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hM2 : M n (Q (F t)) := law_QM_M n (F t) hM1
  have hM3 : M n (Q (Q (F t))) := law_QM_M n (Q (F t)) hM2
  exact hM3
#print axioms via_FQQM_X

theorem via_FQQE_nil (n t : B) : E (Q (Q (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hE3 : E (Q (Q (F t))) := law_QE_E n (Q (F t)) hE2
  exact hE3
#print axioms via_FQQE_nil

theorem via_FQQW_nil (n t : B) : W (Q (Q (F t))) := by
  have hW3 : W (Q (Q (F t))) := law_QW_nil n (Q (F t))
  exact hW3
#print axioms via_FQQW_nil

theorem via_FQQC_nil (n t : B) : C (Q (Q (F t))) := by
  have hW3 : W (Q (Q (F t))) := law_QW_nil n (Q (F t))
  have hC3 : C (Q (Q (F t))) := law_IC_W n (Q (Q (F t))) hW3
  exact hC3
#print axioms via_FQQC_nil

theorem via_FQFG_G (n t : B) (hG0 : G n t) : G n (F (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  have hG3 : G n (F (Q (F t))) := law_IG_H n (F (Q (F t))) hH3
  exact hG3
#print axioms via_FQFG_G

theorem via_FQFG_H (n t : B) (hH0 : H n t) : G n (F (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  have hG3 : G n (F (Q (F t))) := law_IG_H n (F (Q (F t))) hH3
  exact hG3
#print axioms via_FQFG_H

theorem via_FQFG_M (n t : B) (hM0 : M n t) : G n (F (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  have hG3 : G n (F (Q (F t))) := law_IG_H n (F (Q (F t))) hH3
  exact hG3
#print axioms via_FQFG_M

theorem via_FQFG_X (n t : B) (hX0 : X n t) : G n (F (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  have hG3 : G n (F (Q (F t))) := law_IG_H n (F (Q (F t))) hH3
  exact hG3
#print axioms via_FQFG_X

theorem via_FQFH_G (n t : B) (hG0 : G n t) : H n (F (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQFH_G

theorem via_FQFH_H (n t : B) (hH0 : H n t) : H n (F (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQFH_H

theorem via_FQFH_M (n t : B) (hM0 : M n t) : H n (F (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQFH_M

theorem via_FQFH_X (n t : B) (hX0 : X n t) : H n (F (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (F (Q (F t))) := law_FH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQFH_X

theorem via_FQFM_G (n t : B) (hG0 : G n t) : M n (F (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (F (Q (F t))) := law_FM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQFM_G

theorem via_FQFM_H (n t : B) (hH0 : H n t) : M n (F (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (F (Q (F t))) := law_FM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQFM_H

theorem via_FQFM_M (n t : B) (hM0 : M n t) : M n (F (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (F (Q (F t))) := law_FM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQFM_M

theorem via_FQFM_X (n t : B) (hX0 : X n t) : M n (F (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (F (Q (F t))) := law_FM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQFM_X

theorem via_FQFE_nil (n t : B) : E (F (Q (F t))) := by
  have hE3 : E (F (Q (F t))) := law_FE_nil n (Q (F t))
  exact hE3
#print axioms via_FQFE_nil

theorem via_FQFC_nil (n t : B) : C (F (Q (F t))) := by
  have hW2 : W (Q (F t)) := law_QW_nil n (F t)
  have hC2 : C (Q (F t)) := law_IC_W n (Q (F t)) hW2
  have hC3 : C (F (Q (F t))) := law_FC_C n (Q (F t)) hC2
  exact hC3
#print axioms via_FQFC_nil

theorem via_FQLG_G (n t : B) (hG0 : G n t) : G n (L (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  have hG3 : G n (L (Q (F t))) := law_IG_H n (L (Q (F t))) hH3
  exact hG3
#print axioms via_FQLG_G

theorem via_FQLG_H (n t : B) (hH0 : H n t) : G n (L (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  have hG3 : G n (L (Q (F t))) := law_IG_H n (L (Q (F t))) hH3
  exact hG3
#print axioms via_FQLG_H

theorem via_FQLG_M (n t : B) (hM0 : M n t) : G n (L (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  have hG3 : G n (L (Q (F t))) := law_IG_H n (L (Q (F t))) hH3
  exact hG3
#print axioms via_FQLG_M

theorem via_FQLG_X (n t : B) (hX0 : X n t) : G n (L (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  have hG3 : G n (L (Q (F t))) := law_IG_H n (L (Q (F t))) hH3
  exact hG3
#print axioms via_FQLG_X

theorem via_FQLH_G (n t : B) (hG0 : G n t) : H n (L (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQLH_G

theorem via_FQLH_H (n t : B) (hH0 : H n t) : H n (L (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQLH_H

theorem via_FQLH_M (n t : B) (hM0 : M n t) : H n (L (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQLH_M

theorem via_FQLH_X (n t : B) (hX0 : X n t) : H n (L (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hH3 : H n (L (Q (F t))) := law_LH_H n (Q (F t)) hH2
  exact hH3
#print axioms via_FQLH_X

theorem via_FQLM_G (n t : B) (hG0 : G n t) : M n (L (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (L (Q (F t))) := law_LM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQLM_G

theorem via_FQLM_H (n t : B) (hH0 : H n t) : M n (L (Q (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (L (Q (F t))) := law_LM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQLM_H

theorem via_FQLM_M (n t : B) (hM0 : M n t) : M n (L (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (L (Q (F t))) := law_LM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQLM_M

theorem via_FQLM_X (n t : B) (hX0 : X n t) : M n (L (Q (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hH2 : H n (Q (F t)) := law_QH_G n (F t) hG1
  have hG2 : G n (Q (F t)) := law_IG_H n (Q (F t)) hH2
  have hM3 : M n (L (Q (F t))) := law_LM_G n (Q (F t)) hG2
  exact hM3
#print axioms via_FQLM_X

theorem via_FQLE_nil (n t : B) : E (L (Q (F t))) := by
  have hE3 : E (L (Q (F t))) := law_LE_nil n (Q (F t))
  exact hE3
#print axioms via_FQLE_nil

theorem via_FQLC_nil (n t : B) : C (L (Q (F t))) := by
  have hW2 : W (Q (F t)) := law_QW_nil n (F t)
  have hC2 : C (Q (F t)) := law_IC_W n (Q (F t)) hW2
  have hC3 : C (L (Q (F t))) := law_LC_C n (Q (F t)) hC2
  exact hC3
#print axioms via_FQLC_nil

theorem via_FQPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG3 : G n (P (Q (F t))) := add_QPG_GR n (F t) hG1 hR1
  exact hG3
#print axioms via_FQPG_MR

theorem via_FQPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG3 : G n (P (Q (F t))) := add_QPG_GR n (F t) hG1 hR1
  exact hG3
#print axioms via_FQPG_GRE

theorem via_FQPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (Q (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG3 : G n (P (Q (F t))) := add_QPG_GR n (F t) hG1 hR1
  have hR3 : R (P (Q (F t))) := law_PR_nil n (Q (F t))
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hE3 : E (P (Q (F t))) := law_PE_E n (Q (F t)) hE2
  have hM3 : M n (P (Q (F t))) := law_IM_GRE n (P (Q (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FQPM_MR

theorem via_FQPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (Q (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG3 : G n (P (Q (F t))) := add_QPG_GR n (F t) hG1 hR1
  have hR3 : R (P (Q (F t))) := law_PR_nil n (Q (F t))
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hE3 : E (P (Q (F t))) := law_PE_E n (Q (F t)) hE2
  have hM3 : M n (P (Q (F t))) := law_IM_GRE n (P (Q (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FQPM_GRE

theorem via_FQPR_nil (n t : B) : R (P (Q (F t))) := by
  have hR3 : R (P (Q (F t))) := law_PR_nil n (Q (F t))
  exact hR3
#print axioms via_FQPR_nil

theorem via_FQPE_nil (n t : B) : E (P (Q (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (Q (F t)) := law_QE_E n (F t) hE1
  have hE3 : E (P (Q (F t))) := law_PE_E n (Q (F t)) hE2
  exact hE3
#print axioms via_FQPE_nil

theorem via_FFSG_G (n t : B) (hG0 : G n t) : G n (S (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  have hG3 : G n (S (F (F t))) := law_IG_H n (S (F (F t))) hH3
  exact hG3
#print axioms via_FFSG_G

theorem via_FFSG_H (n t : B) (hH0 : H n t) : G n (S (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  have hG3 : G n (S (F (F t))) := law_IG_H n (S (F (F t))) hH3
  exact hG3
#print axioms via_FFSG_H

theorem via_FFSG_M (n t : B) (hM0 : M n t) : G n (S (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  have hG3 : G n (S (F (F t))) := law_IG_H n (S (F (F t))) hH3
  exact hG3
#print axioms via_FFSG_M

theorem via_FFSG_X (n t : B) (hX0 : X n t) : G n (S (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  have hG3 : G n (S (F (F t))) := law_IG_H n (S (F (F t))) hH3
  exact hG3
#print axioms via_FFSG_X

theorem via_FFSH_G (n t : B) (hG0 : G n t) : H n (S (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFSH_G

theorem via_FFSH_H (n t : B) (hH0 : H n t) : H n (S (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFSH_H

theorem via_FFSH_M (n t : B) (hM0 : M n t) : H n (S (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFSH_M

theorem via_FFSH_X (n t : B) (hX0 : X n t) : H n (S (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (S (F (F t))) := law_SH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFSH_X

theorem via_FFSX_G (n t : B) (hG0 : G n t) : X n (S (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hX3 : X n (S (F (F t))) := law_SX_M n (F (F t)) hM2
  exact hX3
#print axioms via_FFSX_G

theorem via_FFSX_H (n t : B) (hH0 : H n t) : X n (S (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hX3 : X n (S (F (F t))) := law_SX_M n (F (F t)) hM2
  exact hX3
#print axioms via_FFSX_H

theorem via_FFSX_M (n t : B) (hM0 : M n t) : X n (S (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hX3 : X n (S (F (F t))) := law_SX_M n (F (F t)) hM2
  exact hX3
#print axioms via_FFSX_M

theorem via_FFSX_X (n t : B) (hX0 : X n t) : X n (S (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hX3 : X n (S (F (F t))) := law_SX_M n (F (F t)) hM2
  exact hX3
#print axioms via_FFSX_X

theorem via_FFSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (F (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hR3 : R (S (F (F t))) := law_SR_RE n (F (F t)) hR2 hE2
  exact hR3
#print axioms via_FFSR_MR

theorem via_FFSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (F (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hR3 : R (S (F (F t))) := law_SR_RE n (F (F t)) hR2 hE2
  exact hR3
#print axioms via_FFSR_RE

theorem via_FFSO_nil (n t : B) : O (S (F (F t))) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hO3 : O (S (F (F t))) := law_SO_E n (F (F t)) hE2
  exact hO3
#print axioms via_FFSO_nil

theorem via_FFDG_G (n t : B) (hG0 : G n t) : G n (D (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  have hG3 : G n (D (F (F t))) := law_IG_H n (D (F (F t))) hH3
  exact hG3
#print axioms via_FFDG_G

theorem via_FFDG_H (n t : B) (hH0 : H n t) : G n (D (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  have hG3 : G n (D (F (F t))) := law_IG_H n (D (F (F t))) hH3
  exact hG3
#print axioms via_FFDG_H

theorem via_FFDG_M (n t : B) (hM0 : M n t) : G n (D (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  have hG3 : G n (D (F (F t))) := law_IG_H n (D (F (F t))) hH3
  exact hG3
#print axioms via_FFDG_M

theorem via_FFDG_X (n t : B) (hX0 : X n t) : G n (D (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  have hG3 : G n (D (F (F t))) := law_IG_H n (D (F (F t))) hH3
  exact hG3
#print axioms via_FFDG_X

theorem via_FFDH_G (n t : B) (hG0 : G n t) : H n (D (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFDH_G

theorem via_FFDH_H (n t : B) (hH0 : H n t) : H n (D (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFDH_H

theorem via_FFDH_M (n t : B) (hM0 : M n t) : H n (D (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFDH_M

theorem via_FFDH_X (n t : B) (hX0 : X n t) : H n (D (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (D (F (F t))) := law_DH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFDH_X

theorem via_FFDM_G (n t : B) (hG0 : G n t) : M n (D (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (D (F (F t))) := law_DM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFDM_G

theorem via_FFDM_H (n t : B) (hH0 : H n t) : M n (D (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (D (F (F t))) := law_DM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFDM_H

theorem via_FFDM_M (n t : B) (hM0 : M n t) : M n (D (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (D (F (F t))) := law_DM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFDM_M

theorem via_FFDM_X (n t : B) (hX0 : X n t) : M n (D (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (D (F (F t))) := law_DM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFDM_X

theorem via_FFDE_nil (n t : B) : E (D (F (F t))) := by
  have hE3 : E (D (F (F t))) := law_DE_nil n (F (F t))
  exact hE3
#print axioms via_FFDE_nil

theorem via_FFDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (F (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hW3 : W (D (F (F t))) := law_DW_RE n (F (F t)) hR2 hE2
  exact hW3
#print axioms via_FFDW_MR

theorem via_FFDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (F (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hW3 : W (D (F (F t))) := law_DW_RE n (F (F t)) hR2 hE2
  exact hW3
#print axioms via_FFDW_RE

theorem via_FFDC_nil (n t : B) : C (D (F (F t))) := by
  have hC3 : C (D (F (F t))) := law_DC_nil n (F (F t))
  exact hC3
#print axioms via_FFDC_nil

theorem via_FFQG_G (n t : B) (hG0 : G n t) : G n (Q (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  have hG3 : G n (Q (F (F t))) := law_IG_H n (Q (F (F t))) hH3
  exact hG3
#print axioms via_FFQG_G

theorem via_FFQG_H (n t : B) (hH0 : H n t) : G n (Q (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  have hG3 : G n (Q (F (F t))) := law_IG_H n (Q (F (F t))) hH3
  exact hG3
#print axioms via_FFQG_H

theorem via_FFQG_M (n t : B) (hM0 : M n t) : G n (Q (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  have hG3 : G n (Q (F (F t))) := law_IG_H n (Q (F (F t))) hH3
  exact hG3
#print axioms via_FFQG_M

theorem via_FFQG_X (n t : B) (hX0 : X n t) : G n (Q (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  have hG3 : G n (Q (F (F t))) := law_IG_H n (Q (F (F t))) hH3
  exact hG3
#print axioms via_FFQG_X

theorem via_FFQH_G (n t : B) (hG0 : G n t) : H n (Q (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFQH_G

theorem via_FFQH_H (n t : B) (hH0 : H n t) : H n (Q (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFQH_H

theorem via_FFQH_M (n t : B) (hM0 : M n t) : H n (Q (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFQH_M

theorem via_FFQH_X (n t : B) (hX0 : X n t) : H n (Q (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hH3 : H n (Q (F (F t))) := law_QH_G n (F (F t)) hG2
  exact hH3
#print axioms via_FFQH_X

theorem via_FFQM_G (n t : B) (hG0 : G n t) : M n (Q (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (Q (F (F t))) := law_QM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFQM_G

theorem via_FFQM_H (n t : B) (hH0 : H n t) : M n (Q (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (Q (F (F t))) := law_QM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFQM_H

theorem via_FFQM_M (n t : B) (hM0 : M n t) : M n (Q (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (Q (F (F t))) := law_QM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFQM_M

theorem via_FFQM_X (n t : B) (hX0 : X n t) : M n (Q (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hM3 : M n (Q (F (F t))) := law_QM_M n (F (F t)) hM2
  exact hM3
#print axioms via_FFQM_X

theorem via_FFQE_nil (n t : B) : E (Q (F (F t))) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (Q (F (F t))) := law_QE_E n (F (F t)) hE2
  exact hE3
#print axioms via_FFQE_nil

theorem via_FFQW_nil (n t : B) : W (Q (F (F t))) := by
  have hW3 : W (Q (F (F t))) := law_QW_nil n (F (F t))
  exact hW3
#print axioms via_FFQW_nil

theorem via_FFQC_nil (n t : B) : C (Q (F (F t))) := by
  have hW3 : W (Q (F (F t))) := law_QW_nil n (F (F t))
  have hC3 : C (Q (F (F t))) := law_IC_W n (Q (F (F t))) hW3
  exact hC3
#print axioms via_FFQC_nil

theorem via_FFFG_G (n t : B) (hG0 : G n t) : G n (F (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (F (F (F t))) := law_FM_G n (F (F t)) hG2
  have hG3 : G n (F (F (F t))) := law_IG_M n (F (F (F t))) hM3
  exact hG3
#print axioms via_FFFG_G

theorem via_FFFG_H (n t : B) (hH0 : H n t) : G n (F (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  have hG3 : G n (F (F (F t))) := law_IG_H n (F (F (F t))) hH3
  exact hG3
#print axioms via_FFFG_H

theorem via_FFFG_M (n t : B) (hM0 : M n t) : G n (F (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (F (F (F t))) := law_FM_G n (F (F t)) hG2
  have hG3 : G n (F (F (F t))) := law_IG_M n (F (F (F t))) hM3
  exact hG3
#print axioms via_FFFG_M

theorem via_FFFG_X (n t : B) (hX0 : X n t) : G n (F (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  have hG3 : G n (F (F (F t))) := law_IG_H n (F (F (F t))) hH3
  exact hG3
#print axioms via_FFFG_X

theorem via_FFFH_H (n t : B) (hH0 : H n t) : H n (F (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_H

theorem via_FFFH_X (n t : B) (hX0 : X n t) : H n (F (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_X

theorem via_FFFH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_GO

theorem via_FFFH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_GW

theorem via_FFFH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F (F (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_MW

theorem via_FFFH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_GC

theorem via_FFFH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F (F (F t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (F (F (F t))) := law_FH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFFH_MC

theorem via_FFFM_G (n t : B) (hG0 : G n t) : M n (F (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (F (F (F t))) := law_FM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFFM_G

theorem via_FFFM_H (n t : B) (hH0 : H n t) : M n (F (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hM3 : M n (F (F (F t))) := law_FM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFFM_H

theorem via_FFFM_M (n t : B) (hM0 : M n t) : M n (F (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (F (F (F t))) := law_FM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFFM_M

theorem via_FFFM_X (n t : B) (hX0 : X n t) : M n (F (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hM3 : M n (F (F (F t))) := law_FM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFFM_X

theorem via_FFFR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (F (F (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hR3 : R (F (F (F t))) := law_FR_RE n (F (F t)) hR2 hE2
  exact hR3
#print axioms via_FFFR_MR

theorem via_FFFR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (F (F (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hR3 : R (F (F (F t))) := law_FR_RE n (F (F t)) hR2 hE2
  exact hR3
#print axioms via_FFFR_RE

theorem via_FFFE_nil (n t : B) : E (F (F (F t))) := by
  have hE3 : E (F (F (F t))) := law_FE_nil n (F (F t))
  exact hE3
#print axioms via_FFFE_nil

theorem via_FFFC_H (n t : B) (hH0 : H n t) : C (F (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hE1 : E (F t) := law_FE_nil n t
  have hC1 : C (F t) := law_IC_HE n (F t) hH1 hE1
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFFC_H

theorem via_FFFC_X (n t : B) (hX0 : X n t) : C (F (F (F t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFFC_X

theorem via_FFFC_O (n t : B) (hO0 : O t) : C (F (F (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFFC_O

theorem via_FFFC_W (n t : B) (hW0 : W t) : C (F (F (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFFC_W

theorem via_FFFC_C (n t : B) (hC0 : C t) : C (F (F (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (F (F (F t))) := law_FC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFFC_C

theorem via_FFLG_G (n t : B) (hG0 : G n t) : G n (L (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (L (F (F t))) := law_LM_G n (F (F t)) hG2
  have hG3 : G n (L (F (F t))) := law_IG_M n (L (F (F t))) hM3
  exact hG3
#print axioms via_FFLG_G

theorem via_FFLG_H (n t : B) (hH0 : H n t) : G n (L (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  have hG3 : G n (L (F (F t))) := law_IG_H n (L (F (F t))) hH3
  exact hG3
#print axioms via_FFLG_H

theorem via_FFLG_M (n t : B) (hM0 : M n t) : G n (L (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (L (F (F t))) := law_LM_G n (F (F t)) hG2
  have hG3 : G n (L (F (F t))) := law_IG_M n (L (F (F t))) hM3
  exact hG3
#print axioms via_FFLG_M

theorem via_FFLG_X (n t : B) (hX0 : X n t) : G n (L (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  have hG3 : G n (L (F (F t))) := law_IG_H n (L (F (F t))) hH3
  exact hG3
#print axioms via_FFLG_X

theorem via_FFLH_H (n t : B) (hH0 : H n t) : H n (L (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_H

theorem via_FFLH_X (n t : B) (hX0 : X n t) : H n (L (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_X

theorem via_FFLH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_GO

theorem via_FFLH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_GW

theorem via_FFLH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L (F (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_MW

theorem via_FFLH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_GC

theorem via_FFLH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L (F (F t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hH3 : H n (L (F (F t))) := law_LH_H n (F (F t)) hH2
  exact hH3
#print axioms via_FFLH_MC

theorem via_FFLM_G (n t : B) (hG0 : G n t) : M n (L (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (L (F (F t))) := law_LM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFLM_G

theorem via_FFLM_H (n t : B) (hH0 : H n t) : M n (L (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hM3 : M n (L (F (F t))) := law_LM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFLM_H

theorem via_FFLM_M (n t : B) (hM0 : M n t) : M n (L (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hM3 : M n (L (F (F t))) := law_LM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFLM_M

theorem via_FFLM_X (n t : B) (hX0 : X n t) : M n (L (F (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (F (F t)) := law_FH_H n (F t) hH1
  have hG2 : G n (F (F t)) := law_IG_H n (F (F t)) hH2
  have hM3 : M n (L (F (F t))) := law_LM_G n (F (F t)) hG2
  exact hM3
#print axioms via_FFLM_X

theorem via_FFLR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (L (F (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hR3 : R (L (F (F t))) := law_LR_RE n (F (F t)) hR2 hE2
  exact hR3
#print axioms via_FFLR_MR

theorem via_FFLR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (L (F (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hR3 : R (L (F (F t))) := law_LR_RE n (F (F t)) hR2 hE2
  exact hR3
#print axioms via_FFLR_RE

theorem via_FFLE_nil (n t : B) : E (L (F (F t))) := by
  have hE3 : E (L (F (F t))) := law_LE_nil n (F (F t))
  exact hE3
#print axioms via_FFLE_nil

theorem via_FFLC_H (n t : B) (hH0 : H n t) : C (L (F (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hE1 : E (F t) := law_FE_nil n t
  have hC1 : C (F t) := law_IC_HE n (F t) hH1 hE1
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFLC_H

theorem via_FFLC_X (n t : B) (hX0 : X n t) : C (L (F (F t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFLC_X

theorem via_FFLC_O (n t : B) (hO0 : O t) : C (L (F (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFLC_O

theorem via_FFLC_W (n t : B) (hW0 : W t) : C (L (F (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFLC_W

theorem via_FFLC_C (n t : B) (hC0 : C t) : C (L (F (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (F (F t)) := law_FC_C n (F t) hC1
  have hC3 : C (L (F (F t))) := law_LC_C n (F (F t)) hC2
  exact hC3
#print axioms via_FFLC_C

theorem via_FFPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hG3 : G n (P (F (F t))) := law_PG_GR n (F (F t)) hG2 hR2
  exact hG3
#print axioms via_FFPG_MR

theorem via_FFPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hG3 : G n (P (F (F t))) := law_PG_GR n (F (F t)) hG2 hR2
  exact hG3
#print axioms via_FFPG_GRE

theorem via_FFPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hG3 : G n (P (F (F t))) := law_PG_GR n (F (F t)) hG2 hR2
  have hR3 : R (P (F (F t))) := law_PR_nil n (F (F t))
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (P (F (F t))) := law_PE_E n (F (F t)) hE2
  have hM3 : M n (P (F (F t))) := law_IM_GRE n (P (F (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FFPM_MR

theorem via_FFPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (F (F t)) := law_FM_G n (F t) hG1
  have hG2 : G n (F (F t)) := law_IG_M n (F (F t)) hM2
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (F (F t)) := law_FR_RE n (F t) hR1 hE1
  have hG3 : G n (P (F (F t))) := law_PG_GR n (F (F t)) hG2 hR2
  have hR3 : R (P (F (F t))) := law_PR_nil n (F (F t))
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (P (F (F t))) := law_PE_E n (F (F t)) hE2
  have hM3 : M n (P (F (F t))) := law_IM_GRE n (P (F (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FFPM_GRE

theorem via_FFPR_nil (n t : B) : R (P (F (F t))) := by
  have hR3 : R (P (F (F t))) := law_PR_nil n (F (F t))
  exact hR3
#print axioms via_FFPR_nil

theorem via_FFPE_nil (n t : B) : E (P (F (F t))) := by
  have hE2 : E (F (F t)) := law_FE_nil n (F t)
  have hE3 : E (P (F (F t))) := law_PE_E n (F (F t)) hE2
  exact hE3
#print axioms via_FFPE_nil

theorem via_FLSG_G (n t : B) (hG0 : G n t) : G n (S (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  have hG3 : G n (S (L (F t))) := law_IG_H n (S (L (F t))) hH3
  exact hG3
#print axioms via_FLSG_G

theorem via_FLSG_H (n t : B) (hH0 : H n t) : G n (S (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  have hG3 : G n (S (L (F t))) := law_IG_H n (S (L (F t))) hH3
  exact hG3
#print axioms via_FLSG_H

theorem via_FLSG_M (n t : B) (hM0 : M n t) : G n (S (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  have hG3 : G n (S (L (F t))) := law_IG_H n (S (L (F t))) hH3
  exact hG3
#print axioms via_FLSG_M

theorem via_FLSG_X (n t : B) (hX0 : X n t) : G n (S (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  have hG3 : G n (S (L (F t))) := law_IG_H n (S (L (F t))) hH3
  exact hG3
#print axioms via_FLSG_X

theorem via_FLSH_G (n t : B) (hG0 : G n t) : H n (S (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLSH_G

theorem via_FLSH_H (n t : B) (hH0 : H n t) : H n (S (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLSH_H

theorem via_FLSH_M (n t : B) (hM0 : M n t) : H n (S (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLSH_M

theorem via_FLSH_X (n t : B) (hX0 : X n t) : H n (S (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (S (L (F t))) := law_SH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLSH_X

theorem via_FLSX_G (n t : B) (hG0 : G n t) : X n (S (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hX3 : X n (S (L (F t))) := law_SX_M n (L (F t)) hM2
  exact hX3
#print axioms via_FLSX_G

theorem via_FLSX_H (n t : B) (hH0 : H n t) : X n (S (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hX3 : X n (S (L (F t))) := law_SX_M n (L (F t)) hM2
  exact hX3
#print axioms via_FLSX_H

theorem via_FLSX_M (n t : B) (hM0 : M n t) : X n (S (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hX3 : X n (S (L (F t))) := law_SX_M n (L (F t)) hM2
  exact hX3
#print axioms via_FLSX_M

theorem via_FLSX_X (n t : B) (hX0 : X n t) : X n (S (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hX3 : X n (S (L (F t))) := law_SX_M n (L (F t)) hM2
  exact hX3
#print axioms via_FLSX_X

theorem via_FLSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (L (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hR3 : R (S (L (F t))) := law_SR_RE n (L (F t)) hR2 hE2
  exact hR3
#print axioms via_FLSR_MR

theorem via_FLSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (L (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hR3 : R (S (L (F t))) := law_SR_RE n (L (F t)) hR2 hE2
  exact hR3
#print axioms via_FLSR_RE

theorem via_FLSO_nil (n t : B) : O (S (L (F t))) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hO3 : O (S (L (F t))) := law_SO_E n (L (F t)) hE2
  exact hO3
#print axioms via_FLSO_nil

theorem via_FLDG_G (n t : B) (hG0 : G n t) : G n (D (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  have hG3 : G n (D (L (F t))) := law_IG_H n (D (L (F t))) hH3
  exact hG3
#print axioms via_FLDG_G

theorem via_FLDG_H (n t : B) (hH0 : H n t) : G n (D (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  have hG3 : G n (D (L (F t))) := law_IG_H n (D (L (F t))) hH3
  exact hG3
#print axioms via_FLDG_H

theorem via_FLDG_M (n t : B) (hM0 : M n t) : G n (D (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  have hG3 : G n (D (L (F t))) := law_IG_H n (D (L (F t))) hH3
  exact hG3
#print axioms via_FLDG_M

theorem via_FLDG_X (n t : B) (hX0 : X n t) : G n (D (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  have hG3 : G n (D (L (F t))) := law_IG_H n (D (L (F t))) hH3
  exact hG3
#print axioms via_FLDG_X

theorem via_FLDH_G (n t : B) (hG0 : G n t) : H n (D (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLDH_G

theorem via_FLDH_H (n t : B) (hH0 : H n t) : H n (D (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLDH_H

theorem via_FLDH_M (n t : B) (hM0 : M n t) : H n (D (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLDH_M

theorem via_FLDH_X (n t : B) (hX0 : X n t) : H n (D (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (D (L (F t))) := law_DH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLDH_X

theorem via_FLDM_G (n t : B) (hG0 : G n t) : M n (D (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (D (L (F t))) := law_DM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLDM_G

theorem via_FLDM_H (n t : B) (hH0 : H n t) : M n (D (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (D (L (F t))) := law_DM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLDM_H

theorem via_FLDM_M (n t : B) (hM0 : M n t) : M n (D (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (D (L (F t))) := law_DM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLDM_M

theorem via_FLDM_X (n t : B) (hX0 : X n t) : M n (D (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (D (L (F t))) := law_DM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLDM_X

theorem via_FLDE_nil (n t : B) : E (D (L (F t))) := by
  have hE3 : E (D (L (F t))) := law_DE_nil n (L (F t))
  exact hE3
#print axioms via_FLDE_nil

theorem via_FLDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (L (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hW3 : W (D (L (F t))) := law_DW_RE n (L (F t)) hR2 hE2
  exact hW3
#print axioms via_FLDW_MR

theorem via_FLDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (L (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hW3 : W (D (L (F t))) := law_DW_RE n (L (F t)) hR2 hE2
  exact hW3
#print axioms via_FLDW_RE

theorem via_FLDC_nil (n t : B) : C (D (L (F t))) := by
  have hC3 : C (D (L (F t))) := law_DC_nil n (L (F t))
  exact hC3
#print axioms via_FLDC_nil

theorem via_FLQG_G (n t : B) (hG0 : G n t) : G n (Q (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  have hG3 : G n (Q (L (F t))) := law_IG_H n (Q (L (F t))) hH3
  exact hG3
#print axioms via_FLQG_G

theorem via_FLQG_H (n t : B) (hH0 : H n t) : G n (Q (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  have hG3 : G n (Q (L (F t))) := law_IG_H n (Q (L (F t))) hH3
  exact hG3
#print axioms via_FLQG_H

theorem via_FLQG_M (n t : B) (hM0 : M n t) : G n (Q (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  have hG3 : G n (Q (L (F t))) := law_IG_H n (Q (L (F t))) hH3
  exact hG3
#print axioms via_FLQG_M

theorem via_FLQG_X (n t : B) (hX0 : X n t) : G n (Q (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  have hG3 : G n (Q (L (F t))) := law_IG_H n (Q (L (F t))) hH3
  exact hG3
#print axioms via_FLQG_X

theorem via_FLQH_G (n t : B) (hG0 : G n t) : H n (Q (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLQH_G

theorem via_FLQH_H (n t : B) (hH0 : H n t) : H n (Q (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLQH_H

theorem via_FLQH_M (n t : B) (hM0 : M n t) : H n (Q (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLQH_M

theorem via_FLQH_X (n t : B) (hX0 : X n t) : H n (Q (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hH3 : H n (Q (L (F t))) := law_QH_G n (L (F t)) hG2
  exact hH3
#print axioms via_FLQH_X

theorem via_FLQM_G (n t : B) (hG0 : G n t) : M n (Q (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (Q (L (F t))) := law_QM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLQM_G

theorem via_FLQM_H (n t : B) (hH0 : H n t) : M n (Q (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (Q (L (F t))) := law_QM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLQM_H

theorem via_FLQM_M (n t : B) (hM0 : M n t) : M n (Q (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (Q (L (F t))) := law_QM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLQM_M

theorem via_FLQM_X (n t : B) (hX0 : X n t) : M n (Q (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hG1 : G n (F t) := law_IG_H n (F t) hH1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hM3 : M n (Q (L (F t))) := law_QM_M n (L (F t)) hM2
  exact hM3
#print axioms via_FLQM_X

theorem via_FLQE_nil (n t : B) : E (Q (L (F t))) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (Q (L (F t))) := law_QE_E n (L (F t)) hE2
  exact hE3
#print axioms via_FLQE_nil

theorem via_FLQW_nil (n t : B) : W (Q (L (F t))) := by
  have hW3 : W (Q (L (F t))) := law_QW_nil n (L (F t))
  exact hW3
#print axioms via_FLQW_nil

theorem via_FLQC_nil (n t : B) : C (Q (L (F t))) := by
  have hW3 : W (Q (L (F t))) := law_QW_nil n (L (F t))
  have hC3 : C (Q (L (F t))) := law_IC_W n (Q (L (F t))) hW3
  exact hC3
#print axioms via_FLQC_nil

theorem via_FLFG_G (n t : B) (hG0 : G n t) : G n (F (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (F (L (F t))) := law_FM_G n (L (F t)) hG2
  have hG3 : G n (F (L (F t))) := law_IG_M n (F (L (F t))) hM3
  exact hG3
#print axioms via_FLFG_G

theorem via_FLFG_H (n t : B) (hH0 : H n t) : G n (F (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  have hG3 : G n (F (L (F t))) := law_IG_H n (F (L (F t))) hH3
  exact hG3
#print axioms via_FLFG_H

theorem via_FLFG_M (n t : B) (hM0 : M n t) : G n (F (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (F (L (F t))) := law_FM_G n (L (F t)) hG2
  have hG3 : G n (F (L (F t))) := law_IG_M n (F (L (F t))) hM3
  exact hG3
#print axioms via_FLFG_M

theorem via_FLFG_X (n t : B) (hX0 : X n t) : G n (F (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  have hG3 : G n (F (L (F t))) := law_IG_H n (F (L (F t))) hH3
  exact hG3
#print axioms via_FLFG_X

theorem via_FLFH_H (n t : B) (hH0 : H n t) : H n (F (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_H

theorem via_FLFH_X (n t : B) (hX0 : X n t) : H n (F (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_X

theorem via_FLFH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_GO

theorem via_FLFH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_GW

theorem via_FLFH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F (L (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_MW

theorem via_FLFH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_GC

theorem via_FLFH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F (L (F t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (F (L (F t))) := law_FH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLFH_MC

theorem via_FLFM_G (n t : B) (hG0 : G n t) : M n (F (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (F (L (F t))) := law_FM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLFM_G

theorem via_FLFM_H (n t : B) (hH0 : H n t) : M n (F (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hM3 : M n (F (L (F t))) := law_FM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLFM_H

theorem via_FLFM_M (n t : B) (hM0 : M n t) : M n (F (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (F (L (F t))) := law_FM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLFM_M

theorem via_FLFM_X (n t : B) (hX0 : X n t) : M n (F (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hM3 : M n (F (L (F t))) := law_FM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLFM_X

theorem via_FLFR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (F (L (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hR3 : R (F (L (F t))) := law_FR_RE n (L (F t)) hR2 hE2
  exact hR3
#print axioms via_FLFR_MR

theorem via_FLFR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (F (L (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hR3 : R (F (L (F t))) := law_FR_RE n (L (F t)) hR2 hE2
  exact hR3
#print axioms via_FLFR_RE

theorem via_FLFE_nil (n t : B) : E (F (L (F t))) := by
  have hE3 : E (F (L (F t))) := law_FE_nil n (L (F t))
  exact hE3
#print axioms via_FLFE_nil

theorem via_FLFC_H (n t : B) (hH0 : H n t) : C (F (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hE1 : E (F t) := law_FE_nil n t
  have hC1 : C (F t) := law_IC_HE n (F t) hH1 hE1
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLFC_H

theorem via_FLFC_X (n t : B) (hX0 : X n t) : C (F (L (F t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLFC_X

theorem via_FLFC_O (n t : B) (hO0 : O t) : C (F (L (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLFC_O

theorem via_FLFC_W (n t : B) (hW0 : W t) : C (F (L (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLFC_W

theorem via_FLFC_C (n t : B) (hC0 : C t) : C (F (L (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (F (L (F t))) := law_FC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLFC_C

theorem via_FLLG_G (n t : B) (hG0 : G n t) : G n (L (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (L (L (F t))) := law_LM_G n (L (F t)) hG2
  have hG3 : G n (L (L (F t))) := law_IG_M n (L (L (F t))) hM3
  exact hG3
#print axioms via_FLLG_G

theorem via_FLLG_H (n t : B) (hH0 : H n t) : G n (L (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  have hG3 : G n (L (L (F t))) := law_IG_H n (L (L (F t))) hH3
  exact hG3
#print axioms via_FLLG_H

theorem via_FLLG_M (n t : B) (hM0 : M n t) : G n (L (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (L (L (F t))) := law_LM_G n (L (F t)) hG2
  have hG3 : G n (L (L (F t))) := law_IG_M n (L (L (F t))) hM3
  exact hG3
#print axioms via_FLLG_M

theorem via_FLLG_X (n t : B) (hX0 : X n t) : G n (L (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  have hG3 : G n (L (L (F t))) := law_IG_H n (L (L (F t))) hH3
  exact hG3
#print axioms via_FLLG_X

theorem via_FLLH_H (n t : B) (hH0 : H n t) : H n (L (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_H

theorem via_FLLH_X (n t : B) (hX0 : X n t) : H n (L (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_X

theorem via_FLLH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_GO

theorem via_FLLH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_GW

theorem via_FLLH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L (L (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_MW

theorem via_FLLH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hH1 : H n (F t) := law_IH_MC n (F t) hM1 hC1
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_GC

theorem via_FLLH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L (L (F t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hH3 : H n (L (L (F t))) := law_LH_H n (L (F t)) hH2
  exact hH3
#print axioms via_FLLH_MC

theorem via_FLLM_G (n t : B) (hG0 : G n t) : M n (L (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (L (L (F t))) := law_LM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLLM_G

theorem via_FLLM_H (n t : B) (hH0 : H n t) : M n (L (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hM3 : M n (L (L (F t))) := law_LM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLLM_H

theorem via_FLLM_M (n t : B) (hM0 : M n t) : M n (L (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hM3 : M n (L (L (F t))) := law_LM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLLM_M

theorem via_FLLM_X (n t : B) (hX0 : X n t) : M n (L (L (F t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hH2 : H n (L (F t)) := law_LH_H n (F t) hH1
  have hG2 : G n (L (F t)) := law_IG_H n (L (F t)) hH2
  have hM3 : M n (L (L (F t))) := law_LM_G n (L (F t)) hG2
  exact hM3
#print axioms via_FLLM_X

theorem via_FLLR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (L (L (F t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hR3 : R (L (L (F t))) := law_LR_RE n (L (F t)) hR2 hE2
  exact hR3
#print axioms via_FLLR_MR

theorem via_FLLR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (L (L (F t))) := by
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hR3 : R (L (L (F t))) := law_LR_RE n (L (F t)) hR2 hE2
  exact hR3
#print axioms via_FLLR_RE

theorem via_FLLE_nil (n t : B) : E (L (L (F t))) := by
  have hE3 : E (L (L (F t))) := law_LE_nil n (L (F t))
  exact hE3
#print axioms via_FLLE_nil

theorem via_FLLC_H (n t : B) (hH0 : H n t) : C (L (L (F t))) := by
  have hH1 : H n (F t) := law_FH_H n t hH0
  have hE1 : E (F t) := law_FE_nil n t
  have hC1 : C (F t) := law_IC_HE n (F t) hH1 hE1
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLLC_H

theorem via_FLLC_X (n t : B) (hX0 : X n t) : C (L (L (F t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLLC_X

theorem via_FLLC_O (n t : B) (hO0 : O t) : C (L (L (F t))) := by
  have hC1 : C (F t) := law_FC_O n t hO0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLLC_O

theorem via_FLLC_W (n t : B) (hW0 : W t) : C (L (L (F t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLLC_W

theorem via_FLLC_C (n t : B) (hC0 : C t) : C (L (L (F t))) := by
  have hC1 : C (F t) := law_FC_C n t hC0
  have hC2 : C (L (F t)) := law_LC_C n (F t) hC1
  have hC3 : C (L (L (F t))) := law_LC_C n (L (F t)) hC2
  exact hC3
#print axioms via_FLLC_C

theorem via_FLPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hG3 : G n (P (L (F t))) := law_PG_GR n (L (F t)) hG2 hR2
  exact hG3
#print axioms via_FLPG_MR

theorem via_FLPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hG3 : G n (P (L (F t))) := law_PG_GR n (L (F t)) hG2 hR2
  exact hG3
#print axioms via_FLPG_GRE

theorem via_FLPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hG3 : G n (P (L (F t))) := law_PG_GR n (L (F t)) hG2 hR2
  have hR3 : R (P (L (F t))) := law_PR_nil n (L (F t))
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (P (L (F t))) := law_PE_E n (L (F t)) hE2
  have hM3 : M n (P (L (F t))) := law_IM_GRE n (P (L (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FLPM_MR

theorem via_FLPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hM2 : M n (L (F t)) := law_LM_G n (F t) hG1
  have hG2 : G n (L (F t)) := law_IG_M n (L (F t)) hM2
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hE1 : E (F t) := law_FE_nil n t
  have hR2 : R (L (F t)) := law_LR_RE n (F t) hR1 hE1
  have hG3 : G n (P (L (F t))) := law_PG_GR n (L (F t)) hG2 hR2
  have hR3 : R (P (L (F t))) := law_PR_nil n (L (F t))
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (P (L (F t))) := law_PE_E n (L (F t)) hE2
  have hM3 : M n (P (L (F t))) := law_IM_GRE n (P (L (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FLPM_GRE

theorem via_FLPR_nil (n t : B) : R (P (L (F t))) := by
  have hR3 : R (P (L (F t))) := law_PR_nil n (L (F t))
  exact hR3
#print axioms via_FLPR_nil

theorem via_FLPE_nil (n t : B) : E (P (L (F t))) := by
  have hE2 : E (L (F t)) := law_LE_nil n (F t)
  have hE3 : E (P (L (F t))) := law_PE_E n (L (F t)) hE2
  exact hE3
#print axioms via_FLPE_nil

theorem via_FPSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (S (P (F t))) := law_SH_G n (P (F t)) hG2
  have hG3 : G n (S (P (F t))) := law_IG_H n (S (P (F t))) hH3
  exact hG3
#print axioms via_FPSG_MR

theorem via_FPSG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (S (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (S (P (F t))) := law_SH_G n (P (F t)) hG2
  have hG3 : G n (S (P (F t))) := law_IG_H n (S (P (F t))) hH3
  exact hG3
#print axioms via_FPSG_GRE

theorem via_FPSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (S (P (F t))) := law_SH_G n (P (F t)) hG2
  exact hH3
#print axioms via_FPSH_MR

theorem via_FPSH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (S (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (S (P (F t))) := law_SH_G n (P (F t)) hG2
  exact hH3
#print axioms via_FPSH_GRE

theorem via_FPSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  have hX3 : X n (S (P (F t))) := law_SX_M n (P (F t)) hM2
  exact hX3
#print axioms via_FPSX_MR

theorem via_FPSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  have hX3 : X n (S (P (F t))) := law_SX_M n (P (F t)) hM2
  exact hX3
#print axioms via_FPSX_GRE

theorem via_FPSR_nil (n t : B) : R (S (P (F t))) := by
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hR3 : R (S (P (F t))) := law_SR_RE n (P (F t)) hR2 hE2
  exact hR3
#print axioms via_FPSR_nil

theorem via_FPSO_nil (n t : B) : O (S (P (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hO3 : O (S (P (F t))) := law_SO_E n (P (F t)) hE2
  exact hO3
#print axioms via_FPSO_nil

theorem via_FPDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (D (P (F t))) := law_DH_G n (P (F t)) hG2
  have hG3 : G n (D (P (F t))) := law_IG_H n (D (P (F t))) hH3
  exact hG3
#print axioms via_FPDG_MR

theorem via_FPDG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (D (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (D (P (F t))) := law_DH_G n (P (F t)) hG2
  have hG3 : G n (D (P (F t))) := law_IG_H n (D (P (F t))) hH3
  exact hG3
#print axioms via_FPDG_GRE

theorem via_FPDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (D (P (F t))) := law_DH_G n (P (F t)) hG2
  exact hH3
#print axioms via_FPDH_MR

theorem via_FPDH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (D (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (D (P (F t))) := law_DH_G n (P (F t)) hG2
  exact hH3
#print axioms via_FPDH_GRE

theorem via_FPDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  have hM3 : M n (D (P (F t))) := law_DM_M n (P (F t)) hM2
  exact hM3
#print axioms via_FPDM_MR

theorem via_FPDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  have hM3 : M n (D (P (F t))) := law_DM_M n (P (F t)) hM2
  exact hM3
#print axioms via_FPDM_GRE

theorem via_FPDE_nil (n t : B) : E (D (P (F t))) := by
  have hE3 : E (D (P (F t))) := law_DE_nil n (P (F t))
  exact hE3
#print axioms via_FPDE_nil

theorem via_FPDW_nil (n t : B) : W (D (P (F t))) := by
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hW3 : W (D (P (F t))) := law_DW_RE n (P (F t)) hR2 hE2
  exact hW3
#print axioms via_FPDW_nil

theorem via_FPDC_nil (n t : B) : C (D (P (F t))) := by
  have hC3 : C (D (P (F t))) := law_DC_nil n (P (F t))
  exact hC3
#print axioms via_FPDC_nil

theorem via_FPQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (Q (P (F t))) := law_QH_G n (P (F t)) hG2
  have hG3 : G n (Q (P (F t))) := law_IG_H n (Q (P (F t))) hH3
  exact hG3
#print axioms via_FPQG_MR

theorem via_FPQG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (Q (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (Q (P (F t))) := law_QH_G n (P (F t)) hG2
  have hG3 : G n (Q (P (F t))) := law_IG_H n (Q (P (F t))) hH3
  exact hG3
#print axioms via_FPQG_GRE

theorem via_FPQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (Q (P (F t))) := law_QH_G n (P (F t)) hG2
  exact hH3
#print axioms via_FPQH_MR

theorem via_FPQH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (Q (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hH3 : H n (Q (P (F t))) := law_QH_G n (P (F t)) hG2
  exact hH3
#print axioms via_FPQH_GRE

theorem via_FPQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (F t))) := law_QM_M n (P (F t)) hM2
  exact hM3
#print axioms via_FPQM_MR

theorem via_FPQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hM2 : M n (P (F t)) := law_IM_GRE n (P (F t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (F t))) := law_QM_M n (P (F t)) hM2
  exact hM3
#print axioms via_FPQM_GRE

theorem via_FPQE_nil (n t : B) : E (Q (P (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hE3 : E (Q (P (F t))) := law_QE_E n (P (F t)) hE2
  exact hE3
#print axioms via_FPQE_nil

theorem via_FPQW_nil (n t : B) : W (Q (P (F t))) := by
  have hW3 : W (Q (P (F t))) := law_QW_nil n (P (F t))
  exact hW3
#print axioms via_FPQW_nil

theorem via_FPQC_nil (n t : B) : C (Q (P (F t))) := by
  have hW3 : W (Q (P (F t))) := law_QW_nil n (P (F t))
  have hC3 : C (Q (P (F t))) := law_IC_W n (Q (P (F t))) hW3
  exact hC3
#print axioms via_FPQC_nil

theorem via_FPFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (F (P (F t))) := law_FM_G n (P (F t)) hG2
  have hG3 : G n (F (P (F t))) := law_IG_M n (F (P (F t))) hM3
  exact hG3
#print axioms via_FPFG_MR

theorem via_FPFG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (F (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (F (P (F t))) := law_FM_G n (P (F t)) hG2
  have hG3 : G n (F (P (F t))) := law_IG_M n (F (P (F t))) hM3
  exact hG3
#print axioms via_FPFG_GRE

theorem via_FPFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (F (P (F t))) := law_FM_G n (P (F t)) hG2
  exact hM3
#print axioms via_FPFM_MR

theorem via_FPFM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (F (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (F (P (F t))) := law_FM_G n (P (F t)) hG2
  exact hM3
#print axioms via_FPFM_GRE

theorem via_FPFR_nil (n t : B) : R (F (P (F t))) := by
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hR3 : R (F (P (F t))) := law_FR_RE n (P (F t)) hR2 hE2
  exact hR3
#print axioms via_FPFR_nil

theorem via_FPFE_nil (n t : B) : E (F (P (F t))) := by
  have hE3 : E (F (P (F t))) := law_FE_nil n (P (F t))
  exact hE3
#print axioms via_FPFE_nil

theorem via_FPLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (L (P (F t))) := law_LM_G n (P (F t)) hG2
  have hG3 : G n (L (P (F t))) := law_IG_M n (L (P (F t))) hM3
  exact hG3
#print axioms via_FPLG_MR

theorem via_FPLG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (L (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (L (P (F t))) := law_LM_G n (P (F t)) hG2
  have hG3 : G n (L (P (F t))) := law_IG_M n (L (P (F t))) hM3
  exact hG3
#print axioms via_FPLG_GRE

theorem via_FPLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (L (P (F t))) := law_LM_G n (P (F t)) hG2
  exact hM3
#print axioms via_FPLM_MR

theorem via_FPLM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (L (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hM3 : M n (L (P (F t))) := law_LM_G n (P (F t)) hG2
  exact hM3
#print axioms via_FPLM_GRE

theorem via_FPLR_nil (n t : B) : R (L (P (F t))) := by
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hR3 : R (L (P (F t))) := law_LR_RE n (P (F t)) hR2 hE2
  exact hR3
#print axioms via_FPLR_nil

theorem via_FPLE_nil (n t : B) : E (L (P (F t))) := by
  have hE3 : E (L (P (F t))) := law_LE_nil n (P (F t))
  exact hE3
#print axioms via_FPLE_nil

theorem via_FPPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hG3 : G n (P (P (F t))) := law_PG_GR n (P (F t)) hG2 hR2
  exact hG3
#print axioms via_FPPG_MR

theorem via_FPPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hG3 : G n (P (P (F t))) := law_PG_GR n (P (F t)) hG2 hR2
  exact hG3
#print axioms via_FPPG_GRE

theorem via_FPPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (P (F t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hG3 : G n (P (P (F t))) := law_PG_GR n (P (F t)) hG2 hR2
  have hR3 : R (P (P (F t))) := law_PR_nil n (P (F t))
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hE3 : E (P (P (F t))) := law_PE_E n (P (F t)) hE2
  have hM3 : M n (P (P (F t))) := law_IM_GRE n (P (P (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FPPM_MR

theorem via_FPPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (P (F t))) := by
  have hM1 : M n (F t) := law_FM_G n t hG0
  have hG1 : G n (F t) := law_IG_M n (F t) hM1
  have hR1 : R (F t) := law_FR_RE n t hR0 hE0
  have hG2 : G n (P (F t)) := law_PG_GR n (F t) hG1 hR1
  have hR2 : R (P (F t)) := law_PR_nil n (F t)
  have hG3 : G n (P (P (F t))) := law_PG_GR n (P (F t)) hG2 hR2
  have hR3 : R (P (P (F t))) := law_PR_nil n (P (F t))
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hE3 : E (P (P (F t))) := law_PE_E n (P (F t)) hE2
  have hM3 : M n (P (P (F t))) := law_IM_GRE n (P (P (F t))) hG3 hR3 hE3
  exact hM3
#print axioms via_FPPM_GRE

theorem via_FPPR_nil (n t : B) : R (P (P (F t))) := by
  have hR3 : R (P (P (F t))) := law_PR_nil n (P (F t))
  exact hR3
#print axioms via_FPPR_nil

theorem via_FPPE_nil (n t : B) : E (P (P (F t))) := by
  have hE1 : E (F t) := law_FE_nil n t
  have hE2 : E (P (F t)) := law_PE_E n (F t) hE1
  have hE3 : E (P (P (F t))) := law_PE_E n (P (F t)) hE2
  exact hE3
#print axioms via_FPPE_nil

theorem via_LSSG_G (n t : B) (hG0 : G n t) : G n (S (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  have hG3 : G n (S (S (L t))) := law_IG_H n (S (S (L t))) hH3
  exact hG3
#print axioms via_LSSG_G

theorem via_LSSG_H (n t : B) (hH0 : H n t) : G n (S (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  have hG3 : G n (S (S (L t))) := law_IG_H n (S (S (L t))) hH3
  exact hG3
#print axioms via_LSSG_H

theorem via_LSSG_M (n t : B) (hM0 : M n t) : G n (S (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  have hG3 : G n (S (S (L t))) := law_IG_H n (S (S (L t))) hH3
  exact hG3
#print axioms via_LSSG_M

theorem via_LSSG_X (n t : B) (hX0 : X n t) : G n (S (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  have hG3 : G n (S (S (L t))) := law_IG_H n (S (S (L t))) hH3
  exact hG3
#print axioms via_LSSG_X

theorem via_LSSH_G (n t : B) (hG0 : G n t) : H n (S (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSSH_G

theorem via_LSSH_H (n t : B) (hH0 : H n t) : H n (S (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSSH_H

theorem via_LSSH_M (n t : B) (hM0 : M n t) : H n (S (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSSH_M

theorem via_LSSH_X (n t : B) (hX0 : X n t) : H n (S (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (S (S (L t))) := law_SH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSSH_X

theorem via_LSSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (S (S (L t))) := add_SSM_GRE n (L t) hG1 hR1 hE1
  exact hM3
#print axioms via_LSSM_MR

theorem via_LSSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (S (S (L t))) := add_SSM_GRE n (L t) hG1 hR1 hE1
  exact hM3
#print axioms via_LSSM_GRE

theorem via_LSSE_nil (n t : B) : E (S (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hE3 : E (S (S (L t))) := law_SE_O n (S (L t)) hO2
  exact hE3
#print axioms via_LSSE_nil

theorem via_LSSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (S (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hW3 : W (S (S (L t))) := add_SSW_RE n (L t) hR1 hE1
  exact hW3
#print axioms via_LSSW_MR

theorem via_LSSW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (S (S (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hW3 : W (S (S (L t))) := add_SSW_RE n (L t) hR1 hE1
  exact hW3
#print axioms via_LSSW_RE

theorem via_LSSC_nil (n t : B) : C (S (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hC3 : C (S (S (L t))) := law_SC_O n (S (L t)) hO2
  exact hC3
#print axioms via_LSSC_nil

theorem via_LSDG_G (n t : B) (hG0 : G n t) : G n (D (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  have hG3 : G n (D (S (L t))) := law_IG_H n (D (S (L t))) hH3
  exact hG3
#print axioms via_LSDG_G

theorem via_LSDG_H (n t : B) (hH0 : H n t) : G n (D (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  have hG3 : G n (D (S (L t))) := law_IG_H n (D (S (L t))) hH3
  exact hG3
#print axioms via_LSDG_H

theorem via_LSDG_M (n t : B) (hM0 : M n t) : G n (D (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  have hG3 : G n (D (S (L t))) := law_IG_H n (D (S (L t))) hH3
  exact hG3
#print axioms via_LSDG_M

theorem via_LSDG_X (n t : B) (hX0 : X n t) : G n (D (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  have hG3 : G n (D (S (L t))) := law_IG_H n (D (S (L t))) hH3
  exact hG3
#print axioms via_LSDG_X

theorem via_LSDH_G (n t : B) (hG0 : G n t) : H n (D (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSDH_G

theorem via_LSDH_H (n t : B) (hH0 : H n t) : H n (D (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSDH_H

theorem via_LSDH_M (n t : B) (hM0 : M n t) : H n (D (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSDH_M

theorem via_LSDH_X (n t : B) (hX0 : X n t) : H n (D (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (D (S (L t))) := law_DH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSDH_X

theorem via_LSDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (D (S (L t))) := add_SDM_GRE n (L t) hG1 hR1 hE1
  exact hM3
#print axioms via_LSDM_MR

theorem via_LSDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (D (S (L t))) := add_SDM_GRE n (L t) hG1 hR1 hE1
  exact hM3
#print axioms via_LSDM_GRE

theorem via_LSDE_nil (n t : B) : E (D (S (L t))) := by
  have hE3 : E (D (S (L t))) := law_DE_nil n (S (L t))
  exact hE3
#print axioms via_LSDE_nil

theorem via_LSDC_nil (n t : B) : C (D (S (L t))) := by
  have hC3 : C (D (S (L t))) := law_DC_nil n (S (L t))
  exact hC3
#print axioms via_LSDC_nil

theorem via_LSQG_G (n t : B) (hG0 : G n t) : G n (Q (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  have hG3 : G n (Q (S (L t))) := law_IG_H n (Q (S (L t))) hH3
  exact hG3
#print axioms via_LSQG_G

theorem via_LSQG_H (n t : B) (hH0 : H n t) : G n (Q (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  have hG3 : G n (Q (S (L t))) := law_IG_H n (Q (S (L t))) hH3
  exact hG3
#print axioms via_LSQG_H

theorem via_LSQG_M (n t : B) (hM0 : M n t) : G n (Q (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  have hG3 : G n (Q (S (L t))) := law_IG_H n (Q (S (L t))) hH3
  exact hG3
#print axioms via_LSQG_M

theorem via_LSQG_X (n t : B) (hX0 : X n t) : G n (Q (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  have hG3 : G n (Q (S (L t))) := law_IG_H n (Q (S (L t))) hH3
  exact hG3
#print axioms via_LSQG_X

theorem via_LSQH_G (n t : B) (hG0 : G n t) : H n (Q (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSQH_G

theorem via_LSQH_H (n t : B) (hH0 : H n t) : H n (Q (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSQH_H

theorem via_LSQH_M (n t : B) (hM0 : M n t) : H n (Q (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSQH_M

theorem via_LSQH_X (n t : B) (hX0 : X n t) : H n (Q (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hH3 : H n (Q (S (L t))) := law_QH_G n (S (L t)) hG2
  exact hH3
#print axioms via_LSQH_X

theorem via_LSQX_G (n t : B) (hG0 : G n t) : X n (Q (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hX3 : X n (Q (S (L t))) := law_QX_X n (S (L t)) hX2
  exact hX3
#print axioms via_LSQX_G

theorem via_LSQX_H (n t : B) (hH0 : H n t) : X n (Q (S (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hX3 : X n (Q (S (L t))) := law_QX_X n (S (L t)) hX2
  exact hX3
#print axioms via_LSQX_H

theorem via_LSQX_M (n t : B) (hM0 : M n t) : X n (Q (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hX3 : X n (Q (S (L t))) := law_QX_X n (S (L t)) hX2
  exact hX3
#print axioms via_LSQX_M

theorem via_LSQX_X (n t : B) (hX0 : X n t) : X n (Q (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hX3 : X n (Q (S (L t))) := law_QX_X n (S (L t)) hX2
  exact hX3
#print axioms via_LSQX_X

theorem via_LSQO_nil (n t : B) : O (Q (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hO3 : O (Q (S (L t))) := law_QO_O n (S (L t)) hO2
  exact hO3
#print axioms via_LSQO_nil

theorem via_LSQW_nil (n t : B) : W (Q (S (L t))) := by
  have hW3 : W (Q (S (L t))) := law_QW_nil n (S (L t))
  exact hW3
#print axioms via_LSQW_nil

theorem via_LSQC_nil (n t : B) : C (Q (S (L t))) := by
  have hW3 : W (Q (S (L t))) := law_QW_nil n (S (L t))
  have hC3 : C (Q (S (L t))) := law_IC_W n (Q (S (L t))) hW3
  exact hC3
#print axioms via_LSQC_nil

theorem via_LSFG_G (n t : B) (hG0 : G n t) : G n (F (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  have hG3 : G n (F (S (L t))) := law_IG_H n (F (S (L t))) hH3
  exact hG3
#print axioms via_LSFG_G

theorem via_LSFG_H (n t : B) (hH0 : H n t) : G n (F (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  have hG3 : G n (F (S (L t))) := law_IG_H n (F (S (L t))) hH3
  exact hG3
#print axioms via_LSFG_H

theorem via_LSFG_M (n t : B) (hM0 : M n t) : G n (F (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  have hG3 : G n (F (S (L t))) := law_IG_H n (F (S (L t))) hH3
  exact hG3
#print axioms via_LSFG_M

theorem via_LSFG_X (n t : B) (hX0 : X n t) : G n (F (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  have hG3 : G n (F (S (L t))) := law_IG_H n (F (S (L t))) hH3
  exact hG3
#print axioms via_LSFG_X

theorem via_LSFH_G (n t : B) (hG0 : G n t) : H n (F (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSFH_G

theorem via_LSFH_H (n t : B) (hH0 : H n t) : H n (F (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSFH_H

theorem via_LSFH_M (n t : B) (hM0 : M n t) : H n (F (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSFH_M

theorem via_LSFH_X (n t : B) (hX0 : X n t) : H n (F (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (F (S (L t))) := law_FH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSFH_X

theorem via_LSFM_G (n t : B) (hG0 : G n t) : M n (F (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (F (S (L t))) := law_FM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSFM_G

theorem via_LSFM_H (n t : B) (hH0 : H n t) : M n (F (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (F (S (L t))) := law_FM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSFM_H

theorem via_LSFM_M (n t : B) (hM0 : M n t) : M n (F (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (F (S (L t))) := law_FM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSFM_M

theorem via_LSFM_X (n t : B) (hX0 : X n t) : M n (F (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (F (S (L t))) := law_FM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSFM_X

theorem via_LSFE_nil (n t : B) : E (F (S (L t))) := by
  have hE3 : E (F (S (L t))) := law_FE_nil n (S (L t))
  exact hE3
#print axioms via_LSFE_nil

theorem via_LSFC_nil (n t : B) : C (F (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hC3 : C (F (S (L t))) := law_FC_O n (S (L t)) hO2
  exact hC3
#print axioms via_LSFC_nil

theorem via_LSLG_G (n t : B) (hG0 : G n t) : G n (L (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  have hG3 : G n (L (S (L t))) := law_IG_H n (L (S (L t))) hH3
  exact hG3
#print axioms via_LSLG_G

theorem via_LSLG_H (n t : B) (hH0 : H n t) : G n (L (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  have hG3 : G n (L (S (L t))) := law_IG_H n (L (S (L t))) hH3
  exact hG3
#print axioms via_LSLG_H

theorem via_LSLG_M (n t : B) (hM0 : M n t) : G n (L (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  have hG3 : G n (L (S (L t))) := law_IG_H n (L (S (L t))) hH3
  exact hG3
#print axioms via_LSLG_M

theorem via_LSLG_X (n t : B) (hX0 : X n t) : G n (L (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  have hG3 : G n (L (S (L t))) := law_IG_H n (L (S (L t))) hH3
  exact hG3
#print axioms via_LSLG_X

theorem via_LSLH_G (n t : B) (hG0 : G n t) : H n (L (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSLH_G

theorem via_LSLH_H (n t : B) (hH0 : H n t) : H n (L (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSLH_H

theorem via_LSLH_M (n t : B) (hM0 : M n t) : H n (L (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSLH_M

theorem via_LSLH_X (n t : B) (hX0 : X n t) : H n (L (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hH3 : H n (L (S (L t))) := law_LH_H n (S (L t)) hH2
  exact hH3
#print axioms via_LSLH_X

theorem via_LSLM_G (n t : B) (hG0 : G n t) : M n (L (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (L (S (L t))) := law_LM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSLM_G

theorem via_LSLM_H (n t : B) (hH0 : H n t) : M n (L (S (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (L (S (L t))) := law_LM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSLM_H

theorem via_LSLM_M (n t : B) (hM0 : M n t) : M n (L (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (L (S (L t))) := law_LM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSLM_M

theorem via_LSLM_X (n t : B) (hX0 : X n t) : M n (L (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (S (L t)) := law_SH_G n (L t) hG1
  have hG2 : G n (S (L t)) := law_IG_H n (S (L t)) hH2
  have hM3 : M n (L (S (L t))) := law_LM_G n (S (L t)) hG2
  exact hM3
#print axioms via_LSLM_X

theorem via_LSLE_nil (n t : B) : E (L (S (L t))) := by
  have hE3 : E (L (S (L t))) := law_LE_nil n (S (L t))
  exact hE3
#print axioms via_LSLE_nil

theorem via_LSLC_nil (n t : B) : C (L (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hC3 : C (L (S (L t))) := law_LC_O n (S (L t)) hO2
  exact hC3
#print axioms via_LSLC_nil

theorem via_LSPG_G (n t : B) (hG0 : G n t) : G n (P (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hG3 : G n (P (S (L t))) := law_IG_H n (P (S (L t))) hH3
  exact hG3
#print axioms via_LSPG_G

theorem via_LSPG_H (n t : B) (hH0 : H n t) : G n (P (S (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hG3 : G n (P (S (L t))) := law_IG_H n (P (S (L t))) hH3
  exact hG3
#print axioms via_LSPG_H

theorem via_LSPG_M (n t : B) (hM0 : M n t) : G n (P (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hG3 : G n (P (S (L t))) := law_IG_H n (P (S (L t))) hH3
  exact hG3
#print axioms via_LSPG_M

theorem via_LSPG_X (n t : B) (hX0 : X n t) : G n (P (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hG3 : G n (P (S (L t))) := law_IG_H n (P (S (L t))) hH3
  exact hG3
#print axioms via_LSPG_X

theorem via_LSPH_G (n t : B) (hG0 : G n t) : H n (P (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  exact hH3
#print axioms via_LSPH_G

theorem via_LSPH_H (n t : B) (hH0 : H n t) : H n (P (S (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  exact hH3
#print axioms via_LSPH_H

theorem via_LSPH_M (n t : B) (hM0 : M n t) : H n (P (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  exact hH3
#print axioms via_LSPH_M

theorem via_LSPH_X (n t : B) (hX0 : X n t) : H n (P (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  exact hH3
#print axioms via_LSPH_X

theorem via_LSPX_G (n t : B) (hG0 : G n t) : X n (P (S (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hR3 : R (P (S (L t))) := law_PR_nil n (S (L t))
  have hX3 : X n (P (S (L t))) := law_IX_HR n (P (S (L t))) hH3 hR3
  exact hX3
#print axioms via_LSPX_G

theorem via_LSPX_H (n t : B) (hH0 : H n t) : X n (P (S (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hR3 : R (P (S (L t))) := law_PR_nil n (S (L t))
  have hX3 : X n (P (S (L t))) := law_IX_HR n (P (S (L t))) hH3 hR3
  exact hX3
#print axioms via_LSPX_H

theorem via_LSPX_M (n t : B) (hM0 : M n t) : X n (P (S (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hR3 : R (P (S (L t))) := law_PR_nil n (S (L t))
  have hX3 : X n (P (S (L t))) := law_IX_HR n (P (S (L t))) hH3 hR3
  exact hX3
#print axioms via_LSPX_M

theorem via_LSPX_X (n t : B) (hX0 : X n t) : X n (P (S (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hX2 : X n (S (L t)) := law_SX_M n (L t) hM1
  have hH3 : H n (P (S (L t))) := law_PH_X n (S (L t)) hX2
  have hR3 : R (P (S (L t))) := law_PR_nil n (S (L t))
  have hX3 : X n (P (S (L t))) := law_IX_HR n (P (S (L t))) hH3 hR3
  exact hX3
#print axioms via_LSPX_X

theorem via_LSPR_nil (n t : B) : R (P (S (L t))) := by
  have hR3 : R (P (S (L t))) := law_PR_nil n (S (L t))
  exact hR3
#print axioms via_LSPR_nil

theorem via_LSPO_nil (n t : B) : O (P (S (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hO2 : O (S (L t)) := law_SO_E n (L t) hE1
  have hO3 : O (P (S (L t))) := law_PO_O n (S (L t)) hO2
  exact hO3
#print axioms via_LSPO_nil

theorem via_LDSG_G (n t : B) (hG0 : G n t) : G n (S (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  have hG3 : G n (S (D (L t))) := law_IG_H n (S (D (L t))) hH3
  exact hG3
#print axioms via_LDSG_G

theorem via_LDSG_H (n t : B) (hH0 : H n t) : G n (S (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  have hG3 : G n (S (D (L t))) := law_IG_H n (S (D (L t))) hH3
  exact hG3
#print axioms via_LDSG_H

theorem via_LDSG_M (n t : B) (hM0 : M n t) : G n (S (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  have hG3 : G n (S (D (L t))) := law_IG_H n (S (D (L t))) hH3
  exact hG3
#print axioms via_LDSG_M

theorem via_LDSG_X (n t : B) (hX0 : X n t) : G n (S (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  have hG3 : G n (S (D (L t))) := law_IG_H n (S (D (L t))) hH3
  exact hG3
#print axioms via_LDSG_X

theorem via_LDSH_G (n t : B) (hG0 : G n t) : H n (S (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDSH_G

theorem via_LDSH_H (n t : B) (hH0 : H n t) : H n (S (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDSH_H

theorem via_LDSH_M (n t : B) (hM0 : M n t) : H n (S (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDSH_M

theorem via_LDSH_X (n t : B) (hX0 : X n t) : H n (S (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (S (D (L t))) := law_SH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDSH_X

theorem via_LDSX_G (n t : B) (hG0 : G n t) : X n (S (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hX3 : X n (S (D (L t))) := law_SX_M n (D (L t)) hM2
  exact hX3
#print axioms via_LDSX_G

theorem via_LDSX_H (n t : B) (hH0 : H n t) : X n (S (D (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hX3 : X n (S (D (L t))) := law_SX_M n (D (L t)) hM2
  exact hX3
#print axioms via_LDSX_H

theorem via_LDSX_M (n t : B) (hM0 : M n t) : X n (S (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hX3 : X n (S (D (L t))) := law_SX_M n (D (L t)) hM2
  exact hX3
#print axioms via_LDSX_M

theorem via_LDSX_X (n t : B) (hX0 : X n t) : X n (S (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hX3 : X n (S (D (L t))) := law_SX_M n (D (L t)) hM2
  exact hX3
#print axioms via_LDSX_X

theorem via_LDSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (D (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR3 : R (S (D (L t))) := add_DSR_RE n (L t) hR1 hE1
  exact hR3
#print axioms via_LDSR_MR

theorem via_LDSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (D (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR3 : R (S (D (L t))) := add_DSR_RE n (L t) hR1 hE1
  exact hR3
#print axioms via_LDSR_RE

theorem via_LDSO_nil (n t : B) : O (S (D (L t))) := by
  have hE2 : E (D (L t)) := law_DE_nil n (L t)
  have hO3 : O (S (D (L t))) := law_SO_E n (D (L t)) hE2
  exact hO3
#print axioms via_LDSO_nil

theorem via_LDDG_G (n t : B) (hG0 : G n t) : G n (D (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  have hG3 : G n (D (D (L t))) := law_IG_H n (D (D (L t))) hH3
  exact hG3
#print axioms via_LDDG_G

theorem via_LDDG_H (n t : B) (hH0 : H n t) : G n (D (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  have hG3 : G n (D (D (L t))) := law_IG_H n (D (D (L t))) hH3
  exact hG3
#print axioms via_LDDG_H

theorem via_LDDG_M (n t : B) (hM0 : M n t) : G n (D (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  have hG3 : G n (D (D (L t))) := law_IG_H n (D (D (L t))) hH3
  exact hG3
#print axioms via_LDDG_M

theorem via_LDDG_X (n t : B) (hX0 : X n t) : G n (D (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  have hG3 : G n (D (D (L t))) := law_IG_H n (D (D (L t))) hH3
  exact hG3
#print axioms via_LDDG_X

theorem via_LDDH_G (n t : B) (hG0 : G n t) : H n (D (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDDH_G

theorem via_LDDH_H (n t : B) (hH0 : H n t) : H n (D (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDDH_H

theorem via_LDDH_M (n t : B) (hM0 : M n t) : H n (D (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDDH_M

theorem via_LDDH_X (n t : B) (hX0 : X n t) : H n (D (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (D (D (L t))) := law_DH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDDH_X

theorem via_LDDM_G (n t : B) (hG0 : G n t) : M n (D (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (D (D (L t))) := law_DM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDDM_G

theorem via_LDDM_H (n t : B) (hH0 : H n t) : M n (D (D (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (D (D (L t))) := law_DM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDDM_H

theorem via_LDDM_M (n t : B) (hM0 : M n t) : M n (D (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (D (D (L t))) := law_DM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDDM_M

theorem via_LDDM_X (n t : B) (hX0 : X n t) : M n (D (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (D (D (L t))) := law_DM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDDM_X

theorem via_LDDE_nil (n t : B) : E (D (D (L t))) := by
  have hE3 : E (D (D (L t))) := law_DE_nil n (D (L t))
  exact hE3
#print axioms via_LDDE_nil

theorem via_LDDC_nil (n t : B) : C (D (D (L t))) := by
  have hC3 : C (D (D (L t))) := law_DC_nil n (D (L t))
  exact hC3
#print axioms via_LDDC_nil

theorem via_LDQG_G (n t : B) (hG0 : G n t) : G n (Q (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  have hG3 : G n (Q (D (L t))) := law_IG_H n (Q (D (L t))) hH3
  exact hG3
#print axioms via_LDQG_G

theorem via_LDQG_H (n t : B) (hH0 : H n t) : G n (Q (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  have hG3 : G n (Q (D (L t))) := law_IG_H n (Q (D (L t))) hH3
  exact hG3
#print axioms via_LDQG_H

theorem via_LDQG_M (n t : B) (hM0 : M n t) : G n (Q (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  have hG3 : G n (Q (D (L t))) := law_IG_H n (Q (D (L t))) hH3
  exact hG3
#print axioms via_LDQG_M

theorem via_LDQG_X (n t : B) (hX0 : X n t) : G n (Q (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  have hG3 : G n (Q (D (L t))) := law_IG_H n (Q (D (L t))) hH3
  exact hG3
#print axioms via_LDQG_X

theorem via_LDQH_G (n t : B) (hG0 : G n t) : H n (Q (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDQH_G

theorem via_LDQH_H (n t : B) (hH0 : H n t) : H n (Q (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDQH_H

theorem via_LDQH_M (n t : B) (hM0 : M n t) : H n (Q (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDQH_M

theorem via_LDQH_X (n t : B) (hX0 : X n t) : H n (Q (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hH3 : H n (Q (D (L t))) := law_QH_G n (D (L t)) hG2
  exact hH3
#print axioms via_LDQH_X

theorem via_LDQM_G (n t : B) (hG0 : G n t) : M n (Q (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (Q (D (L t))) := law_QM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDQM_G

theorem via_LDQM_H (n t : B) (hH0 : H n t) : M n (Q (D (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (Q (D (L t))) := law_QM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDQM_H

theorem via_LDQM_M (n t : B) (hM0 : M n t) : M n (Q (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (Q (D (L t))) := law_QM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDQM_M

theorem via_LDQM_X (n t : B) (hX0 : X n t) : M n (Q (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (D (L t)) := law_DM_M n (L t) hM1
  have hM3 : M n (Q (D (L t))) := law_QM_M n (D (L t)) hM2
  exact hM3
#print axioms via_LDQM_X

theorem via_LDQE_nil (n t : B) : E (Q (D (L t))) := by
  have hE2 : E (D (L t)) := law_DE_nil n (L t)
  have hE3 : E (Q (D (L t))) := law_QE_E n (D (L t)) hE2
  exact hE3
#print axioms via_LDQE_nil

theorem via_LDQW_nil (n t : B) : W (Q (D (L t))) := by
  have hW3 : W (Q (D (L t))) := law_QW_nil n (D (L t))
  exact hW3
#print axioms via_LDQW_nil

theorem via_LDQC_nil (n t : B) : C (Q (D (L t))) := by
  have hW3 : W (Q (D (L t))) := law_QW_nil n (D (L t))
  have hC3 : C (Q (D (L t))) := law_IC_W n (Q (D (L t))) hW3
  exact hC3
#print axioms via_LDQC_nil

theorem via_LDFG_G (n t : B) (hG0 : G n t) : G n (F (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  have hG3 : G n (F (D (L t))) := law_IG_H n (F (D (L t))) hH3
  exact hG3
#print axioms via_LDFG_G

theorem via_LDFG_H (n t : B) (hH0 : H n t) : G n (F (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  have hG3 : G n (F (D (L t))) := law_IG_H n (F (D (L t))) hH3
  exact hG3
#print axioms via_LDFG_H

theorem via_LDFG_M (n t : B) (hM0 : M n t) : G n (F (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  have hG3 : G n (F (D (L t))) := law_IG_H n (F (D (L t))) hH3
  exact hG3
#print axioms via_LDFG_M

theorem via_LDFG_X (n t : B) (hX0 : X n t) : G n (F (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  have hG3 : G n (F (D (L t))) := law_IG_H n (F (D (L t))) hH3
  exact hG3
#print axioms via_LDFG_X

theorem via_LDFH_G (n t : B) (hG0 : G n t) : H n (F (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDFH_G

theorem via_LDFH_H (n t : B) (hH0 : H n t) : H n (F (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDFH_H

theorem via_LDFH_M (n t : B) (hM0 : M n t) : H n (F (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDFH_M

theorem via_LDFH_X (n t : B) (hX0 : X n t) : H n (F (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (F (D (L t))) := law_FH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDFH_X

theorem via_LDFM_G (n t : B) (hG0 : G n t) : M n (F (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (F (D (L t))) := law_FM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDFM_G

theorem via_LDFM_H (n t : B) (hH0 : H n t) : M n (F (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (F (D (L t))) := law_FM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDFM_H

theorem via_LDFM_M (n t : B) (hM0 : M n t) : M n (F (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (F (D (L t))) := law_FM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDFM_M

theorem via_LDFM_X (n t : B) (hX0 : X n t) : M n (F (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (F (D (L t))) := law_FM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDFM_X

theorem via_LDFE_nil (n t : B) : E (F (D (L t))) := by
  have hE3 : E (F (D (L t))) := law_FE_nil n (D (L t))
  exact hE3
#print axioms via_LDFE_nil

theorem via_LDFC_nil (n t : B) : C (F (D (L t))) := by
  have hC2 : C (D (L t)) := law_DC_nil n (L t)
  have hC3 : C (F (D (L t))) := law_FC_C n (D (L t)) hC2
  exact hC3
#print axioms via_LDFC_nil

theorem via_LDLG_G (n t : B) (hG0 : G n t) : G n (L (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  have hG3 : G n (L (D (L t))) := law_IG_H n (L (D (L t))) hH3
  exact hG3
#print axioms via_LDLG_G

theorem via_LDLG_H (n t : B) (hH0 : H n t) : G n (L (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  have hG3 : G n (L (D (L t))) := law_IG_H n (L (D (L t))) hH3
  exact hG3
#print axioms via_LDLG_H

theorem via_LDLG_M (n t : B) (hM0 : M n t) : G n (L (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  have hG3 : G n (L (D (L t))) := law_IG_H n (L (D (L t))) hH3
  exact hG3
#print axioms via_LDLG_M

theorem via_LDLG_X (n t : B) (hX0 : X n t) : G n (L (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  have hG3 : G n (L (D (L t))) := law_IG_H n (L (D (L t))) hH3
  exact hG3
#print axioms via_LDLG_X

theorem via_LDLH_G (n t : B) (hG0 : G n t) : H n (L (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDLH_G

theorem via_LDLH_H (n t : B) (hH0 : H n t) : H n (L (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDLH_H

theorem via_LDLH_M (n t : B) (hM0 : M n t) : H n (L (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDLH_M

theorem via_LDLH_X (n t : B) (hX0 : X n t) : H n (L (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hH3 : H n (L (D (L t))) := law_LH_H n (D (L t)) hH2
  exact hH3
#print axioms via_LDLH_X

theorem via_LDLM_G (n t : B) (hG0 : G n t) : M n (L (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (L (D (L t))) := law_LM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDLM_G

theorem via_LDLM_H (n t : B) (hH0 : H n t) : M n (L (D (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (L (D (L t))) := law_LM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDLM_H

theorem via_LDLM_M (n t : B) (hM0 : M n t) : M n (L (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (L (D (L t))) := law_LM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDLM_M

theorem via_LDLM_X (n t : B) (hX0 : X n t) : M n (L (D (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (D (L t)) := law_DH_G n (L t) hG1
  have hG2 : G n (D (L t)) := law_IG_H n (D (L t)) hH2
  have hM3 : M n (L (D (L t))) := law_LM_G n (D (L t)) hG2
  exact hM3
#print axioms via_LDLM_X

theorem via_LDLE_nil (n t : B) : E (L (D (L t))) := by
  have hE3 : E (L (D (L t))) := law_LE_nil n (D (L t))
  exact hE3
#print axioms via_LDLE_nil

theorem via_LDLC_nil (n t : B) : C (L (D (L t))) := by
  have hC2 : C (D (L t)) := law_DC_nil n (L t)
  have hC3 : C (L (D (L t))) := law_LC_C n (D (L t)) hC2
  exact hC3
#print axioms via_LDLC_nil

theorem via_LDPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (P (D (L t))) := add_DPM_GRE n (L t) hG1 hR1 hE1
  have hG3 : G n (P (D (L t))) := law_IG_M n (P (D (L t))) hM3
  exact hG3
#print axioms via_LDPG_MR

theorem via_LDPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (P (D (L t))) := add_DPM_GRE n (L t) hG1 hR1 hE1
  have hG3 : G n (P (D (L t))) := law_IG_M n (P (D (L t))) hM3
  exact hG3
#print axioms via_LDPG_GRE

theorem via_LDPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (D (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (P (D (L t))) := add_DPM_GRE n (L t) hG1 hR1 hE1
  exact hM3
#print axioms via_LDPM_MR

theorem via_LDPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hM3 : M n (P (D (L t))) := add_DPM_GRE n (L t) hG1 hR1 hE1
  exact hM3
#print axioms via_LDPM_GRE

theorem via_LDPR_nil (n t : B) : R (P (D (L t))) := by
  have hR3 : R (P (D (L t))) := law_PR_nil n (D (L t))
  exact hR3
#print axioms via_LDPR_nil

theorem via_LDPE_nil (n t : B) : E (P (D (L t))) := by
  have hE2 : E (D (L t)) := law_DE_nil n (L t)
  have hE3 : E (P (D (L t))) := law_PE_E n (D (L t)) hE2
  exact hE3
#print axioms via_LDPE_nil

theorem via_LQSG_G (n t : B) (hG0 : G n t) : G n (S (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  have hG3 : G n (S (Q (L t))) := law_IG_H n (S (Q (L t))) hH3
  exact hG3
#print axioms via_LQSG_G

theorem via_LQSG_H (n t : B) (hH0 : H n t) : G n (S (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  have hG3 : G n (S (Q (L t))) := law_IG_H n (S (Q (L t))) hH3
  exact hG3
#print axioms via_LQSG_H

theorem via_LQSG_M (n t : B) (hM0 : M n t) : G n (S (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  have hG3 : G n (S (Q (L t))) := law_IG_H n (S (Q (L t))) hH3
  exact hG3
#print axioms via_LQSG_M

theorem via_LQSG_X (n t : B) (hX0 : X n t) : G n (S (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  have hG3 : G n (S (Q (L t))) := law_IG_H n (S (Q (L t))) hH3
  exact hG3
#print axioms via_LQSG_X

theorem via_LQSH_G (n t : B) (hG0 : G n t) : H n (S (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQSH_G

theorem via_LQSH_H (n t : B) (hH0 : H n t) : H n (S (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQSH_H

theorem via_LQSH_M (n t : B) (hM0 : M n t) : H n (S (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQSH_M

theorem via_LQSH_X (n t : B) (hX0 : X n t) : H n (S (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (S (Q (L t))) := law_SH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQSH_X

theorem via_LQSX_G (n t : B) (hG0 : G n t) : X n (S (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hX3 : X n (S (Q (L t))) := law_SX_M n (Q (L t)) hM2
  exact hX3
#print axioms via_LQSX_G

theorem via_LQSX_H (n t : B) (hH0 : H n t) : X n (S (Q (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hX3 : X n (S (Q (L t))) := law_SX_M n (Q (L t)) hM2
  exact hX3
#print axioms via_LQSX_H

theorem via_LQSX_M (n t : B) (hM0 : M n t) : X n (S (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hX3 : X n (S (Q (L t))) := law_SX_M n (Q (L t)) hM2
  exact hX3
#print axioms via_LQSX_M

theorem via_LQSX_X (n t : B) (hX0 : X n t) : X n (S (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hX3 : X n (S (Q (L t))) := law_SX_M n (Q (L t)) hM2
  exact hX3
#print axioms via_LQSX_X

theorem via_LQSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (Q (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR3 : R (S (Q (L t))) := add_QSR_RE n (L t) hR1 hE1
  exact hR3
#print axioms via_LQSR_MR

theorem via_LQSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (Q (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR3 : R (S (Q (L t))) := add_QSR_RE n (L t) hR1 hE1
  exact hR3
#print axioms via_LQSR_RE

theorem via_LQSO_nil (n t : B) : O (S (Q (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hO3 : O (S (Q (L t))) := law_SO_E n (Q (L t)) hE2
  exact hO3
#print axioms via_LQSO_nil

theorem via_LQDG_G (n t : B) (hG0 : G n t) : G n (D (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  have hG3 : G n (D (Q (L t))) := law_IG_H n (D (Q (L t))) hH3
  exact hG3
#print axioms via_LQDG_G

theorem via_LQDG_H (n t : B) (hH0 : H n t) : G n (D (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  have hG3 : G n (D (Q (L t))) := law_IG_H n (D (Q (L t))) hH3
  exact hG3
#print axioms via_LQDG_H

theorem via_LQDG_M (n t : B) (hM0 : M n t) : G n (D (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  have hG3 : G n (D (Q (L t))) := law_IG_H n (D (Q (L t))) hH3
  exact hG3
#print axioms via_LQDG_M

theorem via_LQDG_X (n t : B) (hX0 : X n t) : G n (D (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  have hG3 : G n (D (Q (L t))) := law_IG_H n (D (Q (L t))) hH3
  exact hG3
#print axioms via_LQDG_X

theorem via_LQDH_G (n t : B) (hG0 : G n t) : H n (D (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQDH_G

theorem via_LQDH_H (n t : B) (hH0 : H n t) : H n (D (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQDH_H

theorem via_LQDH_M (n t : B) (hM0 : M n t) : H n (D (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQDH_M

theorem via_LQDH_X (n t : B) (hX0 : X n t) : H n (D (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (D (Q (L t))) := law_DH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQDH_X

theorem via_LQDM_G (n t : B) (hG0 : G n t) : M n (D (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (D (Q (L t))) := law_DM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQDM_G

theorem via_LQDM_H (n t : B) (hH0 : H n t) : M n (D (Q (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (D (Q (L t))) := law_DM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQDM_H

theorem via_LQDM_M (n t : B) (hM0 : M n t) : M n (D (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (D (Q (L t))) := law_DM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQDM_M

theorem via_LQDM_X (n t : B) (hX0 : X n t) : M n (D (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (D (Q (L t))) := law_DM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQDM_X

theorem via_LQDE_nil (n t : B) : E (D (Q (L t))) := by
  have hE3 : E (D (Q (L t))) := law_DE_nil n (Q (L t))
  exact hE3
#print axioms via_LQDE_nil

theorem via_LQDC_nil (n t : B) : C (D (Q (L t))) := by
  have hC3 : C (D (Q (L t))) := law_DC_nil n (Q (L t))
  exact hC3
#print axioms via_LQDC_nil

theorem via_LQQG_G (n t : B) (hG0 : G n t) : G n (Q (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  have hG3 : G n (Q (Q (L t))) := law_IG_H n (Q (Q (L t))) hH3
  exact hG3
#print axioms via_LQQG_G

theorem via_LQQG_H (n t : B) (hH0 : H n t) : G n (Q (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  have hG3 : G n (Q (Q (L t))) := law_IG_H n (Q (Q (L t))) hH3
  exact hG3
#print axioms via_LQQG_H

theorem via_LQQG_M (n t : B) (hM0 : M n t) : G n (Q (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  have hG3 : G n (Q (Q (L t))) := law_IG_H n (Q (Q (L t))) hH3
  exact hG3
#print axioms via_LQQG_M

theorem via_LQQG_X (n t : B) (hX0 : X n t) : G n (Q (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  have hG3 : G n (Q (Q (L t))) := law_IG_H n (Q (Q (L t))) hH3
  exact hG3
#print axioms via_LQQG_X

theorem via_LQQH_G (n t : B) (hG0 : G n t) : H n (Q (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQQH_G

theorem via_LQQH_H (n t : B) (hH0 : H n t) : H n (Q (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQQH_H

theorem via_LQQH_M (n t : B) (hM0 : M n t) : H n (Q (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQQH_M

theorem via_LQQH_X (n t : B) (hX0 : X n t) : H n (Q (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hH3 : H n (Q (Q (L t))) := law_QH_G n (Q (L t)) hG2
  exact hH3
#print axioms via_LQQH_X

theorem via_LQQM_G (n t : B) (hG0 : G n t) : M n (Q (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (Q (Q (L t))) := law_QM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQQM_G

theorem via_LQQM_H (n t : B) (hH0 : H n t) : M n (Q (Q (L t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (Q (Q (L t))) := law_QM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQQM_H

theorem via_LQQM_M (n t : B) (hM0 : M n t) : M n (Q (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (Q (Q (L t))) := law_QM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQQM_M

theorem via_LQQM_X (n t : B) (hX0 : X n t) : M n (Q (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hG0 : G n t := law_IG_H n t hH0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hM2 : M n (Q (L t)) := law_QM_M n (L t) hM1
  have hM3 : M n (Q (Q (L t))) := law_QM_M n (Q (L t)) hM2
  exact hM3
#print axioms via_LQQM_X

theorem via_LQQE_nil (n t : B) : E (Q (Q (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hE3 : E (Q (Q (L t))) := law_QE_E n (Q (L t)) hE2
  exact hE3
#print axioms via_LQQE_nil

theorem via_LQQW_nil (n t : B) : W (Q (Q (L t))) := by
  have hW3 : W (Q (Q (L t))) := law_QW_nil n (Q (L t))
  exact hW3
#print axioms via_LQQW_nil

theorem via_LQQC_nil (n t : B) : C (Q (Q (L t))) := by
  have hW3 : W (Q (Q (L t))) := law_QW_nil n (Q (L t))
  have hC3 : C (Q (Q (L t))) := law_IC_W n (Q (Q (L t))) hW3
  exact hC3
#print axioms via_LQQC_nil

theorem via_LQFG_G (n t : B) (hG0 : G n t) : G n (F (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  have hG3 : G n (F (Q (L t))) := law_IG_H n (F (Q (L t))) hH3
  exact hG3
#print axioms via_LQFG_G

theorem via_LQFG_H (n t : B) (hH0 : H n t) : G n (F (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  have hG3 : G n (F (Q (L t))) := law_IG_H n (F (Q (L t))) hH3
  exact hG3
#print axioms via_LQFG_H

theorem via_LQFG_M (n t : B) (hM0 : M n t) : G n (F (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  have hG3 : G n (F (Q (L t))) := law_IG_H n (F (Q (L t))) hH3
  exact hG3
#print axioms via_LQFG_M

theorem via_LQFG_X (n t : B) (hX0 : X n t) : G n (F (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  have hG3 : G n (F (Q (L t))) := law_IG_H n (F (Q (L t))) hH3
  exact hG3
#print axioms via_LQFG_X

theorem via_LQFH_G (n t : B) (hG0 : G n t) : H n (F (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQFH_G

theorem via_LQFH_H (n t : B) (hH0 : H n t) : H n (F (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQFH_H

theorem via_LQFH_M (n t : B) (hM0 : M n t) : H n (F (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQFH_M

theorem via_LQFH_X (n t : B) (hX0 : X n t) : H n (F (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (F (Q (L t))) := law_FH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQFH_X

theorem via_LQFM_G (n t : B) (hG0 : G n t) : M n (F (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (F (Q (L t))) := law_FM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQFM_G

theorem via_LQFM_H (n t : B) (hH0 : H n t) : M n (F (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (F (Q (L t))) := law_FM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQFM_H

theorem via_LQFM_M (n t : B) (hM0 : M n t) : M n (F (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (F (Q (L t))) := law_FM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQFM_M

theorem via_LQFM_X (n t : B) (hX0 : X n t) : M n (F (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (F (Q (L t))) := law_FM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQFM_X

theorem via_LQFE_nil (n t : B) : E (F (Q (L t))) := by
  have hE3 : E (F (Q (L t))) := law_FE_nil n (Q (L t))
  exact hE3
#print axioms via_LQFE_nil

theorem via_LQFC_nil (n t : B) : C (F (Q (L t))) := by
  have hW2 : W (Q (L t)) := law_QW_nil n (L t)
  have hC2 : C (Q (L t)) := law_IC_W n (Q (L t)) hW2
  have hC3 : C (F (Q (L t))) := law_FC_C n (Q (L t)) hC2
  exact hC3
#print axioms via_LQFC_nil

theorem via_LQLG_G (n t : B) (hG0 : G n t) : G n (L (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  have hG3 : G n (L (Q (L t))) := law_IG_H n (L (Q (L t))) hH3
  exact hG3
#print axioms via_LQLG_G

theorem via_LQLG_H (n t : B) (hH0 : H n t) : G n (L (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  have hG3 : G n (L (Q (L t))) := law_IG_H n (L (Q (L t))) hH3
  exact hG3
#print axioms via_LQLG_H

theorem via_LQLG_M (n t : B) (hM0 : M n t) : G n (L (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  have hG3 : G n (L (Q (L t))) := law_IG_H n (L (Q (L t))) hH3
  exact hG3
#print axioms via_LQLG_M

theorem via_LQLG_X (n t : B) (hX0 : X n t) : G n (L (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  have hG3 : G n (L (Q (L t))) := law_IG_H n (L (Q (L t))) hH3
  exact hG3
#print axioms via_LQLG_X

theorem via_LQLH_G (n t : B) (hG0 : G n t) : H n (L (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQLH_G

theorem via_LQLH_H (n t : B) (hH0 : H n t) : H n (L (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQLH_H

theorem via_LQLH_M (n t : B) (hM0 : M n t) : H n (L (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQLH_M

theorem via_LQLH_X (n t : B) (hX0 : X n t) : H n (L (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hH3 : H n (L (Q (L t))) := law_LH_H n (Q (L t)) hH2
  exact hH3
#print axioms via_LQLH_X

theorem via_LQLM_G (n t : B) (hG0 : G n t) : M n (L (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (L (Q (L t))) := law_LM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQLM_G

theorem via_LQLM_H (n t : B) (hH0 : H n t) : M n (L (Q (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (L (Q (L t))) := law_LM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQLM_H

theorem via_LQLM_M (n t : B) (hM0 : M n t) : M n (L (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (L (Q (L t))) := law_LM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQLM_M

theorem via_LQLM_X (n t : B) (hX0 : X n t) : M n (L (Q (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hH2 : H n (Q (L t)) := law_QH_G n (L t) hG1
  have hG2 : G n (Q (L t)) := law_IG_H n (Q (L t)) hH2
  have hM3 : M n (L (Q (L t))) := law_LM_G n (Q (L t)) hG2
  exact hM3
#print axioms via_LQLM_X

theorem via_LQLE_nil (n t : B) : E (L (Q (L t))) := by
  have hE3 : E (L (Q (L t))) := law_LE_nil n (Q (L t))
  exact hE3
#print axioms via_LQLE_nil

theorem via_LQLC_nil (n t : B) : C (L (Q (L t))) := by
  have hW2 : W (Q (L t)) := law_QW_nil n (L t)
  have hC2 : C (Q (L t)) := law_IC_W n (Q (L t)) hW2
  have hC3 : C (L (Q (L t))) := law_LC_C n (Q (L t)) hC2
  exact hC3
#print axioms via_LQLC_nil

theorem via_LQPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG3 : G n (P (Q (L t))) := add_QPG_GR n (L t) hG1 hR1
  exact hG3
#print axioms via_LQPG_MR

theorem via_LQPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG3 : G n (P (Q (L t))) := add_QPG_GR n (L t) hG1 hR1
  exact hG3
#print axioms via_LQPG_GRE

theorem via_LQPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (Q (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG3 : G n (P (Q (L t))) := add_QPG_GR n (L t) hG1 hR1
  have hR3 : R (P (Q (L t))) := law_PR_nil n (Q (L t))
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hE3 : E (P (Q (L t))) := law_PE_E n (Q (L t)) hE2
  have hM3 : M n (P (Q (L t))) := law_IM_GRE n (P (Q (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LQPM_MR

theorem via_LQPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (Q (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG3 : G n (P (Q (L t))) := add_QPG_GR n (L t) hG1 hR1
  have hR3 : R (P (Q (L t))) := law_PR_nil n (Q (L t))
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hE3 : E (P (Q (L t))) := law_PE_E n (Q (L t)) hE2
  have hM3 : M n (P (Q (L t))) := law_IM_GRE n (P (Q (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LQPM_GRE

theorem via_LQPR_nil (n t : B) : R (P (Q (L t))) := by
  have hR3 : R (P (Q (L t))) := law_PR_nil n (Q (L t))
  exact hR3
#print axioms via_LQPR_nil

theorem via_LQPE_nil (n t : B) : E (P (Q (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (Q (L t)) := law_QE_E n (L t) hE1
  have hE3 : E (P (Q (L t))) := law_PE_E n (Q (L t)) hE2
  exact hE3
#print axioms via_LQPE_nil

theorem via_LFSG_G (n t : B) (hG0 : G n t) : G n (S (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  have hG3 : G n (S (F (L t))) := law_IG_H n (S (F (L t))) hH3
  exact hG3
#print axioms via_LFSG_G

theorem via_LFSG_H (n t : B) (hH0 : H n t) : G n (S (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  have hG3 : G n (S (F (L t))) := law_IG_H n (S (F (L t))) hH3
  exact hG3
#print axioms via_LFSG_H

theorem via_LFSG_M (n t : B) (hM0 : M n t) : G n (S (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  have hG3 : G n (S (F (L t))) := law_IG_H n (S (F (L t))) hH3
  exact hG3
#print axioms via_LFSG_M

theorem via_LFSG_X (n t : B) (hX0 : X n t) : G n (S (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  have hG3 : G n (S (F (L t))) := law_IG_H n (S (F (L t))) hH3
  exact hG3
#print axioms via_LFSG_X

theorem via_LFSH_G (n t : B) (hG0 : G n t) : H n (S (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFSH_G

theorem via_LFSH_H (n t : B) (hH0 : H n t) : H n (S (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFSH_H

theorem via_LFSH_M (n t : B) (hM0 : M n t) : H n (S (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFSH_M

theorem via_LFSH_X (n t : B) (hX0 : X n t) : H n (S (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (S (F (L t))) := law_SH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFSH_X

theorem via_LFSX_G (n t : B) (hG0 : G n t) : X n (S (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hX3 : X n (S (F (L t))) := law_SX_M n (F (L t)) hM2
  exact hX3
#print axioms via_LFSX_G

theorem via_LFSX_H (n t : B) (hH0 : H n t) : X n (S (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hX3 : X n (S (F (L t))) := law_SX_M n (F (L t)) hM2
  exact hX3
#print axioms via_LFSX_H

theorem via_LFSX_M (n t : B) (hM0 : M n t) : X n (S (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hX3 : X n (S (F (L t))) := law_SX_M n (F (L t)) hM2
  exact hX3
#print axioms via_LFSX_M

theorem via_LFSX_X (n t : B) (hX0 : X n t) : X n (S (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hX3 : X n (S (F (L t))) := law_SX_M n (F (L t)) hM2
  exact hX3
#print axioms via_LFSX_X

theorem via_LFSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (F (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hR3 : R (S (F (L t))) := law_SR_RE n (F (L t)) hR2 hE2
  exact hR3
#print axioms via_LFSR_MR

theorem via_LFSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (F (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hR3 : R (S (F (L t))) := law_SR_RE n (F (L t)) hR2 hE2
  exact hR3
#print axioms via_LFSR_RE

theorem via_LFSO_nil (n t : B) : O (S (F (L t))) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hO3 : O (S (F (L t))) := law_SO_E n (F (L t)) hE2
  exact hO3
#print axioms via_LFSO_nil

theorem via_LFDG_G (n t : B) (hG0 : G n t) : G n (D (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  have hG3 : G n (D (F (L t))) := law_IG_H n (D (F (L t))) hH3
  exact hG3
#print axioms via_LFDG_G

theorem via_LFDG_H (n t : B) (hH0 : H n t) : G n (D (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  have hG3 : G n (D (F (L t))) := law_IG_H n (D (F (L t))) hH3
  exact hG3
#print axioms via_LFDG_H

theorem via_LFDG_M (n t : B) (hM0 : M n t) : G n (D (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  have hG3 : G n (D (F (L t))) := law_IG_H n (D (F (L t))) hH3
  exact hG3
#print axioms via_LFDG_M

theorem via_LFDG_X (n t : B) (hX0 : X n t) : G n (D (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  have hG3 : G n (D (F (L t))) := law_IG_H n (D (F (L t))) hH3
  exact hG3
#print axioms via_LFDG_X

theorem via_LFDH_G (n t : B) (hG0 : G n t) : H n (D (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFDH_G

theorem via_LFDH_H (n t : B) (hH0 : H n t) : H n (D (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFDH_H

theorem via_LFDH_M (n t : B) (hM0 : M n t) : H n (D (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFDH_M

theorem via_LFDH_X (n t : B) (hX0 : X n t) : H n (D (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (D (F (L t))) := law_DH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFDH_X

theorem via_LFDM_G (n t : B) (hG0 : G n t) : M n (D (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (D (F (L t))) := law_DM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFDM_G

theorem via_LFDM_H (n t : B) (hH0 : H n t) : M n (D (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (D (F (L t))) := law_DM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFDM_H

theorem via_LFDM_M (n t : B) (hM0 : M n t) : M n (D (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (D (F (L t))) := law_DM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFDM_M

theorem via_LFDM_X (n t : B) (hX0 : X n t) : M n (D (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (D (F (L t))) := law_DM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFDM_X

theorem via_LFDE_nil (n t : B) : E (D (F (L t))) := by
  have hE3 : E (D (F (L t))) := law_DE_nil n (F (L t))
  exact hE3
#print axioms via_LFDE_nil

theorem via_LFDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (F (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hW3 : W (D (F (L t))) := law_DW_RE n (F (L t)) hR2 hE2
  exact hW3
#print axioms via_LFDW_MR

theorem via_LFDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (F (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hW3 : W (D (F (L t))) := law_DW_RE n (F (L t)) hR2 hE2
  exact hW3
#print axioms via_LFDW_RE

theorem via_LFDC_nil (n t : B) : C (D (F (L t))) := by
  have hC3 : C (D (F (L t))) := law_DC_nil n (F (L t))
  exact hC3
#print axioms via_LFDC_nil

theorem via_LFQG_G (n t : B) (hG0 : G n t) : G n (Q (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  have hG3 : G n (Q (F (L t))) := law_IG_H n (Q (F (L t))) hH3
  exact hG3
#print axioms via_LFQG_G

theorem via_LFQG_H (n t : B) (hH0 : H n t) : G n (Q (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  have hG3 : G n (Q (F (L t))) := law_IG_H n (Q (F (L t))) hH3
  exact hG3
#print axioms via_LFQG_H

theorem via_LFQG_M (n t : B) (hM0 : M n t) : G n (Q (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  have hG3 : G n (Q (F (L t))) := law_IG_H n (Q (F (L t))) hH3
  exact hG3
#print axioms via_LFQG_M

theorem via_LFQG_X (n t : B) (hX0 : X n t) : G n (Q (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  have hG3 : G n (Q (F (L t))) := law_IG_H n (Q (F (L t))) hH3
  exact hG3
#print axioms via_LFQG_X

theorem via_LFQH_G (n t : B) (hG0 : G n t) : H n (Q (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFQH_G

theorem via_LFQH_H (n t : B) (hH0 : H n t) : H n (Q (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFQH_H

theorem via_LFQH_M (n t : B) (hM0 : M n t) : H n (Q (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFQH_M

theorem via_LFQH_X (n t : B) (hX0 : X n t) : H n (Q (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hH3 : H n (Q (F (L t))) := law_QH_G n (F (L t)) hG2
  exact hH3
#print axioms via_LFQH_X

theorem via_LFQM_G (n t : B) (hG0 : G n t) : M n (Q (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (Q (F (L t))) := law_QM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFQM_G

theorem via_LFQM_H (n t : B) (hH0 : H n t) : M n (Q (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (Q (F (L t))) := law_QM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFQM_H

theorem via_LFQM_M (n t : B) (hM0 : M n t) : M n (Q (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (Q (F (L t))) := law_QM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFQM_M

theorem via_LFQM_X (n t : B) (hX0 : X n t) : M n (Q (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hM3 : M n (Q (F (L t))) := law_QM_M n (F (L t)) hM2
  exact hM3
#print axioms via_LFQM_X

theorem via_LFQE_nil (n t : B) : E (Q (F (L t))) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (Q (F (L t))) := law_QE_E n (F (L t)) hE2
  exact hE3
#print axioms via_LFQE_nil

theorem via_LFQW_nil (n t : B) : W (Q (F (L t))) := by
  have hW3 : W (Q (F (L t))) := law_QW_nil n (F (L t))
  exact hW3
#print axioms via_LFQW_nil

theorem via_LFQC_nil (n t : B) : C (Q (F (L t))) := by
  have hW3 : W (Q (F (L t))) := law_QW_nil n (F (L t))
  have hC3 : C (Q (F (L t))) := law_IC_W n (Q (F (L t))) hW3
  exact hC3
#print axioms via_LFQC_nil

theorem via_LFFG_G (n t : B) (hG0 : G n t) : G n (F (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (F (F (L t))) := law_FM_G n (F (L t)) hG2
  have hG3 : G n (F (F (L t))) := law_IG_M n (F (F (L t))) hM3
  exact hG3
#print axioms via_LFFG_G

theorem via_LFFG_H (n t : B) (hH0 : H n t) : G n (F (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  have hG3 : G n (F (F (L t))) := law_IG_H n (F (F (L t))) hH3
  exact hG3
#print axioms via_LFFG_H

theorem via_LFFG_M (n t : B) (hM0 : M n t) : G n (F (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (F (F (L t))) := law_FM_G n (F (L t)) hG2
  have hG3 : G n (F (F (L t))) := law_IG_M n (F (F (L t))) hM3
  exact hG3
#print axioms via_LFFG_M

theorem via_LFFG_X (n t : B) (hX0 : X n t) : G n (F (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  have hG3 : G n (F (F (L t))) := law_IG_H n (F (F (L t))) hH3
  exact hG3
#print axioms via_LFFG_X

theorem via_LFFH_H (n t : B) (hH0 : H n t) : H n (F (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_H

theorem via_LFFH_X (n t : B) (hX0 : X n t) : H n (F (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_X

theorem via_LFFH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_GO

theorem via_LFFH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_GW

theorem via_LFFH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F (F (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_MW

theorem via_LFFH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_GC

theorem via_LFFH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F (F (L t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (F (F (L t))) := law_FH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFFH_MC

theorem via_LFFM_G (n t : B) (hG0 : G n t) : M n (F (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (F (F (L t))) := law_FM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFFM_G

theorem via_LFFM_H (n t : B) (hH0 : H n t) : M n (F (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hM3 : M n (F (F (L t))) := law_FM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFFM_H

theorem via_LFFM_M (n t : B) (hM0 : M n t) : M n (F (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (F (F (L t))) := law_FM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFFM_M

theorem via_LFFM_X (n t : B) (hX0 : X n t) : M n (F (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hM3 : M n (F (F (L t))) := law_FM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFFM_X

theorem via_LFFR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (F (F (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hR3 : R (F (F (L t))) := law_FR_RE n (F (L t)) hR2 hE2
  exact hR3
#print axioms via_LFFR_MR

theorem via_LFFR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (F (F (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hR3 : R (F (F (L t))) := law_FR_RE n (F (L t)) hR2 hE2
  exact hR3
#print axioms via_LFFR_RE

theorem via_LFFE_nil (n t : B) : E (F (F (L t))) := by
  have hE3 : E (F (F (L t))) := law_FE_nil n (F (L t))
  exact hE3
#print axioms via_LFFE_nil

theorem via_LFFC_H (n t : B) (hH0 : H n t) : C (F (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hE1 : E (L t) := law_LE_nil n t
  have hC1 : C (L t) := law_IC_HE n (L t) hH1 hE1
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFFC_H

theorem via_LFFC_X (n t : B) (hX0 : X n t) : C (F (F (L t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFFC_X

theorem via_LFFC_O (n t : B) (hO0 : O t) : C (F (F (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFFC_O

theorem via_LFFC_W (n t : B) (hW0 : W t) : C (F (F (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFFC_W

theorem via_LFFC_C (n t : B) (hC0 : C t) : C (F (F (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (F (F (L t))) := law_FC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFFC_C

theorem via_LFLG_G (n t : B) (hG0 : G n t) : G n (L (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (L (F (L t))) := law_LM_G n (F (L t)) hG2
  have hG3 : G n (L (F (L t))) := law_IG_M n (L (F (L t))) hM3
  exact hG3
#print axioms via_LFLG_G

theorem via_LFLG_H (n t : B) (hH0 : H n t) : G n (L (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  have hG3 : G n (L (F (L t))) := law_IG_H n (L (F (L t))) hH3
  exact hG3
#print axioms via_LFLG_H

theorem via_LFLG_M (n t : B) (hM0 : M n t) : G n (L (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (L (F (L t))) := law_LM_G n (F (L t)) hG2
  have hG3 : G n (L (F (L t))) := law_IG_M n (L (F (L t))) hM3
  exact hG3
#print axioms via_LFLG_M

theorem via_LFLG_X (n t : B) (hX0 : X n t) : G n (L (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  have hG3 : G n (L (F (L t))) := law_IG_H n (L (F (L t))) hH3
  exact hG3
#print axioms via_LFLG_X

theorem via_LFLH_H (n t : B) (hH0 : H n t) : H n (L (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_H

theorem via_LFLH_X (n t : B) (hX0 : X n t) : H n (L (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_X

theorem via_LFLH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_GO

theorem via_LFLH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_GW

theorem via_LFLH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L (F (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_MW

theorem via_LFLH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_GC

theorem via_LFLH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L (F (L t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hH3 : H n (L (F (L t))) := law_LH_H n (F (L t)) hH2
  exact hH3
#print axioms via_LFLH_MC

theorem via_LFLM_G (n t : B) (hG0 : G n t) : M n (L (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (L (F (L t))) := law_LM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFLM_G

theorem via_LFLM_H (n t : B) (hH0 : H n t) : M n (L (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hM3 : M n (L (F (L t))) := law_LM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFLM_H

theorem via_LFLM_M (n t : B) (hM0 : M n t) : M n (L (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hM3 : M n (L (F (L t))) := law_LM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFLM_M

theorem via_LFLM_X (n t : B) (hX0 : X n t) : M n (L (F (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (F (L t)) := law_FH_H n (L t) hH1
  have hG2 : G n (F (L t)) := law_IG_H n (F (L t)) hH2
  have hM3 : M n (L (F (L t))) := law_LM_G n (F (L t)) hG2
  exact hM3
#print axioms via_LFLM_X

theorem via_LFLR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (L (F (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hR3 : R (L (F (L t))) := law_LR_RE n (F (L t)) hR2 hE2
  exact hR3
#print axioms via_LFLR_MR

theorem via_LFLR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (L (F (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hR3 : R (L (F (L t))) := law_LR_RE n (F (L t)) hR2 hE2
  exact hR3
#print axioms via_LFLR_RE

theorem via_LFLE_nil (n t : B) : E (L (F (L t))) := by
  have hE3 : E (L (F (L t))) := law_LE_nil n (F (L t))
  exact hE3
#print axioms via_LFLE_nil

theorem via_LFLC_H (n t : B) (hH0 : H n t) : C (L (F (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hE1 : E (L t) := law_LE_nil n t
  have hC1 : C (L t) := law_IC_HE n (L t) hH1 hE1
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFLC_H

theorem via_LFLC_X (n t : B) (hX0 : X n t) : C (L (F (L t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFLC_X

theorem via_LFLC_O (n t : B) (hO0 : O t) : C (L (F (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFLC_O

theorem via_LFLC_W (n t : B) (hW0 : W t) : C (L (F (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFLC_W

theorem via_LFLC_C (n t : B) (hC0 : C t) : C (L (F (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (F (L t)) := law_FC_C n (L t) hC1
  have hC3 : C (L (F (L t))) := law_LC_C n (F (L t)) hC2
  exact hC3
#print axioms via_LFLC_C

theorem via_LFPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hG3 : G n (P (F (L t))) := law_PG_GR n (F (L t)) hG2 hR2
  exact hG3
#print axioms via_LFPG_MR

theorem via_LFPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hG3 : G n (P (F (L t))) := law_PG_GR n (F (L t)) hG2 hR2
  exact hG3
#print axioms via_LFPG_GRE

theorem via_LFPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hG3 : G n (P (F (L t))) := law_PG_GR n (F (L t)) hG2 hR2
  have hR3 : R (P (F (L t))) := law_PR_nil n (F (L t))
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (P (F (L t))) := law_PE_E n (F (L t)) hE2
  have hM3 : M n (P (F (L t))) := law_IM_GRE n (P (F (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LFPM_MR

theorem via_LFPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (F (L t)) := law_FM_G n (L t) hG1
  have hG2 : G n (F (L t)) := law_IG_M n (F (L t)) hM2
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (F (L t)) := law_FR_RE n (L t) hR1 hE1
  have hG3 : G n (P (F (L t))) := law_PG_GR n (F (L t)) hG2 hR2
  have hR3 : R (P (F (L t))) := law_PR_nil n (F (L t))
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (P (F (L t))) := law_PE_E n (F (L t)) hE2
  have hM3 : M n (P (F (L t))) := law_IM_GRE n (P (F (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LFPM_GRE

theorem via_LFPR_nil (n t : B) : R (P (F (L t))) := by
  have hR3 : R (P (F (L t))) := law_PR_nil n (F (L t))
  exact hR3
#print axioms via_LFPR_nil

theorem via_LFPE_nil (n t : B) : E (P (F (L t))) := by
  have hE2 : E (F (L t)) := law_FE_nil n (L t)
  have hE3 : E (P (F (L t))) := law_PE_E n (F (L t)) hE2
  exact hE3
#print axioms via_LFPE_nil

theorem via_LLSG_G (n t : B) (hG0 : G n t) : G n (S (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  have hG3 : G n (S (L (L t))) := law_IG_H n (S (L (L t))) hH3
  exact hG3
#print axioms via_LLSG_G

theorem via_LLSG_H (n t : B) (hH0 : H n t) : G n (S (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  have hG3 : G n (S (L (L t))) := law_IG_H n (S (L (L t))) hH3
  exact hG3
#print axioms via_LLSG_H

theorem via_LLSG_M (n t : B) (hM0 : M n t) : G n (S (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  have hG3 : G n (S (L (L t))) := law_IG_H n (S (L (L t))) hH3
  exact hG3
#print axioms via_LLSG_M

theorem via_LLSG_X (n t : B) (hX0 : X n t) : G n (S (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  have hG3 : G n (S (L (L t))) := law_IG_H n (S (L (L t))) hH3
  exact hG3
#print axioms via_LLSG_X

theorem via_LLSH_G (n t : B) (hG0 : G n t) : H n (S (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLSH_G

theorem via_LLSH_H (n t : B) (hH0 : H n t) : H n (S (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLSH_H

theorem via_LLSH_M (n t : B) (hM0 : M n t) : H n (S (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLSH_M

theorem via_LLSH_X (n t : B) (hX0 : X n t) : H n (S (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (S (L (L t))) := law_SH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLSH_X

theorem via_LLSX_G (n t : B) (hG0 : G n t) : X n (S (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hX3 : X n (S (L (L t))) := law_SX_M n (L (L t)) hM2
  exact hX3
#print axioms via_LLSX_G

theorem via_LLSX_H (n t : B) (hH0 : H n t) : X n (S (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hX3 : X n (S (L (L t))) := law_SX_M n (L (L t)) hM2
  exact hX3
#print axioms via_LLSX_H

theorem via_LLSX_M (n t : B) (hM0 : M n t) : X n (S (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hX3 : X n (S (L (L t))) := law_SX_M n (L (L t)) hM2
  exact hX3
#print axioms via_LLSX_M

theorem via_LLSX_X (n t : B) (hX0 : X n t) : X n (S (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hX3 : X n (S (L (L t))) := law_SX_M n (L (L t)) hM2
  exact hX3
#print axioms via_LLSX_X

theorem via_LLSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (L (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hR3 : R (S (L (L t))) := law_SR_RE n (L (L t)) hR2 hE2
  exact hR3
#print axioms via_LLSR_MR

theorem via_LLSR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (S (L (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hR3 : R (S (L (L t))) := law_SR_RE n (L (L t)) hR2 hE2
  exact hR3
#print axioms via_LLSR_RE

theorem via_LLSO_nil (n t : B) : O (S (L (L t))) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hO3 : O (S (L (L t))) := law_SO_E n (L (L t)) hE2
  exact hO3
#print axioms via_LLSO_nil

theorem via_LLDG_G (n t : B) (hG0 : G n t) : G n (D (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  have hG3 : G n (D (L (L t))) := law_IG_H n (D (L (L t))) hH3
  exact hG3
#print axioms via_LLDG_G

theorem via_LLDG_H (n t : B) (hH0 : H n t) : G n (D (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  have hG3 : G n (D (L (L t))) := law_IG_H n (D (L (L t))) hH3
  exact hG3
#print axioms via_LLDG_H

theorem via_LLDG_M (n t : B) (hM0 : M n t) : G n (D (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  have hG3 : G n (D (L (L t))) := law_IG_H n (D (L (L t))) hH3
  exact hG3
#print axioms via_LLDG_M

theorem via_LLDG_X (n t : B) (hX0 : X n t) : G n (D (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  have hG3 : G n (D (L (L t))) := law_IG_H n (D (L (L t))) hH3
  exact hG3
#print axioms via_LLDG_X

theorem via_LLDH_G (n t : B) (hG0 : G n t) : H n (D (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLDH_G

theorem via_LLDH_H (n t : B) (hH0 : H n t) : H n (D (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLDH_H

theorem via_LLDH_M (n t : B) (hM0 : M n t) : H n (D (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLDH_M

theorem via_LLDH_X (n t : B) (hX0 : X n t) : H n (D (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (D (L (L t))) := law_DH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLDH_X

theorem via_LLDM_G (n t : B) (hG0 : G n t) : M n (D (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (D (L (L t))) := law_DM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLDM_G

theorem via_LLDM_H (n t : B) (hH0 : H n t) : M n (D (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (D (L (L t))) := law_DM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLDM_H

theorem via_LLDM_M (n t : B) (hM0 : M n t) : M n (D (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (D (L (L t))) := law_DM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLDM_M

theorem via_LLDM_X (n t : B) (hX0 : X n t) : M n (D (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (D (L (L t))) := law_DM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLDM_X

theorem via_LLDE_nil (n t : B) : E (D (L (L t))) := by
  have hE3 : E (D (L (L t))) := law_DE_nil n (L (L t))
  exact hE3
#print axioms via_LLDE_nil

theorem via_LLDW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (D (L (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hW3 : W (D (L (L t))) := law_DW_RE n (L (L t)) hR2 hE2
  exact hW3
#print axioms via_LLDW_MR

theorem via_LLDW_RE (n t : B) (hR0 : R t) (hE0 : E t) : W (D (L (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hW3 : W (D (L (L t))) := law_DW_RE n (L (L t)) hR2 hE2
  exact hW3
#print axioms via_LLDW_RE

theorem via_LLDC_nil (n t : B) : C (D (L (L t))) := by
  have hC3 : C (D (L (L t))) := law_DC_nil n (L (L t))
  exact hC3
#print axioms via_LLDC_nil

theorem via_LLQG_G (n t : B) (hG0 : G n t) : G n (Q (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  have hG3 : G n (Q (L (L t))) := law_IG_H n (Q (L (L t))) hH3
  exact hG3
#print axioms via_LLQG_G

theorem via_LLQG_H (n t : B) (hH0 : H n t) : G n (Q (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  have hG3 : G n (Q (L (L t))) := law_IG_H n (Q (L (L t))) hH3
  exact hG3
#print axioms via_LLQG_H

theorem via_LLQG_M (n t : B) (hM0 : M n t) : G n (Q (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  have hG3 : G n (Q (L (L t))) := law_IG_H n (Q (L (L t))) hH3
  exact hG3
#print axioms via_LLQG_M

theorem via_LLQG_X (n t : B) (hX0 : X n t) : G n (Q (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  have hG3 : G n (Q (L (L t))) := law_IG_H n (Q (L (L t))) hH3
  exact hG3
#print axioms via_LLQG_X

theorem via_LLQH_G (n t : B) (hG0 : G n t) : H n (Q (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLQH_G

theorem via_LLQH_H (n t : B) (hH0 : H n t) : H n (Q (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLQH_H

theorem via_LLQH_M (n t : B) (hM0 : M n t) : H n (Q (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLQH_M

theorem via_LLQH_X (n t : B) (hX0 : X n t) : H n (Q (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hH3 : H n (Q (L (L t))) := law_QH_G n (L (L t)) hG2
  exact hH3
#print axioms via_LLQH_X

theorem via_LLQM_G (n t : B) (hG0 : G n t) : M n (Q (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (Q (L (L t))) := law_QM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLQM_G

theorem via_LLQM_H (n t : B) (hH0 : H n t) : M n (Q (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (Q (L (L t))) := law_QM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLQM_H

theorem via_LLQM_M (n t : B) (hM0 : M n t) : M n (Q (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (Q (L (L t))) := law_QM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLQM_M

theorem via_LLQM_X (n t : B) (hX0 : X n t) : M n (Q (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hG1 : G n (L t) := law_IG_H n (L t) hH1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hM3 : M n (Q (L (L t))) := law_QM_M n (L (L t)) hM2
  exact hM3
#print axioms via_LLQM_X

theorem via_LLQE_nil (n t : B) : E (Q (L (L t))) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (Q (L (L t))) := law_QE_E n (L (L t)) hE2
  exact hE3
#print axioms via_LLQE_nil

theorem via_LLQW_nil (n t : B) : W (Q (L (L t))) := by
  have hW3 : W (Q (L (L t))) := law_QW_nil n (L (L t))
  exact hW3
#print axioms via_LLQW_nil

theorem via_LLQC_nil (n t : B) : C (Q (L (L t))) := by
  have hW3 : W (Q (L (L t))) := law_QW_nil n (L (L t))
  have hC3 : C (Q (L (L t))) := law_IC_W n (Q (L (L t))) hW3
  exact hC3
#print axioms via_LLQC_nil

theorem via_LLFG_G (n t : B) (hG0 : G n t) : G n (F (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (F (L (L t))) := law_FM_G n (L (L t)) hG2
  have hG3 : G n (F (L (L t))) := law_IG_M n (F (L (L t))) hM3
  exact hG3
#print axioms via_LLFG_G

theorem via_LLFG_H (n t : B) (hH0 : H n t) : G n (F (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  have hG3 : G n (F (L (L t))) := law_IG_H n (F (L (L t))) hH3
  exact hG3
#print axioms via_LLFG_H

theorem via_LLFG_M (n t : B) (hM0 : M n t) : G n (F (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (F (L (L t))) := law_FM_G n (L (L t)) hG2
  have hG3 : G n (F (L (L t))) := law_IG_M n (F (L (L t))) hM3
  exact hG3
#print axioms via_LLFG_M

theorem via_LLFG_X (n t : B) (hX0 : X n t) : G n (F (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  have hG3 : G n (F (L (L t))) := law_IG_H n (F (L (L t))) hH3
  exact hG3
#print axioms via_LLFG_X

theorem via_LLFH_H (n t : B) (hH0 : H n t) : H n (F (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_H

theorem via_LLFH_X (n t : B) (hX0 : X n t) : H n (F (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_X

theorem via_LLFH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (F (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_GO

theorem via_LLFH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (F (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_GW

theorem via_LLFH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (F (L (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_MW

theorem via_LLFH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (F (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_GC

theorem via_LLFH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (F (L (L t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (F (L (L t))) := law_FH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLFH_MC

theorem via_LLFM_G (n t : B) (hG0 : G n t) : M n (F (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (F (L (L t))) := law_FM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLFM_G

theorem via_LLFM_H (n t : B) (hH0 : H n t) : M n (F (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hM3 : M n (F (L (L t))) := law_FM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLFM_H

theorem via_LLFM_M (n t : B) (hM0 : M n t) : M n (F (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (F (L (L t))) := law_FM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLFM_M

theorem via_LLFM_X (n t : B) (hX0 : X n t) : M n (F (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hM3 : M n (F (L (L t))) := law_FM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLFM_X

theorem via_LLFR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (F (L (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hR3 : R (F (L (L t))) := law_FR_RE n (L (L t)) hR2 hE2
  exact hR3
#print axioms via_LLFR_MR

theorem via_LLFR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (F (L (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hR3 : R (F (L (L t))) := law_FR_RE n (L (L t)) hR2 hE2
  exact hR3
#print axioms via_LLFR_RE

theorem via_LLFE_nil (n t : B) : E (F (L (L t))) := by
  have hE3 : E (F (L (L t))) := law_FE_nil n (L (L t))
  exact hE3
#print axioms via_LLFE_nil

theorem via_LLFC_H (n t : B) (hH0 : H n t) : C (F (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hE1 : E (L t) := law_LE_nil n t
  have hC1 : C (L t) := law_IC_HE n (L t) hH1 hE1
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLFC_H

theorem via_LLFC_X (n t : B) (hX0 : X n t) : C (F (L (L t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLFC_X

theorem via_LLFC_O (n t : B) (hO0 : O t) : C (F (L (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLFC_O

theorem via_LLFC_W (n t : B) (hW0 : W t) : C (F (L (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLFC_W

theorem via_LLFC_C (n t : B) (hC0 : C t) : C (F (L (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (F (L (L t))) := law_FC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLFC_C

theorem via_LLLG_G (n t : B) (hG0 : G n t) : G n (L (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (L (L (L t))) := law_LM_G n (L (L t)) hG2
  have hG3 : G n (L (L (L t))) := law_IG_M n (L (L (L t))) hM3
  exact hG3
#print axioms via_LLLG_G

theorem via_LLLG_H (n t : B) (hH0 : H n t) : G n (L (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  have hG3 : G n (L (L (L t))) := law_IG_H n (L (L (L t))) hH3
  exact hG3
#print axioms via_LLLG_H

theorem via_LLLG_M (n t : B) (hM0 : M n t) : G n (L (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (L (L (L t))) := law_LM_G n (L (L t)) hG2
  have hG3 : G n (L (L (L t))) := law_IG_M n (L (L (L t))) hM3
  exact hG3
#print axioms via_LLLG_M

theorem via_LLLG_X (n t : B) (hX0 : X n t) : G n (L (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  have hG3 : G n (L (L (L t))) := law_IG_H n (L (L (L t))) hH3
  exact hG3
#print axioms via_LLLG_X

theorem via_LLLH_H (n t : B) (hH0 : H n t) : H n (L (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_H

theorem via_LLLH_X (n t : B) (hX0 : X n t) : H n (L (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_X

theorem via_LLLH_GO (n t : B) (hG0 : G n t) (hO0 : O t) : H n (L (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_GO

theorem via_LLLH_GW (n t : B) (hG0 : G n t) (hW0 : W t) : H n (L (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_GW

theorem via_LLLH_MW (n t : B) (hM0 : M n t) (hW0 : W t) : H n (L (L (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_MW

theorem via_LLLH_GC (n t : B) (hG0 : G n t) (hC0 : C t) : H n (L (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hH1 : H n (L t) := law_IH_MC n (L t) hM1 hC1
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_GC

theorem via_LLLH_MC (n t : B) (hM0 : M n t) (hC0 : C t) : H n (L (L (L t))) := by
  have hH0 : H n t := law_IH_MC n t hM0 hC0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hH3 : H n (L (L (L t))) := law_LH_H n (L (L t)) hH2
  exact hH3
#print axioms via_LLLH_MC

theorem via_LLLM_G (n t : B) (hG0 : G n t) : M n (L (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (L (L (L t))) := law_LM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLLM_G

theorem via_LLLM_H (n t : B) (hH0 : H n t) : M n (L (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hM3 : M n (L (L (L t))) := law_LM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLLM_H

theorem via_LLLM_M (n t : B) (hM0 : M n t) : M n (L (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hM3 : M n (L (L (L t))) := law_LM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLLM_M

theorem via_LLLM_X (n t : B) (hX0 : X n t) : M n (L (L (L t))) := by
  have hH0 : H n t := law_IH_X n t hX0
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hH2 : H n (L (L t)) := law_LH_H n (L t) hH1
  have hG2 : G n (L (L t)) := law_IG_H n (L (L t)) hH2
  have hM3 : M n (L (L (L t))) := law_LM_G n (L (L t)) hG2
  exact hM3
#print axioms via_LLLM_X

theorem via_LLLR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (L (L (L t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hR3 : R (L (L (L t))) := law_LR_RE n (L (L t)) hR2 hE2
  exact hR3
#print axioms via_LLLR_MR

theorem via_LLLR_RE (n t : B) (hR0 : R t) (hE0 : E t) : R (L (L (L t))) := by
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hR3 : R (L (L (L t))) := law_LR_RE n (L (L t)) hR2 hE2
  exact hR3
#print axioms via_LLLR_RE

theorem via_LLLE_nil (n t : B) : E (L (L (L t))) := by
  have hE3 : E (L (L (L t))) := law_LE_nil n (L (L t))
  exact hE3
#print axioms via_LLLE_nil

theorem via_LLLC_H (n t : B) (hH0 : H n t) : C (L (L (L t))) := by
  have hH1 : H n (L t) := law_LH_H n t hH0
  have hE1 : E (L t) := law_LE_nil n t
  have hC1 : C (L t) := law_IC_HE n (L t) hH1 hE1
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLLC_H

theorem via_LLLC_X (n t : B) (hX0 : X n t) : C (L (L (L t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLLC_X

theorem via_LLLC_O (n t : B) (hO0 : O t) : C (L (L (L t))) := by
  have hC1 : C (L t) := law_LC_O n t hO0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLLC_O

theorem via_LLLC_W (n t : B) (hW0 : W t) : C (L (L (L t))) := by
  have hC0 : C t := law_IC_W n t hW0
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLLC_W

theorem via_LLLC_C (n t : B) (hC0 : C t) : C (L (L (L t))) := by
  have hC1 : C (L t) := law_LC_C n t hC0
  have hC2 : C (L (L t)) := law_LC_C n (L t) hC1
  have hC3 : C (L (L (L t))) := law_LC_C n (L (L t)) hC2
  exact hC3
#print axioms via_LLLC_C

theorem via_LLPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hG3 : G n (P (L (L t))) := law_PG_GR n (L (L t)) hG2 hR2
  exact hG3
#print axioms via_LLPG_MR

theorem via_LLPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hG3 : G n (P (L (L t))) := law_PG_GR n (L (L t)) hG2 hR2
  exact hG3
#print axioms via_LLPG_GRE

theorem via_LLPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hG3 : G n (P (L (L t))) := law_PG_GR n (L (L t)) hG2 hR2
  have hR3 : R (P (L (L t))) := law_PR_nil n (L (L t))
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (P (L (L t))) := law_PE_E n (L (L t)) hE2
  have hM3 : M n (P (L (L t))) := law_IM_GRE n (P (L (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LLPM_MR

theorem via_LLPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hM2 : M n (L (L t)) := law_LM_G n (L t) hG1
  have hG2 : G n (L (L t)) := law_IG_M n (L (L t)) hM2
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hE1 : E (L t) := law_LE_nil n t
  have hR2 : R (L (L t)) := law_LR_RE n (L t) hR1 hE1
  have hG3 : G n (P (L (L t))) := law_PG_GR n (L (L t)) hG2 hR2
  have hR3 : R (P (L (L t))) := law_PR_nil n (L (L t))
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (P (L (L t))) := law_PE_E n (L (L t)) hE2
  have hM3 : M n (P (L (L t))) := law_IM_GRE n (P (L (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LLPM_GRE

theorem via_LLPR_nil (n t : B) : R (P (L (L t))) := by
  have hR3 : R (P (L (L t))) := law_PR_nil n (L (L t))
  exact hR3
#print axioms via_LLPR_nil

theorem via_LLPE_nil (n t : B) : E (P (L (L t))) := by
  have hE2 : E (L (L t)) := law_LE_nil n (L t)
  have hE3 : E (P (L (L t))) := law_PE_E n (L (L t)) hE2
  exact hE3
#print axioms via_LLPE_nil

theorem via_LPSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (S (P (L t))) := law_SH_G n (P (L t)) hG2
  have hG3 : G n (S (P (L t))) := law_IG_H n (S (P (L t))) hH3
  exact hG3
#print axioms via_LPSG_MR

theorem via_LPSG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (S (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (S (P (L t))) := law_SH_G n (P (L t)) hG2
  have hG3 : G n (S (P (L t))) := law_IG_H n (S (P (L t))) hH3
  exact hG3
#print axioms via_LPSG_GRE

theorem via_LPSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (S (P (L t))) := law_SH_G n (P (L t)) hG2
  exact hH3
#print axioms via_LPSH_MR

theorem via_LPSH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (S (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (S (P (L t))) := law_SH_G n (P (L t)) hG2
  exact hH3
#print axioms via_LPSH_GRE

theorem via_LPSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  have hX3 : X n (S (P (L t))) := law_SX_M n (P (L t)) hM2
  exact hX3
#print axioms via_LPSX_MR

theorem via_LPSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  have hX3 : X n (S (P (L t))) := law_SX_M n (P (L t)) hM2
  exact hX3
#print axioms via_LPSX_GRE

theorem via_LPSR_nil (n t : B) : R (S (P (L t))) := by
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hR3 : R (S (P (L t))) := law_SR_RE n (P (L t)) hR2 hE2
  exact hR3
#print axioms via_LPSR_nil

theorem via_LPSO_nil (n t : B) : O (S (P (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hO3 : O (S (P (L t))) := law_SO_E n (P (L t)) hE2
  exact hO3
#print axioms via_LPSO_nil

theorem via_LPDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (D (P (L t))) := law_DH_G n (P (L t)) hG2
  have hG3 : G n (D (P (L t))) := law_IG_H n (D (P (L t))) hH3
  exact hG3
#print axioms via_LPDG_MR

theorem via_LPDG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (D (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (D (P (L t))) := law_DH_G n (P (L t)) hG2
  have hG3 : G n (D (P (L t))) := law_IG_H n (D (P (L t))) hH3
  exact hG3
#print axioms via_LPDG_GRE

theorem via_LPDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (D (P (L t))) := law_DH_G n (P (L t)) hG2
  exact hH3
#print axioms via_LPDH_MR

theorem via_LPDH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (D (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (D (P (L t))) := law_DH_G n (P (L t)) hG2
  exact hH3
#print axioms via_LPDH_GRE

theorem via_LPDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  have hM3 : M n (D (P (L t))) := law_DM_M n (P (L t)) hM2
  exact hM3
#print axioms via_LPDM_MR

theorem via_LPDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  have hM3 : M n (D (P (L t))) := law_DM_M n (P (L t)) hM2
  exact hM3
#print axioms via_LPDM_GRE

theorem via_LPDE_nil (n t : B) : E (D (P (L t))) := by
  have hE3 : E (D (P (L t))) := law_DE_nil n (P (L t))
  exact hE3
#print axioms via_LPDE_nil

theorem via_LPDW_nil (n t : B) : W (D (P (L t))) := by
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hW3 : W (D (P (L t))) := law_DW_RE n (P (L t)) hR2 hE2
  exact hW3
#print axioms via_LPDW_nil

theorem via_LPDC_nil (n t : B) : C (D (P (L t))) := by
  have hC3 : C (D (P (L t))) := law_DC_nil n (P (L t))
  exact hC3
#print axioms via_LPDC_nil

theorem via_LPQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (Q (P (L t))) := law_QH_G n (P (L t)) hG2
  have hG3 : G n (Q (P (L t))) := law_IG_H n (Q (P (L t))) hH3
  exact hG3
#print axioms via_LPQG_MR

theorem via_LPQG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (Q (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (Q (P (L t))) := law_QH_G n (P (L t)) hG2
  have hG3 : G n (Q (P (L t))) := law_IG_H n (Q (P (L t))) hH3
  exact hG3
#print axioms via_LPQG_GRE

theorem via_LPQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (Q (P (L t))) := law_QH_G n (P (L t)) hG2
  exact hH3
#print axioms via_LPQH_MR

theorem via_LPQH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (Q (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hH3 : H n (Q (P (L t))) := law_QH_G n (P (L t)) hG2
  exact hH3
#print axioms via_LPQH_GRE

theorem via_LPQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (L t))) := law_QM_M n (P (L t)) hM2
  exact hM3
#print axioms via_LPQM_MR

theorem via_LPQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hM2 : M n (P (L t)) := law_IM_GRE n (P (L t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (L t))) := law_QM_M n (P (L t)) hM2
  exact hM3
#print axioms via_LPQM_GRE

theorem via_LPQE_nil (n t : B) : E (Q (P (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hE3 : E (Q (P (L t))) := law_QE_E n (P (L t)) hE2
  exact hE3
#print axioms via_LPQE_nil

theorem via_LPQW_nil (n t : B) : W (Q (P (L t))) := by
  have hW3 : W (Q (P (L t))) := law_QW_nil n (P (L t))
  exact hW3
#print axioms via_LPQW_nil

theorem via_LPQC_nil (n t : B) : C (Q (P (L t))) := by
  have hW3 : W (Q (P (L t))) := law_QW_nil n (P (L t))
  have hC3 : C (Q (P (L t))) := law_IC_W n (Q (P (L t))) hW3
  exact hC3
#print axioms via_LPQC_nil

theorem via_LPFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (F (P (L t))) := law_FM_G n (P (L t)) hG2
  have hG3 : G n (F (P (L t))) := law_IG_M n (F (P (L t))) hM3
  exact hG3
#print axioms via_LPFG_MR

theorem via_LPFG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (F (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (F (P (L t))) := law_FM_G n (P (L t)) hG2
  have hG3 : G n (F (P (L t))) := law_IG_M n (F (P (L t))) hM3
  exact hG3
#print axioms via_LPFG_GRE

theorem via_LPFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (F (P (L t))) := law_FM_G n (P (L t)) hG2
  exact hM3
#print axioms via_LPFM_MR

theorem via_LPFM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (F (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (F (P (L t))) := law_FM_G n (P (L t)) hG2
  exact hM3
#print axioms via_LPFM_GRE

theorem via_LPFR_nil (n t : B) : R (F (P (L t))) := by
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hR3 : R (F (P (L t))) := law_FR_RE n (P (L t)) hR2 hE2
  exact hR3
#print axioms via_LPFR_nil

theorem via_LPFE_nil (n t : B) : E (F (P (L t))) := by
  have hE3 : E (F (P (L t))) := law_FE_nil n (P (L t))
  exact hE3
#print axioms via_LPFE_nil

theorem via_LPLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (L (P (L t))) := law_LM_G n (P (L t)) hG2
  have hG3 : G n (L (P (L t))) := law_IG_M n (L (P (L t))) hM3
  exact hG3
#print axioms via_LPLG_MR

theorem via_LPLG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (L (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (L (P (L t))) := law_LM_G n (P (L t)) hG2
  have hG3 : G n (L (P (L t))) := law_IG_M n (L (P (L t))) hM3
  exact hG3
#print axioms via_LPLG_GRE

theorem via_LPLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (L (P (L t))) := law_LM_G n (P (L t)) hG2
  exact hM3
#print axioms via_LPLM_MR

theorem via_LPLM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (L (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hM3 : M n (L (P (L t))) := law_LM_G n (P (L t)) hG2
  exact hM3
#print axioms via_LPLM_GRE

theorem via_LPLR_nil (n t : B) : R (L (P (L t))) := by
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hR3 : R (L (P (L t))) := law_LR_RE n (P (L t)) hR2 hE2
  exact hR3
#print axioms via_LPLR_nil

theorem via_LPLE_nil (n t : B) : E (L (P (L t))) := by
  have hE3 : E (L (P (L t))) := law_LE_nil n (P (L t))
  exact hE3
#print axioms via_LPLE_nil

theorem via_LPPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hG3 : G n (P (P (L t))) := law_PG_GR n (P (L t)) hG2 hR2
  exact hG3
#print axioms via_LPPG_MR

theorem via_LPPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hG3 : G n (P (P (L t))) := law_PG_GR n (P (L t)) hG2 hR2
  exact hG3
#print axioms via_LPPG_GRE

theorem via_LPPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (P (L t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hE0 : E t := law_IE_M n t hM0
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hG3 : G n (P (P (L t))) := law_PG_GR n (P (L t)) hG2 hR2
  have hR3 : R (P (P (L t))) := law_PR_nil n (P (L t))
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hE3 : E (P (P (L t))) := law_PE_E n (P (L t)) hE2
  have hM3 : M n (P (P (L t))) := law_IM_GRE n (P (P (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LPPM_MR

theorem via_LPPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (P (L t))) := by
  have hM1 : M n (L t) := law_LM_G n t hG0
  have hG1 : G n (L t) := law_IG_M n (L t) hM1
  have hR1 : R (L t) := law_LR_RE n t hR0 hE0
  have hG2 : G n (P (L t)) := law_PG_GR n (L t) hG1 hR1
  have hR2 : R (P (L t)) := law_PR_nil n (L t)
  have hG3 : G n (P (P (L t))) := law_PG_GR n (P (L t)) hG2 hR2
  have hR3 : R (P (P (L t))) := law_PR_nil n (P (L t))
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hE3 : E (P (P (L t))) := law_PE_E n (P (L t)) hE2
  have hM3 : M n (P (P (L t))) := law_IM_GRE n (P (P (L t))) hG3 hR3 hE3
  exact hM3
#print axioms via_LPPM_GRE

theorem via_LPPR_nil (n t : B) : R (P (P (L t))) := by
  have hR3 : R (P (P (L t))) := law_PR_nil n (P (L t))
  exact hR3
#print axioms via_LPPR_nil

theorem via_LPPE_nil (n t : B) : E (P (P (L t))) := by
  have hE1 : E (L t) := law_LE_nil n t
  have hE2 : E (P (L t)) := law_PE_E n (L t) hE1
  have hE3 : E (P (P (L t))) := law_PE_E n (P (L t)) hE2
  exact hE3
#print axioms via_LPPE_nil

theorem via_PSSG_X (n t : B) (hX0 : X n t) : G n (S (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  have hG3 : G n (S (S (P t))) := law_IG_H n (S (S (P t))) hH3
  exact hG3
#print axioms via_PSSG_X

theorem via_PSSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  have hG3 : G n (S (S (P t))) := law_IG_H n (S (S (P t))) hH3
  exact hG3
#print axioms via_PSSG_GR

theorem via_PSSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  have hG3 : G n (S (S (P t))) := law_IG_H n (S (S (P t))) hH3
  exact hG3
#print axioms via_PSSG_HR

theorem via_PSSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  have hG3 : G n (S (S (P t))) := law_IG_H n (S (S (P t))) hH3
  exact hG3
#print axioms via_PSSG_MR

theorem via_PSSH_X (n t : B) (hX0 : X n t) : H n (S (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSSH_X

theorem via_PSSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSSH_GR

theorem via_PSSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSSH_HR

theorem via_PSSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (S (S (P t))) := law_SH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSSH_MR

theorem via_PSSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (S (S (P t))) := add_SSM_GRE n (P t) hG1 hR1 hE1
  exact hM3
#print axioms via_PSSM_MR

theorem via_PSSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (S (S (P t))) := add_SSM_GRE n (P t) hG1 hR1 hE1
  exact hM3
#print axioms via_PSSM_GRE

theorem via_PSSE_M (n t : B) (hM0 : M n t) : E (S (S (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hE3 : E (S (S (P t))) := law_SE_O n (S (P t)) hO2
  exact hE3
#print axioms via_PSSE_M

theorem via_PSSE_E (n t : B) (hE0 : E t) : E (S (S (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hE3 : E (S (S (P t))) := law_SE_O n (S (P t)) hO2
  exact hE3
#print axioms via_PSSE_E

theorem via_PSSO_X (n t : B) (hX0 : X n t) : O (S (S (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hO3 : O (S (S (P t))) := law_SO_E n (S (P t)) hE2
  exact hO3
#print axioms via_PSSO_X

theorem via_PSSO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (S (S (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hO3 : O (S (S (P t))) := law_SO_E n (S (P t)) hE2
  exact hO3
#print axioms via_PSSO_HR

theorem via_PSSO_O (n t : B) (hO0 : O t) : O (S (S (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hO3 : O (S (S (P t))) := law_SO_E n (S (P t)) hE2
  exact hO3
#print axioms via_PSSO_O

theorem via_PSSW_M (n t : B) (hM0 : M n t) : W (S (S (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hW3 : W (S (S (P t))) := add_SSW_RE n (P t) hR1 hE1
  exact hW3
#print axioms via_PSSW_M

theorem via_PSSW_E (n t : B) (hE0 : E t) : W (S (S (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hW3 : W (S (S (P t))) := add_SSW_RE n (P t) hR1 hE1
  exact hW3
#print axioms via_PSSW_E

theorem via_PSSC_M (n t : B) (hM0 : M n t) : C (S (S (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hC3 : C (S (S (P t))) := law_SC_O n (S (P t)) hO2
  exact hC3
#print axioms via_PSSC_M

theorem via_PSSC_E (n t : B) (hE0 : E t) : C (S (S (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hC3 : C (S (S (P t))) := law_SC_O n (S (P t)) hO2
  exact hC3
#print axioms via_PSSC_E

theorem via_PSDG_X (n t : B) (hX0 : X n t) : G n (D (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  have hG3 : G n (D (S (P t))) := law_IG_H n (D (S (P t))) hH3
  exact hG3
#print axioms via_PSDG_X

theorem via_PSDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  have hG3 : G n (D (S (P t))) := law_IG_H n (D (S (P t))) hH3
  exact hG3
#print axioms via_PSDG_GR

theorem via_PSDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  have hG3 : G n (D (S (P t))) := law_IG_H n (D (S (P t))) hH3
  exact hG3
#print axioms via_PSDG_HR

theorem via_PSDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  have hG3 : G n (D (S (P t))) := law_IG_H n (D (S (P t))) hH3
  exact hG3
#print axioms via_PSDG_MR

theorem via_PSDH_X (n t : B) (hX0 : X n t) : H n (D (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSDH_X

theorem via_PSDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSDH_GR

theorem via_PSDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSDH_HR

theorem via_PSDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (D (S (P t))) := law_DH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSDH_MR

theorem via_PSDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (D (S (P t))) := add_SDM_GRE n (P t) hG1 hR1 hE1
  exact hM3
#print axioms via_PSDM_MR

theorem via_PSDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (D (S (P t))) := add_SDM_GRE n (P t) hG1 hR1 hE1
  exact hM3
#print axioms via_PSDM_GRE

theorem via_PSDE_nil (n t : B) : E (D (S (P t))) := by
  have hE3 : E (D (S (P t))) := law_DE_nil n (S (P t))
  exact hE3
#print axioms via_PSDE_nil

theorem via_PSDC_nil (n t : B) : C (D (S (P t))) := by
  have hC3 : C (D (S (P t))) := law_DC_nil n (S (P t))
  exact hC3
#print axioms via_PSDC_nil

theorem via_PSQG_X (n t : B) (hX0 : X n t) : G n (Q (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  have hG3 : G n (Q (S (P t))) := law_IG_H n (Q (S (P t))) hH3
  exact hG3
#print axioms via_PSQG_X

theorem via_PSQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  have hG3 : G n (Q (S (P t))) := law_IG_H n (Q (S (P t))) hH3
  exact hG3
#print axioms via_PSQG_GR

theorem via_PSQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  have hG3 : G n (Q (S (P t))) := law_IG_H n (Q (S (P t))) hH3
  exact hG3
#print axioms via_PSQG_HR

theorem via_PSQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  have hG3 : G n (Q (S (P t))) := law_IG_H n (Q (S (P t))) hH3
  exact hG3
#print axioms via_PSQG_MR

theorem via_PSQH_X (n t : B) (hX0 : X n t) : H n (Q (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSQH_X

theorem via_PSQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSQH_GR

theorem via_PSQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSQH_HR

theorem via_PSQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hH3 : H n (Q (S (P t))) := law_QH_G n (S (P t)) hG2
  exact hH3
#print axioms via_PSQH_MR

theorem via_PSQX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (Q (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  have hX3 : X n (Q (S (P t))) := law_QX_X n (S (P t)) hX2
  exact hX3
#print axioms via_PSQX_MR

theorem via_PSQX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (Q (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  have hX3 : X n (Q (S (P t))) := law_QX_X n (S (P t)) hX2
  exact hX3
#print axioms via_PSQX_GRE

theorem via_PSQE_X (n t : B) (hX0 : X n t) : E (Q (S (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hE3 : E (Q (S (P t))) := law_QE_E n (S (P t)) hE2
  exact hE3
#print axioms via_PSQE_X

theorem via_PSQE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (Q (S (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hE3 : E (Q (S (P t))) := law_QE_E n (S (P t)) hE2
  exact hE3
#print axioms via_PSQE_HR

theorem via_PSQE_O (n t : B) (hO0 : O t) : E (Q (S (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hE3 : E (Q (S (P t))) := law_QE_E n (S (P t)) hE2
  exact hE3
#print axioms via_PSQE_O

theorem via_PSQO_M (n t : B) (hM0 : M n t) : O (Q (S (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hO3 : O (Q (S (P t))) := law_QO_O n (S (P t)) hO2
  exact hO3
#print axioms via_PSQO_M

theorem via_PSQO_E (n t : B) (hE0 : E t) : O (Q (S (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hO3 : O (Q (S (P t))) := law_QO_O n (S (P t)) hO2
  exact hO3
#print axioms via_PSQO_E

theorem via_PSQW_nil (n t : B) : W (Q (S (P t))) := by
  have hW3 : W (Q (S (P t))) := law_QW_nil n (S (P t))
  exact hW3
#print axioms via_PSQW_nil

theorem via_PSQC_nil (n t : B) : C (Q (S (P t))) := by
  have hW3 : W (Q (S (P t))) := law_QW_nil n (S (P t))
  have hC3 : C (Q (S (P t))) := law_IC_W n (Q (S (P t))) hW3
  exact hC3
#print axioms via_PSQC_nil

theorem via_PSFG_X (n t : B) (hX0 : X n t) : G n (F (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  have hG3 : G n (F (S (P t))) := law_IG_H n (F (S (P t))) hH3
  exact hG3
#print axioms via_PSFG_X

theorem via_PSFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  have hG3 : G n (F (S (P t))) := law_IG_H n (F (S (P t))) hH3
  exact hG3
#print axioms via_PSFG_GR

theorem via_PSFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  have hG3 : G n (F (S (P t))) := law_IG_H n (F (S (P t))) hH3
  exact hG3
#print axioms via_PSFG_HR

theorem via_PSFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  have hG3 : G n (F (S (P t))) := law_IG_H n (F (S (P t))) hH3
  exact hG3
#print axioms via_PSFG_MR

theorem via_PSFH_X (n t : B) (hX0 : X n t) : H n (F (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSFH_X

theorem via_PSFH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (F (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSFH_GR

theorem via_PSFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSFH_HR

theorem via_PSFH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (F (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (F (S (P t))) := law_FH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSFH_MR

theorem via_PSFM_X (n t : B) (hX0 : X n t) : M n (F (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (F (S (P t))) := law_FM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSFM_X

theorem via_PSFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (F (S (P t))) := law_FM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSFM_GR

theorem via_PSFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (F (S (P t))) := law_FM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSFM_HR

theorem via_PSFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (F (S (P t))) := law_FM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSFM_MR

theorem via_PSFE_nil (n t : B) : E (F (S (P t))) := by
  have hE3 : E (F (S (P t))) := law_FE_nil n (S (P t))
  exact hE3
#print axioms via_PSFE_nil

theorem via_PSFC_nil (n t : B) : C (F (S (P t))) := by
  have hC3 : C (F (S (P t))) := add_SFC_nil n (P t)
  exact hC3
#print axioms via_PSFC_nil

theorem via_PSLG_X (n t : B) (hX0 : X n t) : G n (L (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  have hG3 : G n (L (S (P t))) := law_IG_H n (L (S (P t))) hH3
  exact hG3
#print axioms via_PSLG_X

theorem via_PSLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  have hG3 : G n (L (S (P t))) := law_IG_H n (L (S (P t))) hH3
  exact hG3
#print axioms via_PSLG_GR

theorem via_PSLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  have hG3 : G n (L (S (P t))) := law_IG_H n (L (S (P t))) hH3
  exact hG3
#print axioms via_PSLG_HR

theorem via_PSLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  have hG3 : G n (L (S (P t))) := law_IG_H n (L (S (P t))) hH3
  exact hG3
#print axioms via_PSLG_MR

theorem via_PSLH_X (n t : B) (hX0 : X n t) : H n (L (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSLH_X

theorem via_PSLH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (L (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSLH_GR

theorem via_PSLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSLH_HR

theorem via_PSLH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (L (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hH3 : H n (L (S (P t))) := law_LH_H n (S (P t)) hH2
  exact hH3
#print axioms via_PSLH_MR

theorem via_PSLM_X (n t : B) (hX0 : X n t) : M n (L (S (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (L (S (P t))) := law_LM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSLM_X

theorem via_PSLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (L (S (P t))) := law_LM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSLM_GR

theorem via_PSLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (S (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (L (S (P t))) := law_LM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSLM_HR

theorem via_PSLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hM3 : M n (L (S (P t))) := law_LM_G n (S (P t)) hG2
  exact hM3
#print axioms via_PSLM_MR

theorem via_PSLE_nil (n t : B) : E (L (S (P t))) := by
  have hE3 : E (L (S (P t))) := law_LE_nil n (S (P t))
  exact hE3
#print axioms via_PSLE_nil

theorem via_PSLC_nil (n t : B) : C (L (S (P t))) := by
  have hC3 : C (L (S (P t))) := add_SLC_nil n (P t)
  exact hC3
#print axioms via_PSLC_nil

theorem via_PSPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (S (P t)) := law_SR_RE n (P t) hR1 hE1
  have hG3 : G n (P (S (P t))) := law_PG_GR n (S (P t)) hG2 hR2
  exact hG3
#print axioms via_PSPG_MR

theorem via_PSPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (S (P t)) := law_SH_G n (P t) hG1
  have hG2 : G n (S (P t)) := law_IG_H n (S (P t)) hH2
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (S (P t)) := law_SR_RE n (P t) hR1 hE1
  have hG3 : G n (P (S (P t))) := law_PG_GR n (S (P t)) hG2 hR2
  exact hG3
#print axioms via_PSPG_GRE

theorem via_PSPH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (P (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  have hH3 : H n (P (S (P t))) := law_PH_X n (S (P t)) hX2
  exact hH3
#print axioms via_PSPH_MR

theorem via_PSPH_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : H n (P (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  have hH3 : H n (P (S (P t))) := law_PH_X n (S (P t)) hX2
  exact hH3
#print axioms via_PSPH_GRE

theorem via_PSPX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (P (S (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  have hH3 : H n (P (S (P t))) := law_PH_X n (S (P t)) hX2
  have hR3 : R (P (S (P t))) := law_PR_nil n (S (P t))
  have hX3 : X n (P (S (P t))) := law_IX_HR n (P (S (P t))) hH3 hR3
  exact hX3
#print axioms via_PSPX_MR

theorem via_PSPX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (P (S (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hX2 : X n (S (P t)) := law_SX_M n (P t) hM1
  have hH3 : H n (P (S (P t))) := law_PH_X n (S (P t)) hX2
  have hR3 : R (P (S (P t))) := law_PR_nil n (S (P t))
  have hX3 : X n (P (S (P t))) := law_IX_HR n (P (S (P t))) hH3 hR3
  exact hX3
#print axioms via_PSPX_GRE

theorem via_PSPR_nil (n t : B) : R (P (S (P t))) := by
  have hR3 : R (P (S (P t))) := law_PR_nil n (S (P t))
  exact hR3
#print axioms via_PSPR_nil

theorem via_PSPE_X (n t : B) (hX0 : X n t) : E (P (S (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hE3 : E (P (S (P t))) := law_PE_E n (S (P t)) hE2
  exact hE3
#print axioms via_PSPE_X

theorem via_PSPE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (P (S (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hE3 : E (P (S (P t))) := law_PE_E n (S (P t)) hE2
  exact hE3
#print axioms via_PSPE_HR

theorem via_PSPE_O (n t : B) (hO0 : O t) : E (P (S (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hE2 : E (S (P t)) := law_SE_O n (P t) hO1
  have hE3 : E (P (S (P t))) := law_PE_E n (S (P t)) hE2
  exact hE3
#print axioms via_PSPE_O

theorem via_PSPO_M (n t : B) (hM0 : M n t) : O (P (S (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hO3 : O (P (S (P t))) := law_PO_O n (S (P t)) hO2
  exact hO3
#print axioms via_PSPO_M

theorem via_PSPO_E (n t : B) (hE0 : E t) : O (P (S (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hO2 : O (S (P t)) := law_SO_E n (P t) hE1
  have hO3 : O (P (S (P t))) := law_PO_O n (S (P t)) hO2
  exact hO3
#print axioms via_PSPO_E

theorem via_PDSG_X (n t : B) (hX0 : X n t) : G n (S (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  have hG3 : G n (S (D (P t))) := law_IG_H n (S (D (P t))) hH3
  exact hG3
#print axioms via_PDSG_X

theorem via_PDSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  have hG3 : G n (S (D (P t))) := law_IG_H n (S (D (P t))) hH3
  exact hG3
#print axioms via_PDSG_GR

theorem via_PDSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  have hG3 : G n (S (D (P t))) := law_IG_H n (S (D (P t))) hH3
  exact hG3
#print axioms via_PDSG_HR

theorem via_PDSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  have hG3 : G n (S (D (P t))) := law_IG_H n (S (D (P t))) hH3
  exact hG3
#print axioms via_PDSG_MR

theorem via_PDSH_X (n t : B) (hX0 : X n t) : H n (S (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDSH_X

theorem via_PDSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDSH_GR

theorem via_PDSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDSH_HR

theorem via_PDSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (S (D (P t))) := law_SH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDSH_MR

theorem via_PDSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  have hX3 : X n (S (D (P t))) := law_SX_M n (D (P t)) hM2
  exact hX3
#print axioms via_PDSX_MR

theorem via_PDSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  have hX3 : X n (S (D (P t))) := law_SX_M n (D (P t)) hM2
  exact hX3
#print axioms via_PDSX_GRE

theorem via_PDSR_M (n t : B) (hM0 : M n t) : R (S (D (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR3 : R (S (D (P t))) := add_DSR_RE n (P t) hR1 hE1
  exact hR3
#print axioms via_PDSR_M

theorem via_PDSR_E (n t : B) (hE0 : E t) : R (S (D (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR3 : R (S (D (P t))) := add_DSR_RE n (P t) hR1 hE1
  exact hR3
#print axioms via_PDSR_E

theorem via_PDSO_nil (n t : B) : O (S (D (P t))) := by
  have hE2 : E (D (P t)) := law_DE_nil n (P t)
  have hO3 : O (S (D (P t))) := law_SO_E n (D (P t)) hE2
  exact hO3
#print axioms via_PDSO_nil

theorem via_PDDG_X (n t : B) (hX0 : X n t) : G n (D (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  have hG3 : G n (D (D (P t))) := law_IG_H n (D (D (P t))) hH3
  exact hG3
#print axioms via_PDDG_X

theorem via_PDDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  have hG3 : G n (D (D (P t))) := law_IG_H n (D (D (P t))) hH3
  exact hG3
#print axioms via_PDDG_GR

theorem via_PDDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  have hG3 : G n (D (D (P t))) := law_IG_H n (D (D (P t))) hH3
  exact hG3
#print axioms via_PDDG_HR

theorem via_PDDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  have hG3 : G n (D (D (P t))) := law_IG_H n (D (D (P t))) hH3
  exact hG3
#print axioms via_PDDG_MR

theorem via_PDDH_X (n t : B) (hX0 : X n t) : H n (D (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDDH_X

theorem via_PDDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDDH_GR

theorem via_PDDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDDH_HR

theorem via_PDDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (D (D (P t))) := law_DH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDDH_MR

theorem via_PDDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  have hM3 : M n (D (D (P t))) := law_DM_M n (D (P t)) hM2
  exact hM3
#print axioms via_PDDM_MR

theorem via_PDDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  have hM3 : M n (D (D (P t))) := law_DM_M n (D (P t)) hM2
  exact hM3
#print axioms via_PDDM_GRE

theorem via_PDDE_nil (n t : B) : E (D (D (P t))) := by
  have hE3 : E (D (D (P t))) := law_DE_nil n (D (P t))
  exact hE3
#print axioms via_PDDE_nil

theorem via_PDDC_nil (n t : B) : C (D (D (P t))) := by
  have hC3 : C (D (D (P t))) := law_DC_nil n (D (P t))
  exact hC3
#print axioms via_PDDC_nil

theorem via_PDQG_X (n t : B) (hX0 : X n t) : G n (Q (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  have hG3 : G n (Q (D (P t))) := law_IG_H n (Q (D (P t))) hH3
  exact hG3
#print axioms via_PDQG_X

theorem via_PDQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  have hG3 : G n (Q (D (P t))) := law_IG_H n (Q (D (P t))) hH3
  exact hG3
#print axioms via_PDQG_GR

theorem via_PDQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  have hG3 : G n (Q (D (P t))) := law_IG_H n (Q (D (P t))) hH3
  exact hG3
#print axioms via_PDQG_HR

theorem via_PDQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  have hG3 : G n (Q (D (P t))) := law_IG_H n (Q (D (P t))) hH3
  exact hG3
#print axioms via_PDQG_MR

theorem via_PDQH_X (n t : B) (hX0 : X n t) : H n (Q (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDQH_X

theorem via_PDQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDQH_GR

theorem via_PDQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDQH_HR

theorem via_PDQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hH3 : H n (Q (D (P t))) := law_QH_G n (D (P t)) hG2
  exact hH3
#print axioms via_PDQH_MR

theorem via_PDQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  have hM3 : M n (Q (D (P t))) := law_QM_M n (D (P t)) hM2
  exact hM3
#print axioms via_PDQM_MR

theorem via_PDQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (D (P t)) := law_DM_M n (P t) hM1
  have hM3 : M n (Q (D (P t))) := law_QM_M n (D (P t)) hM2
  exact hM3
#print axioms via_PDQM_GRE

theorem via_PDQE_nil (n t : B) : E (Q (D (P t))) := by
  have hE2 : E (D (P t)) := law_DE_nil n (P t)
  have hE3 : E (Q (D (P t))) := law_QE_E n (D (P t)) hE2
  exact hE3
#print axioms via_PDQE_nil

theorem via_PDQW_nil (n t : B) : W (Q (D (P t))) := by
  have hW3 : W (Q (D (P t))) := law_QW_nil n (D (P t))
  exact hW3
#print axioms via_PDQW_nil

theorem via_PDQC_nil (n t : B) : C (Q (D (P t))) := by
  have hW3 : W (Q (D (P t))) := law_QW_nil n (D (P t))
  have hC3 : C (Q (D (P t))) := law_IC_W n (Q (D (P t))) hW3
  exact hC3
#print axioms via_PDQC_nil

theorem via_PDFG_X (n t : B) (hX0 : X n t) : G n (F (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  have hG3 : G n (F (D (P t))) := law_IG_H n (F (D (P t))) hH3
  exact hG3
#print axioms via_PDFG_X

theorem via_PDFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  have hG3 : G n (F (D (P t))) := law_IG_H n (F (D (P t))) hH3
  exact hG3
#print axioms via_PDFG_GR

theorem via_PDFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  have hG3 : G n (F (D (P t))) := law_IG_H n (F (D (P t))) hH3
  exact hG3
#print axioms via_PDFG_HR

theorem via_PDFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  have hG3 : G n (F (D (P t))) := law_IG_H n (F (D (P t))) hH3
  exact hG3
#print axioms via_PDFG_MR

theorem via_PDFH_X (n t : B) (hX0 : X n t) : H n (F (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDFH_X

theorem via_PDFH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (F (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDFH_GR

theorem via_PDFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDFH_HR

theorem via_PDFH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (F (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (F (D (P t))) := law_FH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDFH_MR

theorem via_PDFM_X (n t : B) (hX0 : X n t) : M n (F (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (F (D (P t))) := law_FM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDFM_X

theorem via_PDFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (F (D (P t))) := law_FM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDFM_GR

theorem via_PDFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (F (D (P t))) := law_FM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDFM_HR

theorem via_PDFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (F (D (P t))) := law_FM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDFM_MR

theorem via_PDFE_nil (n t : B) : E (F (D (P t))) := by
  have hE3 : E (F (D (P t))) := law_FE_nil n (D (P t))
  exact hE3
#print axioms via_PDFE_nil

theorem via_PDFC_nil (n t : B) : C (F (D (P t))) := by
  have hC2 : C (D (P t)) := law_DC_nil n (P t)
  have hC3 : C (F (D (P t))) := law_FC_C n (D (P t)) hC2
  exact hC3
#print axioms via_PDFC_nil

theorem via_PDLG_X (n t : B) (hX0 : X n t) : G n (L (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  have hG3 : G n (L (D (P t))) := law_IG_H n (L (D (P t))) hH3
  exact hG3
#print axioms via_PDLG_X

theorem via_PDLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  have hG3 : G n (L (D (P t))) := law_IG_H n (L (D (P t))) hH3
  exact hG3
#print axioms via_PDLG_GR

theorem via_PDLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  have hG3 : G n (L (D (P t))) := law_IG_H n (L (D (P t))) hH3
  exact hG3
#print axioms via_PDLG_HR

theorem via_PDLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  have hG3 : G n (L (D (P t))) := law_IG_H n (L (D (P t))) hH3
  exact hG3
#print axioms via_PDLG_MR

theorem via_PDLH_X (n t : B) (hX0 : X n t) : H n (L (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDLH_X

theorem via_PDLH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (L (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDLH_GR

theorem via_PDLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDLH_HR

theorem via_PDLH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (L (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hH3 : H n (L (D (P t))) := law_LH_H n (D (P t)) hH2
  exact hH3
#print axioms via_PDLH_MR

theorem via_PDLM_X (n t : B) (hX0 : X n t) : M n (L (D (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (L (D (P t))) := law_LM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDLM_X

theorem via_PDLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (L (D (P t))) := law_LM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDLM_GR

theorem via_PDLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (D (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (L (D (P t))) := law_LM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDLM_HR

theorem via_PDLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (D (P t)) := law_DH_G n (P t) hG1
  have hG2 : G n (D (P t)) := law_IG_H n (D (P t)) hH2
  have hM3 : M n (L (D (P t))) := law_LM_G n (D (P t)) hG2
  exact hM3
#print axioms via_PDLM_MR

theorem via_PDLE_nil (n t : B) : E (L (D (P t))) := by
  have hE3 : E (L (D (P t))) := law_LE_nil n (D (P t))
  exact hE3
#print axioms via_PDLE_nil

theorem via_PDLC_nil (n t : B) : C (L (D (P t))) := by
  have hC2 : C (D (P t)) := law_DC_nil n (P t)
  have hC3 : C (L (D (P t))) := law_LC_C n (D (P t)) hC2
  exact hC3
#print axioms via_PDLC_nil

theorem via_PDPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (P (D (P t))) := add_DPM_GRE n (P t) hG1 hR1 hE1
  have hG3 : G n (P (D (P t))) := law_IG_M n (P (D (P t))) hM3
  exact hG3
#print axioms via_PDPG_MR

theorem via_PDPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (P (D (P t))) := add_DPM_GRE n (P t) hG1 hR1 hE1
  have hG3 : G n (P (D (P t))) := law_IG_M n (P (D (P t))) hM3
  exact hG3
#print axioms via_PDPG_GRE

theorem via_PDPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (D (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (P (D (P t))) := add_DPM_GRE n (P t) hG1 hR1 hE1
  exact hM3
#print axioms via_PDPM_MR

theorem via_PDPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM3 : M n (P (D (P t))) := add_DPM_GRE n (P t) hG1 hR1 hE1
  exact hM3
#print axioms via_PDPM_GRE

theorem via_PDPR_nil (n t : B) : R (P (D (P t))) := by
  have hR3 : R (P (D (P t))) := law_PR_nil n (D (P t))
  exact hR3
#print axioms via_PDPR_nil

theorem via_PDPE_nil (n t : B) : E (P (D (P t))) := by
  have hE2 : E (D (P t)) := law_DE_nil n (P t)
  have hE3 : E (P (D (P t))) := law_PE_E n (D (P t)) hE2
  exact hE3
#print axioms via_PDPE_nil

theorem via_PQSG_X (n t : B) (hX0 : X n t) : G n (S (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  have hG3 : G n (S (Q (P t))) := law_IG_H n (S (Q (P t))) hH3
  exact hG3
#print axioms via_PQSG_X

theorem via_PQSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  have hG3 : G n (S (Q (P t))) := law_IG_H n (S (Q (P t))) hH3
  exact hG3
#print axioms via_PQSG_GR

theorem via_PQSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  have hG3 : G n (S (Q (P t))) := law_IG_H n (S (Q (P t))) hH3
  exact hG3
#print axioms via_PQSG_HR

theorem via_PQSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  have hG3 : G n (S (Q (P t))) := law_IG_H n (S (Q (P t))) hH3
  exact hG3
#print axioms via_PQSG_MR

theorem via_PQSH_X (n t : B) (hX0 : X n t) : H n (S (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQSH_X

theorem via_PQSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQSH_GR

theorem via_PQSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQSH_HR

theorem via_PQSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (S (Q (P t))) := law_SH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQSH_MR

theorem via_PQSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  have hX3 : X n (S (Q (P t))) := law_SX_M n (Q (P t)) hM2
  exact hX3
#print axioms via_PQSX_MR

theorem via_PQSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  have hX3 : X n (S (Q (P t))) := law_SX_M n (Q (P t)) hM2
  exact hX3
#print axioms via_PQSX_GRE

theorem via_PQSR_M (n t : B) (hM0 : M n t) : R (S (Q (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR3 : R (S (Q (P t))) := add_QSR_RE n (P t) hR1 hE1
  exact hR3
#print axioms via_PQSR_M

theorem via_PQSR_E (n t : B) (hE0 : E t) : R (S (Q (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR3 : R (S (Q (P t))) := add_QSR_RE n (P t) hR1 hE1
  exact hR3
#print axioms via_PQSR_E

theorem via_PQSE_X (n t : B) (hX0 : X n t) : E (S (Q (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hE3 : E (S (Q (P t))) := law_SE_O n (Q (P t)) hO2
  exact hE3
#print axioms via_PQSE_X

theorem via_PQSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hE3 : E (S (Q (P t))) := law_SE_O n (Q (P t)) hO2
  exact hE3
#print axioms via_PQSE_HR

theorem via_PQSE_O (n t : B) (hO0 : O t) : E (S (Q (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hE3 : E (S (Q (P t))) := law_SE_O n (Q (P t)) hO2
  exact hE3
#print axioms via_PQSE_O

theorem via_PQSO_M (n t : B) (hM0 : M n t) : O (S (Q (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hO3 : O (S (Q (P t))) := law_SO_E n (Q (P t)) hE2
  exact hO3
#print axioms via_PQSO_M

theorem via_PQSO_E (n t : B) (hE0 : E t) : O (S (Q (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hO3 : O (S (Q (P t))) := law_SO_E n (Q (P t)) hE2
  exact hO3
#print axioms via_PQSO_E

theorem via_PQSC_X (n t : B) (hX0 : X n t) : C (S (Q (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hC3 : C (S (Q (P t))) := law_SC_O n (Q (P t)) hO2
  exact hC3
#print axioms via_PQSC_X

theorem via_PQSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hC3 : C (S (Q (P t))) := law_SC_O n (Q (P t)) hO2
  exact hC3
#print axioms via_PQSC_HR

theorem via_PQSC_O (n t : B) (hO0 : O t) : C (S (Q (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hC3 : C (S (Q (P t))) := law_SC_O n (Q (P t)) hO2
  exact hC3
#print axioms via_PQSC_O

theorem via_PQDG_X (n t : B) (hX0 : X n t) : G n (D (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  have hG3 : G n (D (Q (P t))) := law_IG_H n (D (Q (P t))) hH3
  exact hG3
#print axioms via_PQDG_X

theorem via_PQDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  have hG3 : G n (D (Q (P t))) := law_IG_H n (D (Q (P t))) hH3
  exact hG3
#print axioms via_PQDG_GR

theorem via_PQDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  have hG3 : G n (D (Q (P t))) := law_IG_H n (D (Q (P t))) hH3
  exact hG3
#print axioms via_PQDG_HR

theorem via_PQDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  have hG3 : G n (D (Q (P t))) := law_IG_H n (D (Q (P t))) hH3
  exact hG3
#print axioms via_PQDG_MR

theorem via_PQDH_X (n t : B) (hX0 : X n t) : H n (D (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQDH_X

theorem via_PQDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQDH_GR

theorem via_PQDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQDH_HR

theorem via_PQDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (D (Q (P t))) := law_DH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQDH_MR

theorem via_PQDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  have hM3 : M n (D (Q (P t))) := law_DM_M n (Q (P t)) hM2
  exact hM3
#print axioms via_PQDM_MR

theorem via_PQDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  have hM3 : M n (D (Q (P t))) := law_DM_M n (Q (P t)) hM2
  exact hM3
#print axioms via_PQDM_GRE

theorem via_PQDE_nil (n t : B) : E (D (Q (P t))) := by
  have hE3 : E (D (Q (P t))) := law_DE_nil n (Q (P t))
  exact hE3
#print axioms via_PQDE_nil

theorem via_PQDC_nil (n t : B) : C (D (Q (P t))) := by
  have hC3 : C (D (Q (P t))) := law_DC_nil n (Q (P t))
  exact hC3
#print axioms via_PQDC_nil

theorem via_PQQG_X (n t : B) (hX0 : X n t) : G n (Q (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  have hG3 : G n (Q (Q (P t))) := law_IG_H n (Q (Q (P t))) hH3
  exact hG3
#print axioms via_PQQG_X

theorem via_PQQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  have hG3 : G n (Q (Q (P t))) := law_IG_H n (Q (Q (P t))) hH3
  exact hG3
#print axioms via_PQQG_GR

theorem via_PQQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  have hG3 : G n (Q (Q (P t))) := law_IG_H n (Q (Q (P t))) hH3
  exact hG3
#print axioms via_PQQG_HR

theorem via_PQQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  have hG3 : G n (Q (Q (P t))) := law_IG_H n (Q (Q (P t))) hH3
  exact hG3
#print axioms via_PQQG_MR

theorem via_PQQH_X (n t : B) (hX0 : X n t) : H n (Q (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQQH_X

theorem via_PQQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQQH_GR

theorem via_PQQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQQH_HR

theorem via_PQQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hH3 : H n (Q (Q (P t))) := law_QH_G n (Q (P t)) hG2
  exact hH3
#print axioms via_PQQH_MR

theorem via_PQQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  have hM3 : M n (Q (Q (P t))) := law_QM_M n (Q (P t)) hM2
  exact hM3
#print axioms via_PQQM_MR

theorem via_PQQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hM1 : M n (P t) := law_IM_GRE n (P t) hG1 hR1 hE1
  have hM2 : M n (Q (P t)) := law_QM_M n (P t) hM1
  have hM3 : M n (Q (Q (P t))) := law_QM_M n (Q (P t)) hM2
  exact hM3
#print axioms via_PQQM_GRE

theorem via_PQQX_X (n t : B) (hX0 : X n t) : X n (Q (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  have hX3 : X n (Q (Q (P t))) := law_QX_X n (Q (P t)) hX2
  exact hX3
#print axioms via_PQQX_X

theorem via_PQQX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  have hX3 : X n (Q (Q (P t))) := law_QX_X n (Q (P t)) hX2
  exact hX3
#print axioms via_PQQX_HR

theorem via_PQQE_M (n t : B) (hM0 : M n t) : E (Q (Q (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hE3 : E (Q (Q (P t))) := law_QE_E n (Q (P t)) hE2
  exact hE3
#print axioms via_PQQE_M

theorem via_PQQE_E (n t : B) (hE0 : E t) : E (Q (Q (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hE3 : E (Q (Q (P t))) := law_QE_E n (Q (P t)) hE2
  exact hE3
#print axioms via_PQQE_E

theorem via_PQQO_X (n t : B) (hX0 : X n t) : O (Q (Q (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hO3 : O (Q (Q (P t))) := law_QO_O n (Q (P t)) hO2
  exact hO3
#print axioms via_PQQO_X

theorem via_PQQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hO3 : O (Q (Q (P t))) := law_QO_O n (Q (P t)) hO2
  exact hO3
#print axioms via_PQQO_HR

theorem via_PQQO_O (n t : B) (hO0 : O t) : O (Q (Q (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hO3 : O (Q (Q (P t))) := law_QO_O n (Q (P t)) hO2
  exact hO3
#print axioms via_PQQO_O

theorem via_PQQW_nil (n t : B) : W (Q (Q (P t))) := by
  have hW3 : W (Q (Q (P t))) := law_QW_nil n (Q (P t))
  exact hW3
#print axioms via_PQQW_nil

theorem via_PQQC_nil (n t : B) : C (Q (Q (P t))) := by
  have hW3 : W (Q (Q (P t))) := law_QW_nil n (Q (P t))
  have hC3 : C (Q (Q (P t))) := law_IC_W n (Q (Q (P t))) hW3
  exact hC3
#print axioms via_PQQC_nil

theorem via_PQFG_X (n t : B) (hX0 : X n t) : G n (F (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  have hG3 : G n (F (Q (P t))) := law_IG_H n (F (Q (P t))) hH3
  exact hG3
#print axioms via_PQFG_X

theorem via_PQFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  have hG3 : G n (F (Q (P t))) := law_IG_H n (F (Q (P t))) hH3
  exact hG3
#print axioms via_PQFG_GR

theorem via_PQFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  have hG3 : G n (F (Q (P t))) := law_IG_H n (F (Q (P t))) hH3
  exact hG3
#print axioms via_PQFG_HR

theorem via_PQFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  have hG3 : G n (F (Q (P t))) := law_IG_H n (F (Q (P t))) hH3
  exact hG3
#print axioms via_PQFG_MR

theorem via_PQFH_X (n t : B) (hX0 : X n t) : H n (F (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQFH_X

theorem via_PQFH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (F (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQFH_GR

theorem via_PQFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQFH_HR

theorem via_PQFH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (F (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (F (Q (P t))) := law_FH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQFH_MR

theorem via_PQFM_X (n t : B) (hX0 : X n t) : M n (F (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (F (Q (P t))) := law_FM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQFM_X

theorem via_PQFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (F (Q (P t))) := law_FM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQFM_GR

theorem via_PQFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (F (Q (P t))) := law_FM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQFM_HR

theorem via_PQFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (F (Q (P t))) := law_FM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQFM_MR

theorem via_PQFE_nil (n t : B) : E (F (Q (P t))) := by
  have hE3 : E (F (Q (P t))) := law_FE_nil n (Q (P t))
  exact hE3
#print axioms via_PQFE_nil

theorem via_PQFC_nil (n t : B) : C (F (Q (P t))) := by
  have hW2 : W (Q (P t)) := law_QW_nil n (P t)
  have hC2 : C (Q (P t)) := law_IC_W n (Q (P t)) hW2
  have hC3 : C (F (Q (P t))) := law_FC_C n (Q (P t)) hC2
  exact hC3
#print axioms via_PQFC_nil

theorem via_PQLG_X (n t : B) (hX0 : X n t) : G n (L (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  have hG3 : G n (L (Q (P t))) := law_IG_H n (L (Q (P t))) hH3
  exact hG3
#print axioms via_PQLG_X

theorem via_PQLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  have hG3 : G n (L (Q (P t))) := law_IG_H n (L (Q (P t))) hH3
  exact hG3
#print axioms via_PQLG_GR

theorem via_PQLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  have hG3 : G n (L (Q (P t))) := law_IG_H n (L (Q (P t))) hH3
  exact hG3
#print axioms via_PQLG_HR

theorem via_PQLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  have hG3 : G n (L (Q (P t))) := law_IG_H n (L (Q (P t))) hH3
  exact hG3
#print axioms via_PQLG_MR

theorem via_PQLH_X (n t : B) (hX0 : X n t) : H n (L (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQLH_X

theorem via_PQLH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (L (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQLH_GR

theorem via_PQLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQLH_HR

theorem via_PQLH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (L (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hH3 : H n (L (Q (P t))) := law_LH_H n (Q (P t)) hH2
  exact hH3
#print axioms via_PQLH_MR

theorem via_PQLM_X (n t : B) (hX0 : X n t) : M n (L (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (L (Q (P t))) := law_LM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQLM_X

theorem via_PQLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (L (Q (P t))) := law_LM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQLM_GR

theorem via_PQLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (L (Q (P t))) := law_LM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQLM_HR

theorem via_PQLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hH2 : H n (Q (P t)) := law_QH_G n (P t) hG1
  have hG2 : G n (Q (P t)) := law_IG_H n (Q (P t)) hH2
  have hM3 : M n (L (Q (P t))) := law_LM_G n (Q (P t)) hG2
  exact hM3
#print axioms via_PQLM_MR

theorem via_PQLE_nil (n t : B) : E (L (Q (P t))) := by
  have hE3 : E (L (Q (P t))) := law_LE_nil n (Q (P t))
  exact hE3
#print axioms via_PQLE_nil

theorem via_PQLC_nil (n t : B) : C (L (Q (P t))) := by
  have hW2 : W (Q (P t)) := law_QW_nil n (P t)
  have hC2 : C (Q (P t)) := law_IC_W n (Q (P t)) hW2
  have hC3 : C (L (Q (P t))) := law_LC_C n (Q (P t)) hC2
  exact hC3
#print axioms via_PQLC_nil

theorem via_PQPG_X (n t : B) (hX0 : X n t) : G n (P (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG3 : G n (P (Q (P t))) := add_QPG_GR n (P t) hG1 hR1
  exact hG3
#print axioms via_PQPG_X

theorem via_PQPG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (P (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG3 : G n (P (Q (P t))) := add_QPG_GR n (P t) hG1 hR1
  exact hG3
#print axioms via_PQPG_GR

theorem via_PQPG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P (Q (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG3 : G n (P (Q (P t))) := add_QPG_GR n (P t) hG1 hR1
  exact hG3
#print axioms via_PQPG_HR

theorem via_PQPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG3 : G n (P (Q (P t))) := add_QPG_GR n (P t) hG1 hR1
  exact hG3
#print axioms via_PQPG_MR

theorem via_PQPH_X (n t : B) (hX0 : X n t) : H n (P (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  have hH3 : H n (P (Q (P t))) := law_PH_X n (Q (P t)) hX2
  exact hH3
#print axioms via_PQPH_X

theorem via_PQPH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  have hH3 : H n (P (Q (P t))) := law_PH_X n (Q (P t)) hX2
  exact hH3
#print axioms via_PQPH_HR

theorem via_PQPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (Q (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG3 : G n (P (Q (P t))) := add_QPG_GR n (P t) hG1 hR1
  have hR3 : R (P (Q (P t))) := law_PR_nil n (Q (P t))
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hE3 : E (P (Q (P t))) := law_PE_E n (Q (P t)) hE2
  have hM3 : M n (P (Q (P t))) := law_IM_GRE n (P (Q (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PQPM_MR

theorem via_PQPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (Q (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG3 : G n (P (Q (P t))) := add_QPG_GR n (P t) hG1 hR1
  have hR3 : R (P (Q (P t))) := law_PR_nil n (Q (P t))
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hE3 : E (P (Q (P t))) := law_PE_E n (Q (P t)) hE2
  have hM3 : M n (P (Q (P t))) := law_IM_GRE n (P (Q (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PQPM_GRE

theorem via_PQPX_X (n t : B) (hX0 : X n t) : X n (P (Q (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  have hH3 : H n (P (Q (P t))) := law_PH_X n (Q (P t)) hX2
  have hR3 : R (P (Q (P t))) := law_PR_nil n (Q (P t))
  have hX3 : X n (P (Q (P t))) := law_IX_HR n (P (Q (P t))) hH3 hR3
  exact hX3
#print axioms via_PQPX_X

theorem via_PQPX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hX2 : X n (Q (P t)) := law_QX_X n (P t) hX1
  have hH3 : H n (P (Q (P t))) := law_PH_X n (Q (P t)) hX2
  have hR3 : R (P (Q (P t))) := law_PR_nil n (Q (P t))
  have hX3 : X n (P (Q (P t))) := law_IX_HR n (P (Q (P t))) hH3 hR3
  exact hX3
#print axioms via_PQPX_HR

theorem via_PQPR_nil (n t : B) : R (P (Q (P t))) := by
  have hR3 : R (P (Q (P t))) := law_PR_nil n (Q (P t))
  exact hR3
#print axioms via_PQPR_nil

theorem via_PQPE_M (n t : B) (hM0 : M n t) : E (P (Q (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hE3 : E (P (Q (P t))) := law_PE_E n (Q (P t)) hE2
  exact hE3
#print axioms via_PQPE_M

theorem via_PQPE_E (n t : B) (hE0 : E t) : E (P (Q (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (Q (P t)) := law_QE_E n (P t) hE1
  have hE3 : E (P (Q (P t))) := law_PE_E n (Q (P t)) hE2
  exact hE3
#print axioms via_PQPE_E

theorem via_PQPO_X (n t : B) (hX0 : X n t) : O (P (Q (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hO3 : O (P (Q (P t))) := law_PO_O n (Q (P t)) hO2
  exact hO3
#print axioms via_PQPO_X

theorem via_PQPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (Q (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hO3 : O (P (Q (P t))) := law_PO_O n (Q (P t)) hO2
  exact hO3
#print axioms via_PQPO_HR

theorem via_PQPO_O (n t : B) (hO0 : O t) : O (P (Q (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (Q (P t)) := law_QO_O n (P t) hO1
  have hO3 : O (P (Q (P t))) := law_PO_O n (Q (P t)) hO2
  exact hO3
#print axioms via_PQPO_O

theorem via_PFSG_X (n t : B) (hX0 : X n t) : G n (S (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  have hG3 : G n (S (F (P t))) := law_IG_H n (S (F (P t))) hH3
  exact hG3
#print axioms via_PFSG_X

theorem via_PFSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  have hG3 : G n (S (F (P t))) := law_IG_H n (S (F (P t))) hH3
  exact hG3
#print axioms via_PFSG_GR

theorem via_PFSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  have hG3 : G n (S (F (P t))) := law_IG_H n (S (F (P t))) hH3
  exact hG3
#print axioms via_PFSG_HR

theorem via_PFSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  have hG3 : G n (S (F (P t))) := law_IG_H n (S (F (P t))) hH3
  exact hG3
#print axioms via_PFSG_MR

theorem via_PFSH_X (n t : B) (hX0 : X n t) : H n (S (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFSH_X

theorem via_PFSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFSH_GR

theorem via_PFSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFSH_HR

theorem via_PFSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (S (F (P t))) := law_SH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFSH_MR

theorem via_PFSX_X (n t : B) (hX0 : X n t) : X n (S (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hX3 : X n (S (F (P t))) := law_SX_M n (F (P t)) hM2
  exact hX3
#print axioms via_PFSX_X

theorem via_PFSX_GR (n t : B) (hG0 : G n t) (hR0 : R t) : X n (S (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hX3 : X n (S (F (P t))) := law_SX_M n (F (P t)) hM2
  exact hX3
#print axioms via_PFSX_GR

theorem via_PFSX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (S (F (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hX3 : X n (S (F (P t))) := law_SX_M n (F (P t)) hM2
  exact hX3
#print axioms via_PFSX_HR

theorem via_PFSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hX3 : X n (S (F (P t))) := law_SX_M n (F (P t)) hM2
  exact hX3
#print axioms via_PFSX_MR

theorem via_PFSR_M (n t : B) (hM0 : M n t) : R (S (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hR3 : R (S (F (P t))) := law_SR_RE n (F (P t)) hR2 hE2
  exact hR3
#print axioms via_PFSR_M

theorem via_PFSR_E (n t : B) (hE0 : E t) : R (S (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hR3 : R (S (F (P t))) := law_SR_RE n (F (P t)) hR2 hE2
  exact hR3
#print axioms via_PFSR_E

theorem via_PFSO_nil (n t : B) : O (S (F (P t))) := by
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hO3 : O (S (F (P t))) := law_SO_E n (F (P t)) hE2
  exact hO3
#print axioms via_PFSO_nil

theorem via_PFDG_X (n t : B) (hX0 : X n t) : G n (D (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  have hG3 : G n (D (F (P t))) := law_IG_H n (D (F (P t))) hH3
  exact hG3
#print axioms via_PFDG_X

theorem via_PFDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  have hG3 : G n (D (F (P t))) := law_IG_H n (D (F (P t))) hH3
  exact hG3
#print axioms via_PFDG_GR

theorem via_PFDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  have hG3 : G n (D (F (P t))) := law_IG_H n (D (F (P t))) hH3
  exact hG3
#print axioms via_PFDG_HR

theorem via_PFDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  have hG3 : G n (D (F (P t))) := law_IG_H n (D (F (P t))) hH3
  exact hG3
#print axioms via_PFDG_MR

theorem via_PFDH_X (n t : B) (hX0 : X n t) : H n (D (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFDH_X

theorem via_PFDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFDH_GR

theorem via_PFDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFDH_HR

theorem via_PFDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (D (F (P t))) := law_DH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFDH_MR

theorem via_PFDM_X (n t : B) (hX0 : X n t) : M n (D (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (D (F (P t))) := law_DM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFDM_X

theorem via_PFDM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (D (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (D (F (P t))) := law_DM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFDM_GR

theorem via_PFDM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (D (F (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (D (F (P t))) := law_DM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFDM_HR

theorem via_PFDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (D (F (P t))) := law_DM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFDM_MR

theorem via_PFDE_nil (n t : B) : E (D (F (P t))) := by
  have hE3 : E (D (F (P t))) := law_DE_nil n (F (P t))
  exact hE3
#print axioms via_PFDE_nil

theorem via_PFDW_M (n t : B) (hM0 : M n t) : W (D (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hW3 : W (D (F (P t))) := law_DW_RE n (F (P t)) hR2 hE2
  exact hW3
#print axioms via_PFDW_M

theorem via_PFDW_E (n t : B) (hE0 : E t) : W (D (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hW3 : W (D (F (P t))) := law_DW_RE n (F (P t)) hR2 hE2
  exact hW3
#print axioms via_PFDW_E

theorem via_PFDC_nil (n t : B) : C (D (F (P t))) := by
  have hC3 : C (D (F (P t))) := law_DC_nil n (F (P t))
  exact hC3
#print axioms via_PFDC_nil

theorem via_PFQG_X (n t : B) (hX0 : X n t) : G n (Q (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  have hG3 : G n (Q (F (P t))) := law_IG_H n (Q (F (P t))) hH3
  exact hG3
#print axioms via_PFQG_X

theorem via_PFQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  have hG3 : G n (Q (F (P t))) := law_IG_H n (Q (F (P t))) hH3
  exact hG3
#print axioms via_PFQG_GR

theorem via_PFQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  have hG3 : G n (Q (F (P t))) := law_IG_H n (Q (F (P t))) hH3
  exact hG3
#print axioms via_PFQG_HR

theorem via_PFQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  have hG3 : G n (Q (F (P t))) := law_IG_H n (Q (F (P t))) hH3
  exact hG3
#print axioms via_PFQG_MR

theorem via_PFQH_X (n t : B) (hX0 : X n t) : H n (Q (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFQH_X

theorem via_PFQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFQH_GR

theorem via_PFQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFQH_HR

theorem via_PFQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hH3 : H n (Q (F (P t))) := law_QH_G n (F (P t)) hG2
  exact hH3
#print axioms via_PFQH_MR

theorem via_PFQM_X (n t : B) (hX0 : X n t) : M n (Q (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (Q (F (P t))) := law_QM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFQM_X

theorem via_PFQM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (Q (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (Q (F (P t))) := law_QM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFQM_GR

theorem via_PFQM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (Q (F (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (Q (F (P t))) := law_QM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFQM_HR

theorem via_PFQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hM3 : M n (Q (F (P t))) := law_QM_M n (F (P t)) hM2
  exact hM3
#print axioms via_PFQM_MR

theorem via_PFQE_nil (n t : B) : E (Q (F (P t))) := by
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hE3 : E (Q (F (P t))) := law_QE_E n (F (P t)) hE2
  exact hE3
#print axioms via_PFQE_nil

theorem via_PFQW_nil (n t : B) : W (Q (F (P t))) := by
  have hW3 : W (Q (F (P t))) := law_QW_nil n (F (P t))
  exact hW3
#print axioms via_PFQW_nil

theorem via_PFQC_nil (n t : B) : C (Q (F (P t))) := by
  have hW3 : W (Q (F (P t))) := law_QW_nil n (F (P t))
  have hC3 : C (Q (F (P t))) := law_IC_W n (Q (F (P t))) hW3
  exact hC3
#print axioms via_PFQC_nil

theorem via_PFFG_X (n t : B) (hX0 : X n t) : G n (F (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (F (F (P t))) := law_FH_H n (F (P t)) hH2
  have hG3 : G n (F (F (P t))) := law_IG_H n (F (F (P t))) hH3
  exact hG3
#print axioms via_PFFG_X

theorem via_PFFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (F (F (P t))) := law_FM_G n (F (P t)) hG2
  have hG3 : G n (F (F (P t))) := law_IG_M n (F (F (P t))) hM3
  exact hG3
#print axioms via_PFFG_GR

theorem via_PFFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (F (F (P t))) := law_FH_H n (F (P t)) hH2
  have hG3 : G n (F (F (P t))) := law_IG_H n (F (F (P t))) hH3
  exact hG3
#print axioms via_PFFG_HR

theorem via_PFFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (F (F (P t))) := law_FM_G n (F (P t)) hG2
  have hG3 : G n (F (F (P t))) := law_IG_M n (F (F (P t))) hM3
  exact hG3
#print axioms via_PFFG_MR

theorem via_PFFH_X (n t : B) (hX0 : X n t) : H n (F (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (F (F (P t))) := law_FH_H n (F (P t)) hH2
  exact hH3
#print axioms via_PFFH_X

theorem via_PFFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (F (F (P t))) := law_FH_H n (F (P t)) hH2
  exact hH3
#print axioms via_PFFH_HR

theorem via_PFFH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (F (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hH2 : H n (F (P t)) := law_IH_MC n (F (P t)) hM2 hC2
  have hH3 : H n (F (F (P t))) := law_FH_H n (F (P t)) hH2
  exact hH3
#print axioms via_PFFH_GRO

theorem via_PFFM_X (n t : B) (hX0 : X n t) : M n (F (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hM3 : M n (F (F (P t))) := law_FM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFFM_X

theorem via_PFFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (F (F (P t))) := law_FM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFFM_GR

theorem via_PFFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hM3 : M n (F (F (P t))) := law_FM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFFM_HR

theorem via_PFFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (F (F (P t))) := law_FM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFFM_MR

theorem via_PFFR_M (n t : B) (hM0 : M n t) : R (F (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hR3 : R (F (F (P t))) := law_FR_RE n (F (P t)) hR2 hE2
  exact hR3
#print axioms via_PFFR_M

theorem via_PFFR_E (n t : B) (hE0 : E t) : R (F (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hR3 : R (F (F (P t))) := law_FR_RE n (F (P t)) hR2 hE2
  exact hR3
#print axioms via_PFFR_E

theorem via_PFFE_nil (n t : B) : E (F (F (P t))) := by
  have hE3 : E (F (F (P t))) := law_FE_nil n (F (P t))
  exact hE3
#print axioms via_PFFE_nil

theorem via_PFFC_X (n t : B) (hX0 : X n t) : C (F (F (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hC3 : C (F (F (P t))) := law_FC_C n (F (P t)) hC2
  exact hC3
#print axioms via_PFFC_X

theorem via_PFFC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (F (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hC3 : C (F (F (P t))) := law_FC_C n (F (P t)) hC2
  exact hC3
#print axioms via_PFFC_HR

theorem via_PFFC_O (n t : B) (hO0 : O t) : C (F (F (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hC3 : C (F (F (P t))) := law_FC_C n (F (P t)) hC2
  exact hC3
#print axioms via_PFFC_O

theorem via_PFLG_X (n t : B) (hX0 : X n t) : G n (L (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (L (F (P t))) := law_LH_H n (F (P t)) hH2
  have hG3 : G n (L (F (P t))) := law_IG_H n (L (F (P t))) hH3
  exact hG3
#print axioms via_PFLG_X

theorem via_PFLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (L (F (P t))) := law_LM_G n (F (P t)) hG2
  have hG3 : G n (L (F (P t))) := law_IG_M n (L (F (P t))) hM3
  exact hG3
#print axioms via_PFLG_GR

theorem via_PFLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (L (F (P t))) := law_LH_H n (F (P t)) hH2
  have hG3 : G n (L (F (P t))) := law_IG_H n (L (F (P t))) hH3
  exact hG3
#print axioms via_PFLG_HR

theorem via_PFLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (L (F (P t))) := law_LM_G n (F (P t)) hG2
  have hG3 : G n (L (F (P t))) := law_IG_M n (L (F (P t))) hM3
  exact hG3
#print axioms via_PFLG_MR

theorem via_PFLH_X (n t : B) (hX0 : X n t) : H n (L (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (L (F (P t))) := law_LH_H n (F (P t)) hH2
  exact hH3
#print axioms via_PFLH_X

theorem via_PFLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hH3 : H n (L (F (P t))) := law_LH_H n (F (P t)) hH2
  exact hH3
#print axioms via_PFLH_HR

theorem via_PFLH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (L (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hH2 : H n (F (P t)) := law_IH_MC n (F (P t)) hM2 hC2
  have hH3 : H n (L (F (P t))) := law_LH_H n (F (P t)) hH2
  exact hH3
#print axioms via_PFLH_GRO

theorem via_PFLM_X (n t : B) (hX0 : X n t) : M n (L (F (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hM3 : M n (L (F (P t))) := law_LM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFLM_X

theorem via_PFLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (L (F (P t))) := law_LM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFLM_GR

theorem via_PFLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (F (P t)) := law_FH_H n (P t) hH1
  have hG2 : G n (F (P t)) := law_IG_H n (F (P t)) hH2
  have hM3 : M n (L (F (P t))) := law_LM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFLM_HR

theorem via_PFLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hM3 : M n (L (F (P t))) := law_LM_G n (F (P t)) hG2
  exact hM3
#print axioms via_PFLM_MR

theorem via_PFLR_M (n t : B) (hM0 : M n t) : R (L (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hR3 : R (L (F (P t))) := law_LR_RE n (F (P t)) hR2 hE2
  exact hR3
#print axioms via_PFLR_M

theorem via_PFLR_E (n t : B) (hE0 : E t) : R (L (F (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hR3 : R (L (F (P t))) := law_LR_RE n (F (P t)) hR2 hE2
  exact hR3
#print axioms via_PFLR_E

theorem via_PFLE_nil (n t : B) : E (L (F (P t))) := by
  have hE3 : E (L (F (P t))) := law_LE_nil n (F (P t))
  exact hE3
#print axioms via_PFLE_nil

theorem via_PFLC_X (n t : B) (hX0 : X n t) : C (L (F (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hC3 : C (L (F (P t))) := law_LC_C n (F (P t)) hC2
  exact hC3
#print axioms via_PFLC_X

theorem via_PFLC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (L (F (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hC3 : C (L (F (P t))) := law_LC_C n (F (P t)) hC2
  exact hC3
#print axioms via_PFLC_HR

theorem via_PFLC_O (n t : B) (hO0 : O t) : C (L (F (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (F (P t)) := law_FC_O n (P t) hO1
  have hC3 : C (L (F (P t))) := law_LC_C n (F (P t)) hC2
  exact hC3
#print axioms via_PFLC_O

theorem via_PFPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hG3 : G n (P (F (P t))) := law_PG_GR n (F (P t)) hG2 hR2
  exact hG3
#print axioms via_PFPG_MR

theorem via_PFPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hG3 : G n (P (F (P t))) := law_PG_GR n (F (P t)) hG2 hR2
  exact hG3
#print axioms via_PFPG_GRE

theorem via_PFPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hG3 : G n (P (F (P t))) := law_PG_GR n (F (P t)) hG2 hR2
  have hR3 : R (P (F (P t))) := law_PR_nil n (F (P t))
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hE3 : E (P (F (P t))) := law_PE_E n (F (P t)) hE2
  have hM3 : M n (P (F (P t))) := law_IM_GRE n (P (F (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PFPM_MR

theorem via_PFPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (F (P t)) := law_FM_G n (P t) hG1
  have hG2 : G n (F (P t)) := law_IG_M n (F (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (F (P t)) := law_FR_RE n (P t) hR1 hE1
  have hG3 : G n (P (F (P t))) := law_PG_GR n (F (P t)) hG2 hR2
  have hR3 : R (P (F (P t))) := law_PR_nil n (F (P t))
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hE3 : E (P (F (P t))) := law_PE_E n (F (P t)) hE2
  have hM3 : M n (P (F (P t))) := law_IM_GRE n (P (F (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PFPM_GRE

theorem via_PFPR_nil (n t : B) : R (P (F (P t))) := by
  have hR3 : R (P (F (P t))) := law_PR_nil n (F (P t))
  exact hR3
#print axioms via_PFPR_nil

theorem via_PFPE_nil (n t : B) : E (P (F (P t))) := by
  have hE2 : E (F (P t)) := law_FE_nil n (P t)
  have hE3 : E (P (F (P t))) := law_PE_E n (F (P t)) hE2
  exact hE3
#print axioms via_PFPE_nil

theorem via_PLSG_X (n t : B) (hX0 : X n t) : G n (S (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  have hG3 : G n (S (L (P t))) := law_IG_H n (S (L (P t))) hH3
  exact hG3
#print axioms via_PLSG_X

theorem via_PLSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  have hG3 : G n (S (L (P t))) := law_IG_H n (S (L (P t))) hH3
  exact hG3
#print axioms via_PLSG_GR

theorem via_PLSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  have hG3 : G n (S (L (P t))) := law_IG_H n (S (L (P t))) hH3
  exact hG3
#print axioms via_PLSG_HR

theorem via_PLSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  have hG3 : G n (S (L (P t))) := law_IG_H n (S (L (P t))) hH3
  exact hG3
#print axioms via_PLSG_MR

theorem via_PLSH_X (n t : B) (hX0 : X n t) : H n (S (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLSH_X

theorem via_PLSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLSH_GR

theorem via_PLSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLSH_HR

theorem via_PLSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (S (L (P t))) := law_SH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLSH_MR

theorem via_PLSX_X (n t : B) (hX0 : X n t) : X n (S (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hX3 : X n (S (L (P t))) := law_SX_M n (L (P t)) hM2
  exact hX3
#print axioms via_PLSX_X

theorem via_PLSX_GR (n t : B) (hG0 : G n t) (hR0 : R t) : X n (S (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hX3 : X n (S (L (P t))) := law_SX_M n (L (P t)) hM2
  exact hX3
#print axioms via_PLSX_GR

theorem via_PLSX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (S (L (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hX3 : X n (S (L (P t))) := law_SX_M n (L (P t)) hM2
  exact hX3
#print axioms via_PLSX_HR

theorem via_PLSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hX3 : X n (S (L (P t))) := law_SX_M n (L (P t)) hM2
  exact hX3
#print axioms via_PLSX_MR

theorem via_PLSR_M (n t : B) (hM0 : M n t) : R (S (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hR3 : R (S (L (P t))) := law_SR_RE n (L (P t)) hR2 hE2
  exact hR3
#print axioms via_PLSR_M

theorem via_PLSR_E (n t : B) (hE0 : E t) : R (S (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hR3 : R (S (L (P t))) := law_SR_RE n (L (P t)) hR2 hE2
  exact hR3
#print axioms via_PLSR_E

theorem via_PLSO_nil (n t : B) : O (S (L (P t))) := by
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hO3 : O (S (L (P t))) := law_SO_E n (L (P t)) hE2
  exact hO3
#print axioms via_PLSO_nil

theorem via_PLDG_X (n t : B) (hX0 : X n t) : G n (D (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  have hG3 : G n (D (L (P t))) := law_IG_H n (D (L (P t))) hH3
  exact hG3
#print axioms via_PLDG_X

theorem via_PLDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  have hG3 : G n (D (L (P t))) := law_IG_H n (D (L (P t))) hH3
  exact hG3
#print axioms via_PLDG_GR

theorem via_PLDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  have hG3 : G n (D (L (P t))) := law_IG_H n (D (L (P t))) hH3
  exact hG3
#print axioms via_PLDG_HR

theorem via_PLDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  have hG3 : G n (D (L (P t))) := law_IG_H n (D (L (P t))) hH3
  exact hG3
#print axioms via_PLDG_MR

theorem via_PLDH_X (n t : B) (hX0 : X n t) : H n (D (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLDH_X

theorem via_PLDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLDH_GR

theorem via_PLDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLDH_HR

theorem via_PLDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (D (L (P t))) := law_DH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLDH_MR

theorem via_PLDM_X (n t : B) (hX0 : X n t) : M n (D (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (D (L (P t))) := law_DM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLDM_X

theorem via_PLDM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (D (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (D (L (P t))) := law_DM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLDM_GR

theorem via_PLDM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (D (L (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (D (L (P t))) := law_DM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLDM_HR

theorem via_PLDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (D (L (P t))) := law_DM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLDM_MR

theorem via_PLDE_nil (n t : B) : E (D (L (P t))) := by
  have hE3 : E (D (L (P t))) := law_DE_nil n (L (P t))
  exact hE3
#print axioms via_PLDE_nil

theorem via_PLDW_M (n t : B) (hM0 : M n t) : W (D (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hW3 : W (D (L (P t))) := law_DW_RE n (L (P t)) hR2 hE2
  exact hW3
#print axioms via_PLDW_M

theorem via_PLDW_E (n t : B) (hE0 : E t) : W (D (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hW3 : W (D (L (P t))) := law_DW_RE n (L (P t)) hR2 hE2
  exact hW3
#print axioms via_PLDW_E

theorem via_PLDC_nil (n t : B) : C (D (L (P t))) := by
  have hC3 : C (D (L (P t))) := law_DC_nil n (L (P t))
  exact hC3
#print axioms via_PLDC_nil

theorem via_PLQG_X (n t : B) (hX0 : X n t) : G n (Q (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  have hG3 : G n (Q (L (P t))) := law_IG_H n (Q (L (P t))) hH3
  exact hG3
#print axioms via_PLQG_X

theorem via_PLQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  have hG3 : G n (Q (L (P t))) := law_IG_H n (Q (L (P t))) hH3
  exact hG3
#print axioms via_PLQG_GR

theorem via_PLQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  have hG3 : G n (Q (L (P t))) := law_IG_H n (Q (L (P t))) hH3
  exact hG3
#print axioms via_PLQG_HR

theorem via_PLQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  have hG3 : G n (Q (L (P t))) := law_IG_H n (Q (L (P t))) hH3
  exact hG3
#print axioms via_PLQG_MR

theorem via_PLQH_X (n t : B) (hX0 : X n t) : H n (Q (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLQH_X

theorem via_PLQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLQH_GR

theorem via_PLQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLQH_HR

theorem via_PLQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hH3 : H n (Q (L (P t))) := law_QH_G n (L (P t)) hG2
  exact hH3
#print axioms via_PLQH_MR

theorem via_PLQM_X (n t : B) (hX0 : X n t) : M n (Q (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (Q (L (P t))) := law_QM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLQM_X

theorem via_PLQM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (Q (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (Q (L (P t))) := law_QM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLQM_GR

theorem via_PLQM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (Q (L (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (Q (L (P t))) := law_QM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLQM_HR

theorem via_PLQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hM3 : M n (Q (L (P t))) := law_QM_M n (L (P t)) hM2
  exact hM3
#print axioms via_PLQM_MR

theorem via_PLQE_nil (n t : B) : E (Q (L (P t))) := by
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hE3 : E (Q (L (P t))) := law_QE_E n (L (P t)) hE2
  exact hE3
#print axioms via_PLQE_nil

theorem via_PLQW_nil (n t : B) : W (Q (L (P t))) := by
  have hW3 : W (Q (L (P t))) := law_QW_nil n (L (P t))
  exact hW3
#print axioms via_PLQW_nil

theorem via_PLQC_nil (n t : B) : C (Q (L (P t))) := by
  have hW3 : W (Q (L (P t))) := law_QW_nil n (L (P t))
  have hC3 : C (Q (L (P t))) := law_IC_W n (Q (L (P t))) hW3
  exact hC3
#print axioms via_PLQC_nil

theorem via_PLFG_X (n t : B) (hX0 : X n t) : G n (F (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (F (L (P t))) := law_FH_H n (L (P t)) hH2
  have hG3 : G n (F (L (P t))) := law_IG_H n (F (L (P t))) hH3
  exact hG3
#print axioms via_PLFG_X

theorem via_PLFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (F (L (P t))) := law_FM_G n (L (P t)) hG2
  have hG3 : G n (F (L (P t))) := law_IG_M n (F (L (P t))) hM3
  exact hG3
#print axioms via_PLFG_GR

theorem via_PLFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (F (L (P t))) := law_FH_H n (L (P t)) hH2
  have hG3 : G n (F (L (P t))) := law_IG_H n (F (L (P t))) hH3
  exact hG3
#print axioms via_PLFG_HR

theorem via_PLFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (F (L (P t))) := law_FM_G n (L (P t)) hG2
  have hG3 : G n (F (L (P t))) := law_IG_M n (F (L (P t))) hM3
  exact hG3
#print axioms via_PLFG_MR

theorem via_PLFH_X (n t : B) (hX0 : X n t) : H n (F (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (F (L (P t))) := law_FH_H n (L (P t)) hH2
  exact hH3
#print axioms via_PLFH_X

theorem via_PLFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (F (L (P t))) := law_FH_H n (L (P t)) hH2
  exact hH3
#print axioms via_PLFH_HR

theorem via_PLFH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (F (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hH2 : H n (L (P t)) := law_IH_MC n (L (P t)) hM2 hC2
  have hH3 : H n (F (L (P t))) := law_FH_H n (L (P t)) hH2
  exact hH3
#print axioms via_PLFH_GRO

theorem via_PLFM_X (n t : B) (hX0 : X n t) : M n (F (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hM3 : M n (F (L (P t))) := law_FM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLFM_X

theorem via_PLFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (F (L (P t))) := law_FM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLFM_GR

theorem via_PLFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hM3 : M n (F (L (P t))) := law_FM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLFM_HR

theorem via_PLFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (F (L (P t))) := law_FM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLFM_MR

theorem via_PLFR_M (n t : B) (hM0 : M n t) : R (F (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hR3 : R (F (L (P t))) := law_FR_RE n (L (P t)) hR2 hE2
  exact hR3
#print axioms via_PLFR_M

theorem via_PLFR_E (n t : B) (hE0 : E t) : R (F (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hR3 : R (F (L (P t))) := law_FR_RE n (L (P t)) hR2 hE2
  exact hR3
#print axioms via_PLFR_E

theorem via_PLFE_nil (n t : B) : E (F (L (P t))) := by
  have hE3 : E (F (L (P t))) := law_FE_nil n (L (P t))
  exact hE3
#print axioms via_PLFE_nil

theorem via_PLFC_X (n t : B) (hX0 : X n t) : C (F (L (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hC3 : C (F (L (P t))) := law_FC_C n (L (P t)) hC2
  exact hC3
#print axioms via_PLFC_X

theorem via_PLFC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (F (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hC3 : C (F (L (P t))) := law_FC_C n (L (P t)) hC2
  exact hC3
#print axioms via_PLFC_HR

theorem via_PLFC_O (n t : B) (hO0 : O t) : C (F (L (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hC3 : C (F (L (P t))) := law_FC_C n (L (P t)) hC2
  exact hC3
#print axioms via_PLFC_O

theorem via_PLLG_X (n t : B) (hX0 : X n t) : G n (L (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (L (L (P t))) := law_LH_H n (L (P t)) hH2
  have hG3 : G n (L (L (P t))) := law_IG_H n (L (L (P t))) hH3
  exact hG3
#print axioms via_PLLG_X

theorem via_PLLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (L (L (P t))) := law_LM_G n (L (P t)) hG2
  have hG3 : G n (L (L (P t))) := law_IG_M n (L (L (P t))) hM3
  exact hG3
#print axioms via_PLLG_GR

theorem via_PLLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (L (L (P t))) := law_LH_H n (L (P t)) hH2
  have hG3 : G n (L (L (P t))) := law_IG_H n (L (L (P t))) hH3
  exact hG3
#print axioms via_PLLG_HR

theorem via_PLLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (L (L (P t))) := law_LM_G n (L (P t)) hG2
  have hG3 : G n (L (L (P t))) := law_IG_M n (L (L (P t))) hM3
  exact hG3
#print axioms via_PLLG_MR

theorem via_PLLH_X (n t : B) (hX0 : X n t) : H n (L (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (L (L (P t))) := law_LH_H n (L (P t)) hH2
  exact hH3
#print axioms via_PLLH_X

theorem via_PLLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hH3 : H n (L (L (P t))) := law_LH_H n (L (P t)) hH2
  exact hH3
#print axioms via_PLLH_HR

theorem via_PLLH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (L (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hH2 : H n (L (P t)) := law_IH_MC n (L (P t)) hM2 hC2
  have hH3 : H n (L (L (P t))) := law_LH_H n (L (P t)) hH2
  exact hH3
#print axioms via_PLLH_GRO

theorem via_PLLM_X (n t : B) (hX0 : X n t) : M n (L (L (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hM3 : M n (L (L (P t))) := law_LM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLLM_X

theorem via_PLLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (L (L (P t))) := law_LM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLLM_GR

theorem via_PLLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hH2 : H n (L (P t)) := law_LH_H n (P t) hH1
  have hG2 : G n (L (P t)) := law_IG_H n (L (P t)) hH2
  have hM3 : M n (L (L (P t))) := law_LM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLLM_HR

theorem via_PLLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hM3 : M n (L (L (P t))) := law_LM_G n (L (P t)) hG2
  exact hM3
#print axioms via_PLLM_MR

theorem via_PLLR_M (n t : B) (hM0 : M n t) : R (L (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hR3 : R (L (L (P t))) := law_LR_RE n (L (P t)) hR2 hE2
  exact hR3
#print axioms via_PLLR_M

theorem via_PLLR_E (n t : B) (hE0 : E t) : R (L (L (P t))) := by
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hR3 : R (L (L (P t))) := law_LR_RE n (L (P t)) hR2 hE2
  exact hR3
#print axioms via_PLLR_E

theorem via_PLLE_nil (n t : B) : E (L (L (P t))) := by
  have hE3 : E (L (L (P t))) := law_LE_nil n (L (P t))
  exact hE3
#print axioms via_PLLE_nil

theorem via_PLLC_X (n t : B) (hX0 : X n t) : C (L (L (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hC3 : C (L (L (P t))) := law_LC_C n (L (P t)) hC2
  exact hC3
#print axioms via_PLLC_X

theorem via_PLLC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (L (L (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hC3 : C (L (L (P t))) := law_LC_C n (L (P t)) hC2
  exact hC3
#print axioms via_PLLC_HR

theorem via_PLLC_O (n t : B) (hO0 : O t) : C (L (L (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hC2 : C (L (P t)) := law_LC_O n (P t) hO1
  have hC3 : C (L (L (P t))) := law_LC_C n (L (P t)) hC2
  exact hC3
#print axioms via_PLLC_O

theorem via_PLPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hG3 : G n (P (L (P t))) := law_PG_GR n (L (P t)) hG2 hR2
  exact hG3
#print axioms via_PLPG_MR

theorem via_PLPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hG3 : G n (P (L (P t))) := law_PG_GR n (L (P t)) hG2 hR2
  exact hG3
#print axioms via_PLPG_GRE

theorem via_PLPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hG3 : G n (P (L (P t))) := law_PG_GR n (L (P t)) hG2 hR2
  have hR3 : R (P (L (P t))) := law_PR_nil n (L (P t))
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hE3 : E (P (L (P t))) := law_PE_E n (L (P t)) hE2
  have hM3 : M n (P (L (P t))) := law_IM_GRE n (P (L (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PLPM_MR

theorem via_PLPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hM2 : M n (L (P t)) := law_LM_G n (P t) hG1
  have hG2 : G n (L (P t)) := law_IG_M n (L (P t)) hM2
  have hR1 : R (P t) := law_PR_nil n t
  have hE1 : E (P t) := law_PE_E n t hE0
  have hR2 : R (L (P t)) := law_LR_RE n (P t) hR1 hE1
  have hG3 : G n (P (L (P t))) := law_PG_GR n (L (P t)) hG2 hR2
  have hR3 : R (P (L (P t))) := law_PR_nil n (L (P t))
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hE3 : E (P (L (P t))) := law_PE_E n (L (P t)) hE2
  have hM3 : M n (P (L (P t))) := law_IM_GRE n (P (L (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PLPM_GRE

theorem via_PLPR_nil (n t : B) : R (P (L (P t))) := by
  have hR3 : R (P (L (P t))) := law_PR_nil n (L (P t))
  exact hR3
#print axioms via_PLPR_nil

theorem via_PLPE_nil (n t : B) : E (P (L (P t))) := by
  have hE2 : E (L (P t)) := law_LE_nil n (P t)
  have hE3 : E (P (L (P t))) := law_PE_E n (L (P t)) hE2
  exact hE3
#print axioms via_PLPE_nil

theorem via_PPSG_X (n t : B) (hX0 : X n t) : G n (S (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  have hG3 : G n (S (P (P t))) := law_IG_H n (S (P (P t))) hH3
  exact hG3
#print axioms via_PPSG_X

theorem via_PPSG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (S (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  have hG3 : G n (S (P (P t))) := law_IG_H n (S (P (P t))) hH3
  exact hG3
#print axioms via_PPSG_GR

theorem via_PPSG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (S (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  have hG3 : G n (S (P (P t))) := law_IG_H n (S (P (P t))) hH3
  exact hG3
#print axioms via_PPSG_HR

theorem via_PPSG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (S (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  have hG3 : G n (S (P (P t))) := law_IG_H n (S (P (P t))) hH3
  exact hG3
#print axioms via_PPSG_MR

theorem via_PPSH_X (n t : B) (hX0 : X n t) : H n (S (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPSH_X

theorem via_PPSH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (S (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPSH_GR

theorem via_PPSH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (S (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPSH_HR

theorem via_PPSH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (S (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (S (P (P t))) := law_SH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPSH_MR

theorem via_PPSX_MR (n t : B) (hM0 : M n t) (hR0 : R t) : X n (S (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  have hX3 : X n (S (P (P t))) := law_SX_M n (P (P t)) hM2
  exact hX3
#print axioms via_PPSX_MR

theorem via_PPSX_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : X n (S (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  have hX3 : X n (S (P (P t))) := law_SX_M n (P (P t)) hM2
  exact hX3
#print axioms via_PPSX_GRE

theorem via_PPSR_M (n t : B) (hM0 : M n t) : R (S (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hR3 : R (S (P (P t))) := law_SR_RE n (P (P t)) hR2 hE2
  exact hR3
#print axioms via_PPSR_M

theorem via_PPSR_E (n t : B) (hE0 : E t) : R (S (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hR3 : R (S (P (P t))) := law_SR_RE n (P (P t)) hR2 hE2
  exact hR3
#print axioms via_PPSR_E

theorem via_PPSE_X (n t : B) (hX0 : X n t) : E (S (P (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hE3 : E (S (P (P t))) := law_SE_O n (P (P t)) hO2
  exact hE3
#print axioms via_PPSE_X

theorem via_PPSE_HR (n t : B) (hH0 : H n t) (hR0 : R t) : E (S (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hE3 : E (S (P (P t))) := law_SE_O n (P (P t)) hO2
  exact hE3
#print axioms via_PPSE_HR

theorem via_PPSE_O (n t : B) (hO0 : O t) : E (S (P (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hE3 : E (S (P (P t))) := law_SE_O n (P (P t)) hO2
  exact hE3
#print axioms via_PPSE_O

theorem via_PPSO_M (n t : B) (hM0 : M n t) : O (S (P (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hO3 : O (S (P (P t))) := law_SO_E n (P (P t)) hE2
  exact hO3
#print axioms via_PPSO_M

theorem via_PPSO_E (n t : B) (hE0 : E t) : O (S (P (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hO3 : O (S (P (P t))) := law_SO_E n (P (P t)) hE2
  exact hO3
#print axioms via_PPSO_E

theorem via_PPSC_X (n t : B) (hX0 : X n t) : C (S (P (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (S (P (P t))) := law_SC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPSC_X

theorem via_PPSC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (S (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (S (P (P t))) := law_SC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPSC_HR

theorem via_PPSC_O (n t : B) (hO0 : O t) : C (S (P (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (S (P (P t))) := law_SC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPSC_O

theorem via_PPDG_X (n t : B) (hX0 : X n t) : G n (D (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  have hG3 : G n (D (P (P t))) := law_IG_H n (D (P (P t))) hH3
  exact hG3
#print axioms via_PPDG_X

theorem via_PPDG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (D (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  have hG3 : G n (D (P (P t))) := law_IG_H n (D (P (P t))) hH3
  exact hG3
#print axioms via_PPDG_GR

theorem via_PPDG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (D (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  have hG3 : G n (D (P (P t))) := law_IG_H n (D (P (P t))) hH3
  exact hG3
#print axioms via_PPDG_HR

theorem via_PPDG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (D (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  have hG3 : G n (D (P (P t))) := law_IG_H n (D (P (P t))) hH3
  exact hG3
#print axioms via_PPDG_MR

theorem via_PPDH_X (n t : B) (hX0 : X n t) : H n (D (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPDH_X

theorem via_PPDH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (D (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPDH_GR

theorem via_PPDH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (D (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPDH_HR

theorem via_PPDH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (D (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (D (P (P t))) := law_DH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPDH_MR

theorem via_PPDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  have hM3 : M n (D (P (P t))) := law_DM_M n (P (P t)) hM2
  exact hM3
#print axioms via_PPDM_MR

theorem via_PPDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  have hM3 : M n (D (P (P t))) := law_DM_M n (P (P t)) hM2
  exact hM3
#print axioms via_PPDM_GRE

theorem via_PPDE_nil (n t : B) : E (D (P (P t))) := by
  have hE3 : E (D (P (P t))) := law_DE_nil n (P (P t))
  exact hE3
#print axioms via_PPDE_nil

theorem via_PPDW_M (n t : B) (hM0 : M n t) : W (D (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hW3 : W (D (P (P t))) := law_DW_RE n (P (P t)) hR2 hE2
  exact hW3
#print axioms via_PPDW_M

theorem via_PPDW_E (n t : B) (hE0 : E t) : W (D (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hW3 : W (D (P (P t))) := law_DW_RE n (P (P t)) hR2 hE2
  exact hW3
#print axioms via_PPDW_E

theorem via_PPDC_nil (n t : B) : C (D (P (P t))) := by
  have hC3 : C (D (P (P t))) := law_DC_nil n (P (P t))
  exact hC3
#print axioms via_PPDC_nil

theorem via_PPQG_X (n t : B) (hX0 : X n t) : G n (Q (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  have hG3 : G n (Q (P (P t))) := law_IG_H n (Q (P (P t))) hH3
  exact hG3
#print axioms via_PPQG_X

theorem via_PPQG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (Q (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  have hG3 : G n (Q (P (P t))) := law_IG_H n (Q (P (P t))) hH3
  exact hG3
#print axioms via_PPQG_GR

theorem via_PPQG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (Q (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  have hG3 : G n (Q (P (P t))) := law_IG_H n (Q (P (P t))) hH3
  exact hG3
#print axioms via_PPQG_HR

theorem via_PPQG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (Q (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  have hG3 : G n (Q (P (P t))) := law_IG_H n (Q (P (P t))) hH3
  exact hG3
#print axioms via_PPQG_MR

theorem via_PPQH_X (n t : B) (hX0 : X n t) : H n (Q (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPQH_X

theorem via_PPQH_GR (n t : B) (hG0 : G n t) (hR0 : R t) : H n (Q (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPQH_GR

theorem via_PPQH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (Q (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPQH_HR

theorem via_PPQH_MR (n t : B) (hM0 : M n t) (hR0 : R t) : H n (Q (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hH3 : H n (Q (P (P t))) := law_QH_G n (P (P t)) hG2
  exact hH3
#print axioms via_PPQH_MR

theorem via_PPQM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (Q (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (P t))) := law_QM_M n (P (P t)) hM2
  exact hM3
#print axioms via_PPQM_MR

theorem via_PPQM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (Q (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hM2 : M n (P (P t)) := law_IM_GRE n (P (P t)) hG2 hR2 hE2
  have hM3 : M n (Q (P (P t))) := law_QM_M n (P (P t)) hM2
  exact hM3
#print axioms via_PPQM_GRE

theorem via_PPQX_X (n t : B) (hX0 : X n t) : X n (Q (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  have hX3 : X n (Q (P (P t))) := law_QX_X n (P (P t)) hX2
  exact hX3
#print axioms via_PPQX_X

theorem via_PPQX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (Q (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  have hX3 : X n (Q (P (P t))) := law_QX_X n (P (P t)) hX2
  exact hX3
#print axioms via_PPQX_HR

theorem via_PPQE_M (n t : B) (hM0 : M n t) : E (Q (P (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hE3 : E (Q (P (P t))) := law_QE_E n (P (P t)) hE2
  exact hE3
#print axioms via_PPQE_M

theorem via_PPQE_E (n t : B) (hE0 : E t) : E (Q (P (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hE3 : E (Q (P (P t))) := law_QE_E n (P (P t)) hE2
  exact hE3
#print axioms via_PPQE_E

theorem via_PPQO_X (n t : B) (hX0 : X n t) : O (Q (P (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hO3 : O (Q (P (P t))) := law_QO_O n (P (P t)) hO2
  exact hO3
#print axioms via_PPQO_X

theorem via_PPQO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (Q (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hO3 : O (Q (P (P t))) := law_QO_O n (P (P t)) hO2
  exact hO3
#print axioms via_PPQO_HR

theorem via_PPQO_O (n t : B) (hO0 : O t) : O (Q (P (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hO3 : O (Q (P (P t))) := law_QO_O n (P (P t)) hO2
  exact hO3
#print axioms via_PPQO_O

theorem via_PPQW_nil (n t : B) : W (Q (P (P t))) := by
  have hW3 : W (Q (P (P t))) := law_QW_nil n (P (P t))
  exact hW3
#print axioms via_PPQW_nil

theorem via_PPQC_nil (n t : B) : C (Q (P (P t))) := by
  have hW3 : W (Q (P (P t))) := law_QW_nil n (P (P t))
  have hC3 : C (Q (P (P t))) := law_IC_W n (Q (P (P t))) hW3
  exact hC3
#print axioms via_PPQC_nil

theorem via_PPFG_X (n t : B) (hX0 : X n t) : G n (F (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (F (P (P t))) := law_FH_H n (P (P t)) hH2
  have hG3 : G n (F (P (P t))) := law_IG_H n (F (P (P t))) hH3
  exact hG3
#print axioms via_PPFG_X

theorem via_PPFG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (F (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  have hG3 : G n (F (P (P t))) := law_IG_M n (F (P (P t))) hM3
  exact hG3
#print axioms via_PPFG_GR

theorem via_PPFG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (F (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (F (P (P t))) := law_FH_H n (P (P t)) hH2
  have hG3 : G n (F (P (P t))) := law_IG_H n (F (P (P t))) hH3
  exact hG3
#print axioms via_PPFG_HR

theorem via_PPFG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (F (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  have hG3 : G n (F (P (P t))) := law_IG_M n (F (P (P t))) hM3
  exact hG3
#print axioms via_PPFG_MR

theorem via_PPFH_X (n t : B) (hX0 : X n t) : H n (F (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (F (P (P t))) := law_FH_H n (P (P t)) hH2
  exact hH3
#print axioms via_PPFH_X

theorem via_PPFH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (F (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (F (P (P t))) := law_FH_H n (P (P t)) hH2
  exact hH3
#print axioms via_PPFH_HR

theorem via_PPFH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (F (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (F (P (P t))) := law_FC_O n (P (P t)) hO2
  have hH3 : H n (F (P (P t))) := law_IH_MC n (F (P (P t))) hM3 hC3
  exact hH3
#print axioms via_PPFH_GRO

theorem via_PPFM_X (n t : B) (hX0 : X n t) : M n (F (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPFM_X

theorem via_PPFM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (F (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPFM_GR

theorem via_PPFM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (F (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPFM_HR

theorem via_PPFM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (F (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (F (P (P t))) := law_FM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPFM_MR

theorem via_PPFR_M (n t : B) (hM0 : M n t) : R (F (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hR3 : R (F (P (P t))) := law_FR_RE n (P (P t)) hR2 hE2
  exact hR3
#print axioms via_PPFR_M

theorem via_PPFR_E (n t : B) (hE0 : E t) : R (F (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hR3 : R (F (P (P t))) := law_FR_RE n (P (P t)) hR2 hE2
  exact hR3
#print axioms via_PPFR_E

theorem via_PPFE_nil (n t : B) : E (F (P (P t))) := by
  have hE3 : E (F (P (P t))) := law_FE_nil n (P (P t))
  exact hE3
#print axioms via_PPFE_nil

theorem via_PPFC_X (n t : B) (hX0 : X n t) : C (F (P (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (F (P (P t))) := law_FC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPFC_X

theorem via_PPFC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (F (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (F (P (P t))) := law_FC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPFC_HR

theorem via_PPFC_O (n t : B) (hO0 : O t) : C (F (P (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (F (P (P t))) := law_FC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPFC_O

theorem via_PPLG_X (n t : B) (hX0 : X n t) : G n (L (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (L (P (P t))) := law_LH_H n (P (P t)) hH2
  have hG3 : G n (L (P (P t))) := law_IG_H n (L (P (P t))) hH3
  exact hG3
#print axioms via_PPLG_X

theorem via_PPLG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (L (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  have hG3 : G n (L (P (P t))) := law_IG_M n (L (P (P t))) hM3
  exact hG3
#print axioms via_PPLG_GR

theorem via_PPLG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (L (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (L (P (P t))) := law_LH_H n (P (P t)) hH2
  have hG3 : G n (L (P (P t))) := law_IG_H n (L (P (P t))) hH3
  exact hG3
#print axioms via_PPLG_HR

theorem via_PPLG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (L (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  have hG3 : G n (L (P (P t))) := law_IG_M n (L (P (P t))) hM3
  exact hG3
#print axioms via_PPLG_MR

theorem via_PPLH_X (n t : B) (hX0 : X n t) : H n (L (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (L (P (P t))) := law_LH_H n (P (P t)) hH2
  exact hH3
#print axioms via_PPLH_X

theorem via_PPLH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (L (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hH3 : H n (L (P (P t))) := law_LH_H n (P (P t)) hH2
  exact hH3
#print axioms via_PPLH_HR

theorem via_PPLH_GRO (n t : B) (hG0 : G n t) (hR0 : R t) (hO0 : O t) : H n (L (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (L (P (P t))) := law_LC_O n (P (P t)) hO2
  have hH3 : H n (L (P (P t))) := law_IH_MC n (L (P (P t))) hM3 hC3
  exact hH3
#print axioms via_PPLH_GRO

theorem via_PPLM_X (n t : B) (hX0 : X n t) : M n (L (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPLM_X

theorem via_PPLM_GR (n t : B) (hG0 : G n t) (hR0 : R t) : M n (L (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPLM_GR

theorem via_PPLM_HR (n t : B) (hH0 : H n t) (hR0 : R t) : M n (L (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPLM_HR

theorem via_PPLM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (L (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hM3 : M n (L (P (P t))) := law_LM_G n (P (P t)) hG2
  exact hM3
#print axioms via_PPLM_MR

theorem via_PPLR_M (n t : B) (hM0 : M n t) : R (L (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hR3 : R (L (P (P t))) := law_LR_RE n (P (P t)) hR2 hE2
  exact hR3
#print axioms via_PPLR_M

theorem via_PPLR_E (n t : B) (hE0 : E t) : R (L (P (P t))) := by
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hR3 : R (L (P (P t))) := law_LR_RE n (P (P t)) hR2 hE2
  exact hR3
#print axioms via_PPLR_E

theorem via_PPLE_nil (n t : B) : E (L (P (P t))) := by
  have hE3 : E (L (P (P t))) := law_LE_nil n (P (P t))
  exact hE3
#print axioms via_PPLE_nil

theorem via_PPLC_X (n t : B) (hX0 : X n t) : C (L (P (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (L (P (P t))) := law_LC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPLC_X

theorem via_PPLC_HR (n t : B) (hH0 : H n t) (hR0 : R t) : C (L (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (L (P (P t))) := law_LC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPLC_HR

theorem via_PPLC_O (n t : B) (hO0 : O t) : C (L (P (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hC3 : C (L (P (P t))) := law_LC_O n (P (P t)) hO2
  exact hC3
#print axioms via_PPLC_O

theorem via_PPPG_X (n t : B) (hX0 : X n t) : G n (P (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hG1 : G n (P t) := law_IG_H n (P t) hH1
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hG3 : G n (P (P (P t))) := law_PG_GR n (P (P t)) hG2 hR2
  exact hG3
#print axioms via_PPPG_X

theorem via_PPPG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (P (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hG3 : G n (P (P (P t))) := law_PG_GR n (P (P t)) hG2 hR2
  exact hG3
#print axioms via_PPPG_GR

theorem via_PPPG_HR (n t : B) (hH0 : H n t) (hR0 : R t) : G n (P (P (P t))) := by
  have hG0 : G n t := law_IG_H n t hH0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hG3 : G n (P (P (P t))) := law_PG_GR n (P (P t)) hG2 hR2
  exact hG3
#print axioms via_PPPG_HR

theorem via_PPPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hG3 : G n (P (P (P t))) := law_PG_GR n (P (P t)) hG2 hR2
  exact hG3
#print axioms via_PPPG_MR

theorem via_PPPH_X (n t : B) (hX0 : X n t) : H n (P (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  have hH3 : H n (P (P (P t))) := law_PH_X n (P (P t)) hX2
  exact hH3
#print axioms via_PPPH_X

theorem via_PPPH_HR (n t : B) (hH0 : H n t) (hR0 : R t) : H n (P (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  have hH3 : H n (P (P (P t))) := law_PH_X n (P (P t)) hX2
  exact hH3
#print axioms via_PPPH_HR

theorem via_PPPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (P (P t))) := by
  have hG0 : G n t := law_IG_M n t hM0
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hG3 : G n (P (P (P t))) := law_PG_GR n (P (P t)) hG2 hR2
  have hR3 : R (P (P (P t))) := law_PR_nil n (P (P t))
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hE3 : E (P (P (P t))) := law_PE_E n (P (P t)) hE2
  have hM3 : M n (P (P (P t))) := law_IM_GRE n (P (P (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PPPM_MR

theorem via_PPPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (P (P t))) := by
  have hG1 : G n (P t) := law_PG_GR n t hG0 hR0
  have hR1 : R (P t) := law_PR_nil n t
  have hG2 : G n (P (P t)) := law_PG_GR n (P t) hG1 hR1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hG3 : G n (P (P (P t))) := law_PG_GR n (P (P t)) hG2 hR2
  have hR3 : R (P (P (P t))) := law_PR_nil n (P (P t))
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hE3 : E (P (P (P t))) := law_PE_E n (P (P t)) hE2
  have hM3 : M n (P (P (P t))) := law_IM_GRE n (P (P (P t))) hG3 hR3 hE3
  exact hM3
#print axioms via_PPPM_GRE

theorem via_PPPX_X (n t : B) (hX0 : X n t) : X n (P (P (P t))) := by
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  have hH3 : H n (P (P (P t))) := law_PH_X n (P (P t)) hX2
  have hR3 : R (P (P (P t))) := law_PR_nil n (P (P t))
  have hX3 : X n (P (P (P t))) := law_IX_HR n (P (P (P t))) hH3 hR3
  exact hX3
#print axioms via_PPPX_X

theorem via_PPPX_HR (n t : B) (hH0 : H n t) (hR0 : R t) : X n (P (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hH1 : H n (P t) := law_PH_X n t hX0
  have hR1 : R (P t) := law_PR_nil n t
  have hX1 : X n (P t) := law_IX_HR n (P t) hH1 hR1
  have hH2 : H n (P (P t)) := law_PH_X n (P t) hX1
  have hR2 : R (P (P t)) := law_PR_nil n (P t)
  have hX2 : X n (P (P t)) := law_IX_HR n (P (P t)) hH2 hR2
  have hH3 : H n (P (P (P t))) := law_PH_X n (P (P t)) hX2
  have hR3 : R (P (P (P t))) := law_PR_nil n (P (P t))
  have hX3 : X n (P (P (P t))) := law_IX_HR n (P (P (P t))) hH3 hR3
  exact hX3
#print axioms via_PPPX_HR

theorem via_PPPR_nil (n t : B) : R (P (P (P t))) := by
  have hR3 : R (P (P (P t))) := law_PR_nil n (P (P t))
  exact hR3
#print axioms via_PPPR_nil

theorem via_PPPE_M (n t : B) (hM0 : M n t) : E (P (P (P t))) := by
  have hE0 : E t := law_IE_M n t hM0
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hE3 : E (P (P (P t))) := law_PE_E n (P (P t)) hE2
  exact hE3
#print axioms via_PPPE_M

theorem via_PPPE_E (n t : B) (hE0 : E t) : E (P (P (P t))) := by
  have hE1 : E (P t) := law_PE_E n t hE0
  have hE2 : E (P (P t)) := law_PE_E n (P t) hE1
  have hE3 : E (P (P (P t))) := law_PE_E n (P (P t)) hE2
  exact hE3
#print axioms via_PPPE_E

theorem via_PPPO_X (n t : B) (hX0 : X n t) : O (P (P (P t))) := by
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hO3 : O (P (P (P t))) := law_PO_O n (P (P t)) hO2
  exact hO3
#print axioms via_PPPO_X

theorem via_PPPO_HR (n t : B) (hH0 : H n t) (hR0 : R t) : O (P (P (P t))) := by
  have hX0 : X n t := law_IX_HR n t hH0 hR0
  have hO0 : O t := law_IO_X n t hX0
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hO3 : O (P (P (P t))) := law_PO_O n (P (P t)) hO2
  exact hO3
#print axioms via_PPPO_HR

theorem via_PPPO_O (n t : B) (hO0 : O t) : O (P (P (P t))) := by
  have hO1 : O (P t) := law_PO_O n t hO0
  have hO2 : O (P (P t)) := law_PO_O n (P t) hO1
  have hO3 : O (P (P (P t))) := law_PO_O n (P (P t)) hO2
  exact hO3
#print axioms via_PPPO_O

end ProofNodes
