import Relations
namespace ProofNodes
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem memory_SSSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (S (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 5 1 (by decide) (by decide) (by decide)
#print axioms memory_SSSR_RE

theorem memory_SDSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (D (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 7 1 (by decide) (by decide) (by decide)
#print axioms memory_SDSR_RE

theorem memory_SFSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (F (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 7 1 (by decide) (by decide) (by decide)
#print axioms memory_SFSR_RE

theorem memory_SLSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (L (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 7 1 (by decide) (by decide) (by decide)
#print axioms memory_SLSR_RE

theorem memory_SPSW_RE (_n t : B) (hR0 : R t) (hE0 : E t) : W (S (P (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨2, by decide⟩
#print axioms memory_SPSW_RE

theorem memory_DDSW_RE (_n t : B) (hR0 : R t) (hE0 : E t) : W (S (D (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨3, by decide⟩
#print axioms memory_DDSW_RE

theorem memory_DDSC_RE (_n t : B) (hR0 : R t) (hE0 : E t) : C (S (D (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨3, by decide, by decide, by decide⟩
#print axioms memory_DDSC_RE

theorem memory_DQSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (Q (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 17 3 (by decide) (by decide) (by decide)
#print axioms memory_DQSR_RE

theorem memory_DFSW_RE (_n t : B) (hR0 : R t) (hE0 : E t) : W (S (F (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨5, by decide⟩
#print axioms memory_DFSW_RE

theorem memory_DFSC_RE (_n t : B) (hR0 : R t) (hE0 : E t) : C (S (F (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨5, by decide, by decide, by decide⟩
#print axioms memory_DFSC_RE

theorem memory_DLSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (L (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 13 2 (by decide) (by decide) (by decide)
#print axioms memory_DLSR_RE

theorem memory_QDSW_RE (_n t : B) (hR0 : R t) (hE0 : E t) : W (S (D (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨3, by decide⟩
#print axioms memory_QDSW_RE

theorem memory_QDSC_RE (_n t : B) (hR0 : R t) (hE0 : E t) : C (S (D (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨3, by decide, by decide, by decide⟩
#print axioms memory_QDSC_RE

theorem memory_QQSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (Q (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 17 3 (by decide) (by decide) (by decide)
#print axioms memory_QQSR_RE

theorem memory_QFSW_RE (_n t : B) (hR0 : R t) (hE0 : E t) : W (S (F (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨5, by decide⟩
#print axioms memory_QFSW_RE

theorem memory_QFSC_RE (_n t : B) (hR0 : R t) (hE0 : E t) : C (S (F (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact ⟨5, by decide, by decide, by decide⟩
#print axioms memory_QFSC_RE

theorem memory_QLSR_RE (_n t : B) (hR0 : R t) (hE0 : E t) : R (S (L (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  rw [et]
  exact primeCert 13 2 (by decide) (by decide) (by decide)
#print axioms memory_QLSR_RE

theorem memory_SSPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (S (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_SSPG_GRE

theorem memory_SSPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (S (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SSPM_GRE

theorem memory_SDPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_SDPG_GRE

theorem memory_SDPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SDPM_GRE

theorem memory_SQSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (Q (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SQSM_GRE

theorem memory_SQDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (Q (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SQDM_GRE

theorem memory_SFPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_SFPG_GRE

theorem memory_SFPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SFPM_GRE

theorem memory_SLPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_SLPG_GRE

theorem memory_SLPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SLPM_GRE

theorem memory_SPSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (P (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SPSM_GRE

theorem memory_SPDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (P (S t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_SPDM_GRE

theorem memory_DSSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (S (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_DSSM_GRE

theorem memory_DSDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_DSDM_GRE

theorem memory_DDPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_DDPG_GRE

theorem memory_DDPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_DDPM_GRE

theorem memory_DQPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (Q (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_DQPG_GRE

theorem memory_DQPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (Q (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_DQPM_GRE

theorem memory_DFPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_DFPG_GRE

theorem memory_DFPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_DFPM_GRE

theorem memory_DLPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_DLPG_GRE

theorem memory_DLPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L (D t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_DLPM_GRE

theorem memory_QSSM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (S (S (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_QSSM_GRE

theorem memory_QSDM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (D (S (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_QSDM_GRE

theorem memory_QDPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (D (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_QDPG_GRE

theorem memory_QDPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (D (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_QDPM_GRE

theorem memory_QQPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (Q (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_QQPG_GRE

theorem memory_QQPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (Q (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_QQPM_GRE

theorem memory_QFPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (F (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_QFPG_GRE

theorem memory_QFPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (F (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_QFPM_GRE

theorem memory_QLPG_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : G n (P (L (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  unfold G; decide
#print axioms memory_QLPG_GRE

theorem memory_QLPM_GRE (n t : B) (hG0 : G n t) (hR0 : R t) (hE0 : E t) : M n (P (L (Q t))) := by
  have et : t = ⟨2, by decide⟩ := Subtype.ext (onlyTwo hR0 hE0)
  have en : n = ⟨2, by decide⟩ := by
    have h : n.val ≤ t.val := hG0
    have := n.property
    apply Subtype.ext
    change n.val = 2
    rw [et] at h
    change n.val ≤ 2 at h
    omega
  rw [en, et]
  intro d hd le
  change d ≤ 2 at le
  have : d = 2 := by omega
  rw [this]; decide
#print axioms memory_QLPM_GRE

theorem memory_DQSC_W (_n t : B) (hW0 : W t) : C (S (Q (D t))) := by
  exact splitFactors (remember (shift (hW0)))
#print axioms memory_DQSC_W

theorem memory_QQPG_GR (n t : B) (hG0 : G n t) (hR0 : R t) : G n (P (Q (Q t))) := by
  rw [leastSquare, leastSquare, primeFix hR0]
  exact hG0
#print axioms memory_QQPG_GR

theorem memory_SSSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (S (S t))) := by
  exact memory_SSSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_SSSR_MR

theorem memory_SDSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (D (S t))) := by
  exact memory_SDSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_SDSR_MR

theorem memory_SFSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (F (S t))) := by
  exact memory_SFSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_SFSR_MR

theorem memory_SLSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (L (S t))) := by
  exact memory_SLSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_SLSR_MR

theorem memory_SPSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (P (S t))) := by
  exact memory_SPSW_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_SPSW_MR

theorem memory_DDSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (D (D t))) := by
  exact memory_DDSW_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_DDSW_MR

theorem memory_DDSC_MR (n t : B) (hM0 : M n t) (hR0 : R t) : C (S (D (D t))) := by
  exact memory_DDSC_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_DDSC_MR

theorem memory_DQSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (Q (D t))) := by
  exact memory_DQSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_DQSR_MR

theorem memory_DFSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (F (D t))) := by
  exact memory_DFSW_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_DFSW_MR

theorem memory_DFSC_MR (n t : B) (hM0 : M n t) (hR0 : R t) : C (S (F (D t))) := by
  exact memory_DFSC_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_DFSC_MR

theorem memory_DLSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (L (D t))) := by
  exact memory_DLSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_DLSR_MR

theorem memory_QDSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (D (Q t))) := by
  exact memory_QDSW_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_QDSW_MR

theorem memory_QDSC_MR (n t : B) (hM0 : M n t) (hR0 : R t) : C (S (D (Q t))) := by
  exact memory_QDSC_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_QDSC_MR

theorem memory_QQSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (Q (Q t))) := by
  exact memory_QQSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_QQSR_MR

theorem memory_QFSW_MR (n t : B) (hM0 : M n t) (hR0 : R t) : W (S (F (Q t))) := by
  exact memory_QFSW_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_QFSW_MR

theorem memory_QFSC_MR (n t : B) (hM0 : M n t) (hR0 : R t) : C (S (F (Q t))) := by
  exact memory_QFSC_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_QFSC_MR

theorem memory_QLSR_MR (n t : B) (hM0 : M n t) (hR0 : R t) : R (S (L (Q t))) := by
  exact memory_QLSR_RE n t hR0 (law_IE_M n t hM0)
#print axioms memory_QLSR_MR

theorem memory_SSPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (S (S t))) := by
  exact memory_SSPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SSPG_MR

theorem memory_SSPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (S (S t))) := by
  exact memory_SSPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SSPM_MR

theorem memory_SDPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (D (S t))) := by
  exact memory_SDPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SDPG_MR

theorem memory_SDPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (D (S t))) := by
  exact memory_SDPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SDPM_MR

theorem memory_SQSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (Q (S t))) := by
  exact memory_SQSM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SQSM_MR

theorem memory_SQDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (Q (S t))) := by
  exact memory_SQDM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SQDM_MR

theorem memory_SFPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F (S t))) := by
  exact memory_SFPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SFPG_MR

theorem memory_SFPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F (S t))) := by
  exact memory_SFPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SFPM_MR

theorem memory_SLPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L (S t))) := by
  exact memory_SLPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SLPG_MR

theorem memory_SLPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L (S t))) := by
  exact memory_SLPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SLPM_MR

theorem memory_SPSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (P (S t))) := by
  exact memory_SPSM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SPSM_MR

theorem memory_SPDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (P (S t))) := by
  exact memory_SPDM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_SPDM_MR

theorem memory_DSSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (S (D t))) := by
  exact memory_DSSM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DSSM_MR

theorem memory_DSDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (S (D t))) := by
  exact memory_DSDM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DSDM_MR

theorem memory_DDPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (D (D t))) := by
  exact memory_DDPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DDPG_MR

theorem memory_DDPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (D (D t))) := by
  exact memory_DDPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DDPM_MR

theorem memory_DQPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (Q (D t))) := by
  exact memory_DQPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DQPG_MR

theorem memory_DQPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (Q (D t))) := by
  exact memory_DQPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DQPM_MR

theorem memory_DFPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F (D t))) := by
  exact memory_DFPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DFPG_MR

theorem memory_DFPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F (D t))) := by
  exact memory_DFPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DFPM_MR

theorem memory_DLPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L (D t))) := by
  exact memory_DLPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DLPG_MR

theorem memory_DLPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L (D t))) := by
  exact memory_DLPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_DLPM_MR

theorem memory_QSSM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (S (S (Q t))) := by
  exact memory_QSSM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QSSM_MR

theorem memory_QSDM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (D (S (Q t))) := by
  exact memory_QSDM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QSDM_MR

theorem memory_QDPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (D (Q t))) := by
  exact memory_QDPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QDPG_MR

theorem memory_QDPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (D (Q t))) := by
  exact memory_QDPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QDPM_MR

theorem memory_QQPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (Q (Q t))) := by
  exact memory_QQPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QQPG_MR

theorem memory_QQPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (Q (Q t))) := by
  exact memory_QQPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QQPM_MR

theorem memory_QFPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (F (Q t))) := by
  exact memory_QFPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QFPG_MR

theorem memory_QFPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (F (Q t))) := by
  exact memory_QFPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QFPM_MR

theorem memory_QLPG_MR (n t : B) (hM0 : M n t) (hR0 : R t) : G n (P (L (Q t))) := by
  exact memory_QLPG_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QLPG_MR

theorem memory_QLPM_MR (n t : B) (hM0 : M n t) (hR0 : R t) : M n (P (L (Q t))) := by
  exact memory_QLPM_GRE n t (law_IG_M n t hM0) hR0 (law_IE_M n t hM0)
#print axioms memory_QLPM_MR

theorem chain_QDQS_nil (t : B) : C (S (Q (D (Q t)))) := by
  exact splitFactors (remember (shift (r25 t)))
#print axioms chain_QDQS_nil

theorem chain_DDDQS_W (t : B) (hW0 : W t) : C (S (Q (D (D (D t))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (hW0)))))
#print axioms chain_DDDQS_W

theorem chain_DQDQS_nil (t : B) : C (S (Q (D (Q (D t))))) := by
  exact splitFactors (remember (shift (r25 (D t))))
#print axioms chain_DQDQS_nil

theorem chain_QQDQS_nil (t : B) : C (S (Q (D (Q (Q t))))) := by
  exact splitFactors (remember (shift (r25 (Q t))))
#print axioms chain_QQDQS_nil

theorem chain_DDQDQS_nil (t : B) : C (S (Q (D (Q (D (D t)))))) := by
  exact splitFactors (remember (shift (r25 (D (D t)))))
#print axioms chain_DDQDQS_nil

theorem chain_DQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D t)))))) := by
  exact splitFactors (remember (shift (r25 (Q (D t)))))
#print axioms chain_DQQDQS_nil

theorem chain_QDDDQS_nil (t : B) : C (S (Q (D (D (D (Q t)))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 t)))))
#print axioms chain_QDDDQS_nil

theorem chain_QDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q t)))))) := by
  exact splitFactors (remember (shift (r25 (D (Q t)))))
#print axioms chain_QDQDQS_nil

theorem chain_QQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q t)))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q t)))))
#print axioms chain_QQQDQS_nil

theorem chain_DDDDDQS_W (t : B) (hW0 : W t) : C (S (Q (D (D (D (D (D t))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (twiceSquare (shift (hW0)))))))
#print axioms chain_DDDDDQS_W

theorem chain_DDDQDQS_nil (t : B) : C (S (Q (D (Q (D (D (D t))))))) := by
  exact splitFactors (remember (shift (r25 (D (D (D t))))))
#print axioms chain_DDDQDQS_nil

theorem chain_DDQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D (D t))))))) := by
  exact splitFactors (remember (shift (r25 (Q (D (D t))))))
#print axioms chain_DDQQDQS_nil

theorem chain_DQDDDQS_nil (t : B) : C (S (Q (D (D (D (Q (D t))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 (D t))))))
#print axioms chain_DQDDDQS_nil

theorem chain_DQDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q (D t))))))) := by
  exact splitFactors (remember (shift (r25 (D (Q (D t))))))
#print axioms chain_DQDQDQS_nil

theorem chain_DQQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q (D t))))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q (D t))))))
#print axioms chain_DQQQDQS_nil

theorem chain_QDDQDQS_nil (t : B) : C (S (Q (D (Q (D (D (Q t))))))) := by
  exact splitFactors (remember (shift (r25 (D (D (Q t))))))
#print axioms chain_QDDQDQS_nil

theorem chain_QDQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D (Q t))))))) := by
  exact splitFactors (remember (shift (r25 (Q (D (Q t))))))
#print axioms chain_QDQQDQS_nil

theorem chain_QQDDDQS_nil (t : B) : C (S (Q (D (D (D (Q (Q t))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 (Q t))))))
#print axioms chain_QQDDDQS_nil

theorem chain_QQDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q (Q t))))))) := by
  exact splitFactors (remember (shift (r25 (D (Q (Q t))))))
#print axioms chain_QQDQDQS_nil

theorem chain_QQQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q (Q t))))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q (Q t))))))
#print axioms chain_QQQQDQS_nil

theorem chain_DDDDQDQS_nil (t : B) : C (S (Q (D (Q (D (D (D (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (D (D (D t)))))))
#print axioms chain_DDDDQDQS_nil

theorem chain_DDDQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D (D (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (D (D (D t)))))))
#print axioms chain_DDDQQDQS_nil

theorem chain_DDQDDDQS_nil (t : B) : C (S (Q (D (D (D (Q (D (D t)))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 (D (D t)))))))
#print axioms chain_DDQDDDQS_nil

theorem chain_DDQDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q (D (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (Q (D (D t)))))))
#print axioms chain_DDQDQDQS_nil

theorem chain_DDQQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q (D (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q (D (D t)))))))
#print axioms chain_DDQQQDQS_nil

theorem chain_DQDDQDQS_nil (t : B) : C (S (Q (D (Q (D (D (Q (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (D (Q (D t)))))))
#print axioms chain_DQDDQDQS_nil

theorem chain_DQDQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D (Q (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (D (Q (D t)))))))
#print axioms chain_DQDQQDQS_nil

theorem chain_DQQDDDQS_nil (t : B) : C (S (Q (D (D (D (Q (Q (D t)))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 (Q (D t)))))))
#print axioms chain_DQQDDDQS_nil

theorem chain_DQQDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q (Q (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (Q (Q (D t)))))))
#print axioms chain_DQQDQDQS_nil

theorem chain_DQQQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q (Q (D t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q (Q (D t)))))))
#print axioms chain_DQQQQDQS_nil

theorem chain_QDDDDDQS_nil (t : B) : C (S (Q (D (D (D (D (D (Q t)))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (twiceSquare (shift (r25 t)))))))
#print axioms chain_QDDDDDQS_nil

theorem chain_QDDDQDQS_nil (t : B) : C (S (Q (D (Q (D (D (D (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (D (D (Q t)))))))
#print axioms chain_QDDDQDQS_nil

theorem chain_QDDQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D (D (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (D (D (Q t)))))))
#print axioms chain_QDDQQDQS_nil

theorem chain_QDQDDDQS_nil (t : B) : C (S (Q (D (D (D (Q (D (Q t)))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 (D (Q t)))))))
#print axioms chain_QDQDDDQS_nil

theorem chain_QDQDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q (D (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (Q (D (Q t)))))))
#print axioms chain_QDQDQDQS_nil

theorem chain_QDQQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q (D (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q (D (Q t)))))))
#print axioms chain_QDQQQDQS_nil

theorem chain_QQDDQDQS_nil (t : B) : C (S (Q (D (Q (D (D (Q (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (D (Q (Q t)))))))
#print axioms chain_QQDDQDQS_nil

theorem chain_QQDQQDQS_nil (t : B) : C (S (Q (D (Q (Q (D (Q (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (D (Q (Q t)))))))
#print axioms chain_QQDQQDQS_nil

theorem chain_QQQDDDQS_nil (t : B) : C (S (Q (D (D (D (Q (Q (Q t)))))))) := by
  exact splitFactors (remember (shift (twiceSquare (shift (r25 (Q (Q t)))))))
#print axioms chain_QQQDDDQS_nil

theorem chain_QQQDQDQS_nil (t : B) : C (S (Q (D (Q (D (Q (Q (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (D (Q (Q (Q t)))))))
#print axioms chain_QQQDQDQS_nil

theorem chain_QQQQQDQS_nil (t : B) : C (S (Q (D (Q (Q (Q (Q (Q t)))))))) := by
  exact splitFactors (remember (shift (r25 (Q (Q (Q (Q t)))))))
#print axioms chain_QQQQQDQS_nil

end ProofNodes
