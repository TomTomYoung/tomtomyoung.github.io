import Remainder
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_W_SQSS (t : B) (ht : W t) : C (S (S (Q (S t)))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [2] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.inc,.sq,.inc,.inc] a 3 (by decide) (by decide) h5
#print axioms test_W_SQSS

theorem test_W_SQDS (t : B) (ht : W t) : C (S (D (Q (S t)))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .twice [2] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h5
#print axioms test_W_SQDS

theorem test_A_DSQS (t : B) : C (S (Q (S (D t)))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  exact finish [.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h4
#print axioms test_A_DSQS

theorem test_W_DSQS (t : B) (ht : W t) : C (S (Q (S (D t)))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h5
#print axioms test_W_DSQS

theorem test_A_DQSS (t : B) : C (S (S (Q (D t)))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  exact finish [.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h4
#print axioms test_A_DQSS

theorem test_W_DQSS (t : B) (ht : W t) : C (S (S (Q (D t)))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h5
#print axioms test_W_DQSS

theorem test_A_SDSQS (t : B) : C (S (Q (S (D (S t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.inc,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_SDSQS

theorem test_W_SDSQS (t : B) (ht : W t) : C (S (Q (S (D (S t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_SDSQS

theorem test_A_SDQSS (t : B) : C (S (S (Q (D (S t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.inc,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_SDQSS

theorem test_W_SDQSS (t : B) (ht : W t) : C (S (S (Q (D (S t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_SDQSS

theorem test_W_SDQDS (t : B) (ht : W t) : C (S (D (Q (D (S t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .twice [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.twice,.inc] a 3 (by decide) (by decide) h6
#print axioms test_W_SDQDS

theorem test_W_SQQSS (t : B) (ht : W t) : C (S (S (Q (Q (S t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.sq,.sq,.inc,.inc] a 3 (by decide) (by decide) h6
#print axioms test_W_SQQSS

theorem test_W_SQQDS (t : B) (ht : W t) : C (S (D (Q (Q (S t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.sq,.sq,.twice,.inc] a 3 (by decide) (by decide) h6
#print axioms test_W_SQQDS

theorem test_A_DSSSS (t : B) : C (S (S (S (S (D t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .inc [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.twice,.inc,.inc,.inc,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_DSSSS

theorem test_W_DSSSS (t : B) (ht : W t) : C (S (S (S (S (D t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.inc,.inc,.inc,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_DSSSS

theorem test_A_DSQQS (t : B) : C (S (Q (Q (S (D t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.twice,.inc,.sq,.sq,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_DSQQS

theorem test_W_DSQQS (t : B) (ht : W t) : C (S (Q (Q (S (D t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.inc,.sq,.sq,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_DSQQS

theorem test_A_DDSQS (t : B) : C (S (Q (S (D (D t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.twice,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_DDSQS

theorem test_W_DDSQS (t : B) (ht : W t) : C (S (Q (S (D (D t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_DDSQS

theorem test_A_DDQSS (t : B) : C (S (S (Q (D (D t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.twice,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_DDQSS

theorem test_W_DDQSS (t : B) (ht : W t) : C (S (S (Q (D (D t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_DDQSS

theorem test_A_DQSQS (t : B) : C (S (Q (S (Q (D t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.twice,.sq,.inc,.sq,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_DQSQS

theorem test_W_DQSQS (t : B) (ht : W t) : C (S (Q (S (Q (D t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.sq,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_DQSQS

theorem test_A_DQQSS (t : B) : C (S (S (Q (Q (D t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.twice,.sq,.sq,.inc,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_DQQSS

theorem test_W_DQQSS (t : B) (ht : W t) : C (S (S (Q (Q (D t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.sq,.sq,.inc,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_DQQSS

theorem test_W_QSSQS (t : B) (ht : W t) : C (S (Q (S (S (Q t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 5 (by decide) a
  have h1 := move .sq [0,1,4] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .inc [2,3] h3 (by decide)
  have h5 := move .sq [4] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.inc,.inc,.sq,.inc] a 5 (by decide) (by decide) h6
#print axioms test_W_QSSQS

theorem test_A_QSQSS (t : B) : C (S (S (Q (S (Q t))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [2] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.inc,.sq,.inc,.inc] t 3 (by decide) (by decide) h5
#print axioms test_A_QSQSS

theorem test_W_QSQSS (t : B) (ht : W t) : C (S (S (Q (S (Q t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.inc,.sq,.inc,.inc] a 3 (by decide) (by decide) h6
#print axioms test_W_QSQSS

theorem test_A_QSQDS (t : B) : C (S (D (Q (S (Q t))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .twice [2] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.inc,.sq,.twice,.inc] t 3 (by decide) (by decide) h5
#print axioms test_A_QSQDS

theorem test_W_QSQDS (t : B) (ht : W t) : C (S (D (Q (S (Q t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h6
#print axioms test_W_QSQDS

theorem test_A_QDSQS (t : B) : C (S (Q (S (D (Q t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_QDSQS

theorem test_W_QDSQS (t : B) (ht : W t) : C (S (Q (S (D (Q t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_QDSQS

theorem test_A_QDQSS (t : B) : C (S (S (Q (D (Q t))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h5
#print axioms test_A_QDQSS

theorem test_W_QDQSS (t : B) (ht : W t) : C (S (S (Q (D (Q t))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h6
#print axioms test_W_QDQSS

theorem test_A_SSDSQS (t : B) : C (S (Q (S (D (S (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.inc,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SSDSQS

theorem test_W_SSDSQS (t : B) (ht : W t) : C (S (Q (S (D (S (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .inc [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.inc,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SSDSQS

theorem test_A_SSDQSS (t : B) : C (S (S (Q (D (S (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.inc,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SSDQSS

theorem test_W_SSDQSS (t : B) (ht : W t) : C (S (S (Q (D (S (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .inc [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.inc,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SSDQSS

theorem test_A_SDSSSS (t : B) : C (S (S (S (S (D (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.twice,.inc,.inc,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SDSSSS

theorem test_W_SDSSSS (t : B) (ht : W t) : C (S (S (S (S (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.inc,.inc,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SDSSSS

theorem test_A_SDSQQS (t : B) : C (S (Q (Q (S (D (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.twice,.inc,.sq,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SDSQQS

theorem test_W_SDSQQS (t : B) (ht : W t) : C (S (Q (Q (S (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.inc,.sq,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SDSQQS

theorem test_A_SDDSQS (t : B) : C (S (Q (S (D (D (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.twice,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SDDSQS

theorem test_W_SDDSQS (t : B) (ht : W t) : C (S (Q (S (D (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SDDSQS

theorem test_A_SDDQSS (t : B) : C (S (S (Q (D (D (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.twice,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SDDQSS

theorem test_W_SDDQSS (t : B) (ht : W t) : C (S (S (Q (D (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SDDQSS

theorem test_W_SDDQDS (t : B) (ht : W t) : C (S (D (Q (D (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .twice [1,2] h2 (by decide)
  have h4 := move .twice [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.twice,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SDDQDS

theorem test_A_SDQSQS (t : B) : C (S (Q (S (Q (D (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.twice,.sq,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SDQSQS

theorem test_W_SDQSQS (t : B) (ht : W t) : C (S (Q (S (Q (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SDQSQS

theorem test_A_SDQQSS (t : B) : C (S (S (Q (Q (D (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.twice,.sq,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SDQQSS

theorem test_W_SDQQSS (t : B) (ht : W t) : C (S (S (Q (Q (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SDQQSS

theorem test_W_SDQQDS (t : B) (ht : W t) : C (S (D (Q (Q (D (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .twice [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SDQQDS

theorem test_W_SQSDDS (t : B) (ht : W t) : C (S (D (D (S (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [2] h3 (by decide)
  have h5 := move .twice [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.inc,.twice,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQSDDS

theorem test_A_SQSQSS (t : B) : C (S (S (Q (S (Q (S t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .inc [0,1,2] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.sq,.inc,.sq,.inc,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_SQSQSS

theorem test_W_SQSQSS (t : B) (ht : W t) : C (S (S (Q (S (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.inc,.sq,.inc,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQSQSS

theorem test_A_SQSQDS (t : B) : C (S (D (Q (S (Q (S t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .inc [0,1,2] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.sq,.inc,.sq,.twice,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_SQSQDS

theorem test_W_SQSQDS (t : B) (ht : W t) : C (S (D (Q (S (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQSQDS

theorem test_A_SQDSQS (t : B) : C (S (Q (S (D (Q (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.sq,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SQDSQS

theorem test_W_SQDSQS (t : B) (ht : W t) : C (S (Q (S (D (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SQDSQS

theorem test_W_SQDDDS (t : B) (ht : W t) : C (S (D (D (D (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .twice [2] h3 (by decide)
  have h5 := move .twice [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.twice,.twice,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQDDDS

theorem test_A_SQDQSS (t : B) : C (S (S (Q (D (Q (S t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .inc [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.inc,.sq,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_SQDQSS

theorem test_W_SQDQSS (t : B) (ht : W t) : C (S (S (Q (D (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_SQDQSS

theorem test_W_SQDQDS (t : B) (ht : W t) : C (S (D (Q (D (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .twice [2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.twice,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQDQDS

theorem test_W_SQQQSS (t : B) (ht : W t) : C (S (S (Q (Q (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.sq,.sq,.inc,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQQQSS

theorem test_W_SQQQDS (t : B) (ht : W t) : C (S (D (Q (Q (Q (S t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.inc,.sq,.sq,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_SQQQDS

theorem test_A_DSSSQS (t : B) : C (S (Q (S (S (S (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .inc [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.inc,.inc,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DSSSQS

theorem test_W_DSSSQS (t : B) (ht : W t) : C (S (Q (S (S (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.inc,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DSSSQS

theorem test_A_DSSQSS (t : B) : C (S (S (Q (S (S (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .inc [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.inc,.inc,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DSSQSS

theorem test_W_DSSQSS (t : B) (ht : W t) : C (S (S (Q (S (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.inc,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DSSQSS

theorem test_W_DSSQDS (t : B) (ht : W t) : C (S (D (Q (S (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0,2] h1 (by decide)
  have h3 := move .inc [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_DSSQDS

theorem test_A_DSDSQS (t : B) : C (S (Q (S (D (S (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.inc,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DSDSQS

theorem test_W_DSDSQS (t : B) (ht : W t) : C (S (Q (S (D (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DSDSQS

theorem test_A_DSDQSS (t : B) : C (S (S (Q (D (S (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.inc,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DSDQSS

theorem test_W_DSDQSS (t : B) (ht : W t) : C (S (S (Q (D (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DSDQSS

theorem test_A_DSQSSS (t : B) : C (S (S (S (Q (S (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.inc,.sq,.inc,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DSQSSS

theorem test_W_DSQSSS (t : B) (ht : W t) : C (S (S (S (Q (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.sq,.inc,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DSQSSS

theorem test_A_DSQQQS (t : B) : C (S (Q (Q (Q (S (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .inc [1] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.inc,.sq,.sq,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DSQQQS

theorem test_W_DSQQQS (t : B) (ht : W t) : C (S (Q (Q (Q (S (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.inc,.sq,.sq,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DSQQQS

theorem test_A_DDSSSS (t : B) : C (S (S (S (S (D (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.twice,.inc,.inc,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DDSSSS

theorem test_W_DDSSSS (t : B) (ht : W t) : C (S (S (S (S (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.inc,.inc,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DDSSSS

theorem test_W_DDSQSS (t : B) (ht : W t) : C (S (S (Q (S (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0,2] h1 (by decide)
  have h3 := move .twice [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.inc,.sq,.inc,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_DDSQSS

theorem test_W_DDSQDS (t : B) (ht : W t) : C (S (D (Q (S (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0,2] h1 (by decide)
  have h3 := move .twice [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_DDSQDS

theorem test_A_DDSQQS (t : B) : C (S (Q (Q (S (D (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.twice,.inc,.sq,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DDSQQS

theorem test_W_DDSQQS (t : B) (ht : W t) : C (S (Q (Q (S (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.inc,.sq,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DDSQQS

theorem test_A_DDDSQS (t : B) : C (S (Q (S (D (D (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.twice,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DDDSQS

theorem test_W_DDDSQS (t : B) (ht : W t) : C (S (Q (S (D (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DDDSQS

theorem test_A_DDDQSS (t : B) : C (S (S (Q (D (D (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.twice,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DDDQSS

theorem test_W_DDDQSS (t : B) (ht : W t) : C (S (S (Q (D (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DDDQSS

theorem test_A_DDQSQS (t : B) : C (S (Q (S (Q (D (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.twice,.sq,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DDQSQS

theorem test_W_DDQSQS (t : B) (ht : W t) : C (S (Q (S (Q (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.sq,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DDQSQS

theorem test_A_DDQQSS (t : B) : C (S (S (Q (Q (D (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.twice,.sq,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DDQQSS

theorem test_W_DDQQSS (t : B) (ht : W t) : C (S (S (Q (Q (D (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.twice,.sq,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DDQQSS

theorem test_A_DQSSSS (t : B) : C (S (S (S (S (Q (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.inc,.inc,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DQSSSS

theorem test_W_DQSSSS (t : B) (ht : W t) : C (S (S (S (S (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.inc,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DQSSSS

theorem test_A_DQSQSS (t : B) : C (S (S (Q (S (Q (D t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .twice [0,1,2] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.inc,.sq,.inc,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_DQSQSS

theorem test_W_DQSQSS (t : B) (ht : W t) : C (S (S (Q (S (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0,2] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.sq,.inc,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_DQSQSS

theorem test_A_DQSQDS (t : B) : C (S (D (Q (S (Q (D t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .twice [0,1,2] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.inc,.sq,.twice,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_DQSQDS

theorem test_W_DQSQDS (t : B) (ht : W t) : C (S (D (Q (S (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0,2] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_DQSQDS

theorem test_A_DQSQQS (t : B) : C (S (Q (Q (S (Q (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.inc,.sq,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DQSQQS

theorem test_W_DQSQQS (t : B) (ht : W t) : C (S (Q (Q (S (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.sq,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DQSQQS

theorem test_A_DQDSQS (t : B) : C (S (Q (S (D (Q (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DQDSQS

theorem test_W_DQDSQS (t : B) (ht : W t) : C (S (Q (S (D (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DQDSQS

theorem test_A_DQDQSS (t : B) : C (S (S (Q (D (Q (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DQDQSS

theorem test_W_DQDQSS (t : B) (ht : W t) : C (S (S (Q (D (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DQDQSS

theorem test_A_DQQSQS (t : B) : C (S (Q (S (Q (Q (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.sq,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DQQSQS

theorem test_W_DQQSQS (t : B) (ht : W t) : C (S (Q (S (Q (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.sq,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DQQSQS

theorem test_A_DQQQSS (t : B) : C (S (S (Q (Q (Q (D t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .twice [0] h0 (by decide)
  have h2 := move .sq [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.twice,.sq,.sq,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_DQQQSS

theorem test_W_DQQQSS (t : B) (ht : W t) : C (S (S (Q (Q (Q (D t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.twice,.sq,.sq,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_DQQQSS

theorem test_A_QSDSQS (t : B) : C (S (Q (S (D (S (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QSDSQS

theorem test_W_QSDSQS (t : B) (ht : W t) : C (S (Q (S (D (S (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.inc,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QSDSQS

theorem test_A_QSDQSS (t : B) : C (S (S (Q (D (S (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QSDQSS

theorem test_W_QSDQSS (t : B) (ht : W t) : C (S (S (Q (D (S (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.inc,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QSDQSS

theorem test_A_QSDQDS (t : B) : C (S (D (Q (D (S (Q t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .twice [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.twice,.sq,.twice,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_QSDQDS

theorem test_W_QSDQDS (t : B) (ht : W t) : C (S (D (Q (D (S (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .twice [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.inc,.twice,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_QSDQDS

theorem test_A_QSQQSS (t : B) : C (S (S (Q (Q (S (Q t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.sq,.sq,.inc,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_QSQQSS

theorem test_W_QSQQSS (t : B) (ht : W t) : C (S (S (Q (Q (S (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.inc,.sq,.sq,.inc,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_QSQQSS

theorem test_A_QSQQDS (t : B) : C (S (D (Q (Q (S (Q t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .inc [1,2] h1 (by decide)
  have h3 := move .sq [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.inc,.sq,.sq,.twice,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_QSQQDS

theorem test_W_QSQQDS (t : B) (ht : W t) : C (S (D (Q (Q (S (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.inc,.sq,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_QSQQDS

theorem test_A_QDSSSS (t : B) : C (S (S (S (S (D (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .inc [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.inc,.inc,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QDSSSS

theorem test_W_QDSSSS (t : B) (ht : W t) : C (S (S (S (S (D (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .inc [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.twice,.inc,.inc,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QDSSSS

theorem test_A_QDSQQS (t : B) : C (S (Q (Q (S (D (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .inc [1] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.inc,.sq,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QDSQQS

theorem test_W_QDSQQS (t : B) (ht : W t) : C (S (Q (Q (S (D (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.twice,.inc,.sq,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QDSQQS

theorem test_A_QDDSQS (t : B) : C (S (Q (S (D (D (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QDDSQS

theorem test_W_QDDSQS (t : B) (ht : W t) : C (S (Q (S (D (D (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.twice,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QDDSQS

theorem test_A_QDDQSS (t : B) : C (S (S (Q (D (D (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QDDQSS

theorem test_W_QDDQSS (t : B) (ht : W t) : C (S (S (Q (D (D (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.twice,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QDDQSS

theorem test_A_QDQSQS (t : B) : C (S (Q (S (Q (D (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.sq,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QDQSQS

theorem test_W_QDQSQS (t : B) (ht : W t) : C (S (Q (S (Q (D (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.twice,.sq,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QDQSQS

theorem test_A_QDQQSS (t : B) : C (S (S (Q (Q (D (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .twice [0] h1 (by decide)
  have h3 := move .sq [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.twice,.sq,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QDQQSS

theorem test_W_QDQQSS (t : B) (ht : W t) : C (S (S (Q (Q (D (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.twice,.sq,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QDQQSS

theorem test_A_QQSSQS (t : B) : C (S (Q (S (S (Q (Q t)))))) := by
  have h0 := firstOK 5 (by decide) t
  have h1 := move .sq [0,1,4] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .inc [2,3] h3 (by decide)
  have h5 := move .sq [4] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.inc,.inc,.sq,.inc] t 5 (by decide) (by decide) h6
#print axioms test_A_QQSSQS

theorem test_W_QQSSQS (t : B) (ht : W t) : C (S (Q (S (S (Q (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 5 (by decide) a
  have h1 := move .sq [0,1,4] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .inc [2,3] h4 (by decide)
  have h6 := move .sq [4] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.sq,.inc,.inc,.sq,.inc] a 5 (by decide) (by decide) h7
#print axioms test_W_QQSSQS

theorem test_A_QQSQSS (t : B) : C (S (S (Q (S (Q (Q t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .inc [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.inc,.sq,.inc,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_QQSQSS

theorem test_W_QQSQSS (t : B) (ht : W t) : C (S (S (Q (S (Q (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.sq,.inc,.sq,.inc,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_QQSQSS

theorem test_A_QQSQDS (t : B) : C (S (D (Q (S (Q (Q t)))))) := by
  have h0 := firstOK 3 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .inc [1,2] h2 (by decide)
  have h4 := move .sq [1] h3 (by decide)
  have h5 := move .twice [2] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.inc,.sq,.twice,.inc] t 3 (by decide) (by decide) h6
#print axioms test_A_QQSQDS

theorem test_W_QQSQDS (t : B) (ht : W t) : C (S (D (Q (S (Q (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 3 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .inc [1,2] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .twice [2] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.sq,.inc,.sq,.twice,.inc] a 3 (by decide) (by decide) h7
#print axioms test_W_QQSQDS

theorem test_A_QQDSQS (t : B) : C (S (Q (S (D (Q (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .inc [1] h3 (by decide)
  have h5 := move .sq [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.twice,.inc,.sq,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QQDSQS

theorem test_W_QQDSQS (t : B) (ht : W t) : C (S (Q (S (D (Q (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .sq [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.sq,.twice,.inc,.sq,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QQDSQS

theorem test_A_QQDQSS (t : B) : C (S (S (Q (D (Q (Q t)))))) := by
  have h0 := firstOK 2 (by decide) t
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .twice [0] h2 (by decide)
  have h4 := move .sq [0] h3 (by decide)
  have h5 := move .inc [1] h4 (by decide)
  have h6 := move .inc [0] h5 (by decide)
  exact finish [.sq,.sq,.twice,.sq,.inc,.inc] t 2 (by decide) (by decide) h6
#print axioms test_A_QQDQSS

theorem test_W_QQDQSS (t : B) (ht : W t) : C (S (S (Q (D (Q (Q t)))))) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  have h0 := firstOK 2 (by decide) a
  have h1 := move .sq [0,1] h0 (by decide)
  have h2 := move .sq [0,1] h1 (by decide)
  have h3 := move .sq [0,1] h2 (by decide)
  have h4 := move .twice [0] h3 (by decide)
  have h5 := move .sq [0] h4 (by decide)
  have h6 := move .inc [1] h5 (by decide)
  have h7 := move .inc [0] h6 (by decide)
  exact finish [.sq,.sq,.sq,.twice,.sq,.inc,.inc] a 2 (by decide) (by decide) h7
#print axioms test_W_QQDQSS

end ProofNodes
