import Cells
namespace ProofNodes.Forest.Extension
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem mine_W_SSQSSDDS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_SSQSSDDS

theorem mine_W_SSQSDSSDS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_SSQSDSSDS

theorem mine_W_DSDQSSDDS (t : B) (ht : W t) : C (run [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSDQSSDDS

theorem mine_W_DSQDSDDDS (t : B) (ht : W t) : C (run [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSQDSDDDS

theorem mine_A_QSSQSSDDS (t : B) : C (run [.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QSSQSSDDS

theorem mine_W_SSSQSSSDDS (t : B) (ht : W t) : C (run [.inc,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.inc,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_SSSQSSSDDS

theorem mine_W_SSQSDSDSSS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.inc,.twice,.inc,.twice,.inc,.inc,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.inc,.inc,.sq,.inc,.twice,.inc,.twice,.inc,.inc,.inc] (by decide +kernel) a
#print axioms mine_W_SSQSDSDSSS

theorem mine_W_SSQDSSSSDS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.twice,.inc,.inc,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.inc,.inc,.sq,.twice,.inc,.inc,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_SSQDSSSSDS

theorem mine_A_SQSSQSSDDS (t : B) : C (run [.inc,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.inc] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_SQSSQSSDDS

theorem mine_W_DSDQSDSSDS (t : B) (ht : W t) : C (run [.twice,.inc,.twice,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.twice,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSDQSDSSDS

theorem mine_W_DSQDDSSDDS (t : B) (ht : W t) : C (run [.twice,.inc,.sq,.twice,.twice,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.sq,.twice,.twice,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSQDDSSDDS

theorem mine_W_DDSSQSSDDS (t : B) (ht : W t) : C (run [.twice,.twice,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.twice,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DDSSQSSDDS

theorem mine_A_DQSSQSSDDS (t : B) : C (run [.twice,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.twice] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_DQSSQSSDDS

theorem mine_W_DQSSQSSDDS (t : B) (ht : W t) : C (run [.twice,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.twice] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DQSSQSSDDS

theorem mine_A_QSSQSDSSDS (t : B) : C (run [.sq,.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  exact provePath [] [.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QSSQSDSSDS

theorem mine_A_QDSDQSSDDS (t : B) : C (run [.sq,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QDSDQSSDDS

theorem mine_W_QDSDQSSDDS (t : B) (ht : W t) : C (run [.sq,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QDSDQSSDDS

theorem mine_A_QDSQDSDDDS (t : B) : C (run [.sq,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  exact provePath [] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QDSQDSDDDS

theorem mine_W_QDSQDSDDDS (t : B) (ht : W t) : C (run [.sq,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QDSQDSDDDS

theorem mine_A_SSQSSQSSDDS (t : B) : C (run [.inc,.inc,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.inc,.inc] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_SSQSSQSSDDS

theorem mine_W_SSQSSQSSDDS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.inc,.inc] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_SSQSSQSSDDS

theorem mine_W_SSQDSSSDSSS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.twice,.inc,.inc,.inc,.twice,.inc,.inc,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.inc,.inc,.sq,.twice,.inc,.inc,.inc,.twice,.inc,.inc,.inc] (by decide +kernel) a
#print axioms mine_W_SSQDSSSDSSS

theorem mine_A_SDQSSQSSDDS (t : B) : C (run [.inc,.twice,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.inc,.twice] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_SDQSSQSSDDS

theorem mine_A_SQSSQSDSSDS (t : B) : C (run [.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  exact provePath [.inc] [.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_SQSSQSDSSDS

theorem mine_A_SQDSDQSSDDS (t : B) : C (run [.inc,.sq,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.inc] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_SQDSDQSSDDS

theorem mine_A_SQDSQDSDDDS (t : B) : C (run [.inc,.sq,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  exact provePath [.inc] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_SQDSQDSDDDS

theorem mine_W_DSDSQSSSDDS (t : B) (ht : W t) : C (run [.twice,.inc,.twice,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.twice,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSDSQSSSDDS

theorem mine_W_DSDQSDSDSSS (t : B) (ht : W t) : C (run [.twice,.inc,.twice,.sq,.inc,.twice,.inc,.twice,.inc,.inc,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.twice,.sq,.inc,.twice,.inc,.twice,.inc,.inc,.inc] (by decide +kernel) a
#print axioms mine_W_DSDQSDSDSSS

theorem mine_W_DSDQDSSSSDS (t : B) (ht : W t) : C (run [.twice,.inc,.twice,.sq,.twice,.inc,.inc,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.twice,.sq,.twice,.inc,.inc,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSDQDSSSSDS

theorem mine_A_DSQSSQSSDDS (t : B) : C (run [.twice,.inc,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.twice,.inc] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_DSQSSQSSDDS

theorem mine_W_DSQSSQSSDDS (t : B) (ht : W t) : C (run [.twice,.inc,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.twice,.inc] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSQSSQSSDDS

theorem mine_W_DSQDDSDSSDS (t : B) (ht : W t) : C (run [.twice,.inc,.sq,.twice,.twice,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.inc,.sq,.twice,.twice,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DSQDDSDSSDS

theorem mine_W_DDSSQSDSSDS (t : B) (ht : W t) : C (run [.twice,.twice,.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.twice,.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DDSSQSDSSDS

theorem mine_W_DDDSDQSSDDS (t : B) (ht : W t) : C (run [.twice,.twice,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.twice,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DDDSDQSSDDS

theorem mine_W_DDDSQDSDDDS (t : B) (ht : W t) : C (run [.twice,.twice,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [] [.twice,.twice,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DDDSQDSDDDS

theorem mine_A_DDQSSQSSDDS (t : B) : C (run [.twice,.twice,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.twice,.twice] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_DDQSSQSSDDS

theorem mine_A_DQSSQSDSSDS (t : B) : C (run [.twice,.sq,.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  exact provePath [.twice] [.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_DQSSQSDSSDS

theorem mine_W_DQSSQSDSSDS (t : B) (ht : W t) : C (run [.twice,.sq,.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.twice] [.inc,.inc,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_DQSSQSDSSDS

theorem mine_A_DQDSDQSSDDS (t : B) : C (run [.twice,.sq,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.twice] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_DQDSDQSSDDS

theorem mine_A_DQDSQDSDDDS (t : B) : C (run [.twice,.sq,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  exact provePath [.twice] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_DQDSQDSDDDS

theorem mine_A_QSSSQSSSDDS (t : B) : C (run [.sq,.inc,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [] [.inc,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QSSSQSSSDDS

theorem mine_W_QSSSQSSSDDS (t : B) (ht : W t) : C (run [.sq,.inc,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq] [.inc,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QSSSQSSSDDS

theorem mine_A_QSSQSDSDSSS (t : B) : C (run [.sq,.inc,.inc,.sq,.inc,.twice,.inc,.twice,.inc,.inc,.inc] t) := by
  exact provePath [] [.inc,.inc,.sq,.inc,.twice,.inc,.twice,.inc,.inc,.inc] (by decide +kernel) t
#print axioms mine_A_QSSQSDSDSSS

theorem mine_A_QSSQDSSSSDS (t : B) : C (run [.sq,.inc,.inc,.sq,.twice,.inc,.inc,.inc,.inc,.twice,.inc] t) := by
  exact provePath [] [.inc,.inc,.sq,.twice,.inc,.inc,.inc,.inc,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QSSQDSSSSDS

theorem mine_A_QDSDQSDSSDS (t : B) : C (run [.sq,.twice,.inc,.twice,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  exact provePath [] [.twice,.inc,.twice,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QDSDQSDSSDS

theorem mine_W_QDSDQSDSSDS (t : B) (ht : W t) : C (run [.sq,.twice,.inc,.twice,.sq,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq] [.twice,.inc,.twice,.sq,.inc,.twice,.inc,.inc,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QDSDQSDSSDS

theorem mine_A_QDSQDDSSDDS (t : B) : C (run [.sq,.twice,.inc,.sq,.twice,.twice,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [] [.twice,.inc,.sq,.twice,.twice,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QDSQDDSSDDS

theorem mine_W_QDSQDDSSDDS (t : B) (ht : W t) : C (run [.sq,.twice,.inc,.sq,.twice,.twice,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq] [.twice,.inc,.sq,.twice,.twice,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QDSQDDSSDDS

theorem mine_A_QDDSSQSSDDS (t : B) : C (run [.sq,.twice,.twice,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [] [.twice,.twice,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QDDSSQSSDDS

theorem mine_W_QDDSSQSSDDS (t : B) (ht : W t) : C (run [.sq,.twice,.twice,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq] [.twice,.twice,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QDDSSQSSDDS

theorem mine_A_QDQSSQSSDDS (t : B) : C (run [.sq,.twice,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.sq,.twice] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QDQSSQSSDDS

theorem mine_W_QDQSSQSSDDS (t : B) (ht : W t) : C (run [.sq,.twice,.sq,.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.sq,.twice] [.inc,.inc,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QDQSSQSSDDS

theorem mine_A_QQDSDQSSDDS (t : B) : C (run [.sq,.sq,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  exact provePath [.sq] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QQDSDQSSDDS

theorem mine_W_QQDSDQSSDDS (t : B) (ht : W t) : C (run [.sq,.sq,.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.sq] [.twice,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QQDSDQSSDDS

theorem mine_A_QQDSQDSDDDS (t : B) : C (run [.sq,.sq,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  exact provePath [.sq] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) t
#print axioms mine_A_QQDSQDSDDDS

theorem mine_W_QQDSQDSDDDS (t : B) (ht : W t) : C (run [.sq,.sq,.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact provePath [.sq,.sq] [.twice,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.inc] (by decide +kernel) a
#print axioms mine_W_QQDSQDSDDDS
end ProofNodes.Forest.Extension
