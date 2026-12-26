import Squares
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_A_SSSD (t : B) : C (D (S (S (S t)))) := by
  exact node_A_D_0 (S (S (S t)))
#print axioms test_A_SSSD

theorem test_W_SSSD (t : B) (_ht : W t) : C (D (S (S (S t)))) := by
  exact node_A_D_0 (S (S (S t)))
#print axioms test_W_SSSD

theorem test_A_SSSQ (t : B) : C (Q (S (S (S t)))) := by
  exact node_A_Q_0 (S (S (S t)))
#print axioms test_A_SSSQ

theorem test_W_SSSQ (t : B) (_ht : W t) : C (Q (S (S (S t)))) := by
  exact node_A_Q_0 (S (S (S t)))
#print axioms test_W_SSSQ

theorem test_A_SSDD (t : B) : C (D (D (S (S t)))) := by
  exact node_A_D_0 (D (S (S t)))
#print axioms test_A_SSDD

theorem test_W_SSDD (t : B) (_ht : W t) : C (D (D (S (S t)))) := by
  exact node_A_D_0 (D (S (S t)))
#print axioms test_W_SSDD

theorem test_A_SSDQ (t : B) : C (Q (D (S (S t)))) := by
  exact node_A_Q_0 (D (S (S t)))
#print axioms test_A_SSDQ

theorem test_W_SSDQ (t : B) (_ht : W t) : C (Q (D (S (S t)))) := by
  exact node_A_Q_0 (D (S (S t)))
#print axioms test_W_SSDQ

theorem test_A_SSQD (t : B) : C (D (Q (S (S t)))) := by
  exact node_A_D_0 (Q (S (S t)))
#print axioms test_A_SSQD

theorem test_W_SSQD (t : B) (_ht : W t) : C (D (Q (S (S t)))) := by
  exact node_A_D_0 (Q (S (S t)))
#print axioms test_W_SSQD

theorem test_A_SSQQ (t : B) : C (Q (Q (S (S t)))) := by
  exact node_A_Q_0 (Q (S (S t)))
#print axioms test_A_SSQQ

theorem test_W_SSQQ (t : B) (_ht : W t) : C (Q (Q (S (S t)))) := by
  exact node_A_Q_0 (Q (S (S t)))
#print axioms test_W_SSQQ

theorem test_A_SDSS (t : B) : C (S (S (D (S t)))) := by
  exact node_A_DSS_0 (S t)
#print axioms test_A_SDSS

theorem test_W_SDSS (t : B) (_ht : W t) : C (S (S (D (S t)))) := by
  exact node_A_DSS_0 (S t)
#print axioms test_W_SDSS

theorem test_A_SDSD (t : B) : C (D (S (D (S t)))) := by
  exact node_A_D_0 (S (D (S t)))
#print axioms test_A_SDSD

theorem test_W_SDSD (t : B) (_ht : W t) : C (D (S (D (S t)))) := by
  exact node_A_D_0 (S (D (S t)))
#print axioms test_W_SDSD

theorem test_A_SDSQ (t : B) : C (Q (S (D (S t)))) := by
  exact node_A_Q_0 (S (D (S t)))
#print axioms test_A_SDSQ

theorem test_W_SDSQ (t : B) (_ht : W t) : C (Q (S (D (S t)))) := by
  exact node_A_Q_0 (S (D (S t)))
#print axioms test_W_SDSQ

theorem test_A_SDDD (t : B) : C (D (D (D (S t)))) := by
  exact node_A_D_0 (D (D (S t)))
#print axioms test_A_SDDD

theorem test_W_SDDD (t : B) (_ht : W t) : C (D (D (D (S t)))) := by
  exact node_A_D_0 (D (D (S t)))
#print axioms test_W_SDDD

theorem test_A_SDDQ (t : B) : C (Q (D (D (S t)))) := by
  exact node_A_Q_0 (D (D (S t)))
#print axioms test_A_SDDQ

theorem test_W_SDDQ (t : B) (_ht : W t) : C (Q (D (D (S t)))) := by
  exact node_A_Q_0 (D (D (S t)))
#print axioms test_W_SDDQ

theorem test_A_SDQD (t : B) : C (D (Q (D (S t)))) := by
  exact node_A_D_0 (Q (D (S t)))
#print axioms test_A_SDQD

theorem test_W_SDQD (t : B) (_ht : W t) : C (D (Q (D (S t)))) := by
  exact node_A_D_0 (Q (D (S t)))
#print axioms test_W_SDQD

theorem test_A_SDQQ (t : B) : C (Q (Q (D (S t)))) := by
  exact node_A_Q_0 (Q (D (S t)))
#print axioms test_A_SDQQ

theorem test_W_SDQQ (t : B) (_ht : W t) : C (Q (Q (D (S t)))) := by
  exact node_A_Q_0 (Q (D (S t)))
#print axioms test_W_SDQQ

theorem test_A_SQSD (t : B) : C (D (S (Q (S t)))) := by
  exact node_A_D_0 (S (Q (S t)))
#print axioms test_A_SQSD

theorem test_W_SQSD (t : B) (_ht : W t) : C (D (S (Q (S t)))) := by
  exact node_A_D_0 (S (Q (S t)))
#print axioms test_W_SQSD

theorem test_A_SQSQ (t : B) : C (Q (S (Q (S t)))) := by
  exact node_A_Q_0 (S (Q (S t)))
#print axioms test_A_SQSQ

theorem test_W_SQSQ (t : B) (_ht : W t) : C (Q (S (Q (S t)))) := by
  exact node_A_Q_0 (S (Q (S t)))
#print axioms test_W_SQSQ

theorem test_A_SQDD (t : B) : C (D (D (Q (S t)))) := by
  exact node_A_D_0 (D (Q (S t)))
#print axioms test_A_SQDD

theorem test_W_SQDD (t : B) (_ht : W t) : C (D (D (Q (S t)))) := by
  exact node_A_D_0 (D (Q (S t)))
#print axioms test_W_SQDD

theorem test_A_SQDQ (t : B) : C (Q (D (Q (S t)))) := by
  exact node_A_Q_0 (D (Q (S t)))
#print axioms test_A_SQDQ

theorem test_W_SQDQ (t : B) (_ht : W t) : C (Q (D (Q (S t)))) := by
  exact node_A_Q_0 (D (Q (S t)))
#print axioms test_W_SQDQ

theorem test_A_SQQD (t : B) : C (D (Q (Q (S t)))) := by
  exact node_A_D_0 (Q (Q (S t)))
#print axioms test_A_SQQD

theorem test_W_SQQD (t : B) (_ht : W t) : C (D (Q (Q (S t)))) := by
  exact node_A_D_0 (Q (Q (S t)))
#print axioms test_W_SQQD

theorem test_A_SQQQ (t : B) : C (Q (Q (Q (S t)))) := by
  exact node_A_Q_0 (Q (Q (S t)))
#print axioms test_A_SQQQ

theorem test_W_SQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S t)))) := by
  exact node_A_Q_0 (Q (Q (S t)))
#print axioms test_W_SQQQ

theorem test_A_SSSSD (t : B) : C (D (S (S (S (S t))))) := by
  exact node_A_D_0 (S (S (S (S t))))
#print axioms test_A_SSSSD

theorem test_W_SSSSD (t : B) (_ht : W t) : C (D (S (S (S (S t))))) := by
  exact node_A_D_0 (S (S (S (S t))))
#print axioms test_W_SSSSD

theorem test_A_SSSSQ (t : B) : C (Q (S (S (S (S t))))) := by
  exact node_A_Q_0 (S (S (S (S t))))
#print axioms test_A_SSSSQ

theorem test_W_SSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (S t))))) := by
  exact node_A_Q_0 (S (S (S (S t))))
#print axioms test_W_SSSSQ

theorem test_A_SSSDD (t : B) : C (D (D (S (S (S t))))) := by
  exact node_A_D_0 (D (S (S (S t))))
#print axioms test_A_SSSDD

theorem test_W_SSSDD (t : B) (_ht : W t) : C (D (D (S (S (S t))))) := by
  exact node_A_D_0 (D (S (S (S t))))
#print axioms test_W_SSSDD

theorem test_A_SSSDQ (t : B) : C (Q (D (S (S (S t))))) := by
  exact node_A_Q_0 (D (S (S (S t))))
#print axioms test_A_SSSDQ

theorem test_W_SSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (S t))))) := by
  exact node_A_Q_0 (D (S (S (S t))))
#print axioms test_W_SSSDQ

theorem test_A_SSSQD (t : B) : C (D (Q (S (S (S t))))) := by
  exact node_A_D_0 (Q (S (S (S t))))
#print axioms test_A_SSSQD

theorem test_W_SSSQD (t : B) (_ht : W t) : C (D (Q (S (S (S t))))) := by
  exact node_A_D_0 (Q (S (S (S t))))
#print axioms test_W_SSSQD

theorem test_A_SSSQQ (t : B) : C (Q (Q (S (S (S t))))) := by
  exact node_A_Q_0 (Q (S (S (S t))))
#print axioms test_A_SSSQQ

theorem test_W_SSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (S t))))) := by
  exact node_A_Q_0 (Q (S (S (S t))))
#print axioms test_W_SSSQQ

theorem test_A_SSDSS (t : B) : C (S (S (D (S (S t))))) := by
  exact node_A_DSS_0 (S (S t))
#print axioms test_A_SSDSS

theorem test_W_SSDSS (t : B) (_ht : W t) : C (S (S (D (S (S t))))) := by
  exact node_A_DSS_0 (S (S t))
#print axioms test_W_SSDSS

theorem test_A_SSDSD (t : B) : C (D (S (D (S (S t))))) := by
  exact node_A_D_0 (S (D (S (S t))))
#print axioms test_A_SSDSD

theorem test_W_SSDSD (t : B) (_ht : W t) : C (D (S (D (S (S t))))) := by
  exact node_A_D_0 (S (D (S (S t))))
#print axioms test_W_SSDSD

theorem test_A_SSDSQ (t : B) : C (Q (S (D (S (S t))))) := by
  exact node_A_Q_0 (S (D (S (S t))))
#print axioms test_A_SSDSQ

theorem test_W_SSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (S t))))) := by
  exact node_A_Q_0 (S (D (S (S t))))
#print axioms test_W_SSDSQ

theorem test_A_SSDDD (t : B) : C (D (D (D (S (S t))))) := by
  exact node_A_D_0 (D (D (S (S t))))
#print axioms test_A_SSDDD

theorem test_W_SSDDD (t : B) (_ht : W t) : C (D (D (D (S (S t))))) := by
  exact node_A_D_0 (D (D (S (S t))))
#print axioms test_W_SSDDD

theorem test_A_SSDDQ (t : B) : C (Q (D (D (S (S t))))) := by
  exact node_A_Q_0 (D (D (S (S t))))
#print axioms test_A_SSDDQ

theorem test_W_SSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (S t))))) := by
  exact node_A_Q_0 (D (D (S (S t))))
#print axioms test_W_SSDDQ

theorem test_A_SSDQD (t : B) : C (D (Q (D (S (S t))))) := by
  exact node_A_D_0 (Q (D (S (S t))))
#print axioms test_A_SSDQD

theorem test_W_SSDQD (t : B) (_ht : W t) : C (D (Q (D (S (S t))))) := by
  exact node_A_D_0 (Q (D (S (S t))))
#print axioms test_W_SSDQD

theorem test_A_SSDQQ (t : B) : C (Q (Q (D (S (S t))))) := by
  exact node_A_Q_0 (Q (D (S (S t))))
#print axioms test_A_SSDQQ

theorem test_W_SSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (S t))))) := by
  exact node_A_Q_0 (Q (D (S (S t))))
#print axioms test_W_SSDQQ

theorem test_A_SSQSD (t : B) : C (D (S (Q (S (S t))))) := by
  exact node_A_D_0 (S (Q (S (S t))))
#print axioms test_A_SSQSD

theorem test_W_SSQSD (t : B) (_ht : W t) : C (D (S (Q (S (S t))))) := by
  exact node_A_D_0 (S (Q (S (S t))))
#print axioms test_W_SSQSD

theorem test_A_SSQSQ (t : B) : C (Q (S (Q (S (S t))))) := by
  exact node_A_Q_0 (S (Q (S (S t))))
#print axioms test_A_SSQSQ

theorem test_W_SSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (S t))))) := by
  exact node_A_Q_0 (S (Q (S (S t))))
#print axioms test_W_SSQSQ

theorem test_A_SSQDD (t : B) : C (D (D (Q (S (S t))))) := by
  exact node_A_D_0 (D (Q (S (S t))))
#print axioms test_A_SSQDD

theorem test_W_SSQDD (t : B) (_ht : W t) : C (D (D (Q (S (S t))))) := by
  exact node_A_D_0 (D (Q (S (S t))))
#print axioms test_W_SSQDD

theorem test_A_SSQDQ (t : B) : C (Q (D (Q (S (S t))))) := by
  exact node_A_Q_0 (D (Q (S (S t))))
#print axioms test_A_SSQDQ

theorem test_W_SSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (S t))))) := by
  exact node_A_Q_0 (D (Q (S (S t))))
#print axioms test_W_SSQDQ

theorem test_A_SSQQD (t : B) : C (D (Q (Q (S (S t))))) := by
  exact node_A_D_0 (Q (Q (S (S t))))
#print axioms test_A_SSQQD

theorem test_W_SSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (S t))))) := by
  exact node_A_D_0 (Q (Q (S (S t))))
#print axioms test_W_SSQQD

theorem test_A_SSQQQ (t : B) : C (Q (Q (Q (S (S t))))) := by
  exact node_A_Q_0 (Q (Q (S (S t))))
#print axioms test_A_SSQQQ

theorem test_W_SSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (S t))))) := by
  exact node_A_Q_0 (Q (Q (S (S t))))
#print axioms test_W_SSQQQ

theorem test_A_SDSSD (t : B) : C (D (S (S (D (S t))))) := by
  exact node_A_D_0 (S (S (D (S t))))
#print axioms test_A_SDSSD

theorem test_W_SDSSD (t : B) (_ht : W t) : C (D (S (S (D (S t))))) := by
  exact node_A_D_0 (S (S (D (S t))))
#print axioms test_W_SDSSD

theorem test_A_SDSSQ (t : B) : C (Q (S (S (D (S t))))) := by
  exact node_A_Q_0 (S (S (D (S t))))
#print axioms test_A_SDSSQ

theorem test_W_SDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (S t))))) := by
  exact node_A_Q_0 (S (S (D (S t))))
#print axioms test_W_SDSSQ

theorem test_A_SDSDD (t : B) : C (D (D (S (D (S t))))) := by
  exact node_A_D_0 (D (S (D (S t))))
#print axioms test_A_SDSDD

theorem test_W_SDSDD (t : B) (_ht : W t) : C (D (D (S (D (S t))))) := by
  exact node_A_D_0 (D (S (D (S t))))
#print axioms test_W_SDSDD

theorem test_A_SDSDQ (t : B) : C (Q (D (S (D (S t))))) := by
  exact node_A_Q_0 (D (S (D (S t))))
#print axioms test_A_SDSDQ

theorem test_W_SDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (S t))))) := by
  exact node_A_Q_0 (D (S (D (S t))))
#print axioms test_W_SDSDQ

theorem test_A_SDSQD (t : B) : C (D (Q (S (D (S t))))) := by
  exact node_A_D_0 (Q (S (D (S t))))
#print axioms test_A_SDSQD

theorem test_W_SDSQD (t : B) (_ht : W t) : C (D (Q (S (D (S t))))) := by
  exact node_A_D_0 (Q (S (D (S t))))
#print axioms test_W_SDSQD

theorem test_A_SDSQQ (t : B) : C (Q (Q (S (D (S t))))) := by
  exact node_A_Q_0 (Q (S (D (S t))))
#print axioms test_A_SDSQQ

theorem test_W_SDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (S t))))) := by
  exact node_A_Q_0 (Q (S (D (S t))))
#print axioms test_W_SDSQQ

theorem test_A_SDDSS (t : B) : C (S (S (D (D (S t))))) := by
  exact node_A_DSS_0 (D (S t))
#print axioms test_A_SDDSS

theorem test_W_SDDSS (t : B) (_ht : W t) : C (S (S (D (D (S t))))) := by
  exact node_A_DSS_0 (D (S t))
#print axioms test_W_SDDSS

theorem test_A_SDDSD (t : B) : C (D (S (D (D (S t))))) := by
  exact node_A_D_0 (S (D (D (S t))))
#print axioms test_A_SDDSD

theorem test_W_SDDSD (t : B) (_ht : W t) : C (D (S (D (D (S t))))) := by
  exact node_A_D_0 (S (D (D (S t))))
#print axioms test_W_SDDSD

theorem test_A_SDDSQ (t : B) : C (Q (S (D (D (S t))))) := by
  exact node_A_Q_0 (S (D (D (S t))))
#print axioms test_A_SDDSQ

theorem test_W_SDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (S t))))) := by
  exact node_A_Q_0 (S (D (D (S t))))
#print axioms test_W_SDDSQ

theorem test_A_SDDDD (t : B) : C (D (D (D (D (S t))))) := by
  exact node_A_D_0 (D (D (D (S t))))
#print axioms test_A_SDDDD

theorem test_W_SDDDD (t : B) (_ht : W t) : C (D (D (D (D (S t))))) := by
  exact node_A_D_0 (D (D (D (S t))))
#print axioms test_W_SDDDD

theorem test_A_SDDDQ (t : B) : C (Q (D (D (D (S t))))) := by
  exact node_A_Q_0 (D (D (D (S t))))
#print axioms test_A_SDDDQ

theorem test_W_SDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (S t))))) := by
  exact node_A_Q_0 (D (D (D (S t))))
#print axioms test_W_SDDDQ

theorem test_A_SDDQD (t : B) : C (D (Q (D (D (S t))))) := by
  exact node_A_D_0 (Q (D (D (S t))))
#print axioms test_A_SDDQD

theorem test_W_SDDQD (t : B) (_ht : W t) : C (D (Q (D (D (S t))))) := by
  exact node_A_D_0 (Q (D (D (S t))))
#print axioms test_W_SDDQD

theorem test_A_SDDQQ (t : B) : C (Q (Q (D (D (S t))))) := by
  exact node_A_Q_0 (Q (D (D (S t))))
#print axioms test_A_SDDQQ

theorem test_W_SDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (S t))))) := by
  exact node_A_Q_0 (Q (D (D (S t))))
#print axioms test_W_SDDQQ

theorem test_A_SDQSD (t : B) : C (D (S (Q (D (S t))))) := by
  exact node_A_D_0 (S (Q (D (S t))))
#print axioms test_A_SDQSD

theorem test_W_SDQSD (t : B) (_ht : W t) : C (D (S (Q (D (S t))))) := by
  exact node_A_D_0 (S (Q (D (S t))))
#print axioms test_W_SDQSD

theorem test_A_SDQSQ (t : B) : C (Q (S (Q (D (S t))))) := by
  exact node_A_Q_0 (S (Q (D (S t))))
#print axioms test_A_SDQSQ

theorem test_W_SDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (S t))))) := by
  exact node_A_Q_0 (S (Q (D (S t))))
#print axioms test_W_SDQSQ

theorem test_A_SDQDD (t : B) : C (D (D (Q (D (S t))))) := by
  exact node_A_D_0 (D (Q (D (S t))))
#print axioms test_A_SDQDD

theorem test_W_SDQDD (t : B) (_ht : W t) : C (D (D (Q (D (S t))))) := by
  exact node_A_D_0 (D (Q (D (S t))))
#print axioms test_W_SDQDD

theorem test_A_SDQDQ (t : B) : C (Q (D (Q (D (S t))))) := by
  exact node_A_Q_0 (D (Q (D (S t))))
#print axioms test_A_SDQDQ

theorem test_W_SDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (S t))))) := by
  exact node_A_Q_0 (D (Q (D (S t))))
#print axioms test_W_SDQDQ

theorem test_A_SDQQD (t : B) : C (D (Q (Q (D (S t))))) := by
  exact node_A_D_0 (Q (Q (D (S t))))
#print axioms test_A_SDQQD

theorem test_W_SDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (S t))))) := by
  exact node_A_D_0 (Q (Q (D (S t))))
#print axioms test_W_SDQQD

theorem test_A_SDQQQ (t : B) : C (Q (Q (Q (D (S t))))) := by
  exact node_A_Q_0 (Q (Q (D (S t))))
#print axioms test_A_SDQQQ

theorem test_W_SDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (S t))))) := by
  exact node_A_Q_0 (Q (Q (D (S t))))
#print axioms test_W_SDQQQ

theorem test_A_SQSSD (t : B) : C (D (S (S (Q (S t))))) := by
  exact node_A_D_0 (S (S (Q (S t))))
#print axioms test_A_SQSSD

theorem test_W_SQSSD (t : B) (_ht : W t) : C (D (S (S (Q (S t))))) := by
  exact node_A_D_0 (S (S (Q (S t))))
#print axioms test_W_SQSSD

theorem test_A_SQSSQ (t : B) : C (Q (S (S (Q (S t))))) := by
  exact node_A_Q_0 (S (S (Q (S t))))
#print axioms test_A_SQSSQ

theorem test_W_SQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (S t))))) := by
  exact node_A_Q_0 (S (S (Q (S t))))
#print axioms test_W_SQSSQ

theorem test_A_SQSDD (t : B) : C (D (D (S (Q (S t))))) := by
  exact node_A_D_0 (D (S (Q (S t))))
#print axioms test_A_SQSDD

theorem test_W_SQSDD (t : B) (_ht : W t) : C (D (D (S (Q (S t))))) := by
  exact node_A_D_0 (D (S (Q (S t))))
#print axioms test_W_SQSDD

theorem test_A_SQSDQ (t : B) : C (Q (D (S (Q (S t))))) := by
  exact node_A_Q_0 (D (S (Q (S t))))
#print axioms test_A_SQSDQ

theorem test_W_SQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (S t))))) := by
  exact node_A_Q_0 (D (S (Q (S t))))
#print axioms test_W_SQSDQ

theorem test_A_SQSQD (t : B) : C (D (Q (S (Q (S t))))) := by
  exact node_A_D_0 (Q (S (Q (S t))))
#print axioms test_A_SQSQD

theorem test_W_SQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (S t))))) := by
  exact node_A_D_0 (Q (S (Q (S t))))
#print axioms test_W_SQSQD

theorem test_A_SQSQQ (t : B) : C (Q (Q (S (Q (S t))))) := by
  exact node_A_Q_0 (Q (S (Q (S t))))
#print axioms test_A_SQSQQ

theorem test_W_SQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (S t))))) := by
  exact node_A_Q_0 (Q (S (Q (S t))))
#print axioms test_W_SQSQQ

theorem test_A_SQDSS (t : B) : C (S (S (D (Q (S t))))) := by
  exact node_A_DSS_0 (Q (S t))
#print axioms test_A_SQDSS

theorem test_W_SQDSS (t : B) (_ht : W t) : C (S (S (D (Q (S t))))) := by
  exact node_A_DSS_0 (Q (S t))
#print axioms test_W_SQDSS

theorem test_A_SQDSD (t : B) : C (D (S (D (Q (S t))))) := by
  exact node_A_D_0 (S (D (Q (S t))))
#print axioms test_A_SQDSD

theorem test_W_SQDSD (t : B) (_ht : W t) : C (D (S (D (Q (S t))))) := by
  exact node_A_D_0 (S (D (Q (S t))))
#print axioms test_W_SQDSD

theorem test_A_SQDSQ (t : B) : C (Q (S (D (Q (S t))))) := by
  exact node_A_Q_0 (S (D (Q (S t))))
#print axioms test_A_SQDSQ

theorem test_W_SQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (S t))))) := by
  exact node_A_Q_0 (S (D (Q (S t))))
#print axioms test_W_SQDSQ

theorem test_A_SQDDD (t : B) : C (D (D (D (Q (S t))))) := by
  exact node_A_D_0 (D (D (Q (S t))))
#print axioms test_A_SQDDD

theorem test_W_SQDDD (t : B) (_ht : W t) : C (D (D (D (Q (S t))))) := by
  exact node_A_D_0 (D (D (Q (S t))))
#print axioms test_W_SQDDD

theorem test_A_SQDDQ (t : B) : C (Q (D (D (Q (S t))))) := by
  exact node_A_Q_0 (D (D (Q (S t))))
#print axioms test_A_SQDDQ

theorem test_W_SQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (S t))))) := by
  exact node_A_Q_0 (D (D (Q (S t))))
#print axioms test_W_SQDDQ

theorem test_A_SQDQS (t : B) : C (S (Q (D (Q (S t))))) := by
  have h0 := sq_A_Q (S t)
  exact node_W_DQS_0 (Q (S t)) h0
#print axioms test_A_SQDQS

theorem test_W_SQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (S t))))) := by
  have h0 := sq_A_Q (S t)
  exact node_W_DQS_0 (Q (S t)) h0
#print axioms test_W_SQDQS

theorem test_A_SQDQD (t : B) : C (D (Q (D (Q (S t))))) := by
  exact node_A_D_0 (Q (D (Q (S t))))
#print axioms test_A_SQDQD

theorem test_W_SQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (S t))))) := by
  exact node_A_D_0 (Q (D (Q (S t))))
#print axioms test_W_SQDQD

theorem test_A_SQDQQ (t : B) : C (Q (Q (D (Q (S t))))) := by
  exact node_A_Q_0 (Q (D (Q (S t))))
#print axioms test_A_SQDQQ

theorem test_W_SQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (S t))))) := by
  exact node_A_Q_0 (Q (D (Q (S t))))
#print axioms test_W_SQDQQ

theorem test_A_SQQSD (t : B) : C (D (S (Q (Q (S t))))) := by
  exact node_A_D_0 (S (Q (Q (S t))))
#print axioms test_A_SQQSD

theorem test_W_SQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (S t))))) := by
  exact node_A_D_0 (S (Q (Q (S t))))
#print axioms test_W_SQQSD

theorem test_A_SQQSQ (t : B) : C (Q (S (Q (Q (S t))))) := by
  exact node_A_Q_0 (S (Q (Q (S t))))
#print axioms test_A_SQQSQ

theorem test_W_SQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (S t))))) := by
  exact node_A_Q_0 (S (Q (Q (S t))))
#print axioms test_W_SQQSQ

theorem test_A_SQQDD (t : B) : C (D (D (Q (Q (S t))))) := by
  exact node_A_D_0 (D (Q (Q (S t))))
#print axioms test_A_SQQDD

theorem test_W_SQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (S t))))) := by
  exact node_A_D_0 (D (Q (Q (S t))))
#print axioms test_W_SQQDD

theorem test_A_SQQDQ (t : B) : C (Q (D (Q (Q (S t))))) := by
  exact node_A_Q_0 (D (Q (Q (S t))))
#print axioms test_A_SQQDQ

theorem test_W_SQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (S t))))) := by
  exact node_A_Q_0 (D (Q (Q (S t))))
#print axioms test_W_SQQDQ

theorem test_A_SQQQD (t : B) : C (D (Q (Q (Q (S t))))) := by
  exact node_A_D_0 (Q (Q (Q (S t))))
#print axioms test_A_SQQQD

theorem test_W_SQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (S t))))) := by
  exact node_A_D_0 (Q (Q (Q (S t))))
#print axioms test_W_SQQQD

theorem test_A_SQQQQ (t : B) : C (Q (Q (Q (Q (S t))))) := by
  exact node_A_Q_0 (Q (Q (Q (S t))))
#print axioms test_A_SQQQQ

theorem test_W_SQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (S t))))) := by
  exact node_A_Q_0 (Q (Q (Q (S t))))
#print axioms test_W_SQQQQ

theorem test_A_SSSSSD (t : B) : C (D (S (S (S (S (S t)))))) := by
  exact node_A_D_0 (S (S (S (S (S t)))))
#print axioms test_A_SSSSSD

theorem test_W_SSSSSD (t : B) (_ht : W t) : C (D (S (S (S (S (S t)))))) := by
  exact node_A_D_0 (S (S (S (S (S t)))))
#print axioms test_W_SSSSSD

theorem test_A_SSSSSQ (t : B) : C (Q (S (S (S (S (S t)))))) := by
  exact node_A_Q_0 (S (S (S (S (S t)))))
#print axioms test_A_SSSSSQ

theorem test_W_SSSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (S (S t)))))) := by
  exact node_A_Q_0 (S (S (S (S (S t)))))
#print axioms test_W_SSSSSQ

theorem test_A_SSSSDD (t : B) : C (D (D (S (S (S (S t)))))) := by
  exact node_A_D_0 (D (S (S (S (S t)))))
#print axioms test_A_SSSSDD

theorem test_W_SSSSDD (t : B) (_ht : W t) : C (D (D (S (S (S (S t)))))) := by
  exact node_A_D_0 (D (S (S (S (S t)))))
#print axioms test_W_SSSSDD

theorem test_A_SSSSDQ (t : B) : C (Q (D (S (S (S (S t)))))) := by
  exact node_A_Q_0 (D (S (S (S (S t)))))
#print axioms test_A_SSSSDQ

theorem test_W_SSSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (S (S t)))))) := by
  exact node_A_Q_0 (D (S (S (S (S t)))))
#print axioms test_W_SSSSDQ

theorem test_A_SSSSQD (t : B) : C (D (Q (S (S (S (S t)))))) := by
  exact node_A_D_0 (Q (S (S (S (S t)))))
#print axioms test_A_SSSSQD

theorem test_W_SSSSQD (t : B) (_ht : W t) : C (D (Q (S (S (S (S t)))))) := by
  exact node_A_D_0 (Q (S (S (S (S t)))))
#print axioms test_W_SSSSQD

theorem test_A_SSSSQQ (t : B) : C (Q (Q (S (S (S (S t)))))) := by
  exact node_A_Q_0 (Q (S (S (S (S t)))))
#print axioms test_A_SSSSQQ

theorem test_W_SSSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (S (S t)))))) := by
  exact node_A_Q_0 (Q (S (S (S (S t)))))
#print axioms test_W_SSSSQQ

theorem test_A_SSSDSS (t : B) : C (S (S (D (S (S (S t)))))) := by
  exact node_A_DSS_0 (S (S (S t)))
#print axioms test_A_SSSDSS

theorem test_W_SSSDSS (t : B) (_ht : W t) : C (S (S (D (S (S (S t)))))) := by
  exact node_A_DSS_0 (S (S (S t)))
#print axioms test_W_SSSDSS

theorem test_A_SSSDSD (t : B) : C (D (S (D (S (S (S t)))))) := by
  exact node_A_D_0 (S (D (S (S (S t)))))
#print axioms test_A_SSSDSD

theorem test_W_SSSDSD (t : B) (_ht : W t) : C (D (S (D (S (S (S t)))))) := by
  exact node_A_D_0 (S (D (S (S (S t)))))
#print axioms test_W_SSSDSD

theorem test_A_SSSDSQ (t : B) : C (Q (S (D (S (S (S t)))))) := by
  exact node_A_Q_0 (S (D (S (S (S t)))))
#print axioms test_A_SSSDSQ

theorem test_W_SSSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (S (S t)))))) := by
  exact node_A_Q_0 (S (D (S (S (S t)))))
#print axioms test_W_SSSDSQ

theorem test_A_SSSDDD (t : B) : C (D (D (D (S (S (S t)))))) := by
  exact node_A_D_0 (D (D (S (S (S t)))))
#print axioms test_A_SSSDDD

theorem test_W_SSSDDD (t : B) (_ht : W t) : C (D (D (D (S (S (S t)))))) := by
  exact node_A_D_0 (D (D (S (S (S t)))))
#print axioms test_W_SSSDDD

theorem test_A_SSSDDQ (t : B) : C (Q (D (D (S (S (S t)))))) := by
  exact node_A_Q_0 (D (D (S (S (S t)))))
#print axioms test_A_SSSDDQ

theorem test_W_SSSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (S (S t)))))) := by
  exact node_A_Q_0 (D (D (S (S (S t)))))
#print axioms test_W_SSSDDQ

theorem test_A_SSSDQD (t : B) : C (D (Q (D (S (S (S t)))))) := by
  exact node_A_D_0 (Q (D (S (S (S t)))))
#print axioms test_A_SSSDQD

theorem test_W_SSSDQD (t : B) (_ht : W t) : C (D (Q (D (S (S (S t)))))) := by
  exact node_A_D_0 (Q (D (S (S (S t)))))
#print axioms test_W_SSSDQD

theorem test_A_SSSDQQ (t : B) : C (Q (Q (D (S (S (S t)))))) := by
  exact node_A_Q_0 (Q (D (S (S (S t)))))
#print axioms test_A_SSSDQQ

theorem test_W_SSSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (S (S t)))))) := by
  exact node_A_Q_0 (Q (D (S (S (S t)))))
#print axioms test_W_SSSDQQ

theorem test_A_SSSQSD (t : B) : C (D (S (Q (S (S (S t)))))) := by
  exact node_A_D_0 (S (Q (S (S (S t)))))
#print axioms test_A_SSSQSD

theorem test_W_SSSQSD (t : B) (_ht : W t) : C (D (S (Q (S (S (S t)))))) := by
  exact node_A_D_0 (S (Q (S (S (S t)))))
#print axioms test_W_SSSQSD

theorem test_A_SSSQSQ (t : B) : C (Q (S (Q (S (S (S t)))))) := by
  exact node_A_Q_0 (S (Q (S (S (S t)))))
#print axioms test_A_SSSQSQ

theorem test_W_SSSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (S (S t)))))) := by
  exact node_A_Q_0 (S (Q (S (S (S t)))))
#print axioms test_W_SSSQSQ

theorem test_A_SSSQDD (t : B) : C (D (D (Q (S (S (S t)))))) := by
  exact node_A_D_0 (D (Q (S (S (S t)))))
#print axioms test_A_SSSQDD

theorem test_W_SSSQDD (t : B) (_ht : W t) : C (D (D (Q (S (S (S t)))))) := by
  exact node_A_D_0 (D (Q (S (S (S t)))))
#print axioms test_W_SSSQDD

theorem test_A_SSSQDQ (t : B) : C (Q (D (Q (S (S (S t)))))) := by
  exact node_A_Q_0 (D (Q (S (S (S t)))))
#print axioms test_A_SSSQDQ

theorem test_W_SSSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (S (S t)))))) := by
  exact node_A_Q_0 (D (Q (S (S (S t)))))
#print axioms test_W_SSSQDQ

theorem test_A_SSSQQD (t : B) : C (D (Q (Q (S (S (S t)))))) := by
  exact node_A_D_0 (Q (Q (S (S (S t)))))
#print axioms test_A_SSSQQD

theorem test_W_SSSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (S (S t)))))) := by
  exact node_A_D_0 (Q (Q (S (S (S t)))))
#print axioms test_W_SSSQQD

theorem test_A_SSSQQQ (t : B) : C (Q (Q (Q (S (S (S t)))))) := by
  exact node_A_Q_0 (Q (Q (S (S (S t)))))
#print axioms test_A_SSSQQQ

theorem test_W_SSSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (S (S t)))))) := by
  exact node_A_Q_0 (Q (Q (S (S (S t)))))
#print axioms test_W_SSSQQQ

theorem test_A_SSDSSD (t : B) : C (D (S (S (D (S (S t)))))) := by
  exact node_A_D_0 (S (S (D (S (S t)))))
#print axioms test_A_SSDSSD

theorem test_W_SSDSSD (t : B) (_ht : W t) : C (D (S (S (D (S (S t)))))) := by
  exact node_A_D_0 (S (S (D (S (S t)))))
#print axioms test_W_SSDSSD

theorem test_A_SSDSSQ (t : B) : C (Q (S (S (D (S (S t)))))) := by
  exact node_A_Q_0 (S (S (D (S (S t)))))
#print axioms test_A_SSDSSQ

theorem test_W_SSDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (S (S t)))))) := by
  exact node_A_Q_0 (S (S (D (S (S t)))))
#print axioms test_W_SSDSSQ

theorem test_A_SSDSDD (t : B) : C (D (D (S (D (S (S t)))))) := by
  exact node_A_D_0 (D (S (D (S (S t)))))
#print axioms test_A_SSDSDD

theorem test_W_SSDSDD (t : B) (_ht : W t) : C (D (D (S (D (S (S t)))))) := by
  exact node_A_D_0 (D (S (D (S (S t)))))
#print axioms test_W_SSDSDD

theorem test_A_SSDSDQ (t : B) : C (Q (D (S (D (S (S t)))))) := by
  exact node_A_Q_0 (D (S (D (S (S t)))))
#print axioms test_A_SSDSDQ

theorem test_W_SSDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (S (S t)))))) := by
  exact node_A_Q_0 (D (S (D (S (S t)))))
#print axioms test_W_SSDSDQ

theorem test_A_SSDSQD (t : B) : C (D (Q (S (D (S (S t)))))) := by
  exact node_A_D_0 (Q (S (D (S (S t)))))
#print axioms test_A_SSDSQD

theorem test_W_SSDSQD (t : B) (_ht : W t) : C (D (Q (S (D (S (S t)))))) := by
  exact node_A_D_0 (Q (S (D (S (S t)))))
#print axioms test_W_SSDSQD

theorem test_A_SSDSQQ (t : B) : C (Q (Q (S (D (S (S t)))))) := by
  exact node_A_Q_0 (Q (S (D (S (S t)))))
#print axioms test_A_SSDSQQ

theorem test_W_SSDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (S (S t)))))) := by
  exact node_A_Q_0 (Q (S (D (S (S t)))))
#print axioms test_W_SSDSQQ

theorem test_A_SSDDSS (t : B) : C (S (S (D (D (S (S t)))))) := by
  exact node_A_DSS_0 (D (S (S t)))
#print axioms test_A_SSDDSS

theorem test_W_SSDDSS (t : B) (_ht : W t) : C (S (S (D (D (S (S t)))))) := by
  exact node_A_DSS_0 (D (S (S t)))
#print axioms test_W_SSDDSS

theorem test_A_SSDDSD (t : B) : C (D (S (D (D (S (S t)))))) := by
  exact node_A_D_0 (S (D (D (S (S t)))))
#print axioms test_A_SSDDSD

theorem test_W_SSDDSD (t : B) (_ht : W t) : C (D (S (D (D (S (S t)))))) := by
  exact node_A_D_0 (S (D (D (S (S t)))))
#print axioms test_W_SSDDSD

theorem test_A_SSDDSQ (t : B) : C (Q (S (D (D (S (S t)))))) := by
  exact node_A_Q_0 (S (D (D (S (S t)))))
#print axioms test_A_SSDDSQ

theorem test_W_SSDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (S (S t)))))) := by
  exact node_A_Q_0 (S (D (D (S (S t)))))
#print axioms test_W_SSDDSQ

theorem test_A_SSDDDD (t : B) : C (D (D (D (D (S (S t)))))) := by
  exact node_A_D_0 (D (D (D (S (S t)))))
#print axioms test_A_SSDDDD

theorem test_W_SSDDDD (t : B) (_ht : W t) : C (D (D (D (D (S (S t)))))) := by
  exact node_A_D_0 (D (D (D (S (S t)))))
#print axioms test_W_SSDDDD

theorem test_A_SSDDDQ (t : B) : C (Q (D (D (D (S (S t)))))) := by
  exact node_A_Q_0 (D (D (D (S (S t)))))
#print axioms test_A_SSDDDQ

theorem test_W_SSDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (S (S t)))))) := by
  exact node_A_Q_0 (D (D (D (S (S t)))))
#print axioms test_W_SSDDDQ

theorem test_A_SSDDQD (t : B) : C (D (Q (D (D (S (S t)))))) := by
  exact node_A_D_0 (Q (D (D (S (S t)))))
#print axioms test_A_SSDDQD

theorem test_W_SSDDQD (t : B) (_ht : W t) : C (D (Q (D (D (S (S t)))))) := by
  exact node_A_D_0 (Q (D (D (S (S t)))))
#print axioms test_W_SSDDQD

theorem test_A_SSDDQQ (t : B) : C (Q (Q (D (D (S (S t)))))) := by
  exact node_A_Q_0 (Q (D (D (S (S t)))))
#print axioms test_A_SSDDQQ

theorem test_W_SSDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (S (S t)))))) := by
  exact node_A_Q_0 (Q (D (D (S (S t)))))
#print axioms test_W_SSDDQQ

theorem test_A_SSDQSD (t : B) : C (D (S (Q (D (S (S t)))))) := by
  exact node_A_D_0 (S (Q (D (S (S t)))))
#print axioms test_A_SSDQSD

theorem test_W_SSDQSD (t : B) (_ht : W t) : C (D (S (Q (D (S (S t)))))) := by
  exact node_A_D_0 (S (Q (D (S (S t)))))
#print axioms test_W_SSDQSD

theorem test_A_SSDQSQ (t : B) : C (Q (S (Q (D (S (S t)))))) := by
  exact node_A_Q_0 (S (Q (D (S (S t)))))
#print axioms test_A_SSDQSQ

theorem test_W_SSDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (S (S t)))))) := by
  exact node_A_Q_0 (S (Q (D (S (S t)))))
#print axioms test_W_SSDQSQ

theorem test_A_SSDQDD (t : B) : C (D (D (Q (D (S (S t)))))) := by
  exact node_A_D_0 (D (Q (D (S (S t)))))
#print axioms test_A_SSDQDD

theorem test_W_SSDQDD (t : B) (_ht : W t) : C (D (D (Q (D (S (S t)))))) := by
  exact node_A_D_0 (D (Q (D (S (S t)))))
#print axioms test_W_SSDQDD

theorem test_A_SSDQDQ (t : B) : C (Q (D (Q (D (S (S t)))))) := by
  exact node_A_Q_0 (D (Q (D (S (S t)))))
#print axioms test_A_SSDQDQ

theorem test_W_SSDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (S (S t)))))) := by
  exact node_A_Q_0 (D (Q (D (S (S t)))))
#print axioms test_W_SSDQDQ

theorem test_A_SSDQQD (t : B) : C (D (Q (Q (D (S (S t)))))) := by
  exact node_A_D_0 (Q (Q (D (S (S t)))))
#print axioms test_A_SSDQQD

theorem test_W_SSDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (S (S t)))))) := by
  exact node_A_D_0 (Q (Q (D (S (S t)))))
#print axioms test_W_SSDQQD

theorem test_A_SSDQQQ (t : B) : C (Q (Q (Q (D (S (S t)))))) := by
  exact node_A_Q_0 (Q (Q (D (S (S t)))))
#print axioms test_A_SSDQQQ

theorem test_W_SSDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (S (S t)))))) := by
  exact node_A_Q_0 (Q (Q (D (S (S t)))))
#print axioms test_W_SSDQQQ

theorem test_A_SSQSSD (t : B) : C (D (S (S (Q (S (S t)))))) := by
  exact node_A_D_0 (S (S (Q (S (S t)))))
#print axioms test_A_SSQSSD

theorem test_W_SSQSSD (t : B) (_ht : W t) : C (D (S (S (Q (S (S t)))))) := by
  exact node_A_D_0 (S (S (Q (S (S t)))))
#print axioms test_W_SSQSSD

theorem test_A_SSQSSQ (t : B) : C (Q (S (S (Q (S (S t)))))) := by
  exact node_A_Q_0 (S (S (Q (S (S t)))))
#print axioms test_A_SSQSSQ

theorem test_W_SSQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (S (S t)))))) := by
  exact node_A_Q_0 (S (S (Q (S (S t)))))
#print axioms test_W_SSQSSQ

theorem test_A_SSQSDD (t : B) : C (D (D (S (Q (S (S t)))))) := by
  exact node_A_D_0 (D (S (Q (S (S t)))))
#print axioms test_A_SSQSDD

theorem test_W_SSQSDD (t : B) (_ht : W t) : C (D (D (S (Q (S (S t)))))) := by
  exact node_A_D_0 (D (S (Q (S (S t)))))
#print axioms test_W_SSQSDD

theorem test_A_SSQSDQ (t : B) : C (Q (D (S (Q (S (S t)))))) := by
  exact node_A_Q_0 (D (S (Q (S (S t)))))
#print axioms test_A_SSQSDQ

theorem test_W_SSQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (S (S t)))))) := by
  exact node_A_Q_0 (D (S (Q (S (S t)))))
#print axioms test_W_SSQSDQ

theorem test_A_SSQSQD (t : B) : C (D (Q (S (Q (S (S t)))))) := by
  exact node_A_D_0 (Q (S (Q (S (S t)))))
#print axioms test_A_SSQSQD

theorem test_W_SSQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (S (S t)))))) := by
  exact node_A_D_0 (Q (S (Q (S (S t)))))
#print axioms test_W_SSQSQD

theorem test_A_SSQSQQ (t : B) : C (Q (Q (S (Q (S (S t)))))) := by
  exact node_A_Q_0 (Q (S (Q (S (S t)))))
#print axioms test_A_SSQSQQ

theorem test_W_SSQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (S (S t)))))) := by
  exact node_A_Q_0 (Q (S (Q (S (S t)))))
#print axioms test_W_SSQSQQ

theorem test_A_SSQDSS (t : B) : C (S (S (D (Q (S (S t)))))) := by
  exact node_A_DSS_0 (Q (S (S t)))
#print axioms test_A_SSQDSS

theorem test_W_SSQDSS (t : B) (_ht : W t) : C (S (S (D (Q (S (S t)))))) := by
  exact node_A_DSS_0 (Q (S (S t)))
#print axioms test_W_SSQDSS

theorem test_A_SSQDSD (t : B) : C (D (S (D (Q (S (S t)))))) := by
  exact node_A_D_0 (S (D (Q (S (S t)))))
#print axioms test_A_SSQDSD

theorem test_W_SSQDSD (t : B) (_ht : W t) : C (D (S (D (Q (S (S t)))))) := by
  exact node_A_D_0 (S (D (Q (S (S t)))))
#print axioms test_W_SSQDSD

theorem test_A_SSQDSQ (t : B) : C (Q (S (D (Q (S (S t)))))) := by
  exact node_A_Q_0 (S (D (Q (S (S t)))))
#print axioms test_A_SSQDSQ

theorem test_W_SSQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (S (S t)))))) := by
  exact node_A_Q_0 (S (D (Q (S (S t)))))
#print axioms test_W_SSQDSQ

theorem test_A_SSQDDD (t : B) : C (D (D (D (Q (S (S t)))))) := by
  exact node_A_D_0 (D (D (Q (S (S t)))))
#print axioms test_A_SSQDDD

theorem test_W_SSQDDD (t : B) (_ht : W t) : C (D (D (D (Q (S (S t)))))) := by
  exact node_A_D_0 (D (D (Q (S (S t)))))
#print axioms test_W_SSQDDD

theorem test_A_SSQDDQ (t : B) : C (Q (D (D (Q (S (S t)))))) := by
  exact node_A_Q_0 (D (D (Q (S (S t)))))
#print axioms test_A_SSQDDQ

theorem test_W_SSQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (S (S t)))))) := by
  exact node_A_Q_0 (D (D (Q (S (S t)))))
#print axioms test_W_SSQDDQ

theorem test_A_SSQDQS (t : B) : C (S (Q (D (Q (S (S t)))))) := by
  have h0 := sq_A_Q (S (S t))
  exact node_W_DQS_0 (Q (S (S t))) h0
#print axioms test_A_SSQDQS

theorem test_W_SSQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (S (S t)))))) := by
  have h0 := sq_A_Q (S (S t))
  exact node_W_DQS_0 (Q (S (S t))) h0
#print axioms test_W_SSQDQS

theorem test_A_SSQDQD (t : B) : C (D (Q (D (Q (S (S t)))))) := by
  exact node_A_D_0 (Q (D (Q (S (S t)))))
#print axioms test_A_SSQDQD

theorem test_W_SSQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (S (S t)))))) := by
  exact node_A_D_0 (Q (D (Q (S (S t)))))
#print axioms test_W_SSQDQD

theorem test_A_SSQDQQ (t : B) : C (Q (Q (D (Q (S (S t)))))) := by
  exact node_A_Q_0 (Q (D (Q (S (S t)))))
#print axioms test_A_SSQDQQ

theorem test_W_SSQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (S (S t)))))) := by
  exact node_A_Q_0 (Q (D (Q (S (S t)))))
#print axioms test_W_SSQDQQ

theorem test_A_SSQQSD (t : B) : C (D (S (Q (Q (S (S t)))))) := by
  exact node_A_D_0 (S (Q (Q (S (S t)))))
#print axioms test_A_SSQQSD

theorem test_W_SSQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (S (S t)))))) := by
  exact node_A_D_0 (S (Q (Q (S (S t)))))
#print axioms test_W_SSQQSD

theorem test_A_SSQQSQ (t : B) : C (Q (S (Q (Q (S (S t)))))) := by
  exact node_A_Q_0 (S (Q (Q (S (S t)))))
#print axioms test_A_SSQQSQ

theorem test_W_SSQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (S (S t)))))) := by
  exact node_A_Q_0 (S (Q (Q (S (S t)))))
#print axioms test_W_SSQQSQ

theorem test_A_SSQQDD (t : B) : C (D (D (Q (Q (S (S t)))))) := by
  exact node_A_D_0 (D (Q (Q (S (S t)))))
#print axioms test_A_SSQQDD

theorem test_W_SSQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (S (S t)))))) := by
  exact node_A_D_0 (D (Q (Q (S (S t)))))
#print axioms test_W_SSQQDD

theorem test_A_SSQQDQ (t : B) : C (Q (D (Q (Q (S (S t)))))) := by
  exact node_A_Q_0 (D (Q (Q (S (S t)))))
#print axioms test_A_SSQQDQ

theorem test_W_SSQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (S (S t)))))) := by
  exact node_A_Q_0 (D (Q (Q (S (S t)))))
#print axioms test_W_SSQQDQ

theorem test_A_SSQQQD (t : B) : C (D (Q (Q (Q (S (S t)))))) := by
  exact node_A_D_0 (Q (Q (Q (S (S t)))))
#print axioms test_A_SSQQQD

theorem test_W_SSQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (S (S t)))))) := by
  exact node_A_D_0 (Q (Q (Q (S (S t)))))
#print axioms test_W_SSQQQD

theorem test_A_SSQQQQ (t : B) : C (Q (Q (Q (Q (S (S t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (S (S t)))))
#print axioms test_A_SSQQQQ

theorem test_W_SSQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (S (S t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (S (S t)))))
#print axioms test_W_SSQQQQ

theorem test_A_SDSSSD (t : B) : C (D (S (S (S (D (S t)))))) := by
  exact node_A_D_0 (S (S (S (D (S t)))))
#print axioms test_A_SDSSSD

theorem test_W_SDSSSD (t : B) (_ht : W t) : C (D (S (S (S (D (S t)))))) := by
  exact node_A_D_0 (S (S (S (D (S t)))))
#print axioms test_W_SDSSSD

theorem test_A_SDSSSQ (t : B) : C (Q (S (S (S (D (S t)))))) := by
  exact node_A_Q_0 (S (S (S (D (S t)))))
#print axioms test_A_SDSSSQ

theorem test_W_SDSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (D (S t)))))) := by
  exact node_A_Q_0 (S (S (S (D (S t)))))
#print axioms test_W_SDSSSQ

theorem test_A_SDSSDD (t : B) : C (D (D (S (S (D (S t)))))) := by
  exact node_A_D_0 (D (S (S (D (S t)))))
#print axioms test_A_SDSSDD

theorem test_W_SDSSDD (t : B) (_ht : W t) : C (D (D (S (S (D (S t)))))) := by
  exact node_A_D_0 (D (S (S (D (S t)))))
#print axioms test_W_SDSSDD

theorem test_A_SDSSDQ (t : B) : C (Q (D (S (S (D (S t)))))) := by
  exact node_A_Q_0 (D (S (S (D (S t)))))
#print axioms test_A_SDSSDQ

theorem test_W_SDSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (D (S t)))))) := by
  exact node_A_Q_0 (D (S (S (D (S t)))))
#print axioms test_W_SDSSDQ

theorem test_A_SDSSQD (t : B) : C (D (Q (S (S (D (S t)))))) := by
  exact node_A_D_0 (Q (S (S (D (S t)))))
#print axioms test_A_SDSSQD

theorem test_W_SDSSQD (t : B) (_ht : W t) : C (D (Q (S (S (D (S t)))))) := by
  exact node_A_D_0 (Q (S (S (D (S t)))))
#print axioms test_W_SDSSQD

theorem test_A_SDSSQQ (t : B) : C (Q (Q (S (S (D (S t)))))) := by
  exact node_A_Q_0 (Q (S (S (D (S t)))))
#print axioms test_A_SDSSQQ

theorem test_W_SDSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (D (S t)))))) := by
  exact node_A_Q_0 (Q (S (S (D (S t)))))
#print axioms test_W_SDSSQQ

theorem test_A_SDSDSS (t : B) : C (S (S (D (S (D (S t)))))) := by
  exact node_A_DSS_0 (S (D (S t)))
#print axioms test_A_SDSDSS

theorem test_W_SDSDSS (t : B) (_ht : W t) : C (S (S (D (S (D (S t)))))) := by
  exact node_A_DSS_0 (S (D (S t)))
#print axioms test_W_SDSDSS

theorem test_A_SDSDSD (t : B) : C (D (S (D (S (D (S t)))))) := by
  exact node_A_D_0 (S (D (S (D (S t)))))
#print axioms test_A_SDSDSD

theorem test_W_SDSDSD (t : B) (_ht : W t) : C (D (S (D (S (D (S t)))))) := by
  exact node_A_D_0 (S (D (S (D (S t)))))
#print axioms test_W_SDSDSD

theorem test_A_SDSDSQ (t : B) : C (Q (S (D (S (D (S t)))))) := by
  exact node_A_Q_0 (S (D (S (D (S t)))))
#print axioms test_A_SDSDSQ

theorem test_W_SDSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (D (S t)))))) := by
  exact node_A_Q_0 (S (D (S (D (S t)))))
#print axioms test_W_SDSDSQ

theorem test_A_SDSDDD (t : B) : C (D (D (D (S (D (S t)))))) := by
  exact node_A_D_0 (D (D (S (D (S t)))))
#print axioms test_A_SDSDDD

theorem test_W_SDSDDD (t : B) (_ht : W t) : C (D (D (D (S (D (S t)))))) := by
  exact node_A_D_0 (D (D (S (D (S t)))))
#print axioms test_W_SDSDDD

theorem test_A_SDSDDQ (t : B) : C (Q (D (D (S (D (S t)))))) := by
  exact node_A_Q_0 (D (D (S (D (S t)))))
#print axioms test_A_SDSDDQ

theorem test_W_SDSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (D (S t)))))) := by
  exact node_A_Q_0 (D (D (S (D (S t)))))
#print axioms test_W_SDSDDQ

theorem test_A_SDSDQD (t : B) : C (D (Q (D (S (D (S t)))))) := by
  exact node_A_D_0 (Q (D (S (D (S t)))))
#print axioms test_A_SDSDQD

theorem test_W_SDSDQD (t : B) (_ht : W t) : C (D (Q (D (S (D (S t)))))) := by
  exact node_A_D_0 (Q (D (S (D (S t)))))
#print axioms test_W_SDSDQD

theorem test_A_SDSDQQ (t : B) : C (Q (Q (D (S (D (S t)))))) := by
  exact node_A_Q_0 (Q (D (S (D (S t)))))
#print axioms test_A_SDSDQQ

theorem test_W_SDSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (D (S t)))))) := by
  exact node_A_Q_0 (Q (D (S (D (S t)))))
#print axioms test_W_SDSDQQ

theorem test_A_SDSQSD (t : B) : C (D (S (Q (S (D (S t)))))) := by
  exact node_A_D_0 (S (Q (S (D (S t)))))
#print axioms test_A_SDSQSD

theorem test_W_SDSQSD (t : B) (_ht : W t) : C (D (S (Q (S (D (S t)))))) := by
  exact node_A_D_0 (S (Q (S (D (S t)))))
#print axioms test_W_SDSQSD

theorem test_A_SDSQSQ (t : B) : C (Q (S (Q (S (D (S t)))))) := by
  exact node_A_Q_0 (S (Q (S (D (S t)))))
#print axioms test_A_SDSQSQ

theorem test_W_SDSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (D (S t)))))) := by
  exact node_A_Q_0 (S (Q (S (D (S t)))))
#print axioms test_W_SDSQSQ

theorem test_A_SDSQDD (t : B) : C (D (D (Q (S (D (S t)))))) := by
  exact node_A_D_0 (D (Q (S (D (S t)))))
#print axioms test_A_SDSQDD

theorem test_W_SDSQDD (t : B) (_ht : W t) : C (D (D (Q (S (D (S t)))))) := by
  exact node_A_D_0 (D (Q (S (D (S t)))))
#print axioms test_W_SDSQDD

theorem test_A_SDSQDQ (t : B) : C (Q (D (Q (S (D (S t)))))) := by
  exact node_A_Q_0 (D (Q (S (D (S t)))))
#print axioms test_A_SDSQDQ

theorem test_W_SDSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (D (S t)))))) := by
  exact node_A_Q_0 (D (Q (S (D (S t)))))
#print axioms test_W_SDSQDQ

theorem test_A_SDSQQD (t : B) : C (D (Q (Q (S (D (S t)))))) := by
  exact node_A_D_0 (Q (Q (S (D (S t)))))
#print axioms test_A_SDSQQD

theorem test_W_SDSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (D (S t)))))) := by
  exact node_A_D_0 (Q (Q (S (D (S t)))))
#print axioms test_W_SDSQQD

theorem test_A_SDSQQQ (t : B) : C (Q (Q (Q (S (D (S t)))))) := by
  exact node_A_Q_0 (Q (Q (S (D (S t)))))
#print axioms test_A_SDSQQQ

theorem test_W_SDSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (D (S t)))))) := by
  exact node_A_Q_0 (Q (Q (S (D (S t)))))
#print axioms test_W_SDSQQQ

theorem test_A_SDDSSD (t : B) : C (D (S (S (D (D (S t)))))) := by
  exact node_A_D_0 (S (S (D (D (S t)))))
#print axioms test_A_SDDSSD

theorem test_W_SDDSSD (t : B) (_ht : W t) : C (D (S (S (D (D (S t)))))) := by
  exact node_A_D_0 (S (S (D (D (S t)))))
#print axioms test_W_SDDSSD

theorem test_A_SDDSSQ (t : B) : C (Q (S (S (D (D (S t)))))) := by
  exact node_A_Q_0 (S (S (D (D (S t)))))
#print axioms test_A_SDDSSQ

theorem test_W_SDDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (D (S t)))))) := by
  exact node_A_Q_0 (S (S (D (D (S t)))))
#print axioms test_W_SDDSSQ

theorem test_A_SDDSDD (t : B) : C (D (D (S (D (D (S t)))))) := by
  exact node_A_D_0 (D (S (D (D (S t)))))
#print axioms test_A_SDDSDD

theorem test_W_SDDSDD (t : B) (_ht : W t) : C (D (D (S (D (D (S t)))))) := by
  exact node_A_D_0 (D (S (D (D (S t)))))
#print axioms test_W_SDDSDD

theorem test_A_SDDSDQ (t : B) : C (Q (D (S (D (D (S t)))))) := by
  exact node_A_Q_0 (D (S (D (D (S t)))))
#print axioms test_A_SDDSDQ

theorem test_W_SDDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (D (S t)))))) := by
  exact node_A_Q_0 (D (S (D (D (S t)))))
#print axioms test_W_SDDSDQ

theorem test_A_SDDSQD (t : B) : C (D (Q (S (D (D (S t)))))) := by
  exact node_A_D_0 (Q (S (D (D (S t)))))
#print axioms test_A_SDDSQD

theorem test_W_SDDSQD (t : B) (_ht : W t) : C (D (Q (S (D (D (S t)))))) := by
  exact node_A_D_0 (Q (S (D (D (S t)))))
#print axioms test_W_SDDSQD

theorem test_A_SDDSQQ (t : B) : C (Q (Q (S (D (D (S t)))))) := by
  exact node_A_Q_0 (Q (S (D (D (S t)))))
#print axioms test_A_SDDSQQ

theorem test_W_SDDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (D (S t)))))) := by
  exact node_A_Q_0 (Q (S (D (D (S t)))))
#print axioms test_W_SDDSQQ

theorem test_A_SDDDSS (t : B) : C (S (S (D (D (D (S t)))))) := by
  exact node_A_DSS_0 (D (D (S t)))
#print axioms test_A_SDDDSS

theorem test_W_SDDDSS (t : B) (_ht : W t) : C (S (S (D (D (D (S t)))))) := by
  exact node_A_DSS_0 (D (D (S t)))
#print axioms test_W_SDDDSS

theorem test_A_SDDDSD (t : B) : C (D (S (D (D (D (S t)))))) := by
  exact node_A_D_0 (S (D (D (D (S t)))))
#print axioms test_A_SDDDSD

theorem test_W_SDDDSD (t : B) (_ht : W t) : C (D (S (D (D (D (S t)))))) := by
  exact node_A_D_0 (S (D (D (D (S t)))))
#print axioms test_W_SDDDSD

theorem test_A_SDDDSQ (t : B) : C (Q (S (D (D (D (S t)))))) := by
  exact node_A_Q_0 (S (D (D (D (S t)))))
#print axioms test_A_SDDDSQ

theorem test_W_SDDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (D (S t)))))) := by
  exact node_A_Q_0 (S (D (D (D (S t)))))
#print axioms test_W_SDDDSQ

theorem test_A_SDDDDD (t : B) : C (D (D (D (D (D (S t)))))) := by
  exact node_A_D_0 (D (D (D (D (S t)))))
#print axioms test_A_SDDDDD

theorem test_W_SDDDDD (t : B) (_ht : W t) : C (D (D (D (D (D (S t)))))) := by
  exact node_A_D_0 (D (D (D (D (S t)))))
#print axioms test_W_SDDDDD

theorem test_A_SDDDDQ (t : B) : C (Q (D (D (D (D (S t)))))) := by
  exact node_A_Q_0 (D (D (D (D (S t)))))
#print axioms test_A_SDDDDQ

theorem test_W_SDDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (D (S t)))))) := by
  exact node_A_Q_0 (D (D (D (D (S t)))))
#print axioms test_W_SDDDDQ

theorem test_A_SDDDQD (t : B) : C (D (Q (D (D (D (S t)))))) := by
  exact node_A_D_0 (Q (D (D (D (S t)))))
#print axioms test_A_SDDDQD

theorem test_W_SDDDQD (t : B) (_ht : W t) : C (D (Q (D (D (D (S t)))))) := by
  exact node_A_D_0 (Q (D (D (D (S t)))))
#print axioms test_W_SDDDQD

theorem test_A_SDDDQQ (t : B) : C (Q (Q (D (D (D (S t)))))) := by
  exact node_A_Q_0 (Q (D (D (D (S t)))))
#print axioms test_A_SDDDQQ

theorem test_W_SDDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (D (S t)))))) := by
  exact node_A_Q_0 (Q (D (D (D (S t)))))
#print axioms test_W_SDDDQQ

theorem test_A_SDDQSD (t : B) : C (D (S (Q (D (D (S t)))))) := by
  exact node_A_D_0 (S (Q (D (D (S t)))))
#print axioms test_A_SDDQSD

theorem test_W_SDDQSD (t : B) (_ht : W t) : C (D (S (Q (D (D (S t)))))) := by
  exact node_A_D_0 (S (Q (D (D (S t)))))
#print axioms test_W_SDDQSD

theorem test_A_SDDQSQ (t : B) : C (Q (S (Q (D (D (S t)))))) := by
  exact node_A_Q_0 (S (Q (D (D (S t)))))
#print axioms test_A_SDDQSQ

theorem test_W_SDDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (D (S t)))))) := by
  exact node_A_Q_0 (S (Q (D (D (S t)))))
#print axioms test_W_SDDQSQ

theorem test_A_SDDQDD (t : B) : C (D (D (Q (D (D (S t)))))) := by
  exact node_A_D_0 (D (Q (D (D (S t)))))
#print axioms test_A_SDDQDD

theorem test_W_SDDQDD (t : B) (_ht : W t) : C (D (D (Q (D (D (S t)))))) := by
  exact node_A_D_0 (D (Q (D (D (S t)))))
#print axioms test_W_SDDQDD

theorem test_A_SDDQDQ (t : B) : C (Q (D (Q (D (D (S t)))))) := by
  exact node_A_Q_0 (D (Q (D (D (S t)))))
#print axioms test_A_SDDQDQ

theorem test_W_SDDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (D (S t)))))) := by
  exact node_A_Q_0 (D (Q (D (D (S t)))))
#print axioms test_W_SDDQDQ

theorem test_A_SDDQQD (t : B) : C (D (Q (Q (D (D (S t)))))) := by
  exact node_A_D_0 (Q (Q (D (D (S t)))))
#print axioms test_A_SDDQQD

theorem test_W_SDDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (D (S t)))))) := by
  exact node_A_D_0 (Q (Q (D (D (S t)))))
#print axioms test_W_SDDQQD

theorem test_A_SDDQQQ (t : B) : C (Q (Q (Q (D (D (S t)))))) := by
  exact node_A_Q_0 (Q (Q (D (D (S t)))))
#print axioms test_A_SDDQQQ

theorem test_W_SDDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (D (S t)))))) := by
  exact node_A_Q_0 (Q (Q (D (D (S t)))))
#print axioms test_W_SDDQQQ

theorem test_A_SDQSSD (t : B) : C (D (S (S (Q (D (S t)))))) := by
  exact node_A_D_0 (S (S (Q (D (S t)))))
#print axioms test_A_SDQSSD

theorem test_W_SDQSSD (t : B) (_ht : W t) : C (D (S (S (Q (D (S t)))))) := by
  exact node_A_D_0 (S (S (Q (D (S t)))))
#print axioms test_W_SDQSSD

theorem test_A_SDQSSQ (t : B) : C (Q (S (S (Q (D (S t)))))) := by
  exact node_A_Q_0 (S (S (Q (D (S t)))))
#print axioms test_A_SDQSSQ

theorem test_W_SDQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (D (S t)))))) := by
  exact node_A_Q_0 (S (S (Q (D (S t)))))
#print axioms test_W_SDQSSQ

theorem test_A_SDQSDD (t : B) : C (D (D (S (Q (D (S t)))))) := by
  exact node_A_D_0 (D (S (Q (D (S t)))))
#print axioms test_A_SDQSDD

theorem test_W_SDQSDD (t : B) (_ht : W t) : C (D (D (S (Q (D (S t)))))) := by
  exact node_A_D_0 (D (S (Q (D (S t)))))
#print axioms test_W_SDQSDD

theorem test_A_SDQSDQ (t : B) : C (Q (D (S (Q (D (S t)))))) := by
  exact node_A_Q_0 (D (S (Q (D (S t)))))
#print axioms test_A_SDQSDQ

theorem test_W_SDQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (D (S t)))))) := by
  exact node_A_Q_0 (D (S (Q (D (S t)))))
#print axioms test_W_SDQSDQ

theorem test_A_SDQSQD (t : B) : C (D (Q (S (Q (D (S t)))))) := by
  exact node_A_D_0 (Q (S (Q (D (S t)))))
#print axioms test_A_SDQSQD

theorem test_W_SDQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (D (S t)))))) := by
  exact node_A_D_0 (Q (S (Q (D (S t)))))
#print axioms test_W_SDQSQD

theorem test_A_SDQSQQ (t : B) : C (Q (Q (S (Q (D (S t)))))) := by
  exact node_A_Q_0 (Q (S (Q (D (S t)))))
#print axioms test_A_SDQSQQ

theorem test_W_SDQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (D (S t)))))) := by
  exact node_A_Q_0 (Q (S (Q (D (S t)))))
#print axioms test_W_SDQSQQ

theorem test_A_SDQDSS (t : B) : C (S (S (D (Q (D (S t)))))) := by
  exact node_A_DSS_0 (Q (D (S t)))
#print axioms test_A_SDQDSS

theorem test_W_SDQDSS (t : B) (_ht : W t) : C (S (S (D (Q (D (S t)))))) := by
  exact node_A_DSS_0 (Q (D (S t)))
#print axioms test_W_SDQDSS

theorem test_A_SDQDSD (t : B) : C (D (S (D (Q (D (S t)))))) := by
  exact node_A_D_0 (S (D (Q (D (S t)))))
#print axioms test_A_SDQDSD

theorem test_W_SDQDSD (t : B) (_ht : W t) : C (D (S (D (Q (D (S t)))))) := by
  exact node_A_D_0 (S (D (Q (D (S t)))))
#print axioms test_W_SDQDSD

theorem test_A_SDQDSQ (t : B) : C (Q (S (D (Q (D (S t)))))) := by
  exact node_A_Q_0 (S (D (Q (D (S t)))))
#print axioms test_A_SDQDSQ

theorem test_W_SDQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (D (S t)))))) := by
  exact node_A_Q_0 (S (D (Q (D (S t)))))
#print axioms test_W_SDQDSQ

theorem test_A_SDQDDD (t : B) : C (D (D (D (Q (D (S t)))))) := by
  exact node_A_D_0 (D (D (Q (D (S t)))))
#print axioms test_A_SDQDDD

theorem test_W_SDQDDD (t : B) (_ht : W t) : C (D (D (D (Q (D (S t)))))) := by
  exact node_A_D_0 (D (D (Q (D (S t)))))
#print axioms test_W_SDQDDD

theorem test_A_SDQDDQ (t : B) : C (Q (D (D (Q (D (S t)))))) := by
  exact node_A_Q_0 (D (D (Q (D (S t)))))
#print axioms test_A_SDQDDQ

theorem test_W_SDQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (D (S t)))))) := by
  exact node_A_Q_0 (D (D (Q (D (S t)))))
#print axioms test_W_SDQDDQ

theorem test_A_SDQDQS (t : B) : C (S (Q (D (Q (D (S t)))))) := by
  have h0 := sq_A_Q (D (S t))
  exact node_W_DQS_0 (Q (D (S t))) h0
#print axioms test_A_SDQDQS

theorem test_W_SDQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (D (S t)))))) := by
  have h0 := sq_A_Q (D (S t))
  exact node_W_DQS_0 (Q (D (S t))) h0
#print axioms test_W_SDQDQS

theorem test_A_SDQDQD (t : B) : C (D (Q (D (Q (D (S t)))))) := by
  exact node_A_D_0 (Q (D (Q (D (S t)))))
#print axioms test_A_SDQDQD

theorem test_W_SDQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (D (S t)))))) := by
  exact node_A_D_0 (Q (D (Q (D (S t)))))
#print axioms test_W_SDQDQD

theorem test_A_SDQDQQ (t : B) : C (Q (Q (D (Q (D (S t)))))) := by
  exact node_A_Q_0 (Q (D (Q (D (S t)))))
#print axioms test_A_SDQDQQ

theorem test_W_SDQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (D (S t)))))) := by
  exact node_A_Q_0 (Q (D (Q (D (S t)))))
#print axioms test_W_SDQDQQ

theorem test_A_SDQQSD (t : B) : C (D (S (Q (Q (D (S t)))))) := by
  exact node_A_D_0 (S (Q (Q (D (S t)))))
#print axioms test_A_SDQQSD

theorem test_W_SDQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (D (S t)))))) := by
  exact node_A_D_0 (S (Q (Q (D (S t)))))
#print axioms test_W_SDQQSD

theorem test_A_SDQQSQ (t : B) : C (Q (S (Q (Q (D (S t)))))) := by
  exact node_A_Q_0 (S (Q (Q (D (S t)))))
#print axioms test_A_SDQQSQ

theorem test_W_SDQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (D (S t)))))) := by
  exact node_A_Q_0 (S (Q (Q (D (S t)))))
#print axioms test_W_SDQQSQ

theorem test_A_SDQQDD (t : B) : C (D (D (Q (Q (D (S t)))))) := by
  exact node_A_D_0 (D (Q (Q (D (S t)))))
#print axioms test_A_SDQQDD

theorem test_W_SDQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (D (S t)))))) := by
  exact node_A_D_0 (D (Q (Q (D (S t)))))
#print axioms test_W_SDQQDD

theorem test_A_SDQQDQ (t : B) : C (Q (D (Q (Q (D (S t)))))) := by
  exact node_A_Q_0 (D (Q (Q (D (S t)))))
#print axioms test_A_SDQQDQ

theorem test_W_SDQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (D (S t)))))) := by
  exact node_A_Q_0 (D (Q (Q (D (S t)))))
#print axioms test_W_SDQQDQ

theorem test_A_SDQQQD (t : B) : C (D (Q (Q (Q (D (S t)))))) := by
  exact node_A_D_0 (Q (Q (Q (D (S t)))))
#print axioms test_A_SDQQQD

theorem test_W_SDQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (D (S t)))))) := by
  exact node_A_D_0 (Q (Q (Q (D (S t)))))
#print axioms test_W_SDQQQD

theorem test_A_SDQQQQ (t : B) : C (Q (Q (Q (Q (D (S t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (D (S t)))))
#print axioms test_A_SDQQQQ

theorem test_W_SDQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (D (S t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (D (S t)))))
#print axioms test_W_SDQQQQ

theorem test_A_SQSSSD (t : B) : C (D (S (S (S (Q (S t)))))) := by
  exact node_A_D_0 (S (S (S (Q (S t)))))
#print axioms test_A_SQSSSD

theorem test_W_SQSSSD (t : B) (_ht : W t) : C (D (S (S (S (Q (S t)))))) := by
  exact node_A_D_0 (S (S (S (Q (S t)))))
#print axioms test_W_SQSSSD

theorem test_A_SQSSSQ (t : B) : C (Q (S (S (S (Q (S t)))))) := by
  exact node_A_Q_0 (S (S (S (Q (S t)))))
#print axioms test_A_SQSSSQ

theorem test_W_SQSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (Q (S t)))))) := by
  exact node_A_Q_0 (S (S (S (Q (S t)))))
#print axioms test_W_SQSSSQ

theorem test_A_SQSSDD (t : B) : C (D (D (S (S (Q (S t)))))) := by
  exact node_A_D_0 (D (S (S (Q (S t)))))
#print axioms test_A_SQSSDD

theorem test_W_SQSSDD (t : B) (_ht : W t) : C (D (D (S (S (Q (S t)))))) := by
  exact node_A_D_0 (D (S (S (Q (S t)))))
#print axioms test_W_SQSSDD

theorem test_A_SQSSDQ (t : B) : C (Q (D (S (S (Q (S t)))))) := by
  exact node_A_Q_0 (D (S (S (Q (S t)))))
#print axioms test_A_SQSSDQ

theorem test_W_SQSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (Q (S t)))))) := by
  exact node_A_Q_0 (D (S (S (Q (S t)))))
#print axioms test_W_SQSSDQ

theorem test_A_SQSSQD (t : B) : C (D (Q (S (S (Q (S t)))))) := by
  exact node_A_D_0 (Q (S (S (Q (S t)))))
#print axioms test_A_SQSSQD

theorem test_W_SQSSQD (t : B) (_ht : W t) : C (D (Q (S (S (Q (S t)))))) := by
  exact node_A_D_0 (Q (S (S (Q (S t)))))
#print axioms test_W_SQSSQD

theorem test_A_SQSSQQ (t : B) : C (Q (Q (S (S (Q (S t)))))) := by
  exact node_A_Q_0 (Q (S (S (Q (S t)))))
#print axioms test_A_SQSSQQ

theorem test_W_SQSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (Q (S t)))))) := by
  exact node_A_Q_0 (Q (S (S (Q (S t)))))
#print axioms test_W_SQSSQQ

theorem test_A_SQSDSS (t : B) : C (S (S (D (S (Q (S t)))))) := by
  exact node_A_DSS_0 (S (Q (S t)))
#print axioms test_A_SQSDSS

theorem test_W_SQSDSS (t : B) (_ht : W t) : C (S (S (D (S (Q (S t)))))) := by
  exact node_A_DSS_0 (S (Q (S t)))
#print axioms test_W_SQSDSS

theorem test_A_SQSDSD (t : B) : C (D (S (D (S (Q (S t)))))) := by
  exact node_A_D_0 (S (D (S (Q (S t)))))
#print axioms test_A_SQSDSD

theorem test_W_SQSDSD (t : B) (_ht : W t) : C (D (S (D (S (Q (S t)))))) := by
  exact node_A_D_0 (S (D (S (Q (S t)))))
#print axioms test_W_SQSDSD

theorem test_A_SQSDSQ (t : B) : C (Q (S (D (S (Q (S t)))))) := by
  exact node_A_Q_0 (S (D (S (Q (S t)))))
#print axioms test_A_SQSDSQ

theorem test_W_SQSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (Q (S t)))))) := by
  exact node_A_Q_0 (S (D (S (Q (S t)))))
#print axioms test_W_SQSDSQ

theorem test_A_SQSDDD (t : B) : C (D (D (D (S (Q (S t)))))) := by
  exact node_A_D_0 (D (D (S (Q (S t)))))
#print axioms test_A_SQSDDD

theorem test_W_SQSDDD (t : B) (_ht : W t) : C (D (D (D (S (Q (S t)))))) := by
  exact node_A_D_0 (D (D (S (Q (S t)))))
#print axioms test_W_SQSDDD

theorem test_A_SQSDDQ (t : B) : C (Q (D (D (S (Q (S t)))))) := by
  exact node_A_Q_0 (D (D (S (Q (S t)))))
#print axioms test_A_SQSDDQ

theorem test_W_SQSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (Q (S t)))))) := by
  exact node_A_Q_0 (D (D (S (Q (S t)))))
#print axioms test_W_SQSDDQ

theorem test_A_SQSDQD (t : B) : C (D (Q (D (S (Q (S t)))))) := by
  exact node_A_D_0 (Q (D (S (Q (S t)))))
#print axioms test_A_SQSDQD

theorem test_W_SQSDQD (t : B) (_ht : W t) : C (D (Q (D (S (Q (S t)))))) := by
  exact node_A_D_0 (Q (D (S (Q (S t)))))
#print axioms test_W_SQSDQD

theorem test_A_SQSDQQ (t : B) : C (Q (Q (D (S (Q (S t)))))) := by
  exact node_A_Q_0 (Q (D (S (Q (S t)))))
#print axioms test_A_SQSDQQ

theorem test_W_SQSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (Q (S t)))))) := by
  exact node_A_Q_0 (Q (D (S (Q (S t)))))
#print axioms test_W_SQSDQQ

theorem test_A_SQSQSD (t : B) : C (D (S (Q (S (Q (S t)))))) := by
  exact node_A_D_0 (S (Q (S (Q (S t)))))
#print axioms test_A_SQSQSD

theorem test_W_SQSQSD (t : B) (_ht : W t) : C (D (S (Q (S (Q (S t)))))) := by
  exact node_A_D_0 (S (Q (S (Q (S t)))))
#print axioms test_W_SQSQSD

theorem test_A_SQSQSQ (t : B) : C (Q (S (Q (S (Q (S t)))))) := by
  exact node_A_Q_0 (S (Q (S (Q (S t)))))
#print axioms test_A_SQSQSQ

theorem test_W_SQSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (Q (S t)))))) := by
  exact node_A_Q_0 (S (Q (S (Q (S t)))))
#print axioms test_W_SQSQSQ

theorem test_A_SQSQDD (t : B) : C (D (D (Q (S (Q (S t)))))) := by
  exact node_A_D_0 (D (Q (S (Q (S t)))))
#print axioms test_A_SQSQDD

theorem test_W_SQSQDD (t : B) (_ht : W t) : C (D (D (Q (S (Q (S t)))))) := by
  exact node_A_D_0 (D (Q (S (Q (S t)))))
#print axioms test_W_SQSQDD

theorem test_A_SQSQDQ (t : B) : C (Q (D (Q (S (Q (S t)))))) := by
  exact node_A_Q_0 (D (Q (S (Q (S t)))))
#print axioms test_A_SQSQDQ

theorem test_W_SQSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (Q (S t)))))) := by
  exact node_A_Q_0 (D (Q (S (Q (S t)))))
#print axioms test_W_SQSQDQ

theorem test_A_SQSQQD (t : B) : C (D (Q (Q (S (Q (S t)))))) := by
  exact node_A_D_0 (Q (Q (S (Q (S t)))))
#print axioms test_A_SQSQQD

theorem test_W_SQSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (Q (S t)))))) := by
  exact node_A_D_0 (Q (Q (S (Q (S t)))))
#print axioms test_W_SQSQQD

theorem test_A_SQSQQQ (t : B) : C (Q (Q (Q (S (Q (S t)))))) := by
  exact node_A_Q_0 (Q (Q (S (Q (S t)))))
#print axioms test_A_SQSQQQ

theorem test_W_SQSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (Q (S t)))))) := by
  exact node_A_Q_0 (Q (Q (S (Q (S t)))))
#print axioms test_W_SQSQQQ

theorem test_A_SQDSSD (t : B) : C (D (S (S (D (Q (S t)))))) := by
  exact node_A_D_0 (S (S (D (Q (S t)))))
#print axioms test_A_SQDSSD

theorem test_W_SQDSSD (t : B) (_ht : W t) : C (D (S (S (D (Q (S t)))))) := by
  exact node_A_D_0 (S (S (D (Q (S t)))))
#print axioms test_W_SQDSSD

theorem test_A_SQDSSQ (t : B) : C (Q (S (S (D (Q (S t)))))) := by
  exact node_A_Q_0 (S (S (D (Q (S t)))))
#print axioms test_A_SQDSSQ

theorem test_W_SQDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (Q (S t)))))) := by
  exact node_A_Q_0 (S (S (D (Q (S t)))))
#print axioms test_W_SQDSSQ

theorem test_A_SQDSDD (t : B) : C (D (D (S (D (Q (S t)))))) := by
  exact node_A_D_0 (D (S (D (Q (S t)))))
#print axioms test_A_SQDSDD

theorem test_W_SQDSDD (t : B) (_ht : W t) : C (D (D (S (D (Q (S t)))))) := by
  exact node_A_D_0 (D (S (D (Q (S t)))))
#print axioms test_W_SQDSDD

theorem test_A_SQDSDQ (t : B) : C (Q (D (S (D (Q (S t)))))) := by
  exact node_A_Q_0 (D (S (D (Q (S t)))))
#print axioms test_A_SQDSDQ

theorem test_W_SQDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (Q (S t)))))) := by
  exact node_A_Q_0 (D (S (D (Q (S t)))))
#print axioms test_W_SQDSDQ

theorem test_A_SQDSQD (t : B) : C (D (Q (S (D (Q (S t)))))) := by
  exact node_A_D_0 (Q (S (D (Q (S t)))))
#print axioms test_A_SQDSQD

theorem test_W_SQDSQD (t : B) (_ht : W t) : C (D (Q (S (D (Q (S t)))))) := by
  exact node_A_D_0 (Q (S (D (Q (S t)))))
#print axioms test_W_SQDSQD

theorem test_A_SQDSQQ (t : B) : C (Q (Q (S (D (Q (S t)))))) := by
  exact node_A_Q_0 (Q (S (D (Q (S t)))))
#print axioms test_A_SQDSQQ

theorem test_W_SQDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (Q (S t)))))) := by
  exact node_A_Q_0 (Q (S (D (Q (S t)))))
#print axioms test_W_SQDSQQ

theorem test_A_SQDDSS (t : B) : C (S (S (D (D (Q (S t)))))) := by
  exact node_A_DSS_0 (D (Q (S t)))
#print axioms test_A_SQDDSS

theorem test_W_SQDDSS (t : B) (_ht : W t) : C (S (S (D (D (Q (S t)))))) := by
  exact node_A_DSS_0 (D (Q (S t)))
#print axioms test_W_SQDDSS

theorem test_A_SQDDSD (t : B) : C (D (S (D (D (Q (S t)))))) := by
  exact node_A_D_0 (S (D (D (Q (S t)))))
#print axioms test_A_SQDDSD

theorem test_W_SQDDSD (t : B) (_ht : W t) : C (D (S (D (D (Q (S t)))))) := by
  exact node_A_D_0 (S (D (D (Q (S t)))))
#print axioms test_W_SQDDSD

theorem test_A_SQDDSQ (t : B) : C (Q (S (D (D (Q (S t)))))) := by
  exact node_A_Q_0 (S (D (D (Q (S t)))))
#print axioms test_A_SQDDSQ

theorem test_W_SQDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (Q (S t)))))) := by
  exact node_A_Q_0 (S (D (D (Q (S t)))))
#print axioms test_W_SQDDSQ

theorem test_A_SQDDDD (t : B) : C (D (D (D (D (Q (S t)))))) := by
  exact node_A_D_0 (D (D (D (Q (S t)))))
#print axioms test_A_SQDDDD

theorem test_W_SQDDDD (t : B) (_ht : W t) : C (D (D (D (D (Q (S t)))))) := by
  exact node_A_D_0 (D (D (D (Q (S t)))))
#print axioms test_W_SQDDDD

theorem test_A_SQDDDQ (t : B) : C (Q (D (D (D (Q (S t)))))) := by
  exact node_A_Q_0 (D (D (D (Q (S t)))))
#print axioms test_A_SQDDDQ

theorem test_W_SQDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (Q (S t)))))) := by
  exact node_A_Q_0 (D (D (D (Q (S t)))))
#print axioms test_W_SQDDDQ

theorem test_A_SQDDQD (t : B) : C (D (Q (D (D (Q (S t)))))) := by
  exact node_A_D_0 (Q (D (D (Q (S t)))))
#print axioms test_A_SQDDQD

theorem test_W_SQDDQD (t : B) (_ht : W t) : C (D (Q (D (D (Q (S t)))))) := by
  exact node_A_D_0 (Q (D (D (Q (S t)))))
#print axioms test_W_SQDDQD

theorem test_A_SQDDQQ (t : B) : C (Q (Q (D (D (Q (S t)))))) := by
  exact node_A_Q_0 (Q (D (D (Q (S t)))))
#print axioms test_A_SQDDQQ

theorem test_W_SQDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (Q (S t)))))) := by
  exact node_A_Q_0 (Q (D (D (Q (S t)))))
#print axioms test_W_SQDDQQ

theorem test_A_SQDQSD (t : B) : C (D (S (Q (D (Q (S t)))))) := by
  exact node_A_D_0 (S (Q (D (Q (S t)))))
#print axioms test_A_SQDQSD

theorem test_W_SQDQSD (t : B) (_ht : W t) : C (D (S (Q (D (Q (S t)))))) := by
  exact node_A_D_0 (S (Q (D (Q (S t)))))
#print axioms test_W_SQDQSD

theorem test_A_SQDQSQ (t : B) : C (Q (S (Q (D (Q (S t)))))) := by
  exact node_A_Q_0 (S (Q (D (Q (S t)))))
#print axioms test_A_SQDQSQ

theorem test_W_SQDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (Q (S t)))))) := by
  exact node_A_Q_0 (S (Q (D (Q (S t)))))
#print axioms test_W_SQDQSQ

theorem test_A_SQDQDD (t : B) : C (D (D (Q (D (Q (S t)))))) := by
  exact node_A_D_0 (D (Q (D (Q (S t)))))
#print axioms test_A_SQDQDD

theorem test_W_SQDQDD (t : B) (_ht : W t) : C (D (D (Q (D (Q (S t)))))) := by
  exact node_A_D_0 (D (Q (D (Q (S t)))))
#print axioms test_W_SQDQDD

theorem test_A_SQDQDQ (t : B) : C (Q (D (Q (D (Q (S t)))))) := by
  exact node_A_Q_0 (D (Q (D (Q (S t)))))
#print axioms test_A_SQDQDQ

theorem test_W_SQDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (Q (S t)))))) := by
  exact node_A_Q_0 (D (Q (D (Q (S t)))))
#print axioms test_W_SQDQDQ

theorem test_A_SQDQQD (t : B) : C (D (Q (Q (D (Q (S t)))))) := by
  exact node_A_D_0 (Q (Q (D (Q (S t)))))
#print axioms test_A_SQDQQD

theorem test_W_SQDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (Q (S t)))))) := by
  exact node_A_D_0 (Q (Q (D (Q (S t)))))
#print axioms test_W_SQDQQD

theorem test_A_SQDQQQ (t : B) : C (Q (Q (Q (D (Q (S t)))))) := by
  exact node_A_Q_0 (Q (Q (D (Q (S t)))))
#print axioms test_A_SQDQQQ

theorem test_W_SQDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (Q (S t)))))) := by
  exact node_A_Q_0 (Q (Q (D (Q (S t)))))
#print axioms test_W_SQDQQQ

theorem test_A_SQQSSD (t : B) : C (D (S (S (Q (Q (S t)))))) := by
  exact node_A_D_0 (S (S (Q (Q (S t)))))
#print axioms test_A_SQQSSD

theorem test_W_SQQSSD (t : B) (_ht : W t) : C (D (S (S (Q (Q (S t)))))) := by
  exact node_A_D_0 (S (S (Q (Q (S t)))))
#print axioms test_W_SQQSSD

theorem test_A_SQQSSQ (t : B) : C (Q (S (S (Q (Q (S t)))))) := by
  exact node_A_Q_0 (S (S (Q (Q (S t)))))
#print axioms test_A_SQQSSQ

theorem test_W_SQQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (Q (S t)))))) := by
  exact node_A_Q_0 (S (S (Q (Q (S t)))))
#print axioms test_W_SQQSSQ

theorem test_A_SQQSDD (t : B) : C (D (D (S (Q (Q (S t)))))) := by
  exact node_A_D_0 (D (S (Q (Q (S t)))))
#print axioms test_A_SQQSDD

theorem test_W_SQQSDD (t : B) (_ht : W t) : C (D (D (S (Q (Q (S t)))))) := by
  exact node_A_D_0 (D (S (Q (Q (S t)))))
#print axioms test_W_SQQSDD

theorem test_A_SQQSDQ (t : B) : C (Q (D (S (Q (Q (S t)))))) := by
  exact node_A_Q_0 (D (S (Q (Q (S t)))))
#print axioms test_A_SQQSDQ

theorem test_W_SQQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (Q (S t)))))) := by
  exact node_A_Q_0 (D (S (Q (Q (S t)))))
#print axioms test_W_SQQSDQ

theorem test_A_SQQSQD (t : B) : C (D (Q (S (Q (Q (S t)))))) := by
  exact node_A_D_0 (Q (S (Q (Q (S t)))))
#print axioms test_A_SQQSQD

theorem test_W_SQQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (Q (S t)))))) := by
  exact node_A_D_0 (Q (S (Q (Q (S t)))))
#print axioms test_W_SQQSQD

theorem test_A_SQQSQQ (t : B) : C (Q (Q (S (Q (Q (S t)))))) := by
  exact node_A_Q_0 (Q (S (Q (Q (S t)))))
#print axioms test_A_SQQSQQ

theorem test_W_SQQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (Q (S t)))))) := by
  exact node_A_Q_0 (Q (S (Q (Q (S t)))))
#print axioms test_W_SQQSQQ

theorem test_A_SQQDSS (t : B) : C (S (S (D (Q (Q (S t)))))) := by
  exact node_A_DSS_0 (Q (Q (S t)))
#print axioms test_A_SQQDSS

theorem test_W_SQQDSS (t : B) (_ht : W t) : C (S (S (D (Q (Q (S t)))))) := by
  exact node_A_DSS_0 (Q (Q (S t)))
#print axioms test_W_SQQDSS

theorem test_A_SQQDSD (t : B) : C (D (S (D (Q (Q (S t)))))) := by
  exact node_A_D_0 (S (D (Q (Q (S t)))))
#print axioms test_A_SQQDSD

theorem test_W_SQQDSD (t : B) (_ht : W t) : C (D (S (D (Q (Q (S t)))))) := by
  exact node_A_D_0 (S (D (Q (Q (S t)))))
#print axioms test_W_SQQDSD

theorem test_A_SQQDSQ (t : B) : C (Q (S (D (Q (Q (S t)))))) := by
  exact node_A_Q_0 (S (D (Q (Q (S t)))))
#print axioms test_A_SQQDSQ

theorem test_W_SQQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (Q (S t)))))) := by
  exact node_A_Q_0 (S (D (Q (Q (S t)))))
#print axioms test_W_SQQDSQ

theorem test_A_SQQDDD (t : B) : C (D (D (D (Q (Q (S t)))))) := by
  exact node_A_D_0 (D (D (Q (Q (S t)))))
#print axioms test_A_SQQDDD

theorem test_W_SQQDDD (t : B) (_ht : W t) : C (D (D (D (Q (Q (S t)))))) := by
  exact node_A_D_0 (D (D (Q (Q (S t)))))
#print axioms test_W_SQQDDD

theorem test_A_SQQDDQ (t : B) : C (Q (D (D (Q (Q (S t)))))) := by
  exact node_A_Q_0 (D (D (Q (Q (S t)))))
#print axioms test_A_SQQDDQ

theorem test_W_SQQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (Q (S t)))))) := by
  exact node_A_Q_0 (D (D (Q (Q (S t)))))
#print axioms test_W_SQQDDQ

theorem test_A_SQQDQS (t : B) : C (S (Q (D (Q (Q (S t)))))) := by
  have h0 := sq_A_Q (Q (S t))
  exact node_W_DQS_0 (Q (Q (S t))) h0
#print axioms test_A_SQQDQS

theorem test_W_SQQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (Q (S t)))))) := by
  have h0 := sq_A_Q (Q (S t))
  exact node_W_DQS_0 (Q (Q (S t))) h0
#print axioms test_W_SQQDQS

theorem test_A_SQQDQD (t : B) : C (D (Q (D (Q (Q (S t)))))) := by
  exact node_A_D_0 (Q (D (Q (Q (S t)))))
#print axioms test_A_SQQDQD

theorem test_W_SQQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (Q (S t)))))) := by
  exact node_A_D_0 (Q (D (Q (Q (S t)))))
#print axioms test_W_SQQDQD

theorem test_A_SQQDQQ (t : B) : C (Q (Q (D (Q (Q (S t)))))) := by
  exact node_A_Q_0 (Q (D (Q (Q (S t)))))
#print axioms test_A_SQQDQQ

theorem test_W_SQQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (Q (S t)))))) := by
  exact node_A_Q_0 (Q (D (Q (Q (S t)))))
#print axioms test_W_SQQDQQ

theorem test_A_SQQQSD (t : B) : C (D (S (Q (Q (Q (S t)))))) := by
  exact node_A_D_0 (S (Q (Q (Q (S t)))))
#print axioms test_A_SQQQSD

theorem test_W_SQQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (Q (S t)))))) := by
  exact node_A_D_0 (S (Q (Q (Q (S t)))))
#print axioms test_W_SQQQSD

theorem test_A_SQQQSQ (t : B) : C (Q (S (Q (Q (Q (S t)))))) := by
  exact node_A_Q_0 (S (Q (Q (Q (S t)))))
#print axioms test_A_SQQQSQ

theorem test_W_SQQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (Q (S t)))))) := by
  exact node_A_Q_0 (S (Q (Q (Q (S t)))))
#print axioms test_W_SQQQSQ

theorem test_A_SQQQDD (t : B) : C (D (D (Q (Q (Q (S t)))))) := by
  exact node_A_D_0 (D (Q (Q (Q (S t)))))
#print axioms test_A_SQQQDD

theorem test_W_SQQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (Q (S t)))))) := by
  exact node_A_D_0 (D (Q (Q (Q (S t)))))
#print axioms test_W_SQQQDD

theorem test_A_SQQQDQ (t : B) : C (Q (D (Q (Q (Q (S t)))))) := by
  exact node_A_Q_0 (D (Q (Q (Q (S t)))))
#print axioms test_A_SQQQDQ

theorem test_W_SQQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (Q (S t)))))) := by
  exact node_A_Q_0 (D (Q (Q (Q (S t)))))
#print axioms test_W_SQQQDQ

theorem test_A_SQQQQD (t : B) : C (D (Q (Q (Q (Q (S t)))))) := by
  exact node_A_D_0 (Q (Q (Q (Q (S t)))))
#print axioms test_A_SQQQQD

theorem test_W_SQQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (Q (S t)))))) := by
  exact node_A_D_0 (Q (Q (Q (Q (S t)))))
#print axioms test_W_SQQQQD

theorem test_A_SQQQQQ (t : B) : C (Q (Q (Q (Q (Q (S t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q (S t)))))
#print axioms test_A_SQQQQQ

theorem test_W_SQQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (Q (S t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q (S t)))))
#print axioms test_W_SQQQQQ

end ProofNodes
