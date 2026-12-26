import Squares
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_A_QSSD (t : B) : C (D (S (S (Q t)))) := by
  exact node_A_D_0 (S (S (Q t)))
#print axioms test_A_QSSD

theorem test_W_QSSD (t : B) (_ht : W t) : C (D (S (S (Q t)))) := by
  exact node_A_D_0 (S (S (Q t)))
#print axioms test_W_QSSD

theorem test_A_QSSQ (t : B) : C (Q (S (S (Q t)))) := by
  exact node_A_Q_0 (S (S (Q t)))
#print axioms test_A_QSSQ

theorem test_W_QSSQ (t : B) (_ht : W t) : C (Q (S (S (Q t)))) := by
  exact node_A_Q_0 (S (S (Q t)))
#print axioms test_W_QSSQ

theorem test_A_QSDD (t : B) : C (D (D (S (Q t)))) := by
  exact node_A_D_0 (D (S (Q t)))
#print axioms test_A_QSDD

theorem test_W_QSDD (t : B) (_ht : W t) : C (D (D (S (Q t)))) := by
  exact node_A_D_0 (D (S (Q t)))
#print axioms test_W_QSDD

theorem test_A_QSDQ (t : B) : C (Q (D (S (Q t)))) := by
  exact node_A_Q_0 (D (S (Q t)))
#print axioms test_A_QSDQ

theorem test_W_QSDQ (t : B) (_ht : W t) : C (Q (D (S (Q t)))) := by
  exact node_A_Q_0 (D (S (Q t)))
#print axioms test_W_QSDQ

theorem test_A_QSQD (t : B) : C (D (Q (S (Q t)))) := by
  exact node_A_D_0 (Q (S (Q t)))
#print axioms test_A_QSQD

theorem test_W_QSQD (t : B) (_ht : W t) : C (D (Q (S (Q t)))) := by
  exact node_A_D_0 (Q (S (Q t)))
#print axioms test_W_QSQD

theorem test_A_QSQQ (t : B) : C (Q (Q (S (Q t)))) := by
  exact node_A_Q_0 (Q (S (Q t)))
#print axioms test_A_QSQQ

theorem test_W_QSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q t)))) := by
  exact node_A_Q_0 (Q (S (Q t)))
#print axioms test_W_QSQQ

theorem test_A_QDSS (t : B) : C (S (S (D (Q t)))) := by
  exact node_A_DSS_0 (Q t)
#print axioms test_A_QDSS

theorem test_W_QDSS (t : B) (_ht : W t) : C (S (S (D (Q t)))) := by
  exact node_A_DSS_0 (Q t)
#print axioms test_W_QDSS

theorem test_A_QDSD (t : B) : C (D (S (D (Q t)))) := by
  exact node_A_D_0 (S (D (Q t)))
#print axioms test_A_QDSD

theorem test_W_QDSD (t : B) (_ht : W t) : C (D (S (D (Q t)))) := by
  exact node_A_D_0 (S (D (Q t)))
#print axioms test_W_QDSD

theorem test_A_QDSQ (t : B) : C (Q (S (D (Q t)))) := by
  exact node_A_Q_0 (S (D (Q t)))
#print axioms test_A_QDSQ

theorem test_W_QDSQ (t : B) (_ht : W t) : C (Q (S (D (Q t)))) := by
  exact node_A_Q_0 (S (D (Q t)))
#print axioms test_W_QDSQ

theorem test_A_QDDD (t : B) : C (D (D (D (Q t)))) := by
  exact node_A_D_0 (D (D (Q t)))
#print axioms test_A_QDDD

theorem test_W_QDDD (t : B) (_ht : W t) : C (D (D (D (Q t)))) := by
  exact node_A_D_0 (D (D (Q t)))
#print axioms test_W_QDDD

theorem test_A_QDDQ (t : B) : C (Q (D (D (Q t)))) := by
  exact node_A_Q_0 (D (D (Q t)))
#print axioms test_A_QDDQ

theorem test_W_QDDQ (t : B) (_ht : W t) : C (Q (D (D (Q t)))) := by
  exact node_A_Q_0 (D (D (Q t)))
#print axioms test_W_QDDQ

theorem test_A_QDQS (t : B) : C (S (Q (D (Q t)))) := by
  have h0 := sq_A_Q t
  exact node_W_DQS_0 (Q t) h0
#print axioms test_A_QDQS

theorem test_W_QDQS (t : B) (_ht : W t) : C (S (Q (D (Q t)))) := by
  have h0 := sq_A_Q t
  exact node_W_DQS_0 (Q t) h0
#print axioms test_W_QDQS

theorem test_A_QDQD (t : B) : C (D (Q (D (Q t)))) := by
  exact node_A_D_0 (Q (D (Q t)))
#print axioms test_A_QDQD

theorem test_W_QDQD (t : B) (_ht : W t) : C (D (Q (D (Q t)))) := by
  exact node_A_D_0 (Q (D (Q t)))
#print axioms test_W_QDQD

theorem test_A_QDQQ (t : B) : C (Q (Q (D (Q t)))) := by
  exact node_A_Q_0 (Q (D (Q t)))
#print axioms test_A_QDQQ

theorem test_W_QDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q t)))) := by
  exact node_A_Q_0 (Q (D (Q t)))
#print axioms test_W_QDQQ

theorem test_A_QQSD (t : B) : C (D (S (Q (Q t)))) := by
  exact node_A_D_0 (S (Q (Q t)))
#print axioms test_A_QQSD

theorem test_W_QQSD (t : B) (_ht : W t) : C (D (S (Q (Q t)))) := by
  exact node_A_D_0 (S (Q (Q t)))
#print axioms test_W_QQSD

theorem test_A_QQSQ (t : B) : C (Q (S (Q (Q t)))) := by
  exact node_A_Q_0 (S (Q (Q t)))
#print axioms test_A_QQSQ

theorem test_W_QQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q t)))) := by
  exact node_A_Q_0 (S (Q (Q t)))
#print axioms test_W_QQSQ

theorem test_A_QQDD (t : B) : C (D (D (Q (Q t)))) := by
  exact node_A_D_0 (D (Q (Q t)))
#print axioms test_A_QQDD

theorem test_W_QQDD (t : B) (_ht : W t) : C (D (D (Q (Q t)))) := by
  exact node_A_D_0 (D (Q (Q t)))
#print axioms test_W_QQDD

theorem test_A_QQDQ (t : B) : C (Q (D (Q (Q t)))) := by
  exact node_A_Q_0 (D (Q (Q t)))
#print axioms test_A_QQDQ

theorem test_W_QQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q t)))) := by
  exact node_A_Q_0 (D (Q (Q t)))
#print axioms test_W_QQDQ

theorem test_A_QQQD (t : B) : C (D (Q (Q (Q t)))) := by
  exact node_A_D_0 (Q (Q (Q t)))
#print axioms test_A_QQQD

theorem test_W_QQQD (t : B) (_ht : W t) : C (D (Q (Q (Q t)))) := by
  exact node_A_D_0 (Q (Q (Q t)))
#print axioms test_W_QQQD

theorem test_A_QQQQ (t : B) : C (Q (Q (Q (Q t)))) := by
  exact node_A_Q_0 (Q (Q (Q t)))
#print axioms test_A_QQQQ

theorem test_W_QQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q t)))) := by
  exact node_A_Q_0 (Q (Q (Q t)))
#print axioms test_W_QQQQ

theorem test_A_QSSSD (t : B) : C (D (S (S (S (Q t))))) := by
  exact node_A_D_0 (S (S (S (Q t))))
#print axioms test_A_QSSSD

theorem test_W_QSSSD (t : B) (_ht : W t) : C (D (S (S (S (Q t))))) := by
  exact node_A_D_0 (S (S (S (Q t))))
#print axioms test_W_QSSSD

theorem test_A_QSSSQ (t : B) : C (Q (S (S (S (Q t))))) := by
  exact node_A_Q_0 (S (S (S (Q t))))
#print axioms test_A_QSSSQ

theorem test_W_QSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (Q t))))) := by
  exact node_A_Q_0 (S (S (S (Q t))))
#print axioms test_W_QSSSQ

theorem test_A_QSSDD (t : B) : C (D (D (S (S (Q t))))) := by
  exact node_A_D_0 (D (S (S (Q t))))
#print axioms test_A_QSSDD

theorem test_W_QSSDD (t : B) (_ht : W t) : C (D (D (S (S (Q t))))) := by
  exact node_A_D_0 (D (S (S (Q t))))
#print axioms test_W_QSSDD

theorem test_A_QSSDQ (t : B) : C (Q (D (S (S (Q t))))) := by
  exact node_A_Q_0 (D (S (S (Q t))))
#print axioms test_A_QSSDQ

theorem test_W_QSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (Q t))))) := by
  exact node_A_Q_0 (D (S (S (Q t))))
#print axioms test_W_QSSDQ

theorem test_A_QSSQD (t : B) : C (D (Q (S (S (Q t))))) := by
  exact node_A_D_0 (Q (S (S (Q t))))
#print axioms test_A_QSSQD

theorem test_W_QSSQD (t : B) (_ht : W t) : C (D (Q (S (S (Q t))))) := by
  exact node_A_D_0 (Q (S (S (Q t))))
#print axioms test_W_QSSQD

theorem test_A_QSSQQ (t : B) : C (Q (Q (S (S (Q t))))) := by
  exact node_A_Q_0 (Q (S (S (Q t))))
#print axioms test_A_QSSQQ

theorem test_W_QSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (Q t))))) := by
  exact node_A_Q_0 (Q (S (S (Q t))))
#print axioms test_W_QSSQQ

theorem test_A_QSDSS (t : B) : C (S (S (D (S (Q t))))) := by
  exact node_A_DSS_0 (S (Q t))
#print axioms test_A_QSDSS

theorem test_W_QSDSS (t : B) (_ht : W t) : C (S (S (D (S (Q t))))) := by
  exact node_A_DSS_0 (S (Q t))
#print axioms test_W_QSDSS

theorem test_A_QSDSD (t : B) : C (D (S (D (S (Q t))))) := by
  exact node_A_D_0 (S (D (S (Q t))))
#print axioms test_A_QSDSD

theorem test_W_QSDSD (t : B) (_ht : W t) : C (D (S (D (S (Q t))))) := by
  exact node_A_D_0 (S (D (S (Q t))))
#print axioms test_W_QSDSD

theorem test_A_QSDSQ (t : B) : C (Q (S (D (S (Q t))))) := by
  exact node_A_Q_0 (S (D (S (Q t))))
#print axioms test_A_QSDSQ

theorem test_W_QSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (Q t))))) := by
  exact node_A_Q_0 (S (D (S (Q t))))
#print axioms test_W_QSDSQ

theorem test_A_QSDDD (t : B) : C (D (D (D (S (Q t))))) := by
  exact node_A_D_0 (D (D (S (Q t))))
#print axioms test_A_QSDDD

theorem test_W_QSDDD (t : B) (_ht : W t) : C (D (D (D (S (Q t))))) := by
  exact node_A_D_0 (D (D (S (Q t))))
#print axioms test_W_QSDDD

theorem test_A_QSDDQ (t : B) : C (Q (D (D (S (Q t))))) := by
  exact node_A_Q_0 (D (D (S (Q t))))
#print axioms test_A_QSDDQ

theorem test_W_QSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (Q t))))) := by
  exact node_A_Q_0 (D (D (S (Q t))))
#print axioms test_W_QSDDQ

theorem test_A_QSDQD (t : B) : C (D (Q (D (S (Q t))))) := by
  exact node_A_D_0 (Q (D (S (Q t))))
#print axioms test_A_QSDQD

theorem test_W_QSDQD (t : B) (_ht : W t) : C (D (Q (D (S (Q t))))) := by
  exact node_A_D_0 (Q (D (S (Q t))))
#print axioms test_W_QSDQD

theorem test_A_QSDQQ (t : B) : C (Q (Q (D (S (Q t))))) := by
  exact node_A_Q_0 (Q (D (S (Q t))))
#print axioms test_A_QSDQQ

theorem test_W_QSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (Q t))))) := by
  exact node_A_Q_0 (Q (D (S (Q t))))
#print axioms test_W_QSDQQ

theorem test_A_QSQSD (t : B) : C (D (S (Q (S (Q t))))) := by
  exact node_A_D_0 (S (Q (S (Q t))))
#print axioms test_A_QSQSD

theorem test_W_QSQSD (t : B) (_ht : W t) : C (D (S (Q (S (Q t))))) := by
  exact node_A_D_0 (S (Q (S (Q t))))
#print axioms test_W_QSQSD

theorem test_A_QSQSQ (t : B) : C (Q (S (Q (S (Q t))))) := by
  exact node_A_Q_0 (S (Q (S (Q t))))
#print axioms test_A_QSQSQ

theorem test_W_QSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (Q t))))) := by
  exact node_A_Q_0 (S (Q (S (Q t))))
#print axioms test_W_QSQSQ

theorem test_A_QSQDD (t : B) : C (D (D (Q (S (Q t))))) := by
  exact node_A_D_0 (D (Q (S (Q t))))
#print axioms test_A_QSQDD

theorem test_W_QSQDD (t : B) (_ht : W t) : C (D (D (Q (S (Q t))))) := by
  exact node_A_D_0 (D (Q (S (Q t))))
#print axioms test_W_QSQDD

theorem test_A_QSQDQ (t : B) : C (Q (D (Q (S (Q t))))) := by
  exact node_A_Q_0 (D (Q (S (Q t))))
#print axioms test_A_QSQDQ

theorem test_W_QSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (Q t))))) := by
  exact node_A_Q_0 (D (Q (S (Q t))))
#print axioms test_W_QSQDQ

theorem test_A_QSQQD (t : B) : C (D (Q (Q (S (Q t))))) := by
  exact node_A_D_0 (Q (Q (S (Q t))))
#print axioms test_A_QSQQD

theorem test_W_QSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (Q t))))) := by
  exact node_A_D_0 (Q (Q (S (Q t))))
#print axioms test_W_QSQQD

theorem test_A_QSQQQ (t : B) : C (Q (Q (Q (S (Q t))))) := by
  exact node_A_Q_0 (Q (Q (S (Q t))))
#print axioms test_A_QSQQQ

theorem test_W_QSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (Q t))))) := by
  exact node_A_Q_0 (Q (Q (S (Q t))))
#print axioms test_W_QSQQQ

theorem test_A_QDSSD (t : B) : C (D (S (S (D (Q t))))) := by
  exact node_A_D_0 (S (S (D (Q t))))
#print axioms test_A_QDSSD

theorem test_W_QDSSD (t : B) (_ht : W t) : C (D (S (S (D (Q t))))) := by
  exact node_A_D_0 (S (S (D (Q t))))
#print axioms test_W_QDSSD

theorem test_A_QDSSQ (t : B) : C (Q (S (S (D (Q t))))) := by
  exact node_A_Q_0 (S (S (D (Q t))))
#print axioms test_A_QDSSQ

theorem test_W_QDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (Q t))))) := by
  exact node_A_Q_0 (S (S (D (Q t))))
#print axioms test_W_QDSSQ

theorem test_A_QDSDD (t : B) : C (D (D (S (D (Q t))))) := by
  exact node_A_D_0 (D (S (D (Q t))))
#print axioms test_A_QDSDD

theorem test_W_QDSDD (t : B) (_ht : W t) : C (D (D (S (D (Q t))))) := by
  exact node_A_D_0 (D (S (D (Q t))))
#print axioms test_W_QDSDD

theorem test_A_QDSDQ (t : B) : C (Q (D (S (D (Q t))))) := by
  exact node_A_Q_0 (D (S (D (Q t))))
#print axioms test_A_QDSDQ

theorem test_W_QDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (Q t))))) := by
  exact node_A_Q_0 (D (S (D (Q t))))
#print axioms test_W_QDSDQ

theorem test_A_QDSQD (t : B) : C (D (Q (S (D (Q t))))) := by
  exact node_A_D_0 (Q (S (D (Q t))))
#print axioms test_A_QDSQD

theorem test_W_QDSQD (t : B) (_ht : W t) : C (D (Q (S (D (Q t))))) := by
  exact node_A_D_0 (Q (S (D (Q t))))
#print axioms test_W_QDSQD

theorem test_A_QDSQQ (t : B) : C (Q (Q (S (D (Q t))))) := by
  exact node_A_Q_0 (Q (S (D (Q t))))
#print axioms test_A_QDSQQ

theorem test_W_QDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (Q t))))) := by
  exact node_A_Q_0 (Q (S (D (Q t))))
#print axioms test_W_QDSQQ

theorem test_A_QDDSS (t : B) : C (S (S (D (D (Q t))))) := by
  exact node_A_DSS_0 (D (Q t))
#print axioms test_A_QDDSS

theorem test_W_QDDSS (t : B) (_ht : W t) : C (S (S (D (D (Q t))))) := by
  exact node_A_DSS_0 (D (Q t))
#print axioms test_W_QDDSS

theorem test_A_QDDSD (t : B) : C (D (S (D (D (Q t))))) := by
  exact node_A_D_0 (S (D (D (Q t))))
#print axioms test_A_QDDSD

theorem test_W_QDDSD (t : B) (_ht : W t) : C (D (S (D (D (Q t))))) := by
  exact node_A_D_0 (S (D (D (Q t))))
#print axioms test_W_QDDSD

theorem test_A_QDDSQ (t : B) : C (Q (S (D (D (Q t))))) := by
  exact node_A_Q_0 (S (D (D (Q t))))
#print axioms test_A_QDDSQ

theorem test_W_QDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (Q t))))) := by
  exact node_A_Q_0 (S (D (D (Q t))))
#print axioms test_W_QDDSQ

theorem test_A_QDDDD (t : B) : C (D (D (D (D (Q t))))) := by
  exact node_A_D_0 (D (D (D (Q t))))
#print axioms test_A_QDDDD

theorem test_W_QDDDD (t : B) (_ht : W t) : C (D (D (D (D (Q t))))) := by
  exact node_A_D_0 (D (D (D (Q t))))
#print axioms test_W_QDDDD

theorem test_A_QDDDQ (t : B) : C (Q (D (D (D (Q t))))) := by
  exact node_A_Q_0 (D (D (D (Q t))))
#print axioms test_A_QDDDQ

theorem test_W_QDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (Q t))))) := by
  exact node_A_Q_0 (D (D (D (Q t))))
#print axioms test_W_QDDDQ

theorem test_A_QDDQD (t : B) : C (D (Q (D (D (Q t))))) := by
  exact node_A_D_0 (Q (D (D (Q t))))
#print axioms test_A_QDDQD

theorem test_W_QDDQD (t : B) (_ht : W t) : C (D (Q (D (D (Q t))))) := by
  exact node_A_D_0 (Q (D (D (Q t))))
#print axioms test_W_QDDQD

theorem test_A_QDDQQ (t : B) : C (Q (Q (D (D (Q t))))) := by
  exact node_A_Q_0 (Q (D (D (Q t))))
#print axioms test_A_QDDQQ

theorem test_W_QDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (Q t))))) := by
  exact node_A_Q_0 (Q (D (D (Q t))))
#print axioms test_W_QDDQQ

theorem test_A_QDQSD (t : B) : C (D (S (Q (D (Q t))))) := by
  exact node_A_D_0 (S (Q (D (Q t))))
#print axioms test_A_QDQSD

theorem test_W_QDQSD (t : B) (_ht : W t) : C (D (S (Q (D (Q t))))) := by
  exact node_A_D_0 (S (Q (D (Q t))))
#print axioms test_W_QDQSD

theorem test_A_QDQSQ (t : B) : C (Q (S (Q (D (Q t))))) := by
  exact node_A_Q_0 (S (Q (D (Q t))))
#print axioms test_A_QDQSQ

theorem test_W_QDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (Q t))))) := by
  exact node_A_Q_0 (S (Q (D (Q t))))
#print axioms test_W_QDQSQ

theorem test_A_QDQDD (t : B) : C (D (D (Q (D (Q t))))) := by
  exact node_A_D_0 (D (Q (D (Q t))))
#print axioms test_A_QDQDD

theorem test_W_QDQDD (t : B) (_ht : W t) : C (D (D (Q (D (Q t))))) := by
  exact node_A_D_0 (D (Q (D (Q t))))
#print axioms test_W_QDQDD

theorem test_A_QDQDQ (t : B) : C (Q (D (Q (D (Q t))))) := by
  exact node_A_Q_0 (D (Q (D (Q t))))
#print axioms test_A_QDQDQ

theorem test_W_QDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (Q t))))) := by
  exact node_A_Q_0 (D (Q (D (Q t))))
#print axioms test_W_QDQDQ

theorem test_A_QDQQD (t : B) : C (D (Q (Q (D (Q t))))) := by
  exact node_A_D_0 (Q (Q (D (Q t))))
#print axioms test_A_QDQQD

theorem test_W_QDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (Q t))))) := by
  exact node_A_D_0 (Q (Q (D (Q t))))
#print axioms test_W_QDQQD

theorem test_A_QDQQQ (t : B) : C (Q (Q (Q (D (Q t))))) := by
  exact node_A_Q_0 (Q (Q (D (Q t))))
#print axioms test_A_QDQQQ

theorem test_W_QDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (Q t))))) := by
  exact node_A_Q_0 (Q (Q (D (Q t))))
#print axioms test_W_QDQQQ

theorem test_A_QQSSD (t : B) : C (D (S (S (Q (Q t))))) := by
  exact node_A_D_0 (S (S (Q (Q t))))
#print axioms test_A_QQSSD

theorem test_W_QQSSD (t : B) (_ht : W t) : C (D (S (S (Q (Q t))))) := by
  exact node_A_D_0 (S (S (Q (Q t))))
#print axioms test_W_QQSSD

theorem test_A_QQSSQ (t : B) : C (Q (S (S (Q (Q t))))) := by
  exact node_A_Q_0 (S (S (Q (Q t))))
#print axioms test_A_QQSSQ

theorem test_W_QQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (Q t))))) := by
  exact node_A_Q_0 (S (S (Q (Q t))))
#print axioms test_W_QQSSQ

theorem test_A_QQSDD (t : B) : C (D (D (S (Q (Q t))))) := by
  exact node_A_D_0 (D (S (Q (Q t))))
#print axioms test_A_QQSDD

theorem test_W_QQSDD (t : B) (_ht : W t) : C (D (D (S (Q (Q t))))) := by
  exact node_A_D_0 (D (S (Q (Q t))))
#print axioms test_W_QQSDD

theorem test_A_QQSDQ (t : B) : C (Q (D (S (Q (Q t))))) := by
  exact node_A_Q_0 (D (S (Q (Q t))))
#print axioms test_A_QQSDQ

theorem test_W_QQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (Q t))))) := by
  exact node_A_Q_0 (D (S (Q (Q t))))
#print axioms test_W_QQSDQ

theorem test_A_QQSQD (t : B) : C (D (Q (S (Q (Q t))))) := by
  exact node_A_D_0 (Q (S (Q (Q t))))
#print axioms test_A_QQSQD

theorem test_W_QQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (Q t))))) := by
  exact node_A_D_0 (Q (S (Q (Q t))))
#print axioms test_W_QQSQD

theorem test_A_QQSQQ (t : B) : C (Q (Q (S (Q (Q t))))) := by
  exact node_A_Q_0 (Q (S (Q (Q t))))
#print axioms test_A_QQSQQ

theorem test_W_QQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (Q t))))) := by
  exact node_A_Q_0 (Q (S (Q (Q t))))
#print axioms test_W_QQSQQ

theorem test_A_QQDSS (t : B) : C (S (S (D (Q (Q t))))) := by
  exact node_A_DSS_0 (Q (Q t))
#print axioms test_A_QQDSS

theorem test_W_QQDSS (t : B) (_ht : W t) : C (S (S (D (Q (Q t))))) := by
  exact node_A_DSS_0 (Q (Q t))
#print axioms test_W_QQDSS

theorem test_A_QQDSD (t : B) : C (D (S (D (Q (Q t))))) := by
  exact node_A_D_0 (S (D (Q (Q t))))
#print axioms test_A_QQDSD

theorem test_W_QQDSD (t : B) (_ht : W t) : C (D (S (D (Q (Q t))))) := by
  exact node_A_D_0 (S (D (Q (Q t))))
#print axioms test_W_QQDSD

theorem test_A_QQDSQ (t : B) : C (Q (S (D (Q (Q t))))) := by
  exact node_A_Q_0 (S (D (Q (Q t))))
#print axioms test_A_QQDSQ

theorem test_W_QQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (Q t))))) := by
  exact node_A_Q_0 (S (D (Q (Q t))))
#print axioms test_W_QQDSQ

theorem test_A_QQDDD (t : B) : C (D (D (D (Q (Q t))))) := by
  exact node_A_D_0 (D (D (Q (Q t))))
#print axioms test_A_QQDDD

theorem test_W_QQDDD (t : B) (_ht : W t) : C (D (D (D (Q (Q t))))) := by
  exact node_A_D_0 (D (D (Q (Q t))))
#print axioms test_W_QQDDD

theorem test_A_QQDDQ (t : B) : C (Q (D (D (Q (Q t))))) := by
  exact node_A_Q_0 (D (D (Q (Q t))))
#print axioms test_A_QQDDQ

theorem test_W_QQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (Q t))))) := by
  exact node_A_Q_0 (D (D (Q (Q t))))
#print axioms test_W_QQDDQ

theorem test_A_QQDQS (t : B) : C (S (Q (D (Q (Q t))))) := by
  have h0 := sq_A_Q (Q t)
  exact node_W_DQS_0 (Q (Q t)) h0
#print axioms test_A_QQDQS

theorem test_W_QQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (Q t))))) := by
  have h0 := sq_A_Q (Q t)
  exact node_W_DQS_0 (Q (Q t)) h0
#print axioms test_W_QQDQS

theorem test_A_QQDQD (t : B) : C (D (Q (D (Q (Q t))))) := by
  exact node_A_D_0 (Q (D (Q (Q t))))
#print axioms test_A_QQDQD

theorem test_W_QQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (Q t))))) := by
  exact node_A_D_0 (Q (D (Q (Q t))))
#print axioms test_W_QQDQD

theorem test_A_QQDQQ (t : B) : C (Q (Q (D (Q (Q t))))) := by
  exact node_A_Q_0 (Q (D (Q (Q t))))
#print axioms test_A_QQDQQ

theorem test_W_QQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (Q t))))) := by
  exact node_A_Q_0 (Q (D (Q (Q t))))
#print axioms test_W_QQDQQ

theorem test_A_QQQSD (t : B) : C (D (S (Q (Q (Q t))))) := by
  exact node_A_D_0 (S (Q (Q (Q t))))
#print axioms test_A_QQQSD

theorem test_W_QQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (Q t))))) := by
  exact node_A_D_0 (S (Q (Q (Q t))))
#print axioms test_W_QQQSD

theorem test_A_QQQSQ (t : B) : C (Q (S (Q (Q (Q t))))) := by
  exact node_A_Q_0 (S (Q (Q (Q t))))
#print axioms test_A_QQQSQ

theorem test_W_QQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (Q t))))) := by
  exact node_A_Q_0 (S (Q (Q (Q t))))
#print axioms test_W_QQQSQ

theorem test_A_QQQDD (t : B) : C (D (D (Q (Q (Q t))))) := by
  exact node_A_D_0 (D (Q (Q (Q t))))
#print axioms test_A_QQQDD

theorem test_W_QQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (Q t))))) := by
  exact node_A_D_0 (D (Q (Q (Q t))))
#print axioms test_W_QQQDD

theorem test_A_QQQDQ (t : B) : C (Q (D (Q (Q (Q t))))) := by
  exact node_A_Q_0 (D (Q (Q (Q t))))
#print axioms test_A_QQQDQ

theorem test_W_QQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (Q t))))) := by
  exact node_A_Q_0 (D (Q (Q (Q t))))
#print axioms test_W_QQQDQ

theorem test_A_QQQQD (t : B) : C (D (Q (Q (Q (Q t))))) := by
  exact node_A_D_0 (Q (Q (Q (Q t))))
#print axioms test_A_QQQQD

theorem test_W_QQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (Q t))))) := by
  exact node_A_D_0 (Q (Q (Q (Q t))))
#print axioms test_W_QQQQD

theorem test_A_QQQQQ (t : B) : C (Q (Q (Q (Q (Q t))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q t))))
#print axioms test_A_QQQQQ

theorem test_W_QQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (Q t))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q t))))
#print axioms test_W_QQQQQ

theorem test_A_QSSSSD (t : B) : C (D (S (S (S (S (Q t)))))) := by
  exact node_A_D_0 (S (S (S (S (Q t)))))
#print axioms test_A_QSSSSD

theorem test_W_QSSSSD (t : B) (_ht : W t) : C (D (S (S (S (S (Q t)))))) := by
  exact node_A_D_0 (S (S (S (S (Q t)))))
#print axioms test_W_QSSSSD

theorem test_A_QSSSSQ (t : B) : C (Q (S (S (S (S (Q t)))))) := by
  exact node_A_Q_0 (S (S (S (S (Q t)))))
#print axioms test_A_QSSSSQ

theorem test_W_QSSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (S (Q t)))))) := by
  exact node_A_Q_0 (S (S (S (S (Q t)))))
#print axioms test_W_QSSSSQ

theorem test_A_QSSSDD (t : B) : C (D (D (S (S (S (Q t)))))) := by
  exact node_A_D_0 (D (S (S (S (Q t)))))
#print axioms test_A_QSSSDD

theorem test_W_QSSSDD (t : B) (_ht : W t) : C (D (D (S (S (S (Q t)))))) := by
  exact node_A_D_0 (D (S (S (S (Q t)))))
#print axioms test_W_QSSSDD

theorem test_A_QSSSDQ (t : B) : C (Q (D (S (S (S (Q t)))))) := by
  exact node_A_Q_0 (D (S (S (S (Q t)))))
#print axioms test_A_QSSSDQ

theorem test_W_QSSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (S (Q t)))))) := by
  exact node_A_Q_0 (D (S (S (S (Q t)))))
#print axioms test_W_QSSSDQ

theorem test_A_QSSSQD (t : B) : C (D (Q (S (S (S (Q t)))))) := by
  exact node_A_D_0 (Q (S (S (S (Q t)))))
#print axioms test_A_QSSSQD

theorem test_W_QSSSQD (t : B) (_ht : W t) : C (D (Q (S (S (S (Q t)))))) := by
  exact node_A_D_0 (Q (S (S (S (Q t)))))
#print axioms test_W_QSSSQD

theorem test_A_QSSSQQ (t : B) : C (Q (Q (S (S (S (Q t)))))) := by
  exact node_A_Q_0 (Q (S (S (S (Q t)))))
#print axioms test_A_QSSSQQ

theorem test_W_QSSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (S (Q t)))))) := by
  exact node_A_Q_0 (Q (S (S (S (Q t)))))
#print axioms test_W_QSSSQQ

theorem test_A_QSSDSS (t : B) : C (S (S (D (S (S (Q t)))))) := by
  exact node_A_DSS_0 (S (S (Q t)))
#print axioms test_A_QSSDSS

theorem test_W_QSSDSS (t : B) (_ht : W t) : C (S (S (D (S (S (Q t)))))) := by
  exact node_A_DSS_0 (S (S (Q t)))
#print axioms test_W_QSSDSS

theorem test_A_QSSDSD (t : B) : C (D (S (D (S (S (Q t)))))) := by
  exact node_A_D_0 (S (D (S (S (Q t)))))
#print axioms test_A_QSSDSD

theorem test_W_QSSDSD (t : B) (_ht : W t) : C (D (S (D (S (S (Q t)))))) := by
  exact node_A_D_0 (S (D (S (S (Q t)))))
#print axioms test_W_QSSDSD

theorem test_A_QSSDSQ (t : B) : C (Q (S (D (S (S (Q t)))))) := by
  exact node_A_Q_0 (S (D (S (S (Q t)))))
#print axioms test_A_QSSDSQ

theorem test_W_QSSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (S (Q t)))))) := by
  exact node_A_Q_0 (S (D (S (S (Q t)))))
#print axioms test_W_QSSDSQ

theorem test_A_QSSDDD (t : B) : C (D (D (D (S (S (Q t)))))) := by
  exact node_A_D_0 (D (D (S (S (Q t)))))
#print axioms test_A_QSSDDD

theorem test_W_QSSDDD (t : B) (_ht : W t) : C (D (D (D (S (S (Q t)))))) := by
  exact node_A_D_0 (D (D (S (S (Q t)))))
#print axioms test_W_QSSDDD

theorem test_A_QSSDDQ (t : B) : C (Q (D (D (S (S (Q t)))))) := by
  exact node_A_Q_0 (D (D (S (S (Q t)))))
#print axioms test_A_QSSDDQ

theorem test_W_QSSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (S (Q t)))))) := by
  exact node_A_Q_0 (D (D (S (S (Q t)))))
#print axioms test_W_QSSDDQ

theorem test_A_QSSDQD (t : B) : C (D (Q (D (S (S (Q t)))))) := by
  exact node_A_D_0 (Q (D (S (S (Q t)))))
#print axioms test_A_QSSDQD

theorem test_W_QSSDQD (t : B) (_ht : W t) : C (D (Q (D (S (S (Q t)))))) := by
  exact node_A_D_0 (Q (D (S (S (Q t)))))
#print axioms test_W_QSSDQD

theorem test_A_QSSDQQ (t : B) : C (Q (Q (D (S (S (Q t)))))) := by
  exact node_A_Q_0 (Q (D (S (S (Q t)))))
#print axioms test_A_QSSDQQ

theorem test_W_QSSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (S (Q t)))))) := by
  exact node_A_Q_0 (Q (D (S (S (Q t)))))
#print axioms test_W_QSSDQQ

theorem test_A_QSSQSD (t : B) : C (D (S (Q (S (S (Q t)))))) := by
  exact node_A_D_0 (S (Q (S (S (Q t)))))
#print axioms test_A_QSSQSD

theorem test_W_QSSQSD (t : B) (_ht : W t) : C (D (S (Q (S (S (Q t)))))) := by
  exact node_A_D_0 (S (Q (S (S (Q t)))))
#print axioms test_W_QSSQSD

theorem test_A_QSSQSQ (t : B) : C (Q (S (Q (S (S (Q t)))))) := by
  exact node_A_Q_0 (S (Q (S (S (Q t)))))
#print axioms test_A_QSSQSQ

theorem test_W_QSSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (S (Q t)))))) := by
  exact node_A_Q_0 (S (Q (S (S (Q t)))))
#print axioms test_W_QSSQSQ

theorem test_A_QSSQDD (t : B) : C (D (D (Q (S (S (Q t)))))) := by
  exact node_A_D_0 (D (Q (S (S (Q t)))))
#print axioms test_A_QSSQDD

theorem test_W_QSSQDD (t : B) (_ht : W t) : C (D (D (Q (S (S (Q t)))))) := by
  exact node_A_D_0 (D (Q (S (S (Q t)))))
#print axioms test_W_QSSQDD

theorem test_A_QSSQDQ (t : B) : C (Q (D (Q (S (S (Q t)))))) := by
  exact node_A_Q_0 (D (Q (S (S (Q t)))))
#print axioms test_A_QSSQDQ

theorem test_W_QSSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (S (Q t)))))) := by
  exact node_A_Q_0 (D (Q (S (S (Q t)))))
#print axioms test_W_QSSQDQ

theorem test_A_QSSQQD (t : B) : C (D (Q (Q (S (S (Q t)))))) := by
  exact node_A_D_0 (Q (Q (S (S (Q t)))))
#print axioms test_A_QSSQQD

theorem test_W_QSSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (S (Q t)))))) := by
  exact node_A_D_0 (Q (Q (S (S (Q t)))))
#print axioms test_W_QSSQQD

theorem test_A_QSSQQQ (t : B) : C (Q (Q (Q (S (S (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (S (S (Q t)))))
#print axioms test_A_QSSQQQ

theorem test_W_QSSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (S (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (S (S (Q t)))))
#print axioms test_W_QSSQQQ

theorem test_A_QSDSSD (t : B) : C (D (S (S (D (S (Q t)))))) := by
  exact node_A_D_0 (S (S (D (S (Q t)))))
#print axioms test_A_QSDSSD

theorem test_W_QSDSSD (t : B) (_ht : W t) : C (D (S (S (D (S (Q t)))))) := by
  exact node_A_D_0 (S (S (D (S (Q t)))))
#print axioms test_W_QSDSSD

theorem test_A_QSDSSQ (t : B) : C (Q (S (S (D (S (Q t)))))) := by
  exact node_A_Q_0 (S (S (D (S (Q t)))))
#print axioms test_A_QSDSSQ

theorem test_W_QSDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (S (Q t)))))) := by
  exact node_A_Q_0 (S (S (D (S (Q t)))))
#print axioms test_W_QSDSSQ

theorem test_A_QSDSDD (t : B) : C (D (D (S (D (S (Q t)))))) := by
  exact node_A_D_0 (D (S (D (S (Q t)))))
#print axioms test_A_QSDSDD

theorem test_W_QSDSDD (t : B) (_ht : W t) : C (D (D (S (D (S (Q t)))))) := by
  exact node_A_D_0 (D (S (D (S (Q t)))))
#print axioms test_W_QSDSDD

theorem test_A_QSDSDQ (t : B) : C (Q (D (S (D (S (Q t)))))) := by
  exact node_A_Q_0 (D (S (D (S (Q t)))))
#print axioms test_A_QSDSDQ

theorem test_W_QSDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (S (Q t)))))) := by
  exact node_A_Q_0 (D (S (D (S (Q t)))))
#print axioms test_W_QSDSDQ

theorem test_A_QSDSQD (t : B) : C (D (Q (S (D (S (Q t)))))) := by
  exact node_A_D_0 (Q (S (D (S (Q t)))))
#print axioms test_A_QSDSQD

theorem test_W_QSDSQD (t : B) (_ht : W t) : C (D (Q (S (D (S (Q t)))))) := by
  exact node_A_D_0 (Q (S (D (S (Q t)))))
#print axioms test_W_QSDSQD

theorem test_A_QSDSQQ (t : B) : C (Q (Q (S (D (S (Q t)))))) := by
  exact node_A_Q_0 (Q (S (D (S (Q t)))))
#print axioms test_A_QSDSQQ

theorem test_W_QSDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (S (Q t)))))) := by
  exact node_A_Q_0 (Q (S (D (S (Q t)))))
#print axioms test_W_QSDSQQ

theorem test_A_QSDDSS (t : B) : C (S (S (D (D (S (Q t)))))) := by
  exact node_A_DSS_0 (D (S (Q t)))
#print axioms test_A_QSDDSS

theorem test_W_QSDDSS (t : B) (_ht : W t) : C (S (S (D (D (S (Q t)))))) := by
  exact node_A_DSS_0 (D (S (Q t)))
#print axioms test_W_QSDDSS

theorem test_A_QSDDSD (t : B) : C (D (S (D (D (S (Q t)))))) := by
  exact node_A_D_0 (S (D (D (S (Q t)))))
#print axioms test_A_QSDDSD

theorem test_W_QSDDSD (t : B) (_ht : W t) : C (D (S (D (D (S (Q t)))))) := by
  exact node_A_D_0 (S (D (D (S (Q t)))))
#print axioms test_W_QSDDSD

theorem test_A_QSDDSQ (t : B) : C (Q (S (D (D (S (Q t)))))) := by
  exact node_A_Q_0 (S (D (D (S (Q t)))))
#print axioms test_A_QSDDSQ

theorem test_W_QSDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (S (Q t)))))) := by
  exact node_A_Q_0 (S (D (D (S (Q t)))))
#print axioms test_W_QSDDSQ

theorem test_A_QSDDDD (t : B) : C (D (D (D (D (S (Q t)))))) := by
  exact node_A_D_0 (D (D (D (S (Q t)))))
#print axioms test_A_QSDDDD

theorem test_W_QSDDDD (t : B) (_ht : W t) : C (D (D (D (D (S (Q t)))))) := by
  exact node_A_D_0 (D (D (D (S (Q t)))))
#print axioms test_W_QSDDDD

theorem test_A_QSDDDQ (t : B) : C (Q (D (D (D (S (Q t)))))) := by
  exact node_A_Q_0 (D (D (D (S (Q t)))))
#print axioms test_A_QSDDDQ

theorem test_W_QSDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (S (Q t)))))) := by
  exact node_A_Q_0 (D (D (D (S (Q t)))))
#print axioms test_W_QSDDDQ

theorem test_A_QSDDQD (t : B) : C (D (Q (D (D (S (Q t)))))) := by
  exact node_A_D_0 (Q (D (D (S (Q t)))))
#print axioms test_A_QSDDQD

theorem test_W_QSDDQD (t : B) (_ht : W t) : C (D (Q (D (D (S (Q t)))))) := by
  exact node_A_D_0 (Q (D (D (S (Q t)))))
#print axioms test_W_QSDDQD

theorem test_A_QSDDQQ (t : B) : C (Q (Q (D (D (S (Q t)))))) := by
  exact node_A_Q_0 (Q (D (D (S (Q t)))))
#print axioms test_A_QSDDQQ

theorem test_W_QSDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (S (Q t)))))) := by
  exact node_A_Q_0 (Q (D (D (S (Q t)))))
#print axioms test_W_QSDDQQ

theorem test_A_QSDQSD (t : B) : C (D (S (Q (D (S (Q t)))))) := by
  exact node_A_D_0 (S (Q (D (S (Q t)))))
#print axioms test_A_QSDQSD

theorem test_W_QSDQSD (t : B) (_ht : W t) : C (D (S (Q (D (S (Q t)))))) := by
  exact node_A_D_0 (S (Q (D (S (Q t)))))
#print axioms test_W_QSDQSD

theorem test_A_QSDQSQ (t : B) : C (Q (S (Q (D (S (Q t)))))) := by
  exact node_A_Q_0 (S (Q (D (S (Q t)))))
#print axioms test_A_QSDQSQ

theorem test_W_QSDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (S (Q t)))))) := by
  exact node_A_Q_0 (S (Q (D (S (Q t)))))
#print axioms test_W_QSDQSQ

theorem test_A_QSDQDD (t : B) : C (D (D (Q (D (S (Q t)))))) := by
  exact node_A_D_0 (D (Q (D (S (Q t)))))
#print axioms test_A_QSDQDD

theorem test_W_QSDQDD (t : B) (_ht : W t) : C (D (D (Q (D (S (Q t)))))) := by
  exact node_A_D_0 (D (Q (D (S (Q t)))))
#print axioms test_W_QSDQDD

theorem test_A_QSDQDQ (t : B) : C (Q (D (Q (D (S (Q t)))))) := by
  exact node_A_Q_0 (D (Q (D (S (Q t)))))
#print axioms test_A_QSDQDQ

theorem test_W_QSDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (S (Q t)))))) := by
  exact node_A_Q_0 (D (Q (D (S (Q t)))))
#print axioms test_W_QSDQDQ

theorem test_A_QSDQQD (t : B) : C (D (Q (Q (D (S (Q t)))))) := by
  exact node_A_D_0 (Q (Q (D (S (Q t)))))
#print axioms test_A_QSDQQD

theorem test_W_QSDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (S (Q t)))))) := by
  exact node_A_D_0 (Q (Q (D (S (Q t)))))
#print axioms test_W_QSDQQD

theorem test_A_QSDQQQ (t : B) : C (Q (Q (Q (D (S (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (D (S (Q t)))))
#print axioms test_A_QSDQQQ

theorem test_W_QSDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (S (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (D (S (Q t)))))
#print axioms test_W_QSDQQQ

theorem test_A_QSQSSD (t : B) : C (D (S (S (Q (S (Q t)))))) := by
  exact node_A_D_0 (S (S (Q (S (Q t)))))
#print axioms test_A_QSQSSD

theorem test_W_QSQSSD (t : B) (_ht : W t) : C (D (S (S (Q (S (Q t)))))) := by
  exact node_A_D_0 (S (S (Q (S (Q t)))))
#print axioms test_W_QSQSSD

theorem test_A_QSQSSQ (t : B) : C (Q (S (S (Q (S (Q t)))))) := by
  exact node_A_Q_0 (S (S (Q (S (Q t)))))
#print axioms test_A_QSQSSQ

theorem test_W_QSQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (S (Q t)))))) := by
  exact node_A_Q_0 (S (S (Q (S (Q t)))))
#print axioms test_W_QSQSSQ

theorem test_A_QSQSDD (t : B) : C (D (D (S (Q (S (Q t)))))) := by
  exact node_A_D_0 (D (S (Q (S (Q t)))))
#print axioms test_A_QSQSDD

theorem test_W_QSQSDD (t : B) (_ht : W t) : C (D (D (S (Q (S (Q t)))))) := by
  exact node_A_D_0 (D (S (Q (S (Q t)))))
#print axioms test_W_QSQSDD

theorem test_A_QSQSDQ (t : B) : C (Q (D (S (Q (S (Q t)))))) := by
  exact node_A_Q_0 (D (S (Q (S (Q t)))))
#print axioms test_A_QSQSDQ

theorem test_W_QSQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (S (Q t)))))) := by
  exact node_A_Q_0 (D (S (Q (S (Q t)))))
#print axioms test_W_QSQSDQ

theorem test_A_QSQSQD (t : B) : C (D (Q (S (Q (S (Q t)))))) := by
  exact node_A_D_0 (Q (S (Q (S (Q t)))))
#print axioms test_A_QSQSQD

theorem test_W_QSQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (S (Q t)))))) := by
  exact node_A_D_0 (Q (S (Q (S (Q t)))))
#print axioms test_W_QSQSQD

theorem test_A_QSQSQQ (t : B) : C (Q (Q (S (Q (S (Q t)))))) := by
  exact node_A_Q_0 (Q (S (Q (S (Q t)))))
#print axioms test_A_QSQSQQ

theorem test_W_QSQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (S (Q t)))))) := by
  exact node_A_Q_0 (Q (S (Q (S (Q t)))))
#print axioms test_W_QSQSQQ

theorem test_A_QSQDSS (t : B) : C (S (S (D (Q (S (Q t)))))) := by
  exact node_A_DSS_0 (Q (S (Q t)))
#print axioms test_A_QSQDSS

theorem test_W_QSQDSS (t : B) (_ht : W t) : C (S (S (D (Q (S (Q t)))))) := by
  exact node_A_DSS_0 (Q (S (Q t)))
#print axioms test_W_QSQDSS

theorem test_A_QSQDSD (t : B) : C (D (S (D (Q (S (Q t)))))) := by
  exact node_A_D_0 (S (D (Q (S (Q t)))))
#print axioms test_A_QSQDSD

theorem test_W_QSQDSD (t : B) (_ht : W t) : C (D (S (D (Q (S (Q t)))))) := by
  exact node_A_D_0 (S (D (Q (S (Q t)))))
#print axioms test_W_QSQDSD

theorem test_A_QSQDSQ (t : B) : C (Q (S (D (Q (S (Q t)))))) := by
  exact node_A_Q_0 (S (D (Q (S (Q t)))))
#print axioms test_A_QSQDSQ

theorem test_W_QSQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (S (Q t)))))) := by
  exact node_A_Q_0 (S (D (Q (S (Q t)))))
#print axioms test_W_QSQDSQ

theorem test_A_QSQDDD (t : B) : C (D (D (D (Q (S (Q t)))))) := by
  exact node_A_D_0 (D (D (Q (S (Q t)))))
#print axioms test_A_QSQDDD

theorem test_W_QSQDDD (t : B) (_ht : W t) : C (D (D (D (Q (S (Q t)))))) := by
  exact node_A_D_0 (D (D (Q (S (Q t)))))
#print axioms test_W_QSQDDD

theorem test_A_QSQDDQ (t : B) : C (Q (D (D (Q (S (Q t)))))) := by
  exact node_A_Q_0 (D (D (Q (S (Q t)))))
#print axioms test_A_QSQDDQ

theorem test_W_QSQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (S (Q t)))))) := by
  exact node_A_Q_0 (D (D (Q (S (Q t)))))
#print axioms test_W_QSQDDQ

theorem test_A_QSQDQS (t : B) : C (S (Q (D (Q (S (Q t)))))) := by
  have h0 := sq_A_Q (S (Q t))
  exact node_W_DQS_0 (Q (S (Q t))) h0
#print axioms test_A_QSQDQS

theorem test_W_QSQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (S (Q t)))))) := by
  have h0 := sq_A_Q (S (Q t))
  exact node_W_DQS_0 (Q (S (Q t))) h0
#print axioms test_W_QSQDQS

theorem test_A_QSQDQD (t : B) : C (D (Q (D (Q (S (Q t)))))) := by
  exact node_A_D_0 (Q (D (Q (S (Q t)))))
#print axioms test_A_QSQDQD

theorem test_W_QSQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (S (Q t)))))) := by
  exact node_A_D_0 (Q (D (Q (S (Q t)))))
#print axioms test_W_QSQDQD

theorem test_A_QSQDQQ (t : B) : C (Q (Q (D (Q (S (Q t)))))) := by
  exact node_A_Q_0 (Q (D (Q (S (Q t)))))
#print axioms test_A_QSQDQQ

theorem test_W_QSQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (S (Q t)))))) := by
  exact node_A_Q_0 (Q (D (Q (S (Q t)))))
#print axioms test_W_QSQDQQ

theorem test_A_QSQQSD (t : B) : C (D (S (Q (Q (S (Q t)))))) := by
  exact node_A_D_0 (S (Q (Q (S (Q t)))))
#print axioms test_A_QSQQSD

theorem test_W_QSQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (S (Q t)))))) := by
  exact node_A_D_0 (S (Q (Q (S (Q t)))))
#print axioms test_W_QSQQSD

theorem test_A_QSQQSQ (t : B) : C (Q (S (Q (Q (S (Q t)))))) := by
  exact node_A_Q_0 (S (Q (Q (S (Q t)))))
#print axioms test_A_QSQQSQ

theorem test_W_QSQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (S (Q t)))))) := by
  exact node_A_Q_0 (S (Q (Q (S (Q t)))))
#print axioms test_W_QSQQSQ

theorem test_A_QSQQDD (t : B) : C (D (D (Q (Q (S (Q t)))))) := by
  exact node_A_D_0 (D (Q (Q (S (Q t)))))
#print axioms test_A_QSQQDD

theorem test_W_QSQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (S (Q t)))))) := by
  exact node_A_D_0 (D (Q (Q (S (Q t)))))
#print axioms test_W_QSQQDD

theorem test_A_QSQQDQ (t : B) : C (Q (D (Q (Q (S (Q t)))))) := by
  exact node_A_Q_0 (D (Q (Q (S (Q t)))))
#print axioms test_A_QSQQDQ

theorem test_W_QSQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (S (Q t)))))) := by
  exact node_A_Q_0 (D (Q (Q (S (Q t)))))
#print axioms test_W_QSQQDQ

theorem test_A_QSQQQD (t : B) : C (D (Q (Q (Q (S (Q t)))))) := by
  exact node_A_D_0 (Q (Q (Q (S (Q t)))))
#print axioms test_A_QSQQQD

theorem test_W_QSQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (S (Q t)))))) := by
  exact node_A_D_0 (Q (Q (Q (S (Q t)))))
#print axioms test_W_QSQQQD

theorem test_A_QSQQQQ (t : B) : C (Q (Q (Q (Q (S (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (S (Q t)))))
#print axioms test_A_QSQQQQ

theorem test_W_QSQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (S (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (S (Q t)))))
#print axioms test_W_QSQQQQ

theorem test_A_QDSSSD (t : B) : C (D (S (S (S (D (Q t)))))) := by
  exact node_A_D_0 (S (S (S (D (Q t)))))
#print axioms test_A_QDSSSD

theorem test_W_QDSSSD (t : B) (_ht : W t) : C (D (S (S (S (D (Q t)))))) := by
  exact node_A_D_0 (S (S (S (D (Q t)))))
#print axioms test_W_QDSSSD

theorem test_A_QDSSSQ (t : B) : C (Q (S (S (S (D (Q t)))))) := by
  exact node_A_Q_0 (S (S (S (D (Q t)))))
#print axioms test_A_QDSSSQ

theorem test_W_QDSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (D (Q t)))))) := by
  exact node_A_Q_0 (S (S (S (D (Q t)))))
#print axioms test_W_QDSSSQ

theorem test_A_QDSSDD (t : B) : C (D (D (S (S (D (Q t)))))) := by
  exact node_A_D_0 (D (S (S (D (Q t)))))
#print axioms test_A_QDSSDD

theorem test_W_QDSSDD (t : B) (_ht : W t) : C (D (D (S (S (D (Q t)))))) := by
  exact node_A_D_0 (D (S (S (D (Q t)))))
#print axioms test_W_QDSSDD

theorem test_A_QDSSDQ (t : B) : C (Q (D (S (S (D (Q t)))))) := by
  exact node_A_Q_0 (D (S (S (D (Q t)))))
#print axioms test_A_QDSSDQ

theorem test_W_QDSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (D (Q t)))))) := by
  exact node_A_Q_0 (D (S (S (D (Q t)))))
#print axioms test_W_QDSSDQ

theorem test_A_QDSSQD (t : B) : C (D (Q (S (S (D (Q t)))))) := by
  exact node_A_D_0 (Q (S (S (D (Q t)))))
#print axioms test_A_QDSSQD

theorem test_W_QDSSQD (t : B) (_ht : W t) : C (D (Q (S (S (D (Q t)))))) := by
  exact node_A_D_0 (Q (S (S (D (Q t)))))
#print axioms test_W_QDSSQD

theorem test_A_QDSSQQ (t : B) : C (Q (Q (S (S (D (Q t)))))) := by
  exact node_A_Q_0 (Q (S (S (D (Q t)))))
#print axioms test_A_QDSSQQ

theorem test_W_QDSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (D (Q t)))))) := by
  exact node_A_Q_0 (Q (S (S (D (Q t)))))
#print axioms test_W_QDSSQQ

theorem test_A_QDSDSS (t : B) : C (S (S (D (S (D (Q t)))))) := by
  exact node_A_DSS_0 (S (D (Q t)))
#print axioms test_A_QDSDSS

theorem test_W_QDSDSS (t : B) (_ht : W t) : C (S (S (D (S (D (Q t)))))) := by
  exact node_A_DSS_0 (S (D (Q t)))
#print axioms test_W_QDSDSS

theorem test_A_QDSDSD (t : B) : C (D (S (D (S (D (Q t)))))) := by
  exact node_A_D_0 (S (D (S (D (Q t)))))
#print axioms test_A_QDSDSD

theorem test_W_QDSDSD (t : B) (_ht : W t) : C (D (S (D (S (D (Q t)))))) := by
  exact node_A_D_0 (S (D (S (D (Q t)))))
#print axioms test_W_QDSDSD

theorem test_A_QDSDSQ (t : B) : C (Q (S (D (S (D (Q t)))))) := by
  exact node_A_Q_0 (S (D (S (D (Q t)))))
#print axioms test_A_QDSDSQ

theorem test_W_QDSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (D (Q t)))))) := by
  exact node_A_Q_0 (S (D (S (D (Q t)))))
#print axioms test_W_QDSDSQ

theorem test_A_QDSDDD (t : B) : C (D (D (D (S (D (Q t)))))) := by
  exact node_A_D_0 (D (D (S (D (Q t)))))
#print axioms test_A_QDSDDD

theorem test_W_QDSDDD (t : B) (_ht : W t) : C (D (D (D (S (D (Q t)))))) := by
  exact node_A_D_0 (D (D (S (D (Q t)))))
#print axioms test_W_QDSDDD

theorem test_A_QDSDDQ (t : B) : C (Q (D (D (S (D (Q t)))))) := by
  exact node_A_Q_0 (D (D (S (D (Q t)))))
#print axioms test_A_QDSDDQ

theorem test_W_QDSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (D (Q t)))))) := by
  exact node_A_Q_0 (D (D (S (D (Q t)))))
#print axioms test_W_QDSDDQ

theorem test_A_QDSDQD (t : B) : C (D (Q (D (S (D (Q t)))))) := by
  exact node_A_D_0 (Q (D (S (D (Q t)))))
#print axioms test_A_QDSDQD

theorem test_W_QDSDQD (t : B) (_ht : W t) : C (D (Q (D (S (D (Q t)))))) := by
  exact node_A_D_0 (Q (D (S (D (Q t)))))
#print axioms test_W_QDSDQD

theorem test_A_QDSDQQ (t : B) : C (Q (Q (D (S (D (Q t)))))) := by
  exact node_A_Q_0 (Q (D (S (D (Q t)))))
#print axioms test_A_QDSDQQ

theorem test_W_QDSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (D (Q t)))))) := by
  exact node_A_Q_0 (Q (D (S (D (Q t)))))
#print axioms test_W_QDSDQQ

theorem test_A_QDSQSD (t : B) : C (D (S (Q (S (D (Q t)))))) := by
  exact node_A_D_0 (S (Q (S (D (Q t)))))
#print axioms test_A_QDSQSD

theorem test_W_QDSQSD (t : B) (_ht : W t) : C (D (S (Q (S (D (Q t)))))) := by
  exact node_A_D_0 (S (Q (S (D (Q t)))))
#print axioms test_W_QDSQSD

theorem test_A_QDSQSQ (t : B) : C (Q (S (Q (S (D (Q t)))))) := by
  exact node_A_Q_0 (S (Q (S (D (Q t)))))
#print axioms test_A_QDSQSQ

theorem test_W_QDSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (D (Q t)))))) := by
  exact node_A_Q_0 (S (Q (S (D (Q t)))))
#print axioms test_W_QDSQSQ

theorem test_A_QDSQDD (t : B) : C (D (D (Q (S (D (Q t)))))) := by
  exact node_A_D_0 (D (Q (S (D (Q t)))))
#print axioms test_A_QDSQDD

theorem test_W_QDSQDD (t : B) (_ht : W t) : C (D (D (Q (S (D (Q t)))))) := by
  exact node_A_D_0 (D (Q (S (D (Q t)))))
#print axioms test_W_QDSQDD

theorem test_A_QDSQDQ (t : B) : C (Q (D (Q (S (D (Q t)))))) := by
  exact node_A_Q_0 (D (Q (S (D (Q t)))))
#print axioms test_A_QDSQDQ

theorem test_W_QDSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (D (Q t)))))) := by
  exact node_A_Q_0 (D (Q (S (D (Q t)))))
#print axioms test_W_QDSQDQ

theorem test_A_QDSQQD (t : B) : C (D (Q (Q (S (D (Q t)))))) := by
  exact node_A_D_0 (Q (Q (S (D (Q t)))))
#print axioms test_A_QDSQQD

theorem test_W_QDSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (D (Q t)))))) := by
  exact node_A_D_0 (Q (Q (S (D (Q t)))))
#print axioms test_W_QDSQQD

theorem test_A_QDSQQQ (t : B) : C (Q (Q (Q (S (D (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (S (D (Q t)))))
#print axioms test_A_QDSQQQ

theorem test_W_QDSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (D (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (S (D (Q t)))))
#print axioms test_W_QDSQQQ

theorem test_A_QDDSSD (t : B) : C (D (S (S (D (D (Q t)))))) := by
  exact node_A_D_0 (S (S (D (D (Q t)))))
#print axioms test_A_QDDSSD

theorem test_W_QDDSSD (t : B) (_ht : W t) : C (D (S (S (D (D (Q t)))))) := by
  exact node_A_D_0 (S (S (D (D (Q t)))))
#print axioms test_W_QDDSSD

theorem test_A_QDDSSQ (t : B) : C (Q (S (S (D (D (Q t)))))) := by
  exact node_A_Q_0 (S (S (D (D (Q t)))))
#print axioms test_A_QDDSSQ

theorem test_W_QDDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (D (Q t)))))) := by
  exact node_A_Q_0 (S (S (D (D (Q t)))))
#print axioms test_W_QDDSSQ

theorem test_A_QDDSDD (t : B) : C (D (D (S (D (D (Q t)))))) := by
  exact node_A_D_0 (D (S (D (D (Q t)))))
#print axioms test_A_QDDSDD

theorem test_W_QDDSDD (t : B) (_ht : W t) : C (D (D (S (D (D (Q t)))))) := by
  exact node_A_D_0 (D (S (D (D (Q t)))))
#print axioms test_W_QDDSDD

theorem test_A_QDDSDQ (t : B) : C (Q (D (S (D (D (Q t)))))) := by
  exact node_A_Q_0 (D (S (D (D (Q t)))))
#print axioms test_A_QDDSDQ

theorem test_W_QDDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (D (Q t)))))) := by
  exact node_A_Q_0 (D (S (D (D (Q t)))))
#print axioms test_W_QDDSDQ

theorem test_A_QDDSQD (t : B) : C (D (Q (S (D (D (Q t)))))) := by
  exact node_A_D_0 (Q (S (D (D (Q t)))))
#print axioms test_A_QDDSQD

theorem test_W_QDDSQD (t : B) (_ht : W t) : C (D (Q (S (D (D (Q t)))))) := by
  exact node_A_D_0 (Q (S (D (D (Q t)))))
#print axioms test_W_QDDSQD

theorem test_A_QDDSQQ (t : B) : C (Q (Q (S (D (D (Q t)))))) := by
  exact node_A_Q_0 (Q (S (D (D (Q t)))))
#print axioms test_A_QDDSQQ

theorem test_W_QDDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (D (Q t)))))) := by
  exact node_A_Q_0 (Q (S (D (D (Q t)))))
#print axioms test_W_QDDSQQ

theorem test_A_QDDDSS (t : B) : C (S (S (D (D (D (Q t)))))) := by
  exact node_A_DSS_0 (D (D (Q t)))
#print axioms test_A_QDDDSS

theorem test_W_QDDDSS (t : B) (_ht : W t) : C (S (S (D (D (D (Q t)))))) := by
  exact node_A_DSS_0 (D (D (Q t)))
#print axioms test_W_QDDDSS

theorem test_A_QDDDSD (t : B) : C (D (S (D (D (D (Q t)))))) := by
  exact node_A_D_0 (S (D (D (D (Q t)))))
#print axioms test_A_QDDDSD

theorem test_W_QDDDSD (t : B) (_ht : W t) : C (D (S (D (D (D (Q t)))))) := by
  exact node_A_D_0 (S (D (D (D (Q t)))))
#print axioms test_W_QDDDSD

theorem test_A_QDDDSQ (t : B) : C (Q (S (D (D (D (Q t)))))) := by
  exact node_A_Q_0 (S (D (D (D (Q t)))))
#print axioms test_A_QDDDSQ

theorem test_W_QDDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (D (Q t)))))) := by
  exact node_A_Q_0 (S (D (D (D (Q t)))))
#print axioms test_W_QDDDSQ

theorem test_A_QDDDDD (t : B) : C (D (D (D (D (D (Q t)))))) := by
  exact node_A_D_0 (D (D (D (D (Q t)))))
#print axioms test_A_QDDDDD

theorem test_W_QDDDDD (t : B) (_ht : W t) : C (D (D (D (D (D (Q t)))))) := by
  exact node_A_D_0 (D (D (D (D (Q t)))))
#print axioms test_W_QDDDDD

theorem test_A_QDDDDQ (t : B) : C (Q (D (D (D (D (Q t)))))) := by
  exact node_A_Q_0 (D (D (D (D (Q t)))))
#print axioms test_A_QDDDDQ

theorem test_W_QDDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (D (Q t)))))) := by
  exact node_A_Q_0 (D (D (D (D (Q t)))))
#print axioms test_W_QDDDDQ

theorem test_A_QDDDQS (t : B) : C (S (Q (D (D (D (Q t)))))) := by
  have h0 := sq_A_QDD t
  exact node_W_DQS_0 (D (D (Q t))) h0
#print axioms test_A_QDDDQS

theorem test_W_QDDDQS (t : B) (_ht : W t) : C (S (Q (D (D (D (Q t)))))) := by
  have h0 := sq_A_QDD t
  exact node_W_DQS_0 (D (D (Q t))) h0
#print axioms test_W_QDDDQS

theorem test_A_QDDDQD (t : B) : C (D (Q (D (D (D (Q t)))))) := by
  exact node_A_D_0 (Q (D (D (D (Q t)))))
#print axioms test_A_QDDDQD

theorem test_W_QDDDQD (t : B) (_ht : W t) : C (D (Q (D (D (D (Q t)))))) := by
  exact node_A_D_0 (Q (D (D (D (Q t)))))
#print axioms test_W_QDDDQD

theorem test_A_QDDDQQ (t : B) : C (Q (Q (D (D (D (Q t)))))) := by
  exact node_A_Q_0 (Q (D (D (D (Q t)))))
#print axioms test_A_QDDDQQ

theorem test_W_QDDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (D (Q t)))))) := by
  exact node_A_Q_0 (Q (D (D (D (Q t)))))
#print axioms test_W_QDDDQQ

theorem test_A_QDDQSD (t : B) : C (D (S (Q (D (D (Q t)))))) := by
  exact node_A_D_0 (S (Q (D (D (Q t)))))
#print axioms test_A_QDDQSD

theorem test_W_QDDQSD (t : B) (_ht : W t) : C (D (S (Q (D (D (Q t)))))) := by
  exact node_A_D_0 (S (Q (D (D (Q t)))))
#print axioms test_W_QDDQSD

theorem test_A_QDDQSQ (t : B) : C (Q (S (Q (D (D (Q t)))))) := by
  exact node_A_Q_0 (S (Q (D (D (Q t)))))
#print axioms test_A_QDDQSQ

theorem test_W_QDDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (D (Q t)))))) := by
  exact node_A_Q_0 (S (Q (D (D (Q t)))))
#print axioms test_W_QDDQSQ

theorem test_A_QDDQDD (t : B) : C (D (D (Q (D (D (Q t)))))) := by
  exact node_A_D_0 (D (Q (D (D (Q t)))))
#print axioms test_A_QDDQDD

theorem test_W_QDDQDD (t : B) (_ht : W t) : C (D (D (Q (D (D (Q t)))))) := by
  exact node_A_D_0 (D (Q (D (D (Q t)))))
#print axioms test_W_QDDQDD

theorem test_A_QDDQDQ (t : B) : C (Q (D (Q (D (D (Q t)))))) := by
  exact node_A_Q_0 (D (Q (D (D (Q t)))))
#print axioms test_A_QDDQDQ

theorem test_W_QDDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (D (Q t)))))) := by
  exact node_A_Q_0 (D (Q (D (D (Q t)))))
#print axioms test_W_QDDQDQ

theorem test_A_QDDQQD (t : B) : C (D (Q (Q (D (D (Q t)))))) := by
  exact node_A_D_0 (Q (Q (D (D (Q t)))))
#print axioms test_A_QDDQQD

theorem test_W_QDDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (D (Q t)))))) := by
  exact node_A_D_0 (Q (Q (D (D (Q t)))))
#print axioms test_W_QDDQQD

theorem test_A_QDDQQQ (t : B) : C (Q (Q (Q (D (D (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (D (D (Q t)))))
#print axioms test_A_QDDQQQ

theorem test_W_QDDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (D (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (D (D (Q t)))))
#print axioms test_W_QDDQQQ

theorem test_A_QDQSSD (t : B) : C (D (S (S (Q (D (Q t)))))) := by
  exact node_A_D_0 (S (S (Q (D (Q t)))))
#print axioms test_A_QDQSSD

theorem test_W_QDQSSD (t : B) (_ht : W t) : C (D (S (S (Q (D (Q t)))))) := by
  exact node_A_D_0 (S (S (Q (D (Q t)))))
#print axioms test_W_QDQSSD

theorem test_A_QDQSSQ (t : B) : C (Q (S (S (Q (D (Q t)))))) := by
  exact node_A_Q_0 (S (S (Q (D (Q t)))))
#print axioms test_A_QDQSSQ

theorem test_W_QDQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (D (Q t)))))) := by
  exact node_A_Q_0 (S (S (Q (D (Q t)))))
#print axioms test_W_QDQSSQ

theorem test_A_QDQSDD (t : B) : C (D (D (S (Q (D (Q t)))))) := by
  exact node_A_D_0 (D (S (Q (D (Q t)))))
#print axioms test_A_QDQSDD

theorem test_W_QDQSDD (t : B) (_ht : W t) : C (D (D (S (Q (D (Q t)))))) := by
  exact node_A_D_0 (D (S (Q (D (Q t)))))
#print axioms test_W_QDQSDD

theorem test_A_QDQSDQ (t : B) : C (Q (D (S (Q (D (Q t)))))) := by
  exact node_A_Q_0 (D (S (Q (D (Q t)))))
#print axioms test_A_QDQSDQ

theorem test_W_QDQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (D (Q t)))))) := by
  exact node_A_Q_0 (D (S (Q (D (Q t)))))
#print axioms test_W_QDQSDQ

theorem test_A_QDQSQD (t : B) : C (D (Q (S (Q (D (Q t)))))) := by
  exact node_A_D_0 (Q (S (Q (D (Q t)))))
#print axioms test_A_QDQSQD

theorem test_W_QDQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (D (Q t)))))) := by
  exact node_A_D_0 (Q (S (Q (D (Q t)))))
#print axioms test_W_QDQSQD

theorem test_A_QDQSQQ (t : B) : C (Q (Q (S (Q (D (Q t)))))) := by
  exact node_A_Q_0 (Q (S (Q (D (Q t)))))
#print axioms test_A_QDQSQQ

theorem test_W_QDQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (D (Q t)))))) := by
  exact node_A_Q_0 (Q (S (Q (D (Q t)))))
#print axioms test_W_QDQSQQ

theorem test_A_QDQDSS (t : B) : C (S (S (D (Q (D (Q t)))))) := by
  exact node_A_DSS_0 (Q (D (Q t)))
#print axioms test_A_QDQDSS

theorem test_W_QDQDSS (t : B) (_ht : W t) : C (S (S (D (Q (D (Q t)))))) := by
  exact node_A_DSS_0 (Q (D (Q t)))
#print axioms test_W_QDQDSS

theorem test_A_QDQDSD (t : B) : C (D (S (D (Q (D (Q t)))))) := by
  exact node_A_D_0 (S (D (Q (D (Q t)))))
#print axioms test_A_QDQDSD

theorem test_W_QDQDSD (t : B) (_ht : W t) : C (D (S (D (Q (D (Q t)))))) := by
  exact node_A_D_0 (S (D (Q (D (Q t)))))
#print axioms test_W_QDQDSD

theorem test_A_QDQDSQ (t : B) : C (Q (S (D (Q (D (Q t)))))) := by
  exact node_A_Q_0 (S (D (Q (D (Q t)))))
#print axioms test_A_QDQDSQ

theorem test_W_QDQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (D (Q t)))))) := by
  exact node_A_Q_0 (S (D (Q (D (Q t)))))
#print axioms test_W_QDQDSQ

theorem test_A_QDQDDD (t : B) : C (D (D (D (Q (D (Q t)))))) := by
  exact node_A_D_0 (D (D (Q (D (Q t)))))
#print axioms test_A_QDQDDD

theorem test_W_QDQDDD (t : B) (_ht : W t) : C (D (D (D (Q (D (Q t)))))) := by
  exact node_A_D_0 (D (D (Q (D (Q t)))))
#print axioms test_W_QDQDDD

theorem test_A_QDQDDQ (t : B) : C (Q (D (D (Q (D (Q t)))))) := by
  exact node_A_Q_0 (D (D (Q (D (Q t)))))
#print axioms test_A_QDQDDQ

theorem test_W_QDQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (D (Q t)))))) := by
  exact node_A_Q_0 (D (D (Q (D (Q t)))))
#print axioms test_W_QDQDDQ

theorem test_A_QDQDQS (t : B) : C (S (Q (D (Q (D (Q t)))))) := by
  have h0 := sq_A_Q (D (Q t))
  exact node_W_DQS_0 (Q (D (Q t))) h0
#print axioms test_A_QDQDQS

theorem test_W_QDQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (D (Q t)))))) := by
  have h0 := sq_A_Q (D (Q t))
  exact node_W_DQS_0 (Q (D (Q t))) h0
#print axioms test_W_QDQDQS

theorem test_A_QDQDQD (t : B) : C (D (Q (D (Q (D (Q t)))))) := by
  exact node_A_D_0 (Q (D (Q (D (Q t)))))
#print axioms test_A_QDQDQD

theorem test_W_QDQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (D (Q t)))))) := by
  exact node_A_D_0 (Q (D (Q (D (Q t)))))
#print axioms test_W_QDQDQD

theorem test_A_QDQDQQ (t : B) : C (Q (Q (D (Q (D (Q t)))))) := by
  exact node_A_Q_0 (Q (D (Q (D (Q t)))))
#print axioms test_A_QDQDQQ

theorem test_W_QDQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (D (Q t)))))) := by
  exact node_A_Q_0 (Q (D (Q (D (Q t)))))
#print axioms test_W_QDQDQQ

theorem test_A_QDQQSD (t : B) : C (D (S (Q (Q (D (Q t)))))) := by
  exact node_A_D_0 (S (Q (Q (D (Q t)))))
#print axioms test_A_QDQQSD

theorem test_W_QDQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (D (Q t)))))) := by
  exact node_A_D_0 (S (Q (Q (D (Q t)))))
#print axioms test_W_QDQQSD

theorem test_A_QDQQSQ (t : B) : C (Q (S (Q (Q (D (Q t)))))) := by
  exact node_A_Q_0 (S (Q (Q (D (Q t)))))
#print axioms test_A_QDQQSQ

theorem test_W_QDQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (D (Q t)))))) := by
  exact node_A_Q_0 (S (Q (Q (D (Q t)))))
#print axioms test_W_QDQQSQ

theorem test_A_QDQQDD (t : B) : C (D (D (Q (Q (D (Q t)))))) := by
  exact node_A_D_0 (D (Q (Q (D (Q t)))))
#print axioms test_A_QDQQDD

theorem test_W_QDQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (D (Q t)))))) := by
  exact node_A_D_0 (D (Q (Q (D (Q t)))))
#print axioms test_W_QDQQDD

theorem test_A_QDQQDQ (t : B) : C (Q (D (Q (Q (D (Q t)))))) := by
  exact node_A_Q_0 (D (Q (Q (D (Q t)))))
#print axioms test_A_QDQQDQ

theorem test_W_QDQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (D (Q t)))))) := by
  exact node_A_Q_0 (D (Q (Q (D (Q t)))))
#print axioms test_W_QDQQDQ

theorem test_A_QDQQQD (t : B) : C (D (Q (Q (Q (D (Q t)))))) := by
  exact node_A_D_0 (Q (Q (Q (D (Q t)))))
#print axioms test_A_QDQQQD

theorem test_W_QDQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (D (Q t)))))) := by
  exact node_A_D_0 (Q (Q (Q (D (Q t)))))
#print axioms test_W_QDQQQD

theorem test_A_QDQQQQ (t : B) : C (Q (Q (Q (Q (D (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (D (Q t)))))
#print axioms test_A_QDQQQQ

theorem test_W_QDQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (D (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (D (Q t)))))
#print axioms test_W_QDQQQQ

theorem test_A_QQSSSD (t : B) : C (D (S (S (S (Q (Q t)))))) := by
  exact node_A_D_0 (S (S (S (Q (Q t)))))
#print axioms test_A_QQSSSD

theorem test_W_QQSSSD (t : B) (_ht : W t) : C (D (S (S (S (Q (Q t)))))) := by
  exact node_A_D_0 (S (S (S (Q (Q t)))))
#print axioms test_W_QQSSSD

theorem test_A_QQSSSQ (t : B) : C (Q (S (S (S (Q (Q t)))))) := by
  exact node_A_Q_0 (S (S (S (Q (Q t)))))
#print axioms test_A_QQSSSQ

theorem test_W_QQSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (Q (Q t)))))) := by
  exact node_A_Q_0 (S (S (S (Q (Q t)))))
#print axioms test_W_QQSSSQ

theorem test_A_QQSSDD (t : B) : C (D (D (S (S (Q (Q t)))))) := by
  exact node_A_D_0 (D (S (S (Q (Q t)))))
#print axioms test_A_QQSSDD

theorem test_W_QQSSDD (t : B) (_ht : W t) : C (D (D (S (S (Q (Q t)))))) := by
  exact node_A_D_0 (D (S (S (Q (Q t)))))
#print axioms test_W_QQSSDD

theorem test_A_QQSSDQ (t : B) : C (Q (D (S (S (Q (Q t)))))) := by
  exact node_A_Q_0 (D (S (S (Q (Q t)))))
#print axioms test_A_QQSSDQ

theorem test_W_QQSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (Q (Q t)))))) := by
  exact node_A_Q_0 (D (S (S (Q (Q t)))))
#print axioms test_W_QQSSDQ

theorem test_A_QQSSQD (t : B) : C (D (Q (S (S (Q (Q t)))))) := by
  exact node_A_D_0 (Q (S (S (Q (Q t)))))
#print axioms test_A_QQSSQD

theorem test_W_QQSSQD (t : B) (_ht : W t) : C (D (Q (S (S (Q (Q t)))))) := by
  exact node_A_D_0 (Q (S (S (Q (Q t)))))
#print axioms test_W_QQSSQD

theorem test_A_QQSSQQ (t : B) : C (Q (Q (S (S (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (S (S (Q (Q t)))))
#print axioms test_A_QQSSQQ

theorem test_W_QQSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (S (S (Q (Q t)))))
#print axioms test_W_QQSSQQ

theorem test_A_QQSDSS (t : B) : C (S (S (D (S (Q (Q t)))))) := by
  exact node_A_DSS_0 (S (Q (Q t)))
#print axioms test_A_QQSDSS

theorem test_W_QQSDSS (t : B) (_ht : W t) : C (S (S (D (S (Q (Q t)))))) := by
  exact node_A_DSS_0 (S (Q (Q t)))
#print axioms test_W_QQSDSS

theorem test_A_QQSDSD (t : B) : C (D (S (D (S (Q (Q t)))))) := by
  exact node_A_D_0 (S (D (S (Q (Q t)))))
#print axioms test_A_QQSDSD

theorem test_W_QQSDSD (t : B) (_ht : W t) : C (D (S (D (S (Q (Q t)))))) := by
  exact node_A_D_0 (S (D (S (Q (Q t)))))
#print axioms test_W_QQSDSD

theorem test_A_QQSDSQ (t : B) : C (Q (S (D (S (Q (Q t)))))) := by
  exact node_A_Q_0 (S (D (S (Q (Q t)))))
#print axioms test_A_QQSDSQ

theorem test_W_QQSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (Q (Q t)))))) := by
  exact node_A_Q_0 (S (D (S (Q (Q t)))))
#print axioms test_W_QQSDSQ

theorem test_A_QQSDDD (t : B) : C (D (D (D (S (Q (Q t)))))) := by
  exact node_A_D_0 (D (D (S (Q (Q t)))))
#print axioms test_A_QQSDDD

theorem test_W_QQSDDD (t : B) (_ht : W t) : C (D (D (D (S (Q (Q t)))))) := by
  exact node_A_D_0 (D (D (S (Q (Q t)))))
#print axioms test_W_QQSDDD

theorem test_A_QQSDDQ (t : B) : C (Q (D (D (S (Q (Q t)))))) := by
  exact node_A_Q_0 (D (D (S (Q (Q t)))))
#print axioms test_A_QQSDDQ

theorem test_W_QQSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (Q (Q t)))))) := by
  exact node_A_Q_0 (D (D (S (Q (Q t)))))
#print axioms test_W_QQSDDQ

theorem test_A_QQSDQD (t : B) : C (D (Q (D (S (Q (Q t)))))) := by
  exact node_A_D_0 (Q (D (S (Q (Q t)))))
#print axioms test_A_QQSDQD

theorem test_W_QQSDQD (t : B) (_ht : W t) : C (D (Q (D (S (Q (Q t)))))) := by
  exact node_A_D_0 (Q (D (S (Q (Q t)))))
#print axioms test_W_QQSDQD

theorem test_A_QQSDQQ (t : B) : C (Q (Q (D (S (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (D (S (Q (Q t)))))
#print axioms test_A_QQSDQQ

theorem test_W_QQSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (D (S (Q (Q t)))))
#print axioms test_W_QQSDQQ

theorem test_A_QQSQSD (t : B) : C (D (S (Q (S (Q (Q t)))))) := by
  exact node_A_D_0 (S (Q (S (Q (Q t)))))
#print axioms test_A_QQSQSD

theorem test_W_QQSQSD (t : B) (_ht : W t) : C (D (S (Q (S (Q (Q t)))))) := by
  exact node_A_D_0 (S (Q (S (Q (Q t)))))
#print axioms test_W_QQSQSD

theorem test_A_QQSQSQ (t : B) : C (Q (S (Q (S (Q (Q t)))))) := by
  exact node_A_Q_0 (S (Q (S (Q (Q t)))))
#print axioms test_A_QQSQSQ

theorem test_W_QQSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (Q (Q t)))))) := by
  exact node_A_Q_0 (S (Q (S (Q (Q t)))))
#print axioms test_W_QQSQSQ

theorem test_A_QQSQDD (t : B) : C (D (D (Q (S (Q (Q t)))))) := by
  exact node_A_D_0 (D (Q (S (Q (Q t)))))
#print axioms test_A_QQSQDD

theorem test_W_QQSQDD (t : B) (_ht : W t) : C (D (D (Q (S (Q (Q t)))))) := by
  exact node_A_D_0 (D (Q (S (Q (Q t)))))
#print axioms test_W_QQSQDD

theorem test_A_QQSQDQ (t : B) : C (Q (D (Q (S (Q (Q t)))))) := by
  exact node_A_Q_0 (D (Q (S (Q (Q t)))))
#print axioms test_A_QQSQDQ

theorem test_W_QQSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (Q (Q t)))))) := by
  exact node_A_Q_0 (D (Q (S (Q (Q t)))))
#print axioms test_W_QQSQDQ

theorem test_A_QQSQQD (t : B) : C (D (Q (Q (S (Q (Q t)))))) := by
  exact node_A_D_0 (Q (Q (S (Q (Q t)))))
#print axioms test_A_QQSQQD

theorem test_W_QQSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (Q (Q t)))))) := by
  exact node_A_D_0 (Q (Q (S (Q (Q t)))))
#print axioms test_W_QQSQQD

theorem test_A_QQSQQQ (t : B) : C (Q (Q (Q (S (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (S (Q (Q t)))))
#print axioms test_A_QQSQQQ

theorem test_W_QQSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (S (Q (Q t)))))
#print axioms test_W_QQSQQQ

theorem test_A_QQDSSD (t : B) : C (D (S (S (D (Q (Q t)))))) := by
  exact node_A_D_0 (S (S (D (Q (Q t)))))
#print axioms test_A_QQDSSD

theorem test_W_QQDSSD (t : B) (_ht : W t) : C (D (S (S (D (Q (Q t)))))) := by
  exact node_A_D_0 (S (S (D (Q (Q t)))))
#print axioms test_W_QQDSSD

theorem test_A_QQDSSQ (t : B) : C (Q (S (S (D (Q (Q t)))))) := by
  exact node_A_Q_0 (S (S (D (Q (Q t)))))
#print axioms test_A_QQDSSQ

theorem test_W_QQDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (Q (Q t)))))) := by
  exact node_A_Q_0 (S (S (D (Q (Q t)))))
#print axioms test_W_QQDSSQ

theorem test_A_QQDSDD (t : B) : C (D (D (S (D (Q (Q t)))))) := by
  exact node_A_D_0 (D (S (D (Q (Q t)))))
#print axioms test_A_QQDSDD

theorem test_W_QQDSDD (t : B) (_ht : W t) : C (D (D (S (D (Q (Q t)))))) := by
  exact node_A_D_0 (D (S (D (Q (Q t)))))
#print axioms test_W_QQDSDD

theorem test_A_QQDSDQ (t : B) : C (Q (D (S (D (Q (Q t)))))) := by
  exact node_A_Q_0 (D (S (D (Q (Q t)))))
#print axioms test_A_QQDSDQ

theorem test_W_QQDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (Q (Q t)))))) := by
  exact node_A_Q_0 (D (S (D (Q (Q t)))))
#print axioms test_W_QQDSDQ

theorem test_A_QQDSQD (t : B) : C (D (Q (S (D (Q (Q t)))))) := by
  exact node_A_D_0 (Q (S (D (Q (Q t)))))
#print axioms test_A_QQDSQD

theorem test_W_QQDSQD (t : B) (_ht : W t) : C (D (Q (S (D (Q (Q t)))))) := by
  exact node_A_D_0 (Q (S (D (Q (Q t)))))
#print axioms test_W_QQDSQD

theorem test_A_QQDSQQ (t : B) : C (Q (Q (S (D (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (S (D (Q (Q t)))))
#print axioms test_A_QQDSQQ

theorem test_W_QQDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (S (D (Q (Q t)))))
#print axioms test_W_QQDSQQ

theorem test_A_QQDDSS (t : B) : C (S (S (D (D (Q (Q t)))))) := by
  exact node_A_DSS_0 (D (Q (Q t)))
#print axioms test_A_QQDDSS

theorem test_W_QQDDSS (t : B) (_ht : W t) : C (S (S (D (D (Q (Q t)))))) := by
  exact node_A_DSS_0 (D (Q (Q t)))
#print axioms test_W_QQDDSS

theorem test_A_QQDDSD (t : B) : C (D (S (D (D (Q (Q t)))))) := by
  exact node_A_D_0 (S (D (D (Q (Q t)))))
#print axioms test_A_QQDDSD

theorem test_W_QQDDSD (t : B) (_ht : W t) : C (D (S (D (D (Q (Q t)))))) := by
  exact node_A_D_0 (S (D (D (Q (Q t)))))
#print axioms test_W_QQDDSD

theorem test_A_QQDDSQ (t : B) : C (Q (S (D (D (Q (Q t)))))) := by
  exact node_A_Q_0 (S (D (D (Q (Q t)))))
#print axioms test_A_QQDDSQ

theorem test_W_QQDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (Q (Q t)))))) := by
  exact node_A_Q_0 (S (D (D (Q (Q t)))))
#print axioms test_W_QQDDSQ

theorem test_A_QQDDDD (t : B) : C (D (D (D (D (Q (Q t)))))) := by
  exact node_A_D_0 (D (D (D (Q (Q t)))))
#print axioms test_A_QQDDDD

theorem test_W_QQDDDD (t : B) (_ht : W t) : C (D (D (D (D (Q (Q t)))))) := by
  exact node_A_D_0 (D (D (D (Q (Q t)))))
#print axioms test_W_QQDDDD

theorem test_A_QQDDDQ (t : B) : C (Q (D (D (D (Q (Q t)))))) := by
  exact node_A_Q_0 (D (D (D (Q (Q t)))))
#print axioms test_A_QQDDDQ

theorem test_W_QQDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (Q (Q t)))))) := by
  exact node_A_Q_0 (D (D (D (Q (Q t)))))
#print axioms test_W_QQDDDQ

theorem test_A_QQDDQD (t : B) : C (D (Q (D (D (Q (Q t)))))) := by
  exact node_A_D_0 (Q (D (D (Q (Q t)))))
#print axioms test_A_QQDDQD

theorem test_W_QQDDQD (t : B) (_ht : W t) : C (D (Q (D (D (Q (Q t)))))) := by
  exact node_A_D_0 (Q (D (D (Q (Q t)))))
#print axioms test_W_QQDDQD

theorem test_A_QQDDQQ (t : B) : C (Q (Q (D (D (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (D (D (Q (Q t)))))
#print axioms test_A_QQDDQQ

theorem test_W_QQDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (D (D (Q (Q t)))))
#print axioms test_W_QQDDQQ

theorem test_A_QQDQSD (t : B) : C (D (S (Q (D (Q (Q t)))))) := by
  exact node_A_D_0 (S (Q (D (Q (Q t)))))
#print axioms test_A_QQDQSD

theorem test_W_QQDQSD (t : B) (_ht : W t) : C (D (S (Q (D (Q (Q t)))))) := by
  exact node_A_D_0 (S (Q (D (Q (Q t)))))
#print axioms test_W_QQDQSD

theorem test_A_QQDQSQ (t : B) : C (Q (S (Q (D (Q (Q t)))))) := by
  exact node_A_Q_0 (S (Q (D (Q (Q t)))))
#print axioms test_A_QQDQSQ

theorem test_W_QQDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (Q (Q t)))))) := by
  exact node_A_Q_0 (S (Q (D (Q (Q t)))))
#print axioms test_W_QQDQSQ

theorem test_A_QQDQDD (t : B) : C (D (D (Q (D (Q (Q t)))))) := by
  exact node_A_D_0 (D (Q (D (Q (Q t)))))
#print axioms test_A_QQDQDD

theorem test_W_QQDQDD (t : B) (_ht : W t) : C (D (D (Q (D (Q (Q t)))))) := by
  exact node_A_D_0 (D (Q (D (Q (Q t)))))
#print axioms test_W_QQDQDD

theorem test_A_QQDQDQ (t : B) : C (Q (D (Q (D (Q (Q t)))))) := by
  exact node_A_Q_0 (D (Q (D (Q (Q t)))))
#print axioms test_A_QQDQDQ

theorem test_W_QQDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (Q (Q t)))))) := by
  exact node_A_Q_0 (D (Q (D (Q (Q t)))))
#print axioms test_W_QQDQDQ

theorem test_A_QQDQQD (t : B) : C (D (Q (Q (D (Q (Q t)))))) := by
  exact node_A_D_0 (Q (Q (D (Q (Q t)))))
#print axioms test_A_QQDQQD

theorem test_W_QQDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (Q (Q t)))))) := by
  exact node_A_D_0 (Q (Q (D (Q (Q t)))))
#print axioms test_W_QQDQQD

theorem test_A_QQDQQQ (t : B) : C (Q (Q (Q (D (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (D (Q (Q t)))))
#print axioms test_A_QQDQQQ

theorem test_W_QQDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (D (Q (Q t)))))
#print axioms test_W_QQDQQQ

theorem test_A_QQQSSD (t : B) : C (D (S (S (Q (Q (Q t)))))) := by
  exact node_A_D_0 (S (S (Q (Q (Q t)))))
#print axioms test_A_QQQSSD

theorem test_W_QQQSSD (t : B) (_ht : W t) : C (D (S (S (Q (Q (Q t)))))) := by
  exact node_A_D_0 (S (S (Q (Q (Q t)))))
#print axioms test_W_QQQSSD

theorem test_A_QQQSSQ (t : B) : C (Q (S (S (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (S (S (Q (Q (Q t)))))
#print axioms test_A_QQQSSQ

theorem test_W_QQQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (S (S (Q (Q (Q t)))))
#print axioms test_W_QQQSSQ

theorem test_A_QQQSDD (t : B) : C (D (D (S (Q (Q (Q t)))))) := by
  exact node_A_D_0 (D (S (Q (Q (Q t)))))
#print axioms test_A_QQQSDD

theorem test_W_QQQSDD (t : B) (_ht : W t) : C (D (D (S (Q (Q (Q t)))))) := by
  exact node_A_D_0 (D (S (Q (Q (Q t)))))
#print axioms test_W_QQQSDD

theorem test_A_QQQSDQ (t : B) : C (Q (D (S (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (D (S (Q (Q (Q t)))))
#print axioms test_A_QQQSDQ

theorem test_W_QQQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (D (S (Q (Q (Q t)))))
#print axioms test_W_QQQSDQ

theorem test_A_QQQSQD (t : B) : C (D (Q (S (Q (Q (Q t)))))) := by
  exact node_A_D_0 (Q (S (Q (Q (Q t)))))
#print axioms test_A_QQQSQD

theorem test_W_QQQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (Q (Q t)))))) := by
  exact node_A_D_0 (Q (S (Q (Q (Q t)))))
#print axioms test_W_QQQSQD

theorem test_A_QQQSQQ (t : B) : C (Q (Q (S (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (S (Q (Q (Q t)))))
#print axioms test_A_QQQSQQ

theorem test_W_QQQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (S (Q (Q (Q t)))))
#print axioms test_W_QQQSQQ

theorem test_A_QQQDSS (t : B) : C (S (S (D (Q (Q (Q t)))))) := by
  exact node_A_DSS_0 (Q (Q (Q t)))
#print axioms test_A_QQQDSS

theorem test_W_QQQDSS (t : B) (_ht : W t) : C (S (S (D (Q (Q (Q t)))))) := by
  exact node_A_DSS_0 (Q (Q (Q t)))
#print axioms test_W_QQQDSS

theorem test_A_QQQDSD (t : B) : C (D (S (D (Q (Q (Q t)))))) := by
  exact node_A_D_0 (S (D (Q (Q (Q t)))))
#print axioms test_A_QQQDSD

theorem test_W_QQQDSD (t : B) (_ht : W t) : C (D (S (D (Q (Q (Q t)))))) := by
  exact node_A_D_0 (S (D (Q (Q (Q t)))))
#print axioms test_W_QQQDSD

theorem test_A_QQQDSQ (t : B) : C (Q (S (D (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (S (D (Q (Q (Q t)))))
#print axioms test_A_QQQDSQ

theorem test_W_QQQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (S (D (Q (Q (Q t)))))
#print axioms test_W_QQQDSQ

theorem test_A_QQQDDD (t : B) : C (D (D (D (Q (Q (Q t)))))) := by
  exact node_A_D_0 (D (D (Q (Q (Q t)))))
#print axioms test_A_QQQDDD

theorem test_W_QQQDDD (t : B) (_ht : W t) : C (D (D (D (Q (Q (Q t)))))) := by
  exact node_A_D_0 (D (D (Q (Q (Q t)))))
#print axioms test_W_QQQDDD

theorem test_A_QQQDDQ (t : B) : C (Q (D (D (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (D (D (Q (Q (Q t)))))
#print axioms test_A_QQQDDQ

theorem test_W_QQQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (D (D (Q (Q (Q t)))))
#print axioms test_W_QQQDDQ

theorem test_A_QQQDQS (t : B) : C (S (Q (D (Q (Q (Q t)))))) := by
  have h0 := sq_A_Q (Q (Q t))
  exact node_W_DQS_0 (Q (Q (Q t))) h0
#print axioms test_A_QQQDQS

theorem test_W_QQQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (Q (Q t)))))) := by
  have h0 := sq_A_Q (Q (Q t))
  exact node_W_DQS_0 (Q (Q (Q t))) h0
#print axioms test_W_QQQDQS

theorem test_A_QQQDQD (t : B) : C (D (Q (D (Q (Q (Q t)))))) := by
  exact node_A_D_0 (Q (D (Q (Q (Q t)))))
#print axioms test_A_QQQDQD

theorem test_W_QQQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (Q (Q t)))))) := by
  exact node_A_D_0 (Q (D (Q (Q (Q t)))))
#print axioms test_W_QQQDQD

theorem test_A_QQQDQQ (t : B) : C (Q (Q (D (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (D (Q (Q (Q t)))))
#print axioms test_A_QQQDQQ

theorem test_W_QQQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (D (Q (Q (Q t)))))
#print axioms test_W_QQQDQQ

theorem test_A_QQQQSD (t : B) : C (D (S (Q (Q (Q (Q t)))))) := by
  exact node_A_D_0 (S (Q (Q (Q (Q t)))))
#print axioms test_A_QQQQSD

theorem test_W_QQQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (Q (Q t)))))) := by
  exact node_A_D_0 (S (Q (Q (Q (Q t)))))
#print axioms test_W_QQQQSD

theorem test_A_QQQQSQ (t : B) : C (Q (S (Q (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (S (Q (Q (Q (Q t)))))
#print axioms test_A_QQQQSQ

theorem test_W_QQQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (S (Q (Q (Q (Q t)))))
#print axioms test_W_QQQQSQ

theorem test_A_QQQQDD (t : B) : C (D (D (Q (Q (Q (Q t)))))) := by
  exact node_A_D_0 (D (Q (Q (Q (Q t)))))
#print axioms test_A_QQQQDD

theorem test_W_QQQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (Q (Q t)))))) := by
  exact node_A_D_0 (D (Q (Q (Q (Q t)))))
#print axioms test_W_QQQQDD

theorem test_A_QQQQDQ (t : B) : C (Q (D (Q (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (D (Q (Q (Q (Q t)))))
#print axioms test_A_QQQQDQ

theorem test_W_QQQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (D (Q (Q (Q (Q t)))))
#print axioms test_W_QQQQDQ

theorem test_A_QQQQQD (t : B) : C (D (Q (Q (Q (Q (Q t)))))) := by
  exact node_A_D_0 (Q (Q (Q (Q (Q t)))))
#print axioms test_A_QQQQQD

theorem test_W_QQQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (Q (Q t)))))) := by
  exact node_A_D_0 (Q (Q (Q (Q (Q t)))))
#print axioms test_W_QQQQQD

theorem test_A_QQQQQQ (t : B) : C (Q (Q (Q (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q (Q t)))))
#print axioms test_A_QQQQQQ

theorem test_W_QQQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (Q (Q t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q (Q t)))))
#print axioms test_W_QQQQQQ

theorem test_A_QDDQDQS (t : B) : C (S (Q (D (Q (D (D (Q t))))))) := by
  have h0 := sq_A_Q (D (D (Q t)))
  exact node_W_DQS_0 (Q (D (D (Q t)))) h0
#print axioms test_A_QDDQDQS

theorem test_A_QDQQDQS (t : B) : C (S (Q (D (Q (Q (D (Q t))))))) := by
  have h0 := sq_A_Q (Q (D (Q t)))
  exact node_W_DQS_0 (Q (Q (D (Q t)))) h0
#print axioms test_A_QDQQDQS

theorem test_A_QQDDDQS (t : B) : C (S (Q (D (D (D (Q (Q t))))))) := by
  have h0 := sq_A_QDD (Q t)
  exact node_W_DQS_0 (D (D (Q (Q t)))) h0
#print axioms test_A_QQDDDQS

theorem test_A_QQDQDQS (t : B) : C (S (Q (D (Q (D (Q (Q t))))))) := by
  have h0 := sq_A_Q (D (Q (Q t)))
  exact node_W_DQS_0 (Q (D (Q (Q t)))) h0
#print axioms test_A_QQDQDQS

theorem test_A_QQQQDQS (t : B) : C (S (Q (D (Q (Q (Q (Q t))))))) := by
  have h0 := sq_A_Q (Q (Q (Q t)))
  exact node_W_DQS_0 (Q (Q (Q (Q t)))) h0
#print axioms test_A_QQQQDQS

theorem test_A_QDDDDDQS (t : B) : C (S (Q (D (D (D (D (D (Q t)))))))) := by
  have h0 := sq_A_QDD t
  have h1 := sq_W_DD (D (D (Q t))) h0
  exact node_W_DQS_0 (D (D (D (D (Q t))))) h1
#print axioms test_A_QDDDDDQS

theorem test_A_QDDDQDQS (t : B) : C (S (Q (D (Q (D (D (D (Q t)))))))) := by
  have h0 := sq_A_Q (D (D (D (Q t))))
  exact node_W_DQS_0 (Q (D (D (D (Q t))))) h0
#print axioms test_A_QDDDQDQS

theorem test_A_QDDQQDQS (t : B) : C (S (Q (D (Q (Q (D (D (Q t)))))))) := by
  have h0 := sq_A_Q (Q (D (D (Q t))))
  exact node_W_DQS_0 (Q (Q (D (D (Q t))))) h0
#print axioms test_A_QDDQQDQS

theorem test_A_QDQDDDQS (t : B) : C (S (Q (D (D (D (Q (D (Q t)))))))) := by
  have h0 := sq_A_QDD (D (Q t))
  exact node_W_DQS_0 (D (D (Q (D (Q t))))) h0
#print axioms test_A_QDQDDDQS

theorem test_A_QDQDQDQS (t : B) : C (S (Q (D (Q (D (Q (D (Q t)))))))) := by
  have h0 := sq_A_Q (D (Q (D (Q t))))
  exact node_W_DQS_0 (Q (D (Q (D (Q t))))) h0
#print axioms test_A_QDQDQDQS

theorem test_A_QDQQQDQS (t : B) : C (S (Q (D (Q (Q (Q (D (Q t)))))))) := by
  have h0 := sq_A_Q (Q (Q (D (Q t))))
  exact node_W_DQS_0 (Q (Q (Q (D (Q t))))) h0
#print axioms test_A_QDQQQDQS

theorem test_A_QQDDQDQS (t : B) : C (S (Q (D (Q (D (D (Q (Q t)))))))) := by
  have h0 := sq_A_Q (D (D (Q (Q t))))
  exact node_W_DQS_0 (Q (D (D (Q (Q t))))) h0
#print axioms test_A_QQDDQDQS

theorem test_A_QQDQQDQS (t : B) : C (S (Q (D (Q (Q (D (Q (Q t)))))))) := by
  have h0 := sq_A_Q (Q (D (Q (Q t))))
  exact node_W_DQS_0 (Q (Q (D (Q (Q t))))) h0
#print axioms test_A_QQDQQDQS

theorem test_A_QQQDDDQS (t : B) : C (S (Q (D (D (D (Q (Q (Q t)))))))) := by
  have h0 := sq_A_QDD (Q (Q t))
  exact node_W_DQS_0 (D (D (Q (Q (Q t))))) h0
#print axioms test_A_QQQDDDQS

theorem test_A_QQQDQDQS (t : B) : C (S (Q (D (Q (D (Q (Q (Q t)))))))) := by
  have h0 := sq_A_Q (D (Q (Q (Q t))))
  exact node_W_DQS_0 (Q (D (Q (Q (Q t))))) h0
#print axioms test_A_QQQDQDQS

theorem test_A_QQQQQDQS (t : B) : C (S (Q (D (Q (Q (Q (Q (Q t)))))))) := by
  have h0 := sq_A_Q (Q (Q (Q (Q t))))
  exact node_W_DQS_0 (Q (Q (Q (Q (Q t))))) h0
#print axioms test_A_QQQQQDQS

end ProofNodes
