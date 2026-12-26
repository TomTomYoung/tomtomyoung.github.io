import Squares
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_A_DSSD (t : B) : C (D (S (S (D t)))) := by
  exact node_A_D_0 (S (S (D t)))
#print axioms test_A_DSSD

theorem test_W_DSSD (t : B) (_ht : W t) : C (D (S (S (D t)))) := by
  exact node_A_D_0 (S (S (D t)))
#print axioms test_W_DSSD

theorem test_A_DSSQ (t : B) : C (Q (S (S (D t)))) := by
  exact node_A_Q_0 (S (S (D t)))
#print axioms test_A_DSSQ

theorem test_W_DSSQ (t : B) (_ht : W t) : C (Q (S (S (D t)))) := by
  exact node_A_Q_0 (S (S (D t)))
#print axioms test_W_DSSQ

theorem test_A_DSDD (t : B) : C (D (D (S (D t)))) := by
  exact node_A_D_0 (D (S (D t)))
#print axioms test_A_DSDD

theorem test_W_DSDD (t : B) (_ht : W t) : C (D (D (S (D t)))) := by
  exact node_A_D_0 (D (S (D t)))
#print axioms test_W_DSDD

theorem test_A_DSDQ (t : B) : C (Q (D (S (D t)))) := by
  exact node_A_Q_0 (D (S (D t)))
#print axioms test_A_DSDQ

theorem test_W_DSDQ (t : B) (_ht : W t) : C (Q (D (S (D t)))) := by
  exact node_A_Q_0 (D (S (D t)))
#print axioms test_W_DSDQ

theorem test_A_DSQD (t : B) : C (D (Q (S (D t)))) := by
  exact node_A_D_0 (Q (S (D t)))
#print axioms test_A_DSQD

theorem test_W_DSQD (t : B) (_ht : W t) : C (D (Q (S (D t)))) := by
  exact node_A_D_0 (Q (S (D t)))
#print axioms test_W_DSQD

theorem test_A_DSQQ (t : B) : C (Q (Q (S (D t)))) := by
  exact node_A_Q_0 (Q (S (D t)))
#print axioms test_A_DSQQ

theorem test_W_DSQQ (t : B) (_ht : W t) : C (Q (Q (S (D t)))) := by
  exact node_A_Q_0 (Q (S (D t)))
#print axioms test_W_DSQQ

theorem test_A_DDSS (t : B) : C (S (S (D (D t)))) := by
  exact node_A_DSS_0 (D t)
#print axioms test_A_DDSS

theorem test_W_DDSS (t : B) (_ht : W t) : C (S (S (D (D t)))) := by
  exact node_A_DSS_0 (D t)
#print axioms test_W_DDSS

theorem test_A_DDSD (t : B) : C (D (S (D (D t)))) := by
  exact node_A_D_0 (S (D (D t)))
#print axioms test_A_DDSD

theorem test_W_DDSD (t : B) (_ht : W t) : C (D (S (D (D t)))) := by
  exact node_A_D_0 (S (D (D t)))
#print axioms test_W_DDSD

theorem test_A_DDSQ (t : B) : C (Q (S (D (D t)))) := by
  exact node_A_Q_0 (S (D (D t)))
#print axioms test_A_DDSQ

theorem test_W_DDSQ (t : B) (_ht : W t) : C (Q (S (D (D t)))) := by
  exact node_A_Q_0 (S (D (D t)))
#print axioms test_W_DDSQ

theorem test_A_DDDD (t : B) : C (D (D (D (D t)))) := by
  exact node_A_D_0 (D (D (D t)))
#print axioms test_A_DDDD

theorem test_W_DDDD (t : B) (_ht : W t) : C (D (D (D (D t)))) := by
  exact node_A_D_0 (D (D (D t)))
#print axioms test_W_DDDD

theorem test_A_DDDQ (t : B) : C (Q (D (D (D t)))) := by
  exact node_A_Q_0 (D (D (D t)))
#print axioms test_A_DDDQ

theorem test_W_DDDQ (t : B) (_ht : W t) : C (Q (D (D (D t)))) := by
  exact node_A_Q_0 (D (D (D t)))
#print axioms test_W_DDDQ

theorem test_A_DDQD (t : B) : C (D (Q (D (D t)))) := by
  exact node_A_D_0 (Q (D (D t)))
#print axioms test_A_DDQD

theorem test_W_DDQD (t : B) (_ht : W t) : C (D (Q (D (D t)))) := by
  exact node_A_D_0 (Q (D (D t)))
#print axioms test_W_DDQD

theorem test_A_DDQQ (t : B) : C (Q (Q (D (D t)))) := by
  exact node_A_Q_0 (Q (D (D t)))
#print axioms test_A_DDQQ

theorem test_W_DDQQ (t : B) (_ht : W t) : C (Q (Q (D (D t)))) := by
  exact node_A_Q_0 (Q (D (D t)))
#print axioms test_W_DDQQ

theorem test_A_DQSD (t : B) : C (D (S (Q (D t)))) := by
  exact node_A_D_0 (S (Q (D t)))
#print axioms test_A_DQSD

theorem test_W_DQSD (t : B) (_ht : W t) : C (D (S (Q (D t)))) := by
  exact node_A_D_0 (S (Q (D t)))
#print axioms test_W_DQSD

theorem test_A_DQSQ (t : B) : C (Q (S (Q (D t)))) := by
  exact node_A_Q_0 (S (Q (D t)))
#print axioms test_A_DQSQ

theorem test_W_DQSQ (t : B) (_ht : W t) : C (Q (S (Q (D t)))) := by
  exact node_A_Q_0 (S (Q (D t)))
#print axioms test_W_DQSQ

theorem test_A_DQDD (t : B) : C (D (D (Q (D t)))) := by
  exact node_A_D_0 (D (Q (D t)))
#print axioms test_A_DQDD

theorem test_W_DQDD (t : B) (_ht : W t) : C (D (D (Q (D t)))) := by
  exact node_A_D_0 (D (Q (D t)))
#print axioms test_W_DQDD

theorem test_A_DQDQ (t : B) : C (Q (D (Q (D t)))) := by
  exact node_A_Q_0 (D (Q (D t)))
#print axioms test_A_DQDQ

theorem test_W_DQDQ (t : B) (_ht : W t) : C (Q (D (Q (D t)))) := by
  exact node_A_Q_0 (D (Q (D t)))
#print axioms test_W_DQDQ

theorem test_A_DQQD (t : B) : C (D (Q (Q (D t)))) := by
  exact node_A_D_0 (Q (Q (D t)))
#print axioms test_A_DQQD

theorem test_W_DQQD (t : B) (_ht : W t) : C (D (Q (Q (D t)))) := by
  exact node_A_D_0 (Q (Q (D t)))
#print axioms test_W_DQQD

theorem test_A_DQQQ (t : B) : C (Q (Q (Q (D t)))) := by
  exact node_A_Q_0 (Q (Q (D t)))
#print axioms test_A_DQQQ

theorem test_W_DQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D t)))) := by
  exact node_A_Q_0 (Q (Q (D t)))
#print axioms test_W_DQQQ

theorem test_A_DSSSD (t : B) : C (D (S (S (S (D t))))) := by
  exact node_A_D_0 (S (S (S (D t))))
#print axioms test_A_DSSSD

theorem test_W_DSSSD (t : B) (_ht : W t) : C (D (S (S (S (D t))))) := by
  exact node_A_D_0 (S (S (S (D t))))
#print axioms test_W_DSSSD

theorem test_A_DSSSQ (t : B) : C (Q (S (S (S (D t))))) := by
  exact node_A_Q_0 (S (S (S (D t))))
#print axioms test_A_DSSSQ

theorem test_W_DSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (D t))))) := by
  exact node_A_Q_0 (S (S (S (D t))))
#print axioms test_W_DSSSQ

theorem test_A_DSSDD (t : B) : C (D (D (S (S (D t))))) := by
  exact node_A_D_0 (D (S (S (D t))))
#print axioms test_A_DSSDD

theorem test_W_DSSDD (t : B) (_ht : W t) : C (D (D (S (S (D t))))) := by
  exact node_A_D_0 (D (S (S (D t))))
#print axioms test_W_DSSDD

theorem test_A_DSSDQ (t : B) : C (Q (D (S (S (D t))))) := by
  exact node_A_Q_0 (D (S (S (D t))))
#print axioms test_A_DSSDQ

theorem test_W_DSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (D t))))) := by
  exact node_A_Q_0 (D (S (S (D t))))
#print axioms test_W_DSSDQ

theorem test_A_DSSQD (t : B) : C (D (Q (S (S (D t))))) := by
  exact node_A_D_0 (Q (S (S (D t))))
#print axioms test_A_DSSQD

theorem test_W_DSSQD (t : B) (_ht : W t) : C (D (Q (S (S (D t))))) := by
  exact node_A_D_0 (Q (S (S (D t))))
#print axioms test_W_DSSQD

theorem test_A_DSSQQ (t : B) : C (Q (Q (S (S (D t))))) := by
  exact node_A_Q_0 (Q (S (S (D t))))
#print axioms test_A_DSSQQ

theorem test_W_DSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (D t))))) := by
  exact node_A_Q_0 (Q (S (S (D t))))
#print axioms test_W_DSSQQ

theorem test_A_DSDSS (t : B) : C (S (S (D (S (D t))))) := by
  exact node_A_DSS_0 (S (D t))
#print axioms test_A_DSDSS

theorem test_W_DSDSS (t : B) (_ht : W t) : C (S (S (D (S (D t))))) := by
  exact node_A_DSS_0 (S (D t))
#print axioms test_W_DSDSS

theorem test_A_DSDSD (t : B) : C (D (S (D (S (D t))))) := by
  exact node_A_D_0 (S (D (S (D t))))
#print axioms test_A_DSDSD

theorem test_W_DSDSD (t : B) (_ht : W t) : C (D (S (D (S (D t))))) := by
  exact node_A_D_0 (S (D (S (D t))))
#print axioms test_W_DSDSD

theorem test_A_DSDSQ (t : B) : C (Q (S (D (S (D t))))) := by
  exact node_A_Q_0 (S (D (S (D t))))
#print axioms test_A_DSDSQ

theorem test_W_DSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (D t))))) := by
  exact node_A_Q_0 (S (D (S (D t))))
#print axioms test_W_DSDSQ

theorem test_A_DSDDD (t : B) : C (D (D (D (S (D t))))) := by
  exact node_A_D_0 (D (D (S (D t))))
#print axioms test_A_DSDDD

theorem test_W_DSDDD (t : B) (_ht : W t) : C (D (D (D (S (D t))))) := by
  exact node_A_D_0 (D (D (S (D t))))
#print axioms test_W_DSDDD

theorem test_A_DSDDQ (t : B) : C (Q (D (D (S (D t))))) := by
  exact node_A_Q_0 (D (D (S (D t))))
#print axioms test_A_DSDDQ

theorem test_W_DSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (D t))))) := by
  exact node_A_Q_0 (D (D (S (D t))))
#print axioms test_W_DSDDQ

theorem test_A_DSDQD (t : B) : C (D (Q (D (S (D t))))) := by
  exact node_A_D_0 (Q (D (S (D t))))
#print axioms test_A_DSDQD

theorem test_W_DSDQD (t : B) (_ht : W t) : C (D (Q (D (S (D t))))) := by
  exact node_A_D_0 (Q (D (S (D t))))
#print axioms test_W_DSDQD

theorem test_A_DSDQQ (t : B) : C (Q (Q (D (S (D t))))) := by
  exact node_A_Q_0 (Q (D (S (D t))))
#print axioms test_A_DSDQQ

theorem test_W_DSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (D t))))) := by
  exact node_A_Q_0 (Q (D (S (D t))))
#print axioms test_W_DSDQQ

theorem test_A_DSQSD (t : B) : C (D (S (Q (S (D t))))) := by
  exact node_A_D_0 (S (Q (S (D t))))
#print axioms test_A_DSQSD

theorem test_W_DSQSD (t : B) (_ht : W t) : C (D (S (Q (S (D t))))) := by
  exact node_A_D_0 (S (Q (S (D t))))
#print axioms test_W_DSQSD

theorem test_A_DSQSQ (t : B) : C (Q (S (Q (S (D t))))) := by
  exact node_A_Q_0 (S (Q (S (D t))))
#print axioms test_A_DSQSQ

theorem test_W_DSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (D t))))) := by
  exact node_A_Q_0 (S (Q (S (D t))))
#print axioms test_W_DSQSQ

theorem test_A_DSQDD (t : B) : C (D (D (Q (S (D t))))) := by
  exact node_A_D_0 (D (Q (S (D t))))
#print axioms test_A_DSQDD

theorem test_W_DSQDD (t : B) (_ht : W t) : C (D (D (Q (S (D t))))) := by
  exact node_A_D_0 (D (Q (S (D t))))
#print axioms test_W_DSQDD

theorem test_A_DSQDQ (t : B) : C (Q (D (Q (S (D t))))) := by
  exact node_A_Q_0 (D (Q (S (D t))))
#print axioms test_A_DSQDQ

theorem test_W_DSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (D t))))) := by
  exact node_A_Q_0 (D (Q (S (D t))))
#print axioms test_W_DSQDQ

theorem test_A_DSQQD (t : B) : C (D (Q (Q (S (D t))))) := by
  exact node_A_D_0 (Q (Q (S (D t))))
#print axioms test_A_DSQQD

theorem test_W_DSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (D t))))) := by
  exact node_A_D_0 (Q (Q (S (D t))))
#print axioms test_W_DSQQD

theorem test_A_DSQQQ (t : B) : C (Q (Q (Q (S (D t))))) := by
  exact node_A_Q_0 (Q (Q (S (D t))))
#print axioms test_A_DSQQQ

theorem test_W_DSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (D t))))) := by
  exact node_A_Q_0 (Q (Q (S (D t))))
#print axioms test_W_DSQQQ

theorem test_A_DDSSD (t : B) : C (D (S (S (D (D t))))) := by
  exact node_A_D_0 (S (S (D (D t))))
#print axioms test_A_DDSSD

theorem test_W_DDSSD (t : B) (_ht : W t) : C (D (S (S (D (D t))))) := by
  exact node_A_D_0 (S (S (D (D t))))
#print axioms test_W_DDSSD

theorem test_A_DDSSQ (t : B) : C (Q (S (S (D (D t))))) := by
  exact node_A_Q_0 (S (S (D (D t))))
#print axioms test_A_DDSSQ

theorem test_W_DDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (D t))))) := by
  exact node_A_Q_0 (S (S (D (D t))))
#print axioms test_W_DDSSQ

theorem test_A_DDSDD (t : B) : C (D (D (S (D (D t))))) := by
  exact node_A_D_0 (D (S (D (D t))))
#print axioms test_A_DDSDD

theorem test_W_DDSDD (t : B) (_ht : W t) : C (D (D (S (D (D t))))) := by
  exact node_A_D_0 (D (S (D (D t))))
#print axioms test_W_DDSDD

theorem test_A_DDSDQ (t : B) : C (Q (D (S (D (D t))))) := by
  exact node_A_Q_0 (D (S (D (D t))))
#print axioms test_A_DDSDQ

theorem test_W_DDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (D t))))) := by
  exact node_A_Q_0 (D (S (D (D t))))
#print axioms test_W_DDSDQ

theorem test_A_DDSQD (t : B) : C (D (Q (S (D (D t))))) := by
  exact node_A_D_0 (Q (S (D (D t))))
#print axioms test_A_DDSQD

theorem test_W_DDSQD (t : B) (_ht : W t) : C (D (Q (S (D (D t))))) := by
  exact node_A_D_0 (Q (S (D (D t))))
#print axioms test_W_DDSQD

theorem test_A_DDSQQ (t : B) : C (Q (Q (S (D (D t))))) := by
  exact node_A_Q_0 (Q (S (D (D t))))
#print axioms test_A_DDSQQ

theorem test_W_DDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (D t))))) := by
  exact node_A_Q_0 (Q (S (D (D t))))
#print axioms test_W_DDSQQ

theorem test_A_DDDSS (t : B) : C (S (S (D (D (D t))))) := by
  exact node_A_DSS_0 (D (D t))
#print axioms test_A_DDDSS

theorem test_W_DDDSS (t : B) (_ht : W t) : C (S (S (D (D (D t))))) := by
  exact node_A_DSS_0 (D (D t))
#print axioms test_W_DDDSS

theorem test_A_DDDSD (t : B) : C (D (S (D (D (D t))))) := by
  exact node_A_D_0 (S (D (D (D t))))
#print axioms test_A_DDDSD

theorem test_W_DDDSD (t : B) (_ht : W t) : C (D (S (D (D (D t))))) := by
  exact node_A_D_0 (S (D (D (D t))))
#print axioms test_W_DDDSD

theorem test_A_DDDSQ (t : B) : C (Q (S (D (D (D t))))) := by
  exact node_A_Q_0 (S (D (D (D t))))
#print axioms test_A_DDDSQ

theorem test_W_DDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (D t))))) := by
  exact node_A_Q_0 (S (D (D (D t))))
#print axioms test_W_DDDSQ

theorem test_A_DDDDD (t : B) : C (D (D (D (D (D t))))) := by
  exact node_A_D_0 (D (D (D (D t))))
#print axioms test_A_DDDDD

theorem test_W_DDDDD (t : B) (_ht : W t) : C (D (D (D (D (D t))))) := by
  exact node_A_D_0 (D (D (D (D t))))
#print axioms test_W_DDDDD

theorem test_A_DDDDQ (t : B) : C (Q (D (D (D (D t))))) := by
  exact node_A_Q_0 (D (D (D (D t))))
#print axioms test_A_DDDDQ

theorem test_W_DDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (D t))))) := by
  exact node_A_Q_0 (D (D (D (D t))))
#print axioms test_W_DDDDQ

theorem test_W_DDDQS (t : B) (ht : W t) : C (S (Q (D (D (D t))))) := by
  have h0 := sq_W_DD t ht
  exact node_W_DQS_0 (D (D t)) h0
#print axioms test_W_DDDQS

theorem test_A_DDDQD (t : B) : C (D (Q (D (D (D t))))) := by
  exact node_A_D_0 (Q (D (D (D t))))
#print axioms test_A_DDDQD

theorem test_W_DDDQD (t : B) (_ht : W t) : C (D (Q (D (D (D t))))) := by
  exact node_A_D_0 (Q (D (D (D t))))
#print axioms test_W_DDDQD

theorem test_A_DDDQQ (t : B) : C (Q (Q (D (D (D t))))) := by
  exact node_A_Q_0 (Q (D (D (D t))))
#print axioms test_A_DDDQQ

theorem test_W_DDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (D t))))) := by
  exact node_A_Q_0 (Q (D (D (D t))))
#print axioms test_W_DDDQQ

theorem test_A_DDQSD (t : B) : C (D (S (Q (D (D t))))) := by
  exact node_A_D_0 (S (Q (D (D t))))
#print axioms test_A_DDQSD

theorem test_W_DDQSD (t : B) (_ht : W t) : C (D (S (Q (D (D t))))) := by
  exact node_A_D_0 (S (Q (D (D t))))
#print axioms test_W_DDQSD

theorem test_A_DDQSQ (t : B) : C (Q (S (Q (D (D t))))) := by
  exact node_A_Q_0 (S (Q (D (D t))))
#print axioms test_A_DDQSQ

theorem test_W_DDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (D t))))) := by
  exact node_A_Q_0 (S (Q (D (D t))))
#print axioms test_W_DDQSQ

theorem test_A_DDQDD (t : B) : C (D (D (Q (D (D t))))) := by
  exact node_A_D_0 (D (Q (D (D t))))
#print axioms test_A_DDQDD

theorem test_W_DDQDD (t : B) (_ht : W t) : C (D (D (Q (D (D t))))) := by
  exact node_A_D_0 (D (Q (D (D t))))
#print axioms test_W_DDQDD

theorem test_A_DDQDQ (t : B) : C (Q (D (Q (D (D t))))) := by
  exact node_A_Q_0 (D (Q (D (D t))))
#print axioms test_A_DDQDQ

theorem test_W_DDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (D t))))) := by
  exact node_A_Q_0 (D (Q (D (D t))))
#print axioms test_W_DDQDQ

theorem test_A_DDQQD (t : B) : C (D (Q (Q (D (D t))))) := by
  exact node_A_D_0 (Q (Q (D (D t))))
#print axioms test_A_DDQQD

theorem test_W_DDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (D t))))) := by
  exact node_A_D_0 (Q (Q (D (D t))))
#print axioms test_W_DDQQD

theorem test_A_DDQQQ (t : B) : C (Q (Q (Q (D (D t))))) := by
  exact node_A_Q_0 (Q (Q (D (D t))))
#print axioms test_A_DDQQQ

theorem test_W_DDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (D t))))) := by
  exact node_A_Q_0 (Q (Q (D (D t))))
#print axioms test_W_DDQQQ

theorem test_A_DQSSD (t : B) : C (D (S (S (Q (D t))))) := by
  exact node_A_D_0 (S (S (Q (D t))))
#print axioms test_A_DQSSD

theorem test_W_DQSSD (t : B) (_ht : W t) : C (D (S (S (Q (D t))))) := by
  exact node_A_D_0 (S (S (Q (D t))))
#print axioms test_W_DQSSD

theorem test_A_DQSSQ (t : B) : C (Q (S (S (Q (D t))))) := by
  exact node_A_Q_0 (S (S (Q (D t))))
#print axioms test_A_DQSSQ

theorem test_W_DQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (D t))))) := by
  exact node_A_Q_0 (S (S (Q (D t))))
#print axioms test_W_DQSSQ

theorem test_A_DQSDD (t : B) : C (D (D (S (Q (D t))))) := by
  exact node_A_D_0 (D (S (Q (D t))))
#print axioms test_A_DQSDD

theorem test_W_DQSDD (t : B) (_ht : W t) : C (D (D (S (Q (D t))))) := by
  exact node_A_D_0 (D (S (Q (D t))))
#print axioms test_W_DQSDD

theorem test_A_DQSDQ (t : B) : C (Q (D (S (Q (D t))))) := by
  exact node_A_Q_0 (D (S (Q (D t))))
#print axioms test_A_DQSDQ

theorem test_W_DQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (D t))))) := by
  exact node_A_Q_0 (D (S (Q (D t))))
#print axioms test_W_DQSDQ

theorem test_A_DQSQD (t : B) : C (D (Q (S (Q (D t))))) := by
  exact node_A_D_0 (Q (S (Q (D t))))
#print axioms test_A_DQSQD

theorem test_W_DQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (D t))))) := by
  exact node_A_D_0 (Q (S (Q (D t))))
#print axioms test_W_DQSQD

theorem test_A_DQSQQ (t : B) : C (Q (Q (S (Q (D t))))) := by
  exact node_A_Q_0 (Q (S (Q (D t))))
#print axioms test_A_DQSQQ

theorem test_W_DQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (D t))))) := by
  exact node_A_Q_0 (Q (S (Q (D t))))
#print axioms test_W_DQSQQ

theorem test_A_DQDSS (t : B) : C (S (S (D (Q (D t))))) := by
  exact node_A_DSS_0 (Q (D t))
#print axioms test_A_DQDSS

theorem test_W_DQDSS (t : B) (_ht : W t) : C (S (S (D (Q (D t))))) := by
  exact node_A_DSS_0 (Q (D t))
#print axioms test_W_DQDSS

theorem test_A_DQDSD (t : B) : C (D (S (D (Q (D t))))) := by
  exact node_A_D_0 (S (D (Q (D t))))
#print axioms test_A_DQDSD

theorem test_W_DQDSD (t : B) (_ht : W t) : C (D (S (D (Q (D t))))) := by
  exact node_A_D_0 (S (D (Q (D t))))
#print axioms test_W_DQDSD

theorem test_A_DQDSQ (t : B) : C (Q (S (D (Q (D t))))) := by
  exact node_A_Q_0 (S (D (Q (D t))))
#print axioms test_A_DQDSQ

theorem test_W_DQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (D t))))) := by
  exact node_A_Q_0 (S (D (Q (D t))))
#print axioms test_W_DQDSQ

theorem test_A_DQDDD (t : B) : C (D (D (D (Q (D t))))) := by
  exact node_A_D_0 (D (D (Q (D t))))
#print axioms test_A_DQDDD

theorem test_W_DQDDD (t : B) (_ht : W t) : C (D (D (D (Q (D t))))) := by
  exact node_A_D_0 (D (D (Q (D t))))
#print axioms test_W_DQDDD

theorem test_A_DQDDQ (t : B) : C (Q (D (D (Q (D t))))) := by
  exact node_A_Q_0 (D (D (Q (D t))))
#print axioms test_A_DQDDQ

theorem test_W_DQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (D t))))) := by
  exact node_A_Q_0 (D (D (Q (D t))))
#print axioms test_W_DQDDQ

theorem test_A_DQDQS (t : B) : C (S (Q (D (Q (D t))))) := by
  have h0 := sq_A_Q (D t)
  exact node_W_DQS_0 (Q (D t)) h0
#print axioms test_A_DQDQS

theorem test_W_DQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (D t))))) := by
  have h0 := sq_A_Q (D t)
  exact node_W_DQS_0 (Q (D t)) h0
#print axioms test_W_DQDQS

theorem test_A_DQDQD (t : B) : C (D (Q (D (Q (D t))))) := by
  exact node_A_D_0 (Q (D (Q (D t))))
#print axioms test_A_DQDQD

theorem test_W_DQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (D t))))) := by
  exact node_A_D_0 (Q (D (Q (D t))))
#print axioms test_W_DQDQD

theorem test_A_DQDQQ (t : B) : C (Q (Q (D (Q (D t))))) := by
  exact node_A_Q_0 (Q (D (Q (D t))))
#print axioms test_A_DQDQQ

theorem test_W_DQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (D t))))) := by
  exact node_A_Q_0 (Q (D (Q (D t))))
#print axioms test_W_DQDQQ

theorem test_A_DQQSD (t : B) : C (D (S (Q (Q (D t))))) := by
  exact node_A_D_0 (S (Q (Q (D t))))
#print axioms test_A_DQQSD

theorem test_W_DQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (D t))))) := by
  exact node_A_D_0 (S (Q (Q (D t))))
#print axioms test_W_DQQSD

theorem test_A_DQQSQ (t : B) : C (Q (S (Q (Q (D t))))) := by
  exact node_A_Q_0 (S (Q (Q (D t))))
#print axioms test_A_DQQSQ

theorem test_W_DQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (D t))))) := by
  exact node_A_Q_0 (S (Q (Q (D t))))
#print axioms test_W_DQQSQ

theorem test_A_DQQDD (t : B) : C (D (D (Q (Q (D t))))) := by
  exact node_A_D_0 (D (Q (Q (D t))))
#print axioms test_A_DQQDD

theorem test_W_DQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (D t))))) := by
  exact node_A_D_0 (D (Q (Q (D t))))
#print axioms test_W_DQQDD

theorem test_A_DQQDQ (t : B) : C (Q (D (Q (Q (D t))))) := by
  exact node_A_Q_0 (D (Q (Q (D t))))
#print axioms test_A_DQQDQ

theorem test_W_DQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (D t))))) := by
  exact node_A_Q_0 (D (Q (Q (D t))))
#print axioms test_W_DQQDQ

theorem test_A_DQQQD (t : B) : C (D (Q (Q (Q (D t))))) := by
  exact node_A_D_0 (Q (Q (Q (D t))))
#print axioms test_A_DQQQD

theorem test_W_DQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (D t))))) := by
  exact node_A_D_0 (Q (Q (Q (D t))))
#print axioms test_W_DQQQD

theorem test_A_DQQQQ (t : B) : C (Q (Q (Q (Q (D t))))) := by
  exact node_A_Q_0 (Q (Q (Q (D t))))
#print axioms test_A_DQQQQ

theorem test_W_DQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (D t))))) := by
  exact node_A_Q_0 (Q (Q (Q (D t))))
#print axioms test_W_DQQQQ

theorem test_A_DSSSSD (t : B) : C (D (S (S (S (S (D t)))))) := by
  exact node_A_D_0 (S (S (S (S (D t)))))
#print axioms test_A_DSSSSD

theorem test_W_DSSSSD (t : B) (_ht : W t) : C (D (S (S (S (S (D t)))))) := by
  exact node_A_D_0 (S (S (S (S (D t)))))
#print axioms test_W_DSSSSD

theorem test_A_DSSSSQ (t : B) : C (Q (S (S (S (S (D t)))))) := by
  exact node_A_Q_0 (S (S (S (S (D t)))))
#print axioms test_A_DSSSSQ

theorem test_W_DSSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (S (D t)))))) := by
  exact node_A_Q_0 (S (S (S (S (D t)))))
#print axioms test_W_DSSSSQ

theorem test_A_DSSSDD (t : B) : C (D (D (S (S (S (D t)))))) := by
  exact node_A_D_0 (D (S (S (S (D t)))))
#print axioms test_A_DSSSDD

theorem test_W_DSSSDD (t : B) (_ht : W t) : C (D (D (S (S (S (D t)))))) := by
  exact node_A_D_0 (D (S (S (S (D t)))))
#print axioms test_W_DSSSDD

theorem test_A_DSSSDQ (t : B) : C (Q (D (S (S (S (D t)))))) := by
  exact node_A_Q_0 (D (S (S (S (D t)))))
#print axioms test_A_DSSSDQ

theorem test_W_DSSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (S (D t)))))) := by
  exact node_A_Q_0 (D (S (S (S (D t)))))
#print axioms test_W_DSSSDQ

theorem test_A_DSSSQD (t : B) : C (D (Q (S (S (S (D t)))))) := by
  exact node_A_D_0 (Q (S (S (S (D t)))))
#print axioms test_A_DSSSQD

theorem test_W_DSSSQD (t : B) (_ht : W t) : C (D (Q (S (S (S (D t)))))) := by
  exact node_A_D_0 (Q (S (S (S (D t)))))
#print axioms test_W_DSSSQD

theorem test_A_DSSSQQ (t : B) : C (Q (Q (S (S (S (D t)))))) := by
  exact node_A_Q_0 (Q (S (S (S (D t)))))
#print axioms test_A_DSSSQQ

theorem test_W_DSSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (S (D t)))))) := by
  exact node_A_Q_0 (Q (S (S (S (D t)))))
#print axioms test_W_DSSSQQ

theorem test_A_DSSDSS (t : B) : C (S (S (D (S (S (D t)))))) := by
  exact node_A_DSS_0 (S (S (D t)))
#print axioms test_A_DSSDSS

theorem test_W_DSSDSS (t : B) (_ht : W t) : C (S (S (D (S (S (D t)))))) := by
  exact node_A_DSS_0 (S (S (D t)))
#print axioms test_W_DSSDSS

theorem test_A_DSSDSD (t : B) : C (D (S (D (S (S (D t)))))) := by
  exact node_A_D_0 (S (D (S (S (D t)))))
#print axioms test_A_DSSDSD

theorem test_W_DSSDSD (t : B) (_ht : W t) : C (D (S (D (S (S (D t)))))) := by
  exact node_A_D_0 (S (D (S (S (D t)))))
#print axioms test_W_DSSDSD

theorem test_A_DSSDSQ (t : B) : C (Q (S (D (S (S (D t)))))) := by
  exact node_A_Q_0 (S (D (S (S (D t)))))
#print axioms test_A_DSSDSQ

theorem test_W_DSSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (S (D t)))))) := by
  exact node_A_Q_0 (S (D (S (S (D t)))))
#print axioms test_W_DSSDSQ

theorem test_A_DSSDDD (t : B) : C (D (D (D (S (S (D t)))))) := by
  exact node_A_D_0 (D (D (S (S (D t)))))
#print axioms test_A_DSSDDD

theorem test_W_DSSDDD (t : B) (_ht : W t) : C (D (D (D (S (S (D t)))))) := by
  exact node_A_D_0 (D (D (S (S (D t)))))
#print axioms test_W_DSSDDD

theorem test_A_DSSDDQ (t : B) : C (Q (D (D (S (S (D t)))))) := by
  exact node_A_Q_0 (D (D (S (S (D t)))))
#print axioms test_A_DSSDDQ

theorem test_W_DSSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (S (D t)))))) := by
  exact node_A_Q_0 (D (D (S (S (D t)))))
#print axioms test_W_DSSDDQ

theorem test_A_DSSDQD (t : B) : C (D (Q (D (S (S (D t)))))) := by
  exact node_A_D_0 (Q (D (S (S (D t)))))
#print axioms test_A_DSSDQD

theorem test_W_DSSDQD (t : B) (_ht : W t) : C (D (Q (D (S (S (D t)))))) := by
  exact node_A_D_0 (Q (D (S (S (D t)))))
#print axioms test_W_DSSDQD

theorem test_A_DSSDQQ (t : B) : C (Q (Q (D (S (S (D t)))))) := by
  exact node_A_Q_0 (Q (D (S (S (D t)))))
#print axioms test_A_DSSDQQ

theorem test_W_DSSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (S (D t)))))) := by
  exact node_A_Q_0 (Q (D (S (S (D t)))))
#print axioms test_W_DSSDQQ

theorem test_A_DSSQSD (t : B) : C (D (S (Q (S (S (D t)))))) := by
  exact node_A_D_0 (S (Q (S (S (D t)))))
#print axioms test_A_DSSQSD

theorem test_W_DSSQSD (t : B) (_ht : W t) : C (D (S (Q (S (S (D t)))))) := by
  exact node_A_D_0 (S (Q (S (S (D t)))))
#print axioms test_W_DSSQSD

theorem test_A_DSSQSQ (t : B) : C (Q (S (Q (S (S (D t)))))) := by
  exact node_A_Q_0 (S (Q (S (S (D t)))))
#print axioms test_A_DSSQSQ

theorem test_W_DSSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (S (D t)))))) := by
  exact node_A_Q_0 (S (Q (S (S (D t)))))
#print axioms test_W_DSSQSQ

theorem test_A_DSSQDD (t : B) : C (D (D (Q (S (S (D t)))))) := by
  exact node_A_D_0 (D (Q (S (S (D t)))))
#print axioms test_A_DSSQDD

theorem test_W_DSSQDD (t : B) (_ht : W t) : C (D (D (Q (S (S (D t)))))) := by
  exact node_A_D_0 (D (Q (S (S (D t)))))
#print axioms test_W_DSSQDD

theorem test_A_DSSQDQ (t : B) : C (Q (D (Q (S (S (D t)))))) := by
  exact node_A_Q_0 (D (Q (S (S (D t)))))
#print axioms test_A_DSSQDQ

theorem test_W_DSSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (S (D t)))))) := by
  exact node_A_Q_0 (D (Q (S (S (D t)))))
#print axioms test_W_DSSQDQ

theorem test_A_DSSQQD (t : B) : C (D (Q (Q (S (S (D t)))))) := by
  exact node_A_D_0 (Q (Q (S (S (D t)))))
#print axioms test_A_DSSQQD

theorem test_W_DSSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (S (D t)))))) := by
  exact node_A_D_0 (Q (Q (S (S (D t)))))
#print axioms test_W_DSSQQD

theorem test_A_DSSQQQ (t : B) : C (Q (Q (Q (S (S (D t)))))) := by
  exact node_A_Q_0 (Q (Q (S (S (D t)))))
#print axioms test_A_DSSQQQ

theorem test_W_DSSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (S (D t)))))) := by
  exact node_A_Q_0 (Q (Q (S (S (D t)))))
#print axioms test_W_DSSQQQ

theorem test_A_DSDSSD (t : B) : C (D (S (S (D (S (D t)))))) := by
  exact node_A_D_0 (S (S (D (S (D t)))))
#print axioms test_A_DSDSSD

theorem test_W_DSDSSD (t : B) (_ht : W t) : C (D (S (S (D (S (D t)))))) := by
  exact node_A_D_0 (S (S (D (S (D t)))))
#print axioms test_W_DSDSSD

theorem test_A_DSDSSQ (t : B) : C (Q (S (S (D (S (D t)))))) := by
  exact node_A_Q_0 (S (S (D (S (D t)))))
#print axioms test_A_DSDSSQ

theorem test_W_DSDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (S (D t)))))) := by
  exact node_A_Q_0 (S (S (D (S (D t)))))
#print axioms test_W_DSDSSQ

theorem test_A_DSDSDD (t : B) : C (D (D (S (D (S (D t)))))) := by
  exact node_A_D_0 (D (S (D (S (D t)))))
#print axioms test_A_DSDSDD

theorem test_W_DSDSDD (t : B) (_ht : W t) : C (D (D (S (D (S (D t)))))) := by
  exact node_A_D_0 (D (S (D (S (D t)))))
#print axioms test_W_DSDSDD

theorem test_A_DSDSDQ (t : B) : C (Q (D (S (D (S (D t)))))) := by
  exact node_A_Q_0 (D (S (D (S (D t)))))
#print axioms test_A_DSDSDQ

theorem test_W_DSDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (S (D t)))))) := by
  exact node_A_Q_0 (D (S (D (S (D t)))))
#print axioms test_W_DSDSDQ

theorem test_A_DSDSQD (t : B) : C (D (Q (S (D (S (D t)))))) := by
  exact node_A_D_0 (Q (S (D (S (D t)))))
#print axioms test_A_DSDSQD

theorem test_W_DSDSQD (t : B) (_ht : W t) : C (D (Q (S (D (S (D t)))))) := by
  exact node_A_D_0 (Q (S (D (S (D t)))))
#print axioms test_W_DSDSQD

theorem test_A_DSDSQQ (t : B) : C (Q (Q (S (D (S (D t)))))) := by
  exact node_A_Q_0 (Q (S (D (S (D t)))))
#print axioms test_A_DSDSQQ

theorem test_W_DSDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (S (D t)))))) := by
  exact node_A_Q_0 (Q (S (D (S (D t)))))
#print axioms test_W_DSDSQQ

theorem test_A_DSDDSS (t : B) : C (S (S (D (D (S (D t)))))) := by
  exact node_A_DSS_0 (D (S (D t)))
#print axioms test_A_DSDDSS

theorem test_W_DSDDSS (t : B) (_ht : W t) : C (S (S (D (D (S (D t)))))) := by
  exact node_A_DSS_0 (D (S (D t)))
#print axioms test_W_DSDDSS

theorem test_A_DSDDSD (t : B) : C (D (S (D (D (S (D t)))))) := by
  exact node_A_D_0 (S (D (D (S (D t)))))
#print axioms test_A_DSDDSD

theorem test_W_DSDDSD (t : B) (_ht : W t) : C (D (S (D (D (S (D t)))))) := by
  exact node_A_D_0 (S (D (D (S (D t)))))
#print axioms test_W_DSDDSD

theorem test_A_DSDDSQ (t : B) : C (Q (S (D (D (S (D t)))))) := by
  exact node_A_Q_0 (S (D (D (S (D t)))))
#print axioms test_A_DSDDSQ

theorem test_W_DSDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (S (D t)))))) := by
  exact node_A_Q_0 (S (D (D (S (D t)))))
#print axioms test_W_DSDDSQ

theorem test_A_DSDDDD (t : B) : C (D (D (D (D (S (D t)))))) := by
  exact node_A_D_0 (D (D (D (S (D t)))))
#print axioms test_A_DSDDDD

theorem test_W_DSDDDD (t : B) (_ht : W t) : C (D (D (D (D (S (D t)))))) := by
  exact node_A_D_0 (D (D (D (S (D t)))))
#print axioms test_W_DSDDDD

theorem test_A_DSDDDQ (t : B) : C (Q (D (D (D (S (D t)))))) := by
  exact node_A_Q_0 (D (D (D (S (D t)))))
#print axioms test_A_DSDDDQ

theorem test_W_DSDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (S (D t)))))) := by
  exact node_A_Q_0 (D (D (D (S (D t)))))
#print axioms test_W_DSDDDQ

theorem test_A_DSDDQD (t : B) : C (D (Q (D (D (S (D t)))))) := by
  exact node_A_D_0 (Q (D (D (S (D t)))))
#print axioms test_A_DSDDQD

theorem test_W_DSDDQD (t : B) (_ht : W t) : C (D (Q (D (D (S (D t)))))) := by
  exact node_A_D_0 (Q (D (D (S (D t)))))
#print axioms test_W_DSDDQD

theorem test_A_DSDDQQ (t : B) : C (Q (Q (D (D (S (D t)))))) := by
  exact node_A_Q_0 (Q (D (D (S (D t)))))
#print axioms test_A_DSDDQQ

theorem test_W_DSDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (S (D t)))))) := by
  exact node_A_Q_0 (Q (D (D (S (D t)))))
#print axioms test_W_DSDDQQ

theorem test_A_DSDQSD (t : B) : C (D (S (Q (D (S (D t)))))) := by
  exact node_A_D_0 (S (Q (D (S (D t)))))
#print axioms test_A_DSDQSD

theorem test_W_DSDQSD (t : B) (_ht : W t) : C (D (S (Q (D (S (D t)))))) := by
  exact node_A_D_0 (S (Q (D (S (D t)))))
#print axioms test_W_DSDQSD

theorem test_A_DSDQSQ (t : B) : C (Q (S (Q (D (S (D t)))))) := by
  exact node_A_Q_0 (S (Q (D (S (D t)))))
#print axioms test_A_DSDQSQ

theorem test_W_DSDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (S (D t)))))) := by
  exact node_A_Q_0 (S (Q (D (S (D t)))))
#print axioms test_W_DSDQSQ

theorem test_A_DSDQDD (t : B) : C (D (D (Q (D (S (D t)))))) := by
  exact node_A_D_0 (D (Q (D (S (D t)))))
#print axioms test_A_DSDQDD

theorem test_W_DSDQDD (t : B) (_ht : W t) : C (D (D (Q (D (S (D t)))))) := by
  exact node_A_D_0 (D (Q (D (S (D t)))))
#print axioms test_W_DSDQDD

theorem test_A_DSDQDQ (t : B) : C (Q (D (Q (D (S (D t)))))) := by
  exact node_A_Q_0 (D (Q (D (S (D t)))))
#print axioms test_A_DSDQDQ

theorem test_W_DSDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (S (D t)))))) := by
  exact node_A_Q_0 (D (Q (D (S (D t)))))
#print axioms test_W_DSDQDQ

theorem test_A_DSDQQD (t : B) : C (D (Q (Q (D (S (D t)))))) := by
  exact node_A_D_0 (Q (Q (D (S (D t)))))
#print axioms test_A_DSDQQD

theorem test_W_DSDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (S (D t)))))) := by
  exact node_A_D_0 (Q (Q (D (S (D t)))))
#print axioms test_W_DSDQQD

theorem test_A_DSDQQQ (t : B) : C (Q (Q (Q (D (S (D t)))))) := by
  exact node_A_Q_0 (Q (Q (D (S (D t)))))
#print axioms test_A_DSDQQQ

theorem test_W_DSDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (S (D t)))))) := by
  exact node_A_Q_0 (Q (Q (D (S (D t)))))
#print axioms test_W_DSDQQQ

theorem test_A_DSQSSD (t : B) : C (D (S (S (Q (S (D t)))))) := by
  exact node_A_D_0 (S (S (Q (S (D t)))))
#print axioms test_A_DSQSSD

theorem test_W_DSQSSD (t : B) (_ht : W t) : C (D (S (S (Q (S (D t)))))) := by
  exact node_A_D_0 (S (S (Q (S (D t)))))
#print axioms test_W_DSQSSD

theorem test_A_DSQSSQ (t : B) : C (Q (S (S (Q (S (D t)))))) := by
  exact node_A_Q_0 (S (S (Q (S (D t)))))
#print axioms test_A_DSQSSQ

theorem test_W_DSQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (S (D t)))))) := by
  exact node_A_Q_0 (S (S (Q (S (D t)))))
#print axioms test_W_DSQSSQ

theorem test_A_DSQSDD (t : B) : C (D (D (S (Q (S (D t)))))) := by
  exact node_A_D_0 (D (S (Q (S (D t)))))
#print axioms test_A_DSQSDD

theorem test_W_DSQSDD (t : B) (_ht : W t) : C (D (D (S (Q (S (D t)))))) := by
  exact node_A_D_0 (D (S (Q (S (D t)))))
#print axioms test_W_DSQSDD

theorem test_A_DSQSDQ (t : B) : C (Q (D (S (Q (S (D t)))))) := by
  exact node_A_Q_0 (D (S (Q (S (D t)))))
#print axioms test_A_DSQSDQ

theorem test_W_DSQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (S (D t)))))) := by
  exact node_A_Q_0 (D (S (Q (S (D t)))))
#print axioms test_W_DSQSDQ

theorem test_A_DSQSQD (t : B) : C (D (Q (S (Q (S (D t)))))) := by
  exact node_A_D_0 (Q (S (Q (S (D t)))))
#print axioms test_A_DSQSQD

theorem test_W_DSQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (S (D t)))))) := by
  exact node_A_D_0 (Q (S (Q (S (D t)))))
#print axioms test_W_DSQSQD

theorem test_A_DSQSQQ (t : B) : C (Q (Q (S (Q (S (D t)))))) := by
  exact node_A_Q_0 (Q (S (Q (S (D t)))))
#print axioms test_A_DSQSQQ

theorem test_W_DSQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (S (D t)))))) := by
  exact node_A_Q_0 (Q (S (Q (S (D t)))))
#print axioms test_W_DSQSQQ

theorem test_A_DSQDSS (t : B) : C (S (S (D (Q (S (D t)))))) := by
  exact node_A_DSS_0 (Q (S (D t)))
#print axioms test_A_DSQDSS

theorem test_W_DSQDSS (t : B) (_ht : W t) : C (S (S (D (Q (S (D t)))))) := by
  exact node_A_DSS_0 (Q (S (D t)))
#print axioms test_W_DSQDSS

theorem test_A_DSQDSD (t : B) : C (D (S (D (Q (S (D t)))))) := by
  exact node_A_D_0 (S (D (Q (S (D t)))))
#print axioms test_A_DSQDSD

theorem test_W_DSQDSD (t : B) (_ht : W t) : C (D (S (D (Q (S (D t)))))) := by
  exact node_A_D_0 (S (D (Q (S (D t)))))
#print axioms test_W_DSQDSD

theorem test_A_DSQDSQ (t : B) : C (Q (S (D (Q (S (D t)))))) := by
  exact node_A_Q_0 (S (D (Q (S (D t)))))
#print axioms test_A_DSQDSQ

theorem test_W_DSQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (S (D t)))))) := by
  exact node_A_Q_0 (S (D (Q (S (D t)))))
#print axioms test_W_DSQDSQ

theorem test_A_DSQDDD (t : B) : C (D (D (D (Q (S (D t)))))) := by
  exact node_A_D_0 (D (D (Q (S (D t)))))
#print axioms test_A_DSQDDD

theorem test_W_DSQDDD (t : B) (_ht : W t) : C (D (D (D (Q (S (D t)))))) := by
  exact node_A_D_0 (D (D (Q (S (D t)))))
#print axioms test_W_DSQDDD

theorem test_A_DSQDDQ (t : B) : C (Q (D (D (Q (S (D t)))))) := by
  exact node_A_Q_0 (D (D (Q (S (D t)))))
#print axioms test_A_DSQDDQ

theorem test_W_DSQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (S (D t)))))) := by
  exact node_A_Q_0 (D (D (Q (S (D t)))))
#print axioms test_W_DSQDDQ

theorem test_A_DSQDQS (t : B) : C (S (Q (D (Q (S (D t)))))) := by
  have h0 := sq_A_Q (S (D t))
  exact node_W_DQS_0 (Q (S (D t))) h0
#print axioms test_A_DSQDQS

theorem test_W_DSQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (S (D t)))))) := by
  have h0 := sq_A_Q (S (D t))
  exact node_W_DQS_0 (Q (S (D t))) h0
#print axioms test_W_DSQDQS

theorem test_A_DSQDQD (t : B) : C (D (Q (D (Q (S (D t)))))) := by
  exact node_A_D_0 (Q (D (Q (S (D t)))))
#print axioms test_A_DSQDQD

theorem test_W_DSQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (S (D t)))))) := by
  exact node_A_D_0 (Q (D (Q (S (D t)))))
#print axioms test_W_DSQDQD

theorem test_A_DSQDQQ (t : B) : C (Q (Q (D (Q (S (D t)))))) := by
  exact node_A_Q_0 (Q (D (Q (S (D t)))))
#print axioms test_A_DSQDQQ

theorem test_W_DSQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (S (D t)))))) := by
  exact node_A_Q_0 (Q (D (Q (S (D t)))))
#print axioms test_W_DSQDQQ

theorem test_A_DSQQSD (t : B) : C (D (S (Q (Q (S (D t)))))) := by
  exact node_A_D_0 (S (Q (Q (S (D t)))))
#print axioms test_A_DSQQSD

theorem test_W_DSQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (S (D t)))))) := by
  exact node_A_D_0 (S (Q (Q (S (D t)))))
#print axioms test_W_DSQQSD

theorem test_A_DSQQSQ (t : B) : C (Q (S (Q (Q (S (D t)))))) := by
  exact node_A_Q_0 (S (Q (Q (S (D t)))))
#print axioms test_A_DSQQSQ

theorem test_W_DSQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (S (D t)))))) := by
  exact node_A_Q_0 (S (Q (Q (S (D t)))))
#print axioms test_W_DSQQSQ

theorem test_A_DSQQDD (t : B) : C (D (D (Q (Q (S (D t)))))) := by
  exact node_A_D_0 (D (Q (Q (S (D t)))))
#print axioms test_A_DSQQDD

theorem test_W_DSQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (S (D t)))))) := by
  exact node_A_D_0 (D (Q (Q (S (D t)))))
#print axioms test_W_DSQQDD

theorem test_A_DSQQDQ (t : B) : C (Q (D (Q (Q (S (D t)))))) := by
  exact node_A_Q_0 (D (Q (Q (S (D t)))))
#print axioms test_A_DSQQDQ

theorem test_W_DSQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (S (D t)))))) := by
  exact node_A_Q_0 (D (Q (Q (S (D t)))))
#print axioms test_W_DSQQDQ

theorem test_A_DSQQQD (t : B) : C (D (Q (Q (Q (S (D t)))))) := by
  exact node_A_D_0 (Q (Q (Q (S (D t)))))
#print axioms test_A_DSQQQD

theorem test_W_DSQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (S (D t)))))) := by
  exact node_A_D_0 (Q (Q (Q (S (D t)))))
#print axioms test_W_DSQQQD

theorem test_A_DSQQQQ (t : B) : C (Q (Q (Q (Q (S (D t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (S (D t)))))
#print axioms test_A_DSQQQQ

theorem test_W_DSQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (S (D t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (S (D t)))))
#print axioms test_W_DSQQQQ

theorem test_A_DDSSSD (t : B) : C (D (S (S (S (D (D t)))))) := by
  exact node_A_D_0 (S (S (S (D (D t)))))
#print axioms test_A_DDSSSD

theorem test_W_DDSSSD (t : B) (_ht : W t) : C (D (S (S (S (D (D t)))))) := by
  exact node_A_D_0 (S (S (S (D (D t)))))
#print axioms test_W_DDSSSD

theorem test_A_DDSSSQ (t : B) : C (Q (S (S (S (D (D t)))))) := by
  exact node_A_Q_0 (S (S (S (D (D t)))))
#print axioms test_A_DDSSSQ

theorem test_W_DDSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (D (D t)))))) := by
  exact node_A_Q_0 (S (S (S (D (D t)))))
#print axioms test_W_DDSSSQ

theorem test_A_DDSSDD (t : B) : C (D (D (S (S (D (D t)))))) := by
  exact node_A_D_0 (D (S (S (D (D t)))))
#print axioms test_A_DDSSDD

theorem test_W_DDSSDD (t : B) (_ht : W t) : C (D (D (S (S (D (D t)))))) := by
  exact node_A_D_0 (D (S (S (D (D t)))))
#print axioms test_W_DDSSDD

theorem test_A_DDSSDQ (t : B) : C (Q (D (S (S (D (D t)))))) := by
  exact node_A_Q_0 (D (S (S (D (D t)))))
#print axioms test_A_DDSSDQ

theorem test_W_DDSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (D (D t)))))) := by
  exact node_A_Q_0 (D (S (S (D (D t)))))
#print axioms test_W_DDSSDQ

theorem test_A_DDSSQD (t : B) : C (D (Q (S (S (D (D t)))))) := by
  exact node_A_D_0 (Q (S (S (D (D t)))))
#print axioms test_A_DDSSQD

theorem test_W_DDSSQD (t : B) (_ht : W t) : C (D (Q (S (S (D (D t)))))) := by
  exact node_A_D_0 (Q (S (S (D (D t)))))
#print axioms test_W_DDSSQD

theorem test_A_DDSSQQ (t : B) : C (Q (Q (S (S (D (D t)))))) := by
  exact node_A_Q_0 (Q (S (S (D (D t)))))
#print axioms test_A_DDSSQQ

theorem test_W_DDSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (D (D t)))))) := by
  exact node_A_Q_0 (Q (S (S (D (D t)))))
#print axioms test_W_DDSSQQ

theorem test_A_DDSDSS (t : B) : C (S (S (D (S (D (D t)))))) := by
  exact node_A_DSS_0 (S (D (D t)))
#print axioms test_A_DDSDSS

theorem test_W_DDSDSS (t : B) (_ht : W t) : C (S (S (D (S (D (D t)))))) := by
  exact node_A_DSS_0 (S (D (D t)))
#print axioms test_W_DDSDSS

theorem test_A_DDSDSD (t : B) : C (D (S (D (S (D (D t)))))) := by
  exact node_A_D_0 (S (D (S (D (D t)))))
#print axioms test_A_DDSDSD

theorem test_W_DDSDSD (t : B) (_ht : W t) : C (D (S (D (S (D (D t)))))) := by
  exact node_A_D_0 (S (D (S (D (D t)))))
#print axioms test_W_DDSDSD

theorem test_A_DDSDSQ (t : B) : C (Q (S (D (S (D (D t)))))) := by
  exact node_A_Q_0 (S (D (S (D (D t)))))
#print axioms test_A_DDSDSQ

theorem test_W_DDSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (D (D t)))))) := by
  exact node_A_Q_0 (S (D (S (D (D t)))))
#print axioms test_W_DDSDSQ

theorem test_A_DDSDDD (t : B) : C (D (D (D (S (D (D t)))))) := by
  exact node_A_D_0 (D (D (S (D (D t)))))
#print axioms test_A_DDSDDD

theorem test_W_DDSDDD (t : B) (_ht : W t) : C (D (D (D (S (D (D t)))))) := by
  exact node_A_D_0 (D (D (S (D (D t)))))
#print axioms test_W_DDSDDD

theorem test_A_DDSDDQ (t : B) : C (Q (D (D (S (D (D t)))))) := by
  exact node_A_Q_0 (D (D (S (D (D t)))))
#print axioms test_A_DDSDDQ

theorem test_W_DDSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (D (D t)))))) := by
  exact node_A_Q_0 (D (D (S (D (D t)))))
#print axioms test_W_DDSDDQ

theorem test_A_DDSDQD (t : B) : C (D (Q (D (S (D (D t)))))) := by
  exact node_A_D_0 (Q (D (S (D (D t)))))
#print axioms test_A_DDSDQD

theorem test_W_DDSDQD (t : B) (_ht : W t) : C (D (Q (D (S (D (D t)))))) := by
  exact node_A_D_0 (Q (D (S (D (D t)))))
#print axioms test_W_DDSDQD

theorem test_A_DDSDQQ (t : B) : C (Q (Q (D (S (D (D t)))))) := by
  exact node_A_Q_0 (Q (D (S (D (D t)))))
#print axioms test_A_DDSDQQ

theorem test_W_DDSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (D (D t)))))) := by
  exact node_A_Q_0 (Q (D (S (D (D t)))))
#print axioms test_W_DDSDQQ

theorem test_A_DDSQSD (t : B) : C (D (S (Q (S (D (D t)))))) := by
  exact node_A_D_0 (S (Q (S (D (D t)))))
#print axioms test_A_DDSQSD

theorem test_W_DDSQSD (t : B) (_ht : W t) : C (D (S (Q (S (D (D t)))))) := by
  exact node_A_D_0 (S (Q (S (D (D t)))))
#print axioms test_W_DDSQSD

theorem test_A_DDSQSQ (t : B) : C (Q (S (Q (S (D (D t)))))) := by
  exact node_A_Q_0 (S (Q (S (D (D t)))))
#print axioms test_A_DDSQSQ

theorem test_W_DDSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (D (D t)))))) := by
  exact node_A_Q_0 (S (Q (S (D (D t)))))
#print axioms test_W_DDSQSQ

theorem test_A_DDSQDD (t : B) : C (D (D (Q (S (D (D t)))))) := by
  exact node_A_D_0 (D (Q (S (D (D t)))))
#print axioms test_A_DDSQDD

theorem test_W_DDSQDD (t : B) (_ht : W t) : C (D (D (Q (S (D (D t)))))) := by
  exact node_A_D_0 (D (Q (S (D (D t)))))
#print axioms test_W_DDSQDD

theorem test_A_DDSQDQ (t : B) : C (Q (D (Q (S (D (D t)))))) := by
  exact node_A_Q_0 (D (Q (S (D (D t)))))
#print axioms test_A_DDSQDQ

theorem test_W_DDSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (D (D t)))))) := by
  exact node_A_Q_0 (D (Q (S (D (D t)))))
#print axioms test_W_DDSQDQ

theorem test_A_DDSQQD (t : B) : C (D (Q (Q (S (D (D t)))))) := by
  exact node_A_D_0 (Q (Q (S (D (D t)))))
#print axioms test_A_DDSQQD

theorem test_W_DDSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (D (D t)))))) := by
  exact node_A_D_0 (Q (Q (S (D (D t)))))
#print axioms test_W_DDSQQD

theorem test_A_DDSQQQ (t : B) : C (Q (Q (Q (S (D (D t)))))) := by
  exact node_A_Q_0 (Q (Q (S (D (D t)))))
#print axioms test_A_DDSQQQ

theorem test_W_DDSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (D (D t)))))) := by
  exact node_A_Q_0 (Q (Q (S (D (D t)))))
#print axioms test_W_DDSQQQ

theorem test_A_DDDSSD (t : B) : C (D (S (S (D (D (D t)))))) := by
  exact node_A_D_0 (S (S (D (D (D t)))))
#print axioms test_A_DDDSSD

theorem test_W_DDDSSD (t : B) (_ht : W t) : C (D (S (S (D (D (D t)))))) := by
  exact node_A_D_0 (S (S (D (D (D t)))))
#print axioms test_W_DDDSSD

theorem test_A_DDDSSQ (t : B) : C (Q (S (S (D (D (D t)))))) := by
  exact node_A_Q_0 (S (S (D (D (D t)))))
#print axioms test_A_DDDSSQ

theorem test_W_DDDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (D (D t)))))) := by
  exact node_A_Q_0 (S (S (D (D (D t)))))
#print axioms test_W_DDDSSQ

theorem test_A_DDDSDD (t : B) : C (D (D (S (D (D (D t)))))) := by
  exact node_A_D_0 (D (S (D (D (D t)))))
#print axioms test_A_DDDSDD

theorem test_W_DDDSDD (t : B) (_ht : W t) : C (D (D (S (D (D (D t)))))) := by
  exact node_A_D_0 (D (S (D (D (D t)))))
#print axioms test_W_DDDSDD

theorem test_A_DDDSDQ (t : B) : C (Q (D (S (D (D (D t)))))) := by
  exact node_A_Q_0 (D (S (D (D (D t)))))
#print axioms test_A_DDDSDQ

theorem test_W_DDDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (D (D t)))))) := by
  exact node_A_Q_0 (D (S (D (D (D t)))))
#print axioms test_W_DDDSDQ

theorem test_A_DDDSQD (t : B) : C (D (Q (S (D (D (D t)))))) := by
  exact node_A_D_0 (Q (S (D (D (D t)))))
#print axioms test_A_DDDSQD

theorem test_W_DDDSQD (t : B) (_ht : W t) : C (D (Q (S (D (D (D t)))))) := by
  exact node_A_D_0 (Q (S (D (D (D t)))))
#print axioms test_W_DDDSQD

theorem test_A_DDDSQQ (t : B) : C (Q (Q (S (D (D (D t)))))) := by
  exact node_A_Q_0 (Q (S (D (D (D t)))))
#print axioms test_A_DDDSQQ

theorem test_W_DDDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (D (D t)))))) := by
  exact node_A_Q_0 (Q (S (D (D (D t)))))
#print axioms test_W_DDDSQQ

theorem test_A_DDDDSS (t : B) : C (S (S (D (D (D (D t)))))) := by
  exact node_A_DSS_0 (D (D (D t)))
#print axioms test_A_DDDDSS

theorem test_W_DDDDSS (t : B) (_ht : W t) : C (S (S (D (D (D (D t)))))) := by
  exact node_A_DSS_0 (D (D (D t)))
#print axioms test_W_DDDDSS

theorem test_A_DDDDSD (t : B) : C (D (S (D (D (D (D t)))))) := by
  exact node_A_D_0 (S (D (D (D (D t)))))
#print axioms test_A_DDDDSD

theorem test_W_DDDDSD (t : B) (_ht : W t) : C (D (S (D (D (D (D t)))))) := by
  exact node_A_D_0 (S (D (D (D (D t)))))
#print axioms test_W_DDDDSD

theorem test_A_DDDDSQ (t : B) : C (Q (S (D (D (D (D t)))))) := by
  exact node_A_Q_0 (S (D (D (D (D t)))))
#print axioms test_A_DDDDSQ

theorem test_W_DDDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (D (D t)))))) := by
  exact node_A_Q_0 (S (D (D (D (D t)))))
#print axioms test_W_DDDDSQ

theorem test_A_DDDDDD (t : B) : C (D (D (D (D (D (D t)))))) := by
  exact node_A_D_0 (D (D (D (D (D t)))))
#print axioms test_A_DDDDDD

theorem test_W_DDDDDD (t : B) (_ht : W t) : C (D (D (D (D (D (D t)))))) := by
  exact node_A_D_0 (D (D (D (D (D t)))))
#print axioms test_W_DDDDDD

theorem test_A_DDDDDQ (t : B) : C (Q (D (D (D (D (D t)))))) := by
  exact node_A_Q_0 (D (D (D (D (D t)))))
#print axioms test_A_DDDDDQ

theorem test_W_DDDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (D (D t)))))) := by
  exact node_A_Q_0 (D (D (D (D (D t)))))
#print axioms test_W_DDDDDQ

theorem test_A_DDDDQD (t : B) : C (D (Q (D (D (D (D t)))))) := by
  exact node_A_D_0 (Q (D (D (D (D t)))))
#print axioms test_A_DDDDQD

theorem test_W_DDDDQD (t : B) (_ht : W t) : C (D (Q (D (D (D (D t)))))) := by
  exact node_A_D_0 (Q (D (D (D (D t)))))
#print axioms test_W_DDDDQD

theorem test_A_DDDDQQ (t : B) : C (Q (Q (D (D (D (D t)))))) := by
  exact node_A_Q_0 (Q (D (D (D (D t)))))
#print axioms test_A_DDDDQQ

theorem test_W_DDDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (D (D t)))))) := by
  exact node_A_Q_0 (Q (D (D (D (D t)))))
#print axioms test_W_DDDDQQ

theorem test_A_DDDQSD (t : B) : C (D (S (Q (D (D (D t)))))) := by
  exact node_A_D_0 (S (Q (D (D (D t)))))
#print axioms test_A_DDDQSD

theorem test_W_DDDQSD (t : B) (_ht : W t) : C (D (S (Q (D (D (D t)))))) := by
  exact node_A_D_0 (S (Q (D (D (D t)))))
#print axioms test_W_DDDQSD

theorem test_A_DDDQSQ (t : B) : C (Q (S (Q (D (D (D t)))))) := by
  exact node_A_Q_0 (S (Q (D (D (D t)))))
#print axioms test_A_DDDQSQ

theorem test_W_DDDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (D (D t)))))) := by
  exact node_A_Q_0 (S (Q (D (D (D t)))))
#print axioms test_W_DDDQSQ

theorem test_A_DDDQDD (t : B) : C (D (D (Q (D (D (D t)))))) := by
  exact node_A_D_0 (D (Q (D (D (D t)))))
#print axioms test_A_DDDQDD

theorem test_W_DDDQDD (t : B) (_ht : W t) : C (D (D (Q (D (D (D t)))))) := by
  exact node_A_D_0 (D (Q (D (D (D t)))))
#print axioms test_W_DDDQDD

theorem test_A_DDDQDQ (t : B) : C (Q (D (Q (D (D (D t)))))) := by
  exact node_A_Q_0 (D (Q (D (D (D t)))))
#print axioms test_A_DDDQDQ

theorem test_W_DDDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (D (D t)))))) := by
  exact node_A_Q_0 (D (Q (D (D (D t)))))
#print axioms test_W_DDDQDQ

theorem test_A_DDDQQD (t : B) : C (D (Q (Q (D (D (D t)))))) := by
  exact node_A_D_0 (Q (Q (D (D (D t)))))
#print axioms test_A_DDDQQD

theorem test_W_DDDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (D (D t)))))) := by
  exact node_A_D_0 (Q (Q (D (D (D t)))))
#print axioms test_W_DDDQQD

theorem test_A_DDDQQQ (t : B) : C (Q (Q (Q (D (D (D t)))))) := by
  exact node_A_Q_0 (Q (Q (D (D (D t)))))
#print axioms test_A_DDDQQQ

theorem test_W_DDDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (D (D t)))))) := by
  exact node_A_Q_0 (Q (Q (D (D (D t)))))
#print axioms test_W_DDDQQQ

theorem test_A_DDQSSD (t : B) : C (D (S (S (Q (D (D t)))))) := by
  exact node_A_D_0 (S (S (Q (D (D t)))))
#print axioms test_A_DDQSSD

theorem test_W_DDQSSD (t : B) (_ht : W t) : C (D (S (S (Q (D (D t)))))) := by
  exact node_A_D_0 (S (S (Q (D (D t)))))
#print axioms test_W_DDQSSD

theorem test_A_DDQSSQ (t : B) : C (Q (S (S (Q (D (D t)))))) := by
  exact node_A_Q_0 (S (S (Q (D (D t)))))
#print axioms test_A_DDQSSQ

theorem test_W_DDQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (D (D t)))))) := by
  exact node_A_Q_0 (S (S (Q (D (D t)))))
#print axioms test_W_DDQSSQ

theorem test_A_DDQSDD (t : B) : C (D (D (S (Q (D (D t)))))) := by
  exact node_A_D_0 (D (S (Q (D (D t)))))
#print axioms test_A_DDQSDD

theorem test_W_DDQSDD (t : B) (_ht : W t) : C (D (D (S (Q (D (D t)))))) := by
  exact node_A_D_0 (D (S (Q (D (D t)))))
#print axioms test_W_DDQSDD

theorem test_A_DDQSDQ (t : B) : C (Q (D (S (Q (D (D t)))))) := by
  exact node_A_Q_0 (D (S (Q (D (D t)))))
#print axioms test_A_DDQSDQ

theorem test_W_DDQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (D (D t)))))) := by
  exact node_A_Q_0 (D (S (Q (D (D t)))))
#print axioms test_W_DDQSDQ

theorem test_A_DDQSQD (t : B) : C (D (Q (S (Q (D (D t)))))) := by
  exact node_A_D_0 (Q (S (Q (D (D t)))))
#print axioms test_A_DDQSQD

theorem test_W_DDQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (D (D t)))))) := by
  exact node_A_D_0 (Q (S (Q (D (D t)))))
#print axioms test_W_DDQSQD

theorem test_A_DDQSQQ (t : B) : C (Q (Q (S (Q (D (D t)))))) := by
  exact node_A_Q_0 (Q (S (Q (D (D t)))))
#print axioms test_A_DDQSQQ

theorem test_W_DDQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (D (D t)))))) := by
  exact node_A_Q_0 (Q (S (Q (D (D t)))))
#print axioms test_W_DDQSQQ

theorem test_A_DDQDSS (t : B) : C (S (S (D (Q (D (D t)))))) := by
  exact node_A_DSS_0 (Q (D (D t)))
#print axioms test_A_DDQDSS

theorem test_W_DDQDSS (t : B) (_ht : W t) : C (S (S (D (Q (D (D t)))))) := by
  exact node_A_DSS_0 (Q (D (D t)))
#print axioms test_W_DDQDSS

theorem test_A_DDQDSD (t : B) : C (D (S (D (Q (D (D t)))))) := by
  exact node_A_D_0 (S (D (Q (D (D t)))))
#print axioms test_A_DDQDSD

theorem test_W_DDQDSD (t : B) (_ht : W t) : C (D (S (D (Q (D (D t)))))) := by
  exact node_A_D_0 (S (D (Q (D (D t)))))
#print axioms test_W_DDQDSD

theorem test_A_DDQDSQ (t : B) : C (Q (S (D (Q (D (D t)))))) := by
  exact node_A_Q_0 (S (D (Q (D (D t)))))
#print axioms test_A_DDQDSQ

theorem test_W_DDQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (D (D t)))))) := by
  exact node_A_Q_0 (S (D (Q (D (D t)))))
#print axioms test_W_DDQDSQ

theorem test_A_DDQDDD (t : B) : C (D (D (D (Q (D (D t)))))) := by
  exact node_A_D_0 (D (D (Q (D (D t)))))
#print axioms test_A_DDQDDD

theorem test_W_DDQDDD (t : B) (_ht : W t) : C (D (D (D (Q (D (D t)))))) := by
  exact node_A_D_0 (D (D (Q (D (D t)))))
#print axioms test_W_DDQDDD

theorem test_A_DDQDDQ (t : B) : C (Q (D (D (Q (D (D t)))))) := by
  exact node_A_Q_0 (D (D (Q (D (D t)))))
#print axioms test_A_DDQDDQ

theorem test_W_DDQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (D (D t)))))) := by
  exact node_A_Q_0 (D (D (Q (D (D t)))))
#print axioms test_W_DDQDDQ

theorem test_A_DDQDQS (t : B) : C (S (Q (D (Q (D (D t)))))) := by
  have h0 := sq_A_Q (D (D t))
  exact node_W_DQS_0 (Q (D (D t))) h0
#print axioms test_A_DDQDQS

theorem test_W_DDQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (D (D t)))))) := by
  have h0 := sq_A_Q (D (D t))
  exact node_W_DQS_0 (Q (D (D t))) h0
#print axioms test_W_DDQDQS

theorem test_A_DDQDQD (t : B) : C (D (Q (D (Q (D (D t)))))) := by
  exact node_A_D_0 (Q (D (Q (D (D t)))))
#print axioms test_A_DDQDQD

theorem test_W_DDQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (D (D t)))))) := by
  exact node_A_D_0 (Q (D (Q (D (D t)))))
#print axioms test_W_DDQDQD

theorem test_A_DDQDQQ (t : B) : C (Q (Q (D (Q (D (D t)))))) := by
  exact node_A_Q_0 (Q (D (Q (D (D t)))))
#print axioms test_A_DDQDQQ

theorem test_W_DDQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (D (D t)))))) := by
  exact node_A_Q_0 (Q (D (Q (D (D t)))))
#print axioms test_W_DDQDQQ

theorem test_A_DDQQSD (t : B) : C (D (S (Q (Q (D (D t)))))) := by
  exact node_A_D_0 (S (Q (Q (D (D t)))))
#print axioms test_A_DDQQSD

theorem test_W_DDQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (D (D t)))))) := by
  exact node_A_D_0 (S (Q (Q (D (D t)))))
#print axioms test_W_DDQQSD

theorem test_A_DDQQSQ (t : B) : C (Q (S (Q (Q (D (D t)))))) := by
  exact node_A_Q_0 (S (Q (Q (D (D t)))))
#print axioms test_A_DDQQSQ

theorem test_W_DDQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (D (D t)))))) := by
  exact node_A_Q_0 (S (Q (Q (D (D t)))))
#print axioms test_W_DDQQSQ

theorem test_A_DDQQDD (t : B) : C (D (D (Q (Q (D (D t)))))) := by
  exact node_A_D_0 (D (Q (Q (D (D t)))))
#print axioms test_A_DDQQDD

theorem test_W_DDQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (D (D t)))))) := by
  exact node_A_D_0 (D (Q (Q (D (D t)))))
#print axioms test_W_DDQQDD

theorem test_A_DDQQDQ (t : B) : C (Q (D (Q (Q (D (D t)))))) := by
  exact node_A_Q_0 (D (Q (Q (D (D t)))))
#print axioms test_A_DDQQDQ

theorem test_W_DDQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (D (D t)))))) := by
  exact node_A_Q_0 (D (Q (Q (D (D t)))))
#print axioms test_W_DDQQDQ

theorem test_A_DDQQQD (t : B) : C (D (Q (Q (Q (D (D t)))))) := by
  exact node_A_D_0 (Q (Q (Q (D (D t)))))
#print axioms test_A_DDQQQD

theorem test_W_DDQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (D (D t)))))) := by
  exact node_A_D_0 (Q (Q (Q (D (D t)))))
#print axioms test_W_DDQQQD

theorem test_A_DDQQQQ (t : B) : C (Q (Q (Q (Q (D (D t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (D (D t)))))
#print axioms test_A_DDQQQQ

theorem test_W_DDQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (D (D t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (D (D t)))))
#print axioms test_W_DDQQQQ

theorem test_A_DQSSSD (t : B) : C (D (S (S (S (Q (D t)))))) := by
  exact node_A_D_0 (S (S (S (Q (D t)))))
#print axioms test_A_DQSSSD

theorem test_W_DQSSSD (t : B) (_ht : W t) : C (D (S (S (S (Q (D t)))))) := by
  exact node_A_D_0 (S (S (S (Q (D t)))))
#print axioms test_W_DQSSSD

theorem test_A_DQSSSQ (t : B) : C (Q (S (S (S (Q (D t)))))) := by
  exact node_A_Q_0 (S (S (S (Q (D t)))))
#print axioms test_A_DQSSSQ

theorem test_W_DQSSSQ (t : B) (_ht : W t) : C (Q (S (S (S (Q (D t)))))) := by
  exact node_A_Q_0 (S (S (S (Q (D t)))))
#print axioms test_W_DQSSSQ

theorem test_A_DQSSDD (t : B) : C (D (D (S (S (Q (D t)))))) := by
  exact node_A_D_0 (D (S (S (Q (D t)))))
#print axioms test_A_DQSSDD

theorem test_W_DQSSDD (t : B) (_ht : W t) : C (D (D (S (S (Q (D t)))))) := by
  exact node_A_D_0 (D (S (S (Q (D t)))))
#print axioms test_W_DQSSDD

theorem test_A_DQSSDQ (t : B) : C (Q (D (S (S (Q (D t)))))) := by
  exact node_A_Q_0 (D (S (S (Q (D t)))))
#print axioms test_A_DQSSDQ

theorem test_W_DQSSDQ (t : B) (_ht : W t) : C (Q (D (S (S (Q (D t)))))) := by
  exact node_A_Q_0 (D (S (S (Q (D t)))))
#print axioms test_W_DQSSDQ

theorem test_A_DQSSQD (t : B) : C (D (Q (S (S (Q (D t)))))) := by
  exact node_A_D_0 (Q (S (S (Q (D t)))))
#print axioms test_A_DQSSQD

theorem test_W_DQSSQD (t : B) (_ht : W t) : C (D (Q (S (S (Q (D t)))))) := by
  exact node_A_D_0 (Q (S (S (Q (D t)))))
#print axioms test_W_DQSSQD

theorem test_A_DQSSQQ (t : B) : C (Q (Q (S (S (Q (D t)))))) := by
  exact node_A_Q_0 (Q (S (S (Q (D t)))))
#print axioms test_A_DQSSQQ

theorem test_W_DQSSQQ (t : B) (_ht : W t) : C (Q (Q (S (S (Q (D t)))))) := by
  exact node_A_Q_0 (Q (S (S (Q (D t)))))
#print axioms test_W_DQSSQQ

theorem test_A_DQSDSS (t : B) : C (S (S (D (S (Q (D t)))))) := by
  exact node_A_DSS_0 (S (Q (D t)))
#print axioms test_A_DQSDSS

theorem test_W_DQSDSS (t : B) (_ht : W t) : C (S (S (D (S (Q (D t)))))) := by
  exact node_A_DSS_0 (S (Q (D t)))
#print axioms test_W_DQSDSS

theorem test_A_DQSDSD (t : B) : C (D (S (D (S (Q (D t)))))) := by
  exact node_A_D_0 (S (D (S (Q (D t)))))
#print axioms test_A_DQSDSD

theorem test_W_DQSDSD (t : B) (_ht : W t) : C (D (S (D (S (Q (D t)))))) := by
  exact node_A_D_0 (S (D (S (Q (D t)))))
#print axioms test_W_DQSDSD

theorem test_A_DQSDSQ (t : B) : C (Q (S (D (S (Q (D t)))))) := by
  exact node_A_Q_0 (S (D (S (Q (D t)))))
#print axioms test_A_DQSDSQ

theorem test_W_DQSDSQ (t : B) (_ht : W t) : C (Q (S (D (S (Q (D t)))))) := by
  exact node_A_Q_0 (S (D (S (Q (D t)))))
#print axioms test_W_DQSDSQ

theorem test_A_DQSDDD (t : B) : C (D (D (D (S (Q (D t)))))) := by
  exact node_A_D_0 (D (D (S (Q (D t)))))
#print axioms test_A_DQSDDD

theorem test_W_DQSDDD (t : B) (_ht : W t) : C (D (D (D (S (Q (D t)))))) := by
  exact node_A_D_0 (D (D (S (Q (D t)))))
#print axioms test_W_DQSDDD

theorem test_A_DQSDDQ (t : B) : C (Q (D (D (S (Q (D t)))))) := by
  exact node_A_Q_0 (D (D (S (Q (D t)))))
#print axioms test_A_DQSDDQ

theorem test_W_DQSDDQ (t : B) (_ht : W t) : C (Q (D (D (S (Q (D t)))))) := by
  exact node_A_Q_0 (D (D (S (Q (D t)))))
#print axioms test_W_DQSDDQ

theorem test_A_DQSDQD (t : B) : C (D (Q (D (S (Q (D t)))))) := by
  exact node_A_D_0 (Q (D (S (Q (D t)))))
#print axioms test_A_DQSDQD

theorem test_W_DQSDQD (t : B) (_ht : W t) : C (D (Q (D (S (Q (D t)))))) := by
  exact node_A_D_0 (Q (D (S (Q (D t)))))
#print axioms test_W_DQSDQD

theorem test_A_DQSDQQ (t : B) : C (Q (Q (D (S (Q (D t)))))) := by
  exact node_A_Q_0 (Q (D (S (Q (D t)))))
#print axioms test_A_DQSDQQ

theorem test_W_DQSDQQ (t : B) (_ht : W t) : C (Q (Q (D (S (Q (D t)))))) := by
  exact node_A_Q_0 (Q (D (S (Q (D t)))))
#print axioms test_W_DQSDQQ

theorem test_A_DQSQSD (t : B) : C (D (S (Q (S (Q (D t)))))) := by
  exact node_A_D_0 (S (Q (S (Q (D t)))))
#print axioms test_A_DQSQSD

theorem test_W_DQSQSD (t : B) (_ht : W t) : C (D (S (Q (S (Q (D t)))))) := by
  exact node_A_D_0 (S (Q (S (Q (D t)))))
#print axioms test_W_DQSQSD

theorem test_A_DQSQSQ (t : B) : C (Q (S (Q (S (Q (D t)))))) := by
  exact node_A_Q_0 (S (Q (S (Q (D t)))))
#print axioms test_A_DQSQSQ

theorem test_W_DQSQSQ (t : B) (_ht : W t) : C (Q (S (Q (S (Q (D t)))))) := by
  exact node_A_Q_0 (S (Q (S (Q (D t)))))
#print axioms test_W_DQSQSQ

theorem test_A_DQSQDD (t : B) : C (D (D (Q (S (Q (D t)))))) := by
  exact node_A_D_0 (D (Q (S (Q (D t)))))
#print axioms test_A_DQSQDD

theorem test_W_DQSQDD (t : B) (_ht : W t) : C (D (D (Q (S (Q (D t)))))) := by
  exact node_A_D_0 (D (Q (S (Q (D t)))))
#print axioms test_W_DQSQDD

theorem test_A_DQSQDQ (t : B) : C (Q (D (Q (S (Q (D t)))))) := by
  exact node_A_Q_0 (D (Q (S (Q (D t)))))
#print axioms test_A_DQSQDQ

theorem test_W_DQSQDQ (t : B) (_ht : W t) : C (Q (D (Q (S (Q (D t)))))) := by
  exact node_A_Q_0 (D (Q (S (Q (D t)))))
#print axioms test_W_DQSQDQ

theorem test_A_DQSQQD (t : B) : C (D (Q (Q (S (Q (D t)))))) := by
  exact node_A_D_0 (Q (Q (S (Q (D t)))))
#print axioms test_A_DQSQQD

theorem test_W_DQSQQD (t : B) (_ht : W t) : C (D (Q (Q (S (Q (D t)))))) := by
  exact node_A_D_0 (Q (Q (S (Q (D t)))))
#print axioms test_W_DQSQQD

theorem test_A_DQSQQQ (t : B) : C (Q (Q (Q (S (Q (D t)))))) := by
  exact node_A_Q_0 (Q (Q (S (Q (D t)))))
#print axioms test_A_DQSQQQ

theorem test_W_DQSQQQ (t : B) (_ht : W t) : C (Q (Q (Q (S (Q (D t)))))) := by
  exact node_A_Q_0 (Q (Q (S (Q (D t)))))
#print axioms test_W_DQSQQQ

theorem test_A_DQDSSD (t : B) : C (D (S (S (D (Q (D t)))))) := by
  exact node_A_D_0 (S (S (D (Q (D t)))))
#print axioms test_A_DQDSSD

theorem test_W_DQDSSD (t : B) (_ht : W t) : C (D (S (S (D (Q (D t)))))) := by
  exact node_A_D_0 (S (S (D (Q (D t)))))
#print axioms test_W_DQDSSD

theorem test_A_DQDSSQ (t : B) : C (Q (S (S (D (Q (D t)))))) := by
  exact node_A_Q_0 (S (S (D (Q (D t)))))
#print axioms test_A_DQDSSQ

theorem test_W_DQDSSQ (t : B) (_ht : W t) : C (Q (S (S (D (Q (D t)))))) := by
  exact node_A_Q_0 (S (S (D (Q (D t)))))
#print axioms test_W_DQDSSQ

theorem test_A_DQDSDD (t : B) : C (D (D (S (D (Q (D t)))))) := by
  exact node_A_D_0 (D (S (D (Q (D t)))))
#print axioms test_A_DQDSDD

theorem test_W_DQDSDD (t : B) (_ht : W t) : C (D (D (S (D (Q (D t)))))) := by
  exact node_A_D_0 (D (S (D (Q (D t)))))
#print axioms test_W_DQDSDD

theorem test_A_DQDSDQ (t : B) : C (Q (D (S (D (Q (D t)))))) := by
  exact node_A_Q_0 (D (S (D (Q (D t)))))
#print axioms test_A_DQDSDQ

theorem test_W_DQDSDQ (t : B) (_ht : W t) : C (Q (D (S (D (Q (D t)))))) := by
  exact node_A_Q_0 (D (S (D (Q (D t)))))
#print axioms test_W_DQDSDQ

theorem test_A_DQDSQD (t : B) : C (D (Q (S (D (Q (D t)))))) := by
  exact node_A_D_0 (Q (S (D (Q (D t)))))
#print axioms test_A_DQDSQD

theorem test_W_DQDSQD (t : B) (_ht : W t) : C (D (Q (S (D (Q (D t)))))) := by
  exact node_A_D_0 (Q (S (D (Q (D t)))))
#print axioms test_W_DQDSQD

theorem test_A_DQDSQQ (t : B) : C (Q (Q (S (D (Q (D t)))))) := by
  exact node_A_Q_0 (Q (S (D (Q (D t)))))
#print axioms test_A_DQDSQQ

theorem test_W_DQDSQQ (t : B) (_ht : W t) : C (Q (Q (S (D (Q (D t)))))) := by
  exact node_A_Q_0 (Q (S (D (Q (D t)))))
#print axioms test_W_DQDSQQ

theorem test_A_DQDDSS (t : B) : C (S (S (D (D (Q (D t)))))) := by
  exact node_A_DSS_0 (D (Q (D t)))
#print axioms test_A_DQDDSS

theorem test_W_DQDDSS (t : B) (_ht : W t) : C (S (S (D (D (Q (D t)))))) := by
  exact node_A_DSS_0 (D (Q (D t)))
#print axioms test_W_DQDDSS

theorem test_A_DQDDSD (t : B) : C (D (S (D (D (Q (D t)))))) := by
  exact node_A_D_0 (S (D (D (Q (D t)))))
#print axioms test_A_DQDDSD

theorem test_W_DQDDSD (t : B) (_ht : W t) : C (D (S (D (D (Q (D t)))))) := by
  exact node_A_D_0 (S (D (D (Q (D t)))))
#print axioms test_W_DQDDSD

theorem test_A_DQDDSQ (t : B) : C (Q (S (D (D (Q (D t)))))) := by
  exact node_A_Q_0 (S (D (D (Q (D t)))))
#print axioms test_A_DQDDSQ

theorem test_W_DQDDSQ (t : B) (_ht : W t) : C (Q (S (D (D (Q (D t)))))) := by
  exact node_A_Q_0 (S (D (D (Q (D t)))))
#print axioms test_W_DQDDSQ

theorem test_A_DQDDDD (t : B) : C (D (D (D (D (Q (D t)))))) := by
  exact node_A_D_0 (D (D (D (Q (D t)))))
#print axioms test_A_DQDDDD

theorem test_W_DQDDDD (t : B) (_ht : W t) : C (D (D (D (D (Q (D t)))))) := by
  exact node_A_D_0 (D (D (D (Q (D t)))))
#print axioms test_W_DQDDDD

theorem test_A_DQDDDQ (t : B) : C (Q (D (D (D (Q (D t)))))) := by
  exact node_A_Q_0 (D (D (D (Q (D t)))))
#print axioms test_A_DQDDDQ

theorem test_W_DQDDDQ (t : B) (_ht : W t) : C (Q (D (D (D (Q (D t)))))) := by
  exact node_A_Q_0 (D (D (D (Q (D t)))))
#print axioms test_W_DQDDDQ

theorem test_A_DQDDQD (t : B) : C (D (Q (D (D (Q (D t)))))) := by
  exact node_A_D_0 (Q (D (D (Q (D t)))))
#print axioms test_A_DQDDQD

theorem test_W_DQDDQD (t : B) (_ht : W t) : C (D (Q (D (D (Q (D t)))))) := by
  exact node_A_D_0 (Q (D (D (Q (D t)))))
#print axioms test_W_DQDDQD

theorem test_A_DQDDQQ (t : B) : C (Q (Q (D (D (Q (D t)))))) := by
  exact node_A_Q_0 (Q (D (D (Q (D t)))))
#print axioms test_A_DQDDQQ

theorem test_W_DQDDQQ (t : B) (_ht : W t) : C (Q (Q (D (D (Q (D t)))))) := by
  exact node_A_Q_0 (Q (D (D (Q (D t)))))
#print axioms test_W_DQDDQQ

theorem test_A_DQDQSD (t : B) : C (D (S (Q (D (Q (D t)))))) := by
  exact node_A_D_0 (S (Q (D (Q (D t)))))
#print axioms test_A_DQDQSD

theorem test_W_DQDQSD (t : B) (_ht : W t) : C (D (S (Q (D (Q (D t)))))) := by
  exact node_A_D_0 (S (Q (D (Q (D t)))))
#print axioms test_W_DQDQSD

theorem test_A_DQDQSQ (t : B) : C (Q (S (Q (D (Q (D t)))))) := by
  exact node_A_Q_0 (S (Q (D (Q (D t)))))
#print axioms test_A_DQDQSQ

theorem test_W_DQDQSQ (t : B) (_ht : W t) : C (Q (S (Q (D (Q (D t)))))) := by
  exact node_A_Q_0 (S (Q (D (Q (D t)))))
#print axioms test_W_DQDQSQ

theorem test_A_DQDQDD (t : B) : C (D (D (Q (D (Q (D t)))))) := by
  exact node_A_D_0 (D (Q (D (Q (D t)))))
#print axioms test_A_DQDQDD

theorem test_W_DQDQDD (t : B) (_ht : W t) : C (D (D (Q (D (Q (D t)))))) := by
  exact node_A_D_0 (D (Q (D (Q (D t)))))
#print axioms test_W_DQDQDD

theorem test_A_DQDQDQ (t : B) : C (Q (D (Q (D (Q (D t)))))) := by
  exact node_A_Q_0 (D (Q (D (Q (D t)))))
#print axioms test_A_DQDQDQ

theorem test_W_DQDQDQ (t : B) (_ht : W t) : C (Q (D (Q (D (Q (D t)))))) := by
  exact node_A_Q_0 (D (Q (D (Q (D t)))))
#print axioms test_W_DQDQDQ

theorem test_A_DQDQQD (t : B) : C (D (Q (Q (D (Q (D t)))))) := by
  exact node_A_D_0 (Q (Q (D (Q (D t)))))
#print axioms test_A_DQDQQD

theorem test_W_DQDQQD (t : B) (_ht : W t) : C (D (Q (Q (D (Q (D t)))))) := by
  exact node_A_D_0 (Q (Q (D (Q (D t)))))
#print axioms test_W_DQDQQD

theorem test_A_DQDQQQ (t : B) : C (Q (Q (Q (D (Q (D t)))))) := by
  exact node_A_Q_0 (Q (Q (D (Q (D t)))))
#print axioms test_A_DQDQQQ

theorem test_W_DQDQQQ (t : B) (_ht : W t) : C (Q (Q (Q (D (Q (D t)))))) := by
  exact node_A_Q_0 (Q (Q (D (Q (D t)))))
#print axioms test_W_DQDQQQ

theorem test_A_DQQSSD (t : B) : C (D (S (S (Q (Q (D t)))))) := by
  exact node_A_D_0 (S (S (Q (Q (D t)))))
#print axioms test_A_DQQSSD

theorem test_W_DQQSSD (t : B) (_ht : W t) : C (D (S (S (Q (Q (D t)))))) := by
  exact node_A_D_0 (S (S (Q (Q (D t)))))
#print axioms test_W_DQQSSD

theorem test_A_DQQSSQ (t : B) : C (Q (S (S (Q (Q (D t)))))) := by
  exact node_A_Q_0 (S (S (Q (Q (D t)))))
#print axioms test_A_DQQSSQ

theorem test_W_DQQSSQ (t : B) (_ht : W t) : C (Q (S (S (Q (Q (D t)))))) := by
  exact node_A_Q_0 (S (S (Q (Q (D t)))))
#print axioms test_W_DQQSSQ

theorem test_A_DQQSDD (t : B) : C (D (D (S (Q (Q (D t)))))) := by
  exact node_A_D_0 (D (S (Q (Q (D t)))))
#print axioms test_A_DQQSDD

theorem test_W_DQQSDD (t : B) (_ht : W t) : C (D (D (S (Q (Q (D t)))))) := by
  exact node_A_D_0 (D (S (Q (Q (D t)))))
#print axioms test_W_DQQSDD

theorem test_A_DQQSDQ (t : B) : C (Q (D (S (Q (Q (D t)))))) := by
  exact node_A_Q_0 (D (S (Q (Q (D t)))))
#print axioms test_A_DQQSDQ

theorem test_W_DQQSDQ (t : B) (_ht : W t) : C (Q (D (S (Q (Q (D t)))))) := by
  exact node_A_Q_0 (D (S (Q (Q (D t)))))
#print axioms test_W_DQQSDQ

theorem test_A_DQQSQD (t : B) : C (D (Q (S (Q (Q (D t)))))) := by
  exact node_A_D_0 (Q (S (Q (Q (D t)))))
#print axioms test_A_DQQSQD

theorem test_W_DQQSQD (t : B) (_ht : W t) : C (D (Q (S (Q (Q (D t)))))) := by
  exact node_A_D_0 (Q (S (Q (Q (D t)))))
#print axioms test_W_DQQSQD

theorem test_A_DQQSQQ (t : B) : C (Q (Q (S (Q (Q (D t)))))) := by
  exact node_A_Q_0 (Q (S (Q (Q (D t)))))
#print axioms test_A_DQQSQQ

theorem test_W_DQQSQQ (t : B) (_ht : W t) : C (Q (Q (S (Q (Q (D t)))))) := by
  exact node_A_Q_0 (Q (S (Q (Q (D t)))))
#print axioms test_W_DQQSQQ

theorem test_A_DQQDSS (t : B) : C (S (S (D (Q (Q (D t)))))) := by
  exact node_A_DSS_0 (Q (Q (D t)))
#print axioms test_A_DQQDSS

theorem test_W_DQQDSS (t : B) (_ht : W t) : C (S (S (D (Q (Q (D t)))))) := by
  exact node_A_DSS_0 (Q (Q (D t)))
#print axioms test_W_DQQDSS

theorem test_A_DQQDSD (t : B) : C (D (S (D (Q (Q (D t)))))) := by
  exact node_A_D_0 (S (D (Q (Q (D t)))))
#print axioms test_A_DQQDSD

theorem test_W_DQQDSD (t : B) (_ht : W t) : C (D (S (D (Q (Q (D t)))))) := by
  exact node_A_D_0 (S (D (Q (Q (D t)))))
#print axioms test_W_DQQDSD

theorem test_A_DQQDSQ (t : B) : C (Q (S (D (Q (Q (D t)))))) := by
  exact node_A_Q_0 (S (D (Q (Q (D t)))))
#print axioms test_A_DQQDSQ

theorem test_W_DQQDSQ (t : B) (_ht : W t) : C (Q (S (D (Q (Q (D t)))))) := by
  exact node_A_Q_0 (S (D (Q (Q (D t)))))
#print axioms test_W_DQQDSQ

theorem test_A_DQQDDD (t : B) : C (D (D (D (Q (Q (D t)))))) := by
  exact node_A_D_0 (D (D (Q (Q (D t)))))
#print axioms test_A_DQQDDD

theorem test_W_DQQDDD (t : B) (_ht : W t) : C (D (D (D (Q (Q (D t)))))) := by
  exact node_A_D_0 (D (D (Q (Q (D t)))))
#print axioms test_W_DQQDDD

theorem test_A_DQQDDQ (t : B) : C (Q (D (D (Q (Q (D t)))))) := by
  exact node_A_Q_0 (D (D (Q (Q (D t)))))
#print axioms test_A_DQQDDQ

theorem test_W_DQQDDQ (t : B) (_ht : W t) : C (Q (D (D (Q (Q (D t)))))) := by
  exact node_A_Q_0 (D (D (Q (Q (D t)))))
#print axioms test_W_DQQDDQ

theorem test_A_DQQDQS (t : B) : C (S (Q (D (Q (Q (D t)))))) := by
  have h0 := sq_A_Q (Q (D t))
  exact node_W_DQS_0 (Q (Q (D t))) h0
#print axioms test_A_DQQDQS

theorem test_W_DQQDQS (t : B) (_ht : W t) : C (S (Q (D (Q (Q (D t)))))) := by
  have h0 := sq_A_Q (Q (D t))
  exact node_W_DQS_0 (Q (Q (D t))) h0
#print axioms test_W_DQQDQS

theorem test_A_DQQDQD (t : B) : C (D (Q (D (Q (Q (D t)))))) := by
  exact node_A_D_0 (Q (D (Q (Q (D t)))))
#print axioms test_A_DQQDQD

theorem test_W_DQQDQD (t : B) (_ht : W t) : C (D (Q (D (Q (Q (D t)))))) := by
  exact node_A_D_0 (Q (D (Q (Q (D t)))))
#print axioms test_W_DQQDQD

theorem test_A_DQQDQQ (t : B) : C (Q (Q (D (Q (Q (D t)))))) := by
  exact node_A_Q_0 (Q (D (Q (Q (D t)))))
#print axioms test_A_DQQDQQ

theorem test_W_DQQDQQ (t : B) (_ht : W t) : C (Q (Q (D (Q (Q (D t)))))) := by
  exact node_A_Q_0 (Q (D (Q (Q (D t)))))
#print axioms test_W_DQQDQQ

theorem test_A_DQQQSD (t : B) : C (D (S (Q (Q (Q (D t)))))) := by
  exact node_A_D_0 (S (Q (Q (Q (D t)))))
#print axioms test_A_DQQQSD

theorem test_W_DQQQSD (t : B) (_ht : W t) : C (D (S (Q (Q (Q (D t)))))) := by
  exact node_A_D_0 (S (Q (Q (Q (D t)))))
#print axioms test_W_DQQQSD

theorem test_A_DQQQSQ (t : B) : C (Q (S (Q (Q (Q (D t)))))) := by
  exact node_A_Q_0 (S (Q (Q (Q (D t)))))
#print axioms test_A_DQQQSQ

theorem test_W_DQQQSQ (t : B) (_ht : W t) : C (Q (S (Q (Q (Q (D t)))))) := by
  exact node_A_Q_0 (S (Q (Q (Q (D t)))))
#print axioms test_W_DQQQSQ

theorem test_A_DQQQDD (t : B) : C (D (D (Q (Q (Q (D t)))))) := by
  exact node_A_D_0 (D (Q (Q (Q (D t)))))
#print axioms test_A_DQQQDD

theorem test_W_DQQQDD (t : B) (_ht : W t) : C (D (D (Q (Q (Q (D t)))))) := by
  exact node_A_D_0 (D (Q (Q (Q (D t)))))
#print axioms test_W_DQQQDD

theorem test_A_DQQQDQ (t : B) : C (Q (D (Q (Q (Q (D t)))))) := by
  exact node_A_Q_0 (D (Q (Q (Q (D t)))))
#print axioms test_A_DQQQDQ

theorem test_W_DQQQDQ (t : B) (_ht : W t) : C (Q (D (Q (Q (Q (D t)))))) := by
  exact node_A_Q_0 (D (Q (Q (Q (D t)))))
#print axioms test_W_DQQQDQ

theorem test_A_DQQQQD (t : B) : C (D (Q (Q (Q (Q (D t)))))) := by
  exact node_A_D_0 (Q (Q (Q (Q (D t)))))
#print axioms test_A_DQQQQD

theorem test_W_DQQQQD (t : B) (_ht : W t) : C (D (Q (Q (Q (Q (D t)))))) := by
  exact node_A_D_0 (Q (Q (Q (Q (D t)))))
#print axioms test_W_DQQQQD

theorem test_A_DQQQQQ (t : B) : C (Q (Q (Q (Q (Q (D t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q (D t)))))
#print axioms test_A_DQQQQQ

theorem test_W_DQQQQQ (t : B) (_ht : W t) : C (Q (Q (Q (Q (Q (D t)))))) := by
  exact node_A_Q_0 (Q (Q (Q (Q (D t)))))
#print axioms test_W_DQQQQQ

theorem test_W_DDDDDQS (t : B) (ht : W t) : C (S (Q (D (D (D (D (D t))))))) := by
  have h0 := sq_W_DD t ht
  have h1 := sq_W_DD (D (D t)) h0
  exact node_W_DQS_0 (D (D (D (D t)))) h1
#print axioms test_W_DDDDDQS

theorem test_A_DDDQDQS (t : B) : C (S (Q (D (Q (D (D (D t))))))) := by
  have h0 := sq_A_Q (D (D (D t)))
  exact node_W_DQS_0 (Q (D (D (D t)))) h0
#print axioms test_A_DDDQDQS

theorem test_A_DDQQDQS (t : B) : C (S (Q (D (Q (Q (D (D t))))))) := by
  have h0 := sq_A_Q (Q (D (D t)))
  exact node_W_DQS_0 (Q (Q (D (D t)))) h0
#print axioms test_A_DDQQDQS

theorem test_A_DQDDDQS (t : B) : C (S (Q (D (D (D (Q (D t))))))) := by
  have h0 := sq_A_QDD (D t)
  exact node_W_DQS_0 (D (D (Q (D t)))) h0
#print axioms test_A_DQDDDQS

theorem test_A_DQDQDQS (t : B) : C (S (Q (D (Q (D (Q (D t))))))) := by
  have h0 := sq_A_Q (D (Q (D t)))
  exact node_W_DQS_0 (Q (D (Q (D t)))) h0
#print axioms test_A_DQDQDQS

theorem test_A_DQQQDQS (t : B) : C (S (Q (D (Q (Q (Q (D t))))))) := by
  have h0 := sq_A_Q (Q (Q (D t)))
  exact node_W_DQS_0 (Q (Q (Q (D t)))) h0
#print axioms test_A_DQQQDQS

theorem test_A_DDDDQDQS (t : B) : C (S (Q (D (Q (D (D (D (D t)))))))) := by
  have h0 := sq_A_Q (D (D (D (D t))))
  exact node_W_DQS_0 (Q (D (D (D (D t))))) h0
#print axioms test_A_DDDDQDQS

theorem test_A_DDDQQDQS (t : B) : C (S (Q (D (Q (Q (D (D (D t)))))))) := by
  have h0 := sq_A_Q (Q (D (D (D t))))
  exact node_W_DQS_0 (Q (Q (D (D (D t))))) h0
#print axioms test_A_DDDQQDQS

theorem test_A_DDQDDDQS (t : B) : C (S (Q (D (D (D (Q (D (D t)))))))) := by
  have h0 := sq_A_QDD (D (D t))
  exact node_W_DQS_0 (D (D (Q (D (D t))))) h0
#print axioms test_A_DDQDDDQS

theorem test_A_DDQDQDQS (t : B) : C (S (Q (D (Q (D (Q (D (D t)))))))) := by
  have h0 := sq_A_Q (D (Q (D (D t))))
  exact node_W_DQS_0 (Q (D (Q (D (D t))))) h0
#print axioms test_A_DDQDQDQS

theorem test_A_DDQQQDQS (t : B) : C (S (Q (D (Q (Q (Q (D (D t)))))))) := by
  have h0 := sq_A_Q (Q (Q (D (D t))))
  exact node_W_DQS_0 (Q (Q (Q (D (D t))))) h0
#print axioms test_A_DDQQQDQS

theorem test_A_DQDDQDQS (t : B) : C (S (Q (D (Q (D (D (Q (D t)))))))) := by
  have h0 := sq_A_Q (D (D (Q (D t))))
  exact node_W_DQS_0 (Q (D (D (Q (D t))))) h0
#print axioms test_A_DQDDQDQS

theorem test_A_DQDQQDQS (t : B) : C (S (Q (D (Q (Q (D (Q (D t)))))))) := by
  have h0 := sq_A_Q (Q (D (Q (D t))))
  exact node_W_DQS_0 (Q (Q (D (Q (D t))))) h0
#print axioms test_A_DQDQQDQS

theorem test_A_DQQDDDQS (t : B) : C (S (Q (D (D (D (Q (Q (D t)))))))) := by
  have h0 := sq_A_QDD (Q (D t))
  exact node_W_DQS_0 (D (D (Q (Q (D t))))) h0
#print axioms test_A_DQQDDDQS

theorem test_A_DQQDQDQS (t : B) : C (S (Q (D (Q (D (Q (Q (D t)))))))) := by
  have h0 := sq_A_Q (D (Q (Q (D t))))
  exact node_W_DQS_0 (Q (D (Q (Q (D t))))) h0
#print axioms test_A_DQQDQDQS

theorem test_A_DQQQQDQS (t : B) : C (S (Q (D (Q (Q (Q (Q (D t)))))))) := by
  have h0 := sq_A_Q (Q (Q (Q (D t))))
  exact node_W_DQS_0 (Q (Q (Q (Q (D t))))) h0
#print axioms test_A_DQQQQDQS

end ProofNodes
