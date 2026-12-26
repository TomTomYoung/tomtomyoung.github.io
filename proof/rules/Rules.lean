import Discovery
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem short_DSS (t : B) : (S (S (D t))) = (D (S t)) := by
  apply Subtype.ext
  change (((2*t.val)+1)+1) = (2*(t.val+1))
  grind only
#print axioms short_DSS

theorem short_QDD (t : B) : (D (D (Q t))) = (Q (D t)) := by
  apply Subtype.ext
  change (2*(2*(t.val*t.val))) = ((2*t.val)*(2*t.val))
  grind only
#print axioms short_QDD

theorem split_QQDDS_0 (t : B) : C (S (D (D (Q (Q t))))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 5 + 6*x + 2*x*x
  let k := 13 + 10*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*((t.val*t.val)*(t.val*t.val))))+1) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms split_QQDDS_0

theorem split_QQSSSS_0 (t : B) : C (S (S (S (S (Q (Q t)))))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 2*x + 1*x*x
  let k := 10 + 6*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((((((t.val*t.val)*(t.val*t.val))+1)+1)+1)+1) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms split_QQSSSS_0

theorem mine_W_QDDS (t : B) (ht : W t) : C (S (D (D (Q t)))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q a)]
  exact node_W_DQS_0 (Q a) ⟨a.val, rfl⟩
#print axioms mine_W_QDDS

theorem mine_W_QSSSS (t : B) (ht : W t) : C (S (S (S (S (Q t))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  exact split_QQSSSS_0 a
#print axioms mine_W_QSSSS

theorem mine_A_QQDDS (t : B) : C (S (D (D (Q (Q t))))) := by
  rw [short_QDD (Q t)]
  exact node_W_DQS_0 (Q t) ⟨t.val, rfl⟩
#print axioms mine_A_QQDDS

theorem mine_W_QQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q t))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (Q a))]
  exact node_W_DQS_0 (Q (Q a)) ⟨(Q a).val, rfl⟩
#print axioms mine_W_QQDDS

theorem mine_A_SQQDDS (t : B) : C (S (D (D (Q (Q (S t)))))) := by
  rw [short_QDD (Q (S t))]
  exact node_W_DQS_0 (Q (S t)) ⟨(S t).val, rfl⟩
#print axioms mine_A_SQQDDS

theorem mine_W_SQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (S t)))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (S (Q a)))]
  exact node_W_DQS_0 (Q (S (Q a))) ⟨(S (Q a)).val, rfl⟩
#print axioms mine_W_SQQDDS

theorem mine_W_DDQDDS (t : B) (ht : W t) : C (S (D (D (Q (D (D t)))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD a]
  rw [short_QDD (Q (D a))]
  exact node_W_DQS_0 (Q (D a)) ⟨(D a).val, rfl⟩
#print axioms mine_W_DDQDDS

theorem mine_A_DQQDDS (t : B) : C (S (D (D (Q (Q (D t)))))) := by
  rw [short_QDD (Q (D t))]
  exact node_W_DQS_0 (Q (D t)) ⟨(D t).val, rfl⟩
#print axioms mine_A_DQQDDS

theorem mine_W_DQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (D t)))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (D (Q a)))]
  exact node_W_DQS_0 (Q (D (Q a))) ⟨(D (Q a)).val, rfl⟩
#print axioms mine_W_DQQDDS

theorem mine_A_QQSSSS (t : B) : C (S (S (S (S (Q (Q t)))))) := by
  exact split_QQSSSS_0 t
#print axioms mine_A_QQSSSS

theorem mine_W_QQSSSS (t : B) (ht : W t) : C (S (S (S (S (Q (Q t)))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  exact split_QQSSSS_0 (Q a)
#print axioms mine_W_QQSSSS

theorem mine_A_QQQDDS (t : B) : C (S (D (D (Q (Q (Q t)))))) := by
  rw [short_QDD (Q (Q t))]
  exact node_W_DQS_0 (Q (Q t)) ⟨(Q t).val, rfl⟩
#print axioms mine_A_QQQDDS

theorem mine_W_QQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (Q t)))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (Q (Q a)))]
  exact node_W_DQS_0 (Q (Q (Q a))) ⟨(Q (Q a)).val, rfl⟩
#print axioms mine_W_QQQDDS

theorem mine_A_SSQQDDS (t : B) : C (S (D (D (Q (Q (S (S t))))))) := by
  rw [short_QDD (Q (S (S t)))]
  exact node_W_DQS_0 (Q (S (S t))) ⟨(S (S t)).val, rfl⟩
#print axioms mine_A_SSQQDDS

theorem mine_A_SDQQDDS (t : B) : C (S (D (D (Q (Q (D (S t))))))) := by
  rw [short_QDD (Q (D (S t)))]
  exact node_W_DQS_0 (Q (D (S t))) ⟨(D (S t)).val, rfl⟩
#print axioms mine_A_SDQQDDS

theorem mine_A_SQQSSSS (t : B) : C (S (S (S (S (Q (Q (S t))))))) := by
  exact split_QQSSSS_0 (S t)
#print axioms mine_A_SQQSSSS

theorem mine_A_SQQQDDS (t : B) : C (S (D (D (Q (Q (Q (S t))))))) := by
  rw [short_QDD (Q (Q (S t)))]
  exact node_W_DQS_0 (Q (Q (S t))) ⟨(Q (S t)).val, rfl⟩
#print axioms mine_A_SQQQDDS

theorem mine_A_DSQQDDS (t : B) : C (S (D (D (Q (Q (S (D t))))))) := by
  rw [short_QDD (Q (S (D t)))]
  exact node_W_DQS_0 (Q (S (D t))) ⟨(S (D t)).val, rfl⟩
#print axioms mine_A_DSQQDDS

theorem mine_A_DDQQDDS (t : B) : C (S (D (D (Q (Q (D (D t))))))) := by
  rw [short_QDD (Q (D (D t)))]
  exact node_W_DQS_0 (Q (D (D t))) ⟨(D (D t)).val, rfl⟩
#print axioms mine_A_DDQQDDS

theorem mine_A_DQQQDDS (t : B) : C (S (D (D (Q (Q (Q (D t))))))) := by
  rw [short_QDD (Q (Q (D t)))]
  exact node_W_DQS_0 (Q (Q (D t))) ⟨(Q (D t)).val, rfl⟩
#print axioms mine_A_DQQQDDS

theorem mine_A_QSQQDDS (t : B) : C (S (D (D (Q (Q (S (Q t))))))) := by
  rw [short_QDD (Q (S (Q t)))]
  exact node_W_DQS_0 (Q (S (Q t))) ⟨(S (Q t)).val, rfl⟩
#print axioms mine_A_QSQQDDS

theorem mine_A_QDDQDDS (t : B) : C (S (D (D (Q (D (D (Q t))))))) := by
  rw [short_QDD t]
  rw [short_QDD (Q (D t))]
  exact node_W_DQS_0 (Q (D t)) ⟨(D t).val, rfl⟩
#print axioms mine_A_QDDQDDS

theorem mine_A_QDQQDDS (t : B) : C (S (D (D (Q (Q (D (Q t))))))) := by
  rw [short_QDD (Q (D (Q t)))]
  exact node_W_DQS_0 (Q (D (Q t))) ⟨(D (Q t)).val, rfl⟩
#print axioms mine_A_QDQQDDS

theorem mine_A_QQQSSSS (t : B) : C (S (S (S (S (Q (Q (Q t))))))) := by
  exact split_QQSSSS_0 (Q t)
#print axioms mine_A_QQQSSSS

theorem mine_A_QQQQDDS (t : B) : C (S (D (D (Q (Q (Q (Q t))))))) := by
  rw [short_QDD (Q (Q (Q t)))]
  exact node_W_DQS_0 (Q (Q (Q t))) ⟨(Q (Q t)).val, rfl⟩
#print axioms mine_A_QQQQDDS

theorem mine_W_SDQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (D (S t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (D (S (Q a))))]
  exact node_W_DQS_0 (Q (D (S (Q a)))) ⟨(D (S (Q a))).val, rfl⟩
#print axioms mine_W_SDQQDDS

theorem mine_W_SQQSSSS (t : B) (ht : W t) : C (S (S (S (S (Q (Q (S t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  exact split_QQSSSS_0 (S (Q a))
#print axioms mine_W_SQQSSSS

theorem mine_W_SQQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (Q (S t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (Q (S (Q a))))]
  exact node_W_DQS_0 (Q (Q (S (Q a)))) ⟨(Q (S (Q a))).val, rfl⟩
#print axioms mine_W_SQQQDDS

theorem mine_W_DDQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (D (D t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (D (D (Q a))))]
  exact node_W_DQS_0 (Q (D (D (Q a)))) ⟨(D (D (Q a))).val, rfl⟩
#print axioms mine_W_DDQQDDS

theorem mine_W_DQDDDDS (t : B) (ht : W t) : C (S (D (D (D (D (Q (D t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (D (Q a))]
  rw [short_QDD a]
  rw [short_QDD (Q (D a))]
  exact node_W_DQS_0 (Q (D a)) ⟨(D a).val, rfl⟩
#print axioms mine_W_DQDDDDS

theorem mine_W_DQQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (Q (D t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (Q (D (Q a))))]
  exact node_W_DQS_0 (Q (Q (D (Q a)))) ⟨(Q (D (Q a))).val, rfl⟩
#print axioms mine_W_DQQQDDS

theorem mine_W_QDDQDDS (t : B) (ht : W t) : C (S (D (D (Q (D (D (Q t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q a)]
  rw [short_QDD (Q (D (Q a)))]
  exact node_W_DQS_0 (Q (D (Q a))) ⟨(D (Q a)).val, rfl⟩
#print axioms mine_W_QDDQDDS

theorem mine_W_QDQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (D (Q t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (D (Q (Q a))))]
  exact node_W_DQS_0 (Q (D (Q (Q a)))) ⟨(D (Q (Q a))).val, rfl⟩
#print axioms mine_W_QDQQDDS

theorem mine_W_QQQSSSS (t : B) (ht : W t) : C (S (S (S (S (Q (Q (Q t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  exact split_QQSSSS_0 (Q (Q a))
#print axioms mine_W_QQQSSSS

theorem mine_W_QQQQDDS (t : B) (ht : W t) : C (S (D (D (Q (Q (Q (Q t))))))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let a : B := ⟨x+2, by omega⟩
  have h : t = Q a := Subtype.ext hx
  rw [h]
  rw [short_QDD (Q (Q (Q (Q a))))]
  exact node_W_DQS_0 (Q (Q (Q (Q a)))) ⟨(Q (Q (Q a))).val, rfl⟩
#print axioms mine_W_QQQQDDS

end ProofNodes
