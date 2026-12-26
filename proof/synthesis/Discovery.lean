import Kernel
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem node_A_D_0 (t : B) : C (D t) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 2 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*t.val) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_D_0

theorem node_A_Q_0 (t : B) : C (Q t) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 2 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (t.val*t.val) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_Q_0

theorem node_A_SD_0 (t : B) : C (D (S t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 3 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(t.val+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SD_0

theorem node_A_SQ_0 (t : B) : C (Q (S t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 3 + 1*x
  let k := 3 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((t.val+1)*(t.val+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SQ_0

theorem node_A_DD_0 (t : B) : C (D (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DD_0

theorem node_A_DD_1 (t : B) : C (D (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 4
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DD_1

theorem node_A_DQ_0 (t : B) : C (Q (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*t.val)*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQ_0

theorem node_A_DQ_1 (t : B) : C (Q (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*t.val)*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQ_1

theorem node_A_DQ_2 (t : B) : C (Q (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*t.val)*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQ_2

theorem node_A_DQ_3 (t : B) : C (Q (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 2*x
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*t.val)*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQ_3

theorem node_A_QD_0 (t : B) : C (D (Q t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(t.val*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QD_0

theorem node_A_QD_1 (t : B) : C (D (Q t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(t.val*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QD_1

theorem node_A_QQ_0 (t : B) : C (Q (Q t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 4*x + 1*x*x
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((t.val*t.val)*(t.val*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QQ_0

theorem node_A_SSD_0 (t : B) : C (D (S (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 4 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val+1)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SSD_0

theorem node_A_SSQ_0 (t : B) : C (Q (S (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 1*x
  let k := 4 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((t.val+1)+1)*((t.val+1)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SSQ_0

theorem node_A_SDD_0 (t : B) : C (D (D (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 6 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SDD_0

theorem node_A_SDD_1 (t : B) : C (D (D (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 3 + 1*x
  let k := 4
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SDD_1

theorem node_A_SDQ_0 (t : B) : C (Q (D (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 3 + 1*x
  let k := 12 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(t.val+1))*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SDQ_0

theorem node_A_SDQ_1 (t : B) : C (Q (D (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4
  let k := 9 + 6*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(t.val+1))*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SDQ_1

theorem node_A_SDQ_2 (t : B) : C (Q (D (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 6 + 2*x
  let k := 6 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(t.val+1))*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SDQ_2

theorem node_A_SQD_0 (t : B) : C (D (Q (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 9 + 6*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val+1)*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SQD_0

theorem node_A_SQD_1 (t : B) : C (D (Q (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 3 + 1*x
  let k := 6 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val+1)*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SQD_1

theorem node_A_SQQ_0 (t : B) : C (Q (Q (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 9 + 6*x + 1*x*x
  let k := 9 + 6*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((t.val+1)*(t.val+1))*((t.val+1)*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_SQQ_0

theorem node_A_DSS_0 (t : B) : C (S (S (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 3 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((2*t.val)+1)+1) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DSS_0

theorem node_A_DSD_0 (t : B) : C (D (S (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 5 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DSD_0

theorem node_A_DSQ_0 (t : B) : C (Q (S (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 5 + 2*x
  let k := 5 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((2*t.val)+1)*((2*t.val)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DSQ_0

theorem node_A_DDD_0 (t : B) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDD_0

theorem node_A_DDD_1 (t : B) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 8
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDD_1

theorem node_A_DDD_2 (t : B) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDD_2

theorem node_A_DDQ_0 (t : B) : C (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*t.val))*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDQ_0

theorem node_A_DDQ_1 (t : B) : C (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 2*x
  let k := 16 + 8*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*t.val))*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDQ_1

theorem node_A_DDQ_2 (t : B) : C (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 4*x + 1*x*x
  let k := 16
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*t.val))*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDQ_2

theorem node_A_DDQ_3 (t : B) : C (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 8
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*t.val))*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDQ_3

theorem node_A_DDQ_4 (t : B) : C (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 8 + 4*x
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*t.val))*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DDQ_4

theorem node_A_DQD_0 (t : B) : C (D (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQD_0

theorem node_A_DQD_1 (t : B) : C (D (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 16 + 8*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQD_1

theorem node_A_DQD_2 (t : B) : C (D (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQD_2

theorem node_A_DQD_3 (t : B) : C (D (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 2*x
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQD_3

theorem node_A_DQD_4 (t : B) : C (D (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 4*x + 1*x*x
  let k := 8
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQD_4

theorem node_A_DQQ_0 (t : B) : C (Q (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 16 + 16*x + 4*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((2*t.val)*(2*t.val))*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_DQQ_0

theorem node_A_QSD_0 (t : B) : C (D (S (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val*t.val)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QSD_0

theorem node_A_QSQ_0 (t : B) : C (Q (S (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 5 + 4*x + 1*x*x
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((t.val*t.val)+1)*((t.val*t.val)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QSQ_0

theorem node_A_QDD_0 (t : B) : C (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QDD_0

theorem node_A_QDD_1 (t : B) : C (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 2 + 1*x
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QDD_1

theorem node_A_QDD_2 (t : B) : C (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QDD_2

theorem node_A_QDD_3 (t : B) : C (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 2*x
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QDD_3

theorem node_A_QDQ_0 (t : B) : C (Q (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 4*x + 1*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(t.val*t.val))*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QDQ_0

theorem node_A_QDQ_1 (t : B) : C (Q (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 8 + 8*x + 2*x*x
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(t.val*t.val))*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QDQ_1

theorem node_A_QQD_0 (t : B) : C (D (Q (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  let d := 4 + 4*x + 1*x*x
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val*t.val)*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_A_QQD_0

theorem node_W_D_0 (t : B) (ht : W t) : C (D t) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*t.val) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_D_0

theorem node_W_D_1 (t : B) (ht : W t) : C (D t) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2 + 1*x
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*t.val) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_D_1

theorem node_W_Q_0 (t : B) (ht : W t) : C (Q t) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 4*x + 1*x*x
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (t.val*t.val) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_Q_0

theorem node_W_SD_0 (t : B) (ht : W t) : C (D (S t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(t.val+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SD_0

theorem node_W_SQ_0 (t : B) (ht : W t) : C (Q (S t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 5 + 4*x + 1*x*x
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((t.val+1)*(t.val+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SQ_0

theorem node_W_DD_0 (t : B) (ht : W t) : C (D (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DD_0

theorem node_W_DD_1 (t : B) (ht : W t) : C (D (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2 + 1*x
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DD_1

theorem node_W_DD_2 (t : B) (ht : W t) : C (D (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DD_2

theorem node_W_DD_3 (t : B) (ht : W t) : C (D (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 2*x
  let k := 4 + 2*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DD_3

theorem node_W_DQ_0 (t : B) (ht : W t) : C (Q (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 4*x + 1*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*t.val)*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DQ_0

theorem node_W_DQ_1 (t : B) (ht : W t) : C (Q (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 8 + 8*x + 2*x*x
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*t.val)*(2*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DQ_1

theorem node_W_QD_0 (t : B) (ht : W t) : C (D (Q t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 4*x + 1*x*x
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(t.val*t.val)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_QD_0

theorem node_W_SSD_0 (t : B) (ht : W t) : C (D (S (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 6 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val+1)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SSD_0

theorem node_W_SSQ_0 (t : B) (ht : W t) : C (Q (S (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 6 + 4*x + 1*x*x
  let k := 6 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((t.val+1)+1)*((t.val+1)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SSQ_0

theorem node_W_SDD_0 (t : B) (ht : W t) : C (D (D (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 10 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SDD_0

theorem node_W_SDD_1 (t : B) (ht : W t) : C (D (D (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SDD_1

theorem node_W_SDQ_0 (t : B) (ht : W t) : C (Q (D (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 10 + 8*x + 2*x*x
  let k := 10 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(t.val+1))*(2*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SDQ_0

theorem node_W_SQD_0 (t : B) (ht : W t) : C (D (Q (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 5 + 4*x + 1*x*x
  let k := 10 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((t.val+1)*(t.val+1))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_SQD_0

theorem node_W_DSS_0 (t : B) (ht : W t) : C (S (S (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((2*t.val)+1)+1) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DSS_0

theorem node_W_DSD_0 (t : B) (ht : W t) : C (D (S (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 9 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DSD_0

theorem node_W_DSQ_0 (t : B) (ht : W t) : C (Q (S (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 9 + 8*x + 2*x*x
  let k := 9 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((2*t.val)+1)*((2*t.val)+1)) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DSQ_0

theorem node_W_DDD_0 (t : B) (ht : W t) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DDD_0

theorem node_W_DDD_1 (t : B) (ht : W t) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 2 + 1*x
  let k := 16 + 8*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DDD_1

theorem node_W_DDD_2 (t : B) (ht : W t) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DDD_2

theorem node_W_DDD_3 (t : B) (ht : W t) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 2*x
  let k := 8 + 4*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DDD_3

theorem node_W_DDD_4 (t : B) (ht : W t) : C (D (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 4*x + 1*x*x
  let k := 8
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DDD_4

theorem node_W_DDQ_0 (t : B) (ht : W t) : C (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 16 + 16*x + 4*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change ((2*(2*t.val))*(2*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DDQ_0

theorem node_W_DQS_0 (t : B) (ht : W t) : C (S (Q (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 5 + 6*x + 2*x*x
  let k := 13 + 10*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (((2*t.val)*(2*t.val))+1) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DQS_0

theorem node_W_DQD_0 (t : B) (ht : W t) : C (D (Q (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 8 + 8*x + 2*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*((2*t.val)*(2*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_DQD_0

theorem node_W_QDD_0 (t : B) (ht : W t) : C (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 4 + 4*x + 1*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_QDD_0

theorem node_W_QDD_1 (t : B) (ht : W t) : C (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  let d := 8 + 8*x + 2*x*x
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  change (2*(2*(t.val*t.val))) = d*k
  rw [hx]
  dsimp [d,k]
  grind only
#print axioms node_W_QDD_1

theorem goal_A_SSS : ¬ (∀ t : B, C (S (S (S t)))) := by
  intro h
  have hp : Prime (S (S (S (⟨2, by decide⟩ : B)))).val := primeCert 5 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms goal_A_SSS

theorem goal_A_SSD (t : B) : C (D (S (S t))) :=
  node_A_SSD_0 t
#print axioms goal_A_SSD

theorem goal_A_SSQ (t : B) : C (Q (S (S t))) :=
  node_A_SSQ_0 t
#print axioms goal_A_SSQ

theorem goal_A_SDS : ¬ (∀ t : B, C (S (D (S t)))) := by
  intro h
  have hp : Prime (S (D (S (⟨2, by decide⟩ : B)))).val := primeCert 7 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms goal_A_SDS

theorem goal_A_SDD (t : B) : C (D (D (S t))) :=
  node_A_SDD_0 t
#print axioms goal_A_SDD

theorem goal_A_SDQ (t : B) : C (Q (D (S t))) :=
  node_A_SDQ_0 t
#print axioms goal_A_SDQ

theorem goal_A_SQS : ¬ (∀ t : B, C (S (Q (S t)))) := by
  intro h
  have hp : Prime (S (Q (S (⟨3, by decide⟩ : B)))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms goal_A_SQS

theorem goal_A_SQD (t : B) : C (D (Q (S t))) :=
  node_A_SQD_0 t
#print axioms goal_A_SQD

theorem goal_A_SQQ (t : B) : C (Q (Q (S t))) :=
  node_A_SQQ_0 t
#print axioms goal_A_SQQ

theorem goal_A_DSS (t : B) : C (S (S (D t))) :=
  node_A_DSS_0 t
#print axioms goal_A_DSS

theorem goal_A_DSD (t : B) : C (D (S (D t))) :=
  node_A_DSD_0 t
#print axioms goal_A_DSD

theorem goal_A_DSQ (t : B) : C (Q (S (D t))) :=
  node_A_DSQ_0 t
#print axioms goal_A_DSQ

theorem goal_A_DDS : ¬ (∀ t : B, C (S (D (D t)))) := by
  intro h
  have hp : Prime (S (D (D (⟨3, by decide⟩ : B)))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms goal_A_DDS

theorem goal_A_DDD (t : B) : C (D (D (D t))) :=
  node_A_DDD_0 t
#print axioms goal_A_DDD

theorem goal_A_DDQ (t : B) : C (Q (D (D t))) :=
  node_A_DDQ_0 t
#print axioms goal_A_DDQ

theorem goal_A_DQS : ¬ (∀ t : B, C (S (Q (D t)))) := by
  intro h
  have hp : Prime (S (Q (D (⟨2, by decide⟩ : B)))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms goal_A_DQS

theorem goal_A_DQD (t : B) : C (D (Q (D t))) :=
  node_A_DQD_0 t
#print axioms goal_A_DQD

theorem goal_A_DQQ (t : B) : C (Q (Q (D t))) :=
  node_A_DQQ_0 t
#print axioms goal_A_DQQ

theorem goal_A_QSS : ¬ (∀ t : B, C (S (S (Q t)))) := by
  intro h
  have hp : Prime (S (S (Q (⟨3, by decide⟩ : B)))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms goal_A_QSS

theorem goal_A_QSD (t : B) : C (D (S (Q t))) :=
  node_A_QSD_0 t
#print axioms goal_A_QSD

theorem goal_A_QSQ (t : B) : C (Q (S (Q t))) :=
  node_A_QSQ_0 t
#print axioms goal_A_QSQ

theorem goal_A_QDS : ¬ (∀ t : B, C (S (D (Q t)))) := by
  intro h
  have hp : Prime (S (D (Q (⟨3, by decide⟩ : B)))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms goal_A_QDS

theorem goal_A_QDD (t : B) : C (D (D (Q t))) :=
  node_A_QDD_0 t
#print axioms goal_A_QDD

theorem goal_A_QDQ (t : B) : C (Q (D (Q t))) :=
  node_A_QDQ_0 t
#print axioms goal_A_QDQ

theorem goal_A_QQS : ¬ (∀ t : B, C (S (Q (Q t)))) := by
  intro h
  have hp : Prime (S (Q (Q (⟨2, by decide⟩ : B)))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms goal_A_QQS

theorem goal_A_QQD (t : B) : C (D (Q (Q t))) :=
  node_A_QQD_0 t
#print axioms goal_A_QQD

theorem goal_A_QQQ (t : B) : C (Q (Q (Q t))) :=
  node_A_QQ_0 (Q t)
#print axioms goal_A_QQQ

theorem goal_W_SSS : ¬ (∀ t : B, W t → C (S (S (S t)))) := by
  intro h
  have hp : Prime (S (S (S (⟨4, by decide⟩ : B)))).val := primeCert 7 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms goal_W_SSS

theorem goal_W_SSD (t : B) (ht : W t) : C (D (S (S t))) :=
  node_W_SSD_0 t ht
#print axioms goal_W_SSD

theorem goal_W_SSQ (t : B) (ht : W t) : C (Q (S (S t))) :=
  node_W_SSQ_0 t ht
#print axioms goal_W_SSQ

theorem goal_W_SDS : ¬ (∀ t : B, W t → C (S (D (S t)))) := by
  intro h
  have hp : Prime (S (D (S (⟨4, by decide⟩ : B)))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms goal_W_SDS

theorem goal_W_SDD (t : B) (ht : W t) : C (D (D (S t))) :=
  node_W_SDD_0 t ht
#print axioms goal_W_SDD

theorem goal_W_SDQ (t : B) (ht : W t) : C (Q (D (S t))) :=
  node_W_SDQ_0 t ht
#print axioms goal_W_SDQ

theorem goal_W_SQS : ¬ (∀ t : B, W t → C (S (Q (S t)))) := by
  intro h
  have hp : Prime (S (Q (S (⟨9, by decide⟩ : B)))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms goal_W_SQS

theorem goal_W_SQD (t : B) (ht : W t) : C (D (Q (S t))) :=
  node_W_SQD_0 t ht
#print axioms goal_W_SQD

theorem goal_W_SQQ (t : B) (_ht : W t) : C (Q (Q (S t))) :=
  node_A_QQ_0 (S t)
#print axioms goal_W_SQQ

theorem goal_W_DSS (t : B) (ht : W t) : C (S (S (D t))) :=
  node_W_DSS_0 t ht
#print axioms goal_W_DSS

theorem goal_W_DSD (t : B) (ht : W t) : C (D (S (D t))) :=
  node_W_DSD_0 t ht
#print axioms goal_W_DSD

theorem goal_W_DSQ (t : B) (ht : W t) : C (Q (S (D t))) :=
  node_W_DSQ_0 t ht
#print axioms goal_W_DSQ

theorem goal_W_DDS : ¬ (∀ t : B, W t → C (S (D (D t)))) := by
  intro h
  have hp : Prime (S (D (D (⟨4, by decide⟩ : B)))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms goal_W_DDS

theorem goal_W_DDD (t : B) (ht : W t) : C (D (D (D t))) :=
  node_W_DDD_0 t ht
#print axioms goal_W_DDD

theorem goal_W_DDQ (t : B) (ht : W t) : C (Q (D (D t))) :=
  node_W_DDQ_0 t ht
#print axioms goal_W_DDQ

theorem goal_W_DQS (t : B) (ht : W t) : C (S (Q (D t))) :=
  node_W_DQS_0 t ht
#print axioms goal_W_DQS

theorem goal_W_DQD (t : B) (ht : W t) : C (D (Q (D t))) :=
  node_W_DQD_0 t ht
#print axioms goal_W_DQD

theorem goal_W_DQQ (t : B) (_ht : W t) : C (Q (Q (D t))) :=
  node_A_QQ_0 (D t)
#print axioms goal_W_DQQ

theorem goal_W_QSS : ¬ (∀ t : B, W t → C (S (S (Q t)))) := by
  intro h
  have hp : Prime (S (S (Q (⟨9, by decide⟩ : B)))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms goal_W_QSS

theorem goal_W_QSD (t : B) (_ht : W t) : C (D (S (Q t))) :=
  node_A_SD_0 (Q t)
#print axioms goal_W_QSD

theorem goal_W_QSQ (t : B) (_ht : W t) : C (Q (S (Q t))) :=
  node_A_SQ_0 (Q t)
#print axioms goal_W_QSQ

theorem goal_W_QDS : ¬ (∀ t : B, W t → C (S (D (Q t)))) := by
  intro h
  have hp : Prime (S (D (Q (⟨9, by decide⟩ : B)))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms goal_W_QDS

theorem goal_W_QDD (t : B) (ht : W t) : C (D (D (Q t))) :=
  node_W_QDD_0 t ht
#print axioms goal_W_QDD

theorem goal_W_QDQ (t : B) (_ht : W t) : C (Q (D (Q t))) :=
  node_A_DQ_0 (Q t)
#print axioms goal_W_QDQ

theorem goal_W_QQS : ¬ (∀ t : B, W t → C (S (Q (Q t)))) := by
  intro h
  have hp : Prime (S (Q (Q (⟨4, by decide⟩ : B)))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms goal_W_QQS

theorem goal_W_QQD (t : B) (_ht : W t) : C (D (Q (Q t))) :=
  node_A_QD_0 (Q t)
#print axioms goal_W_QQD

theorem goal_W_QQQ (t : B) (_ht : W t) : C (Q (Q (Q t))) :=
  node_A_QQ_0 (Q t)
#print axioms goal_W_QQQ

end ProofNodes
