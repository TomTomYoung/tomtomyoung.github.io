import Discovery
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem sq_A_Q (t : B) : W (Q t) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨2 + 1*x,?_⟩
  change (t.val*t.val) = _
  rw [hx]
  grind only
#print axioms sq_A_Q

theorem sq_A_SQ (t : B) : W (Q (S t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨3 + 1*x,?_⟩
  change ((t.val+1)*(t.val+1)) = _
  rw [hx]
  grind only
#print axioms sq_A_SQ

theorem sq_A_DQ (t : B) : W (Q (D t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨4 + 2*x,?_⟩
  change ((2*t.val)*(2*t.val)) = _
  rw [hx]
  grind only
#print axioms sq_A_DQ

theorem sq_A_QQ (t : B) : W (Q (Q t)) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨4 + 4*x + 1*x*x,?_⟩
  change ((t.val*t.val)*(t.val*t.val)) = _
  rw [hx]
  grind only
#print axioms sq_A_QQ

theorem sq_A_SSQ (t : B) : W (Q (S (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨4 + 1*x,?_⟩
  change (((t.val+1)+1)*((t.val+1)+1)) = _
  rw [hx]
  grind only
#print axioms sq_A_SSQ

theorem sq_A_SDQ (t : B) : W (Q (D (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨6 + 2*x,?_⟩
  change ((2*(t.val+1))*(2*(t.val+1))) = _
  rw [hx]
  grind only
#print axioms sq_A_SDQ

theorem sq_A_SQQ (t : B) : W (Q (Q (S t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨9 + 6*x + 1*x*x,?_⟩
  change (((t.val+1)*(t.val+1))*((t.val+1)*(t.val+1))) = _
  rw [hx]
  grind only
#print axioms sq_A_SQQ

theorem sq_A_DSQ (t : B) : W (Q (S (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨5 + 2*x,?_⟩
  change (((2*t.val)+1)*((2*t.val)+1)) = _
  rw [hx]
  grind only
#print axioms sq_A_DSQ

theorem sq_A_DDQ (t : B) : W (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨8 + 4*x,?_⟩
  change ((2*(2*t.val))*(2*(2*t.val))) = _
  rw [hx]
  grind only
#print axioms sq_A_DDQ

theorem sq_A_DQQ (t : B) : W (Q (Q (D t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨16 + 16*x + 4*x*x,?_⟩
  change (((2*t.val)*(2*t.val))*((2*t.val)*(2*t.val))) = _
  rw [hx]
  grind only
#print axioms sq_A_DQQ

theorem sq_A_QSQ (t : B) : W (Q (S (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨5 + 4*x + 1*x*x,?_⟩
  change (((t.val*t.val)+1)*((t.val*t.val)+1)) = _
  rw [hx]
  grind only
#print axioms sq_A_QSQ

theorem sq_A_QDD (t : B) : W (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨4 + 2*x,?_⟩
  change (2*(2*(t.val*t.val))) = _
  rw [hx]
  grind only
#print axioms sq_A_QDD

theorem sq_A_QDQ (t : B) : W (Q (D (Q t))) := by
  obtain ⟨x,hx⟩ := coordinates t
  refine ⟨8 + 8*x + 2*x*x,?_⟩
  change ((2*(t.val*t.val))*(2*(t.val*t.val))) = _
  rw [hx]
  grind only
#print axioms sq_A_QDQ

theorem sq_W_Q (t : B) (ht : W t) : W (Q t) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨4 + 4*x + 1*x*x,?_⟩
  change (t.val*t.val) = _
  rw [hx]
  grind only
#print axioms sq_W_Q

theorem sq_W_SQ (t : B) (ht : W t) : W (Q (S t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨5 + 4*x + 1*x*x,?_⟩
  change ((t.val+1)*(t.val+1)) = _
  rw [hx]
  grind only
#print axioms sq_W_SQ

theorem sq_W_DD (t : B) (ht : W t) : W (D (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨4 + 2*x,?_⟩
  change (2*(2*t.val)) = _
  rw [hx]
  grind only
#print axioms sq_W_DD

theorem sq_W_DQ (t : B) (ht : W t) : W (Q (D t)) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨8 + 8*x + 2*x*x,?_⟩
  change ((2*t.val)*(2*t.val)) = _
  rw [hx]
  grind only
#print axioms sq_W_DQ

theorem sq_W_SSQ (t : B) (ht : W t) : W (Q (S (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨6 + 4*x + 1*x*x,?_⟩
  change (((t.val+1)+1)*((t.val+1)+1)) = _
  rw [hx]
  grind only
#print axioms sq_W_SSQ

theorem sq_W_SDQ (t : B) (ht : W t) : W (Q (D (S t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨10 + 8*x + 2*x*x,?_⟩
  change ((2*(t.val+1))*(2*(t.val+1))) = _
  rw [hx]
  grind only
#print axioms sq_W_SDQ

theorem sq_W_DSQ (t : B) (ht : W t) : W (Q (S (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨9 + 8*x + 2*x*x,?_⟩
  change (((2*t.val)+1)*((2*t.val)+1)) = _
  rw [hx]
  grind only
#print axioms sq_W_DSQ

theorem sq_W_DDQ (t : B) (ht : W t) : W (Q (D (D t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨16 + 16*x + 4*x*x,?_⟩
  change ((2*(2*t.val))*(2*(2*t.val))) = _
  rw [hx]
  grind only
#print axioms sq_W_DDQ

theorem sq_W_QDD (t : B) (ht : W t) : W (D (D (Q t))) := by
  obtain ⟨x,hx⟩ := squareCoordinates t ht
  refine ⟨8 + 8*x + 2*x*x,?_⟩
  change (2*(2*(t.val*t.val))) = _
  rw [hx]
  grind only
#print axioms sq_W_QDD

end ProofNodes
