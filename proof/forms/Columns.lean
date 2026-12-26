import Series
import Remainder
namespace ProofNodes.Series
theorem convertFactors (t : B) (h : Factors t.val) : C t := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact fromProduct t a b ha hb e
theorem form_QQSDDSDDDDS (x : Nat) (hx : 2 ≤ x) : Factors (81 + 64*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(17 + 20*z + 8*z^2),(65 + 44*z + 8*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QQSDDSDDDDS (x : B) : C (run [.sq,.sq,.inc,.twice,.twice,.inc,.twice,.twice,.twice,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.sq,.inc,.twice,.twice,.inc,.twice,.twice,.twice,.twice,.inc] x).val = (81 + 64*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QQSDDSDDDDS x.val x.property

theorem column_W_QSDDSDDDDS (t : B) (ht : W t) : C (run [.sq,.inc,.twice,.twice,.inc,.twice,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QQSDDSDDDDS (run [] a)

theorem form_QSSSQSSDSSDS (x : Nat) (hx : 2 ≤ x) : Factors (49 + 24*x^2 + 4*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(11 + 6*z + 2*z^2),(19 + 10*z + 2*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QSSSQSSDSSDS (x : B) : C (run [.sq,.inc,.inc,.inc,.sq,.inc,.inc,.twice,.inc,.inc,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.inc,.inc,.inc,.sq,.inc,.inc,.twice,.inc,.inc,.twice,.inc] x).val = (49 + 24*x.val^2 + 4*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QSSSQSSDSSDS x.val x.property

theorem column_W_SSSQSSDSSDS (t : B) (ht : W t) : C (run [.inc,.inc,.inc,.sq,.inc,.inc,.twice,.inc,.inc,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QSSSQSSDSSDS (run [] a)

theorem form_QSSDQSSDDDDS (x : Nat) (hx : 2 ≤ x) : Factors (289 + 256*x^2 + 64*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(41 + 28*z + 8*z^2),(57 + 36*z + 8*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QSSDQSSDDDDS (x : B) : C (run [.sq,.inc,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.twice,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.inc,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.twice,.twice,.inc] x).val = (289 + 256*x.val^2 + 64*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QSSDQSSDDDDS x.val x.property

theorem column_W_SSDQSSDDDDS (t : B) (ht : W t) : C (run [.inc,.inc,.twice,.sq,.inc,.inc,.twice,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QSSDQSSDDDDS (run [] a)

theorem form_QSSQSDDSSSSS (x : Nat) (hx : 2 ≤ x) : Factors (25 + 16*x^2 + 4*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(9 + 6*z + 2*z^2),(17 + 10*z + 2*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QSSQSDDSSSSS (x : B) : C (run [.sq,.inc,.inc,.sq,.inc,.twice,.twice,.inc,.inc,.inc,.inc,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.inc,.inc,.sq,.inc,.twice,.twice,.inc,.inc,.inc,.inc,.inc] x).val = (25 + 16*x.val^2 + 4*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QSSQSDDSSSSS x.val x.property

theorem column_W_SSQSDDSSSSS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.inc,.twice,.twice,.inc,.inc,.inc,.inc,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QSSQSDDSSSSS (run [] a)

theorem form_QSSQDSDDDDDS (x : Nat) (hx : 2 ≤ x) : Factors (289 + 256*x^2 + 64*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(41 + 28*z + 8*z^2),(57 + 36*z + 8*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QSSQDSDDDDDS (x : B) : C (run [.sq,.inc,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.twice,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.inc,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.twice,.twice,.inc] x).val = (289 + 256*x.val^2 + 64*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QSSQDSDDDDDS x.val x.property

theorem column_W_SSQDSDDDDDS (t : B) (ht : W t) : C (run [.inc,.inc,.sq,.twice,.inc,.twice,.twice,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QSSQDSDDDDDS (run [] a)

theorem form_QSDSQSDSDDDS (x : Nat) (hx : 2 ≤ x) : Factors (169 + 192*x^2 + 64*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(37 + 28*z + 8*z^2),(53 + 36*z + 8*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QSDSQSDSDDDS (x : B) : C (run [.sq,.inc,.twice,.inc,.sq,.inc,.twice,.inc,.twice,.twice,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.inc,.twice,.inc,.sq,.inc,.twice,.inc,.twice,.twice,.twice,.inc] x).val = (169 + 192*x.val^2 + 64*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QSDSQSDSDDDS x.val x.property

theorem column_W_SDSQSDSDDDS (t : B) (ht : W t) : C (run [.inc,.twice,.inc,.sq,.inc,.twice,.inc,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QSDSQSDSDDDS (run [] a)

theorem form_QQSDDDSSDDDS (x : Nat) (hx : 2 ≤ x) : Factors (81 + 64*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(17 + 20*z + 8*z^2),(65 + 44*z + 8*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QQSDDDSSDDDS (x : B) : C (run [.sq,.sq,.inc,.twice,.twice,.twice,.inc,.inc,.twice,.twice,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.sq,.inc,.twice,.twice,.twice,.inc,.inc,.twice,.twice,.twice,.inc] x).val = (81 + 64*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QQSDDDSSDDDS x.val x.property

theorem column_W_QSDDDSSDDDS (t : B) (ht : W t) : C (run [.sq,.inc,.twice,.twice,.twice,.inc,.inc,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QQSDDDSSDDDS (run [] a)

theorem form_QQDSSDSDDDDS (x : Nat) (hx : 2 ≤ x) : Factors (81 + 64*x^4) := by
  obtain ⟨z,hz⟩ : ∃ z, x=z+2 := ⟨x-2,by omega⟩
  refine ⟨(17 + 20*z + 8*z^2),(65 + 44*z + 8*z^2),by omega,by omega,?_⟩
  rw [hz]
  grind only

theorem trail_QQDSSDSDDDDS (x : B) : C (run [.sq,.sq,.twice,.inc,.inc,.twice,.inc,.twice,.twice,.twice,.twice,.inc] x) := by
  apply convertFactors
  have h : (run [.sq,.sq,.twice,.inc,.inc,.twice,.inc,.twice,.twice,.twice,.twice,.inc] x).val = (81 + 64*x.val^4) := by
    simp only [run,act,S,Q,D]
    grind only
  rw [h]
  exact form_QQDSSDSDDDDS x.val x.property

theorem column_W_QDSSDSDDDDS (t : B) (ht : W t) : C (run [.sq,.twice,.inc,.inc,.twice,.inc,.twice,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QQDSSDSDDDDS (run [] a)

theorem column_A_QQSDDSDDDDS (t : B) : C (run [.sq,.sq,.inc,.twice,.twice,.inc,.twice,.twice,.twice,.twice,.inc] t) := by
  exact trail_QQSDDSDDDDS (run [] t)

theorem column_W_QQSDDSDDDDS (t : B) (ht : W t) : C (run [.sq,.sq,.inc,.twice,.twice,.inc,.twice,.twice,.twice,.twice,.inc] t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact trail_QQSDDSDDDDS (run [.sq] a)

end ProofNodes.Series
