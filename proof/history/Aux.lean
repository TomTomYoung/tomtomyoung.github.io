import Base
namespace ProofNodes
theorem badEven {x : B} (h : O x) : ¬ E x := by unfold E O at *; omega
theorem badOdd {x : B} (h : E x) : ¬ O x := by unfold E O at *; omega
theorem badX {x n : B} (h : E x) : ¬ X n x := fun a => badOdd h (r23 a)
theorem badM {x n : B} (h : O x) : ¬ M n x := fun a => badEven h (r18 a)
theorem badW {x : B} (h : R x) : ¬ W x := fun a => incompatible h (r26 a)
theorem badC {x : B} (h : R x) : ¬ C x := incompatible h
theorem badR {x : B} (h : C x) : ¬ R x := fun a => incompatible a h
theorem back2 {x : B} (e : E x) : P x = ⟨2,by decide⟩ := Subtype.ext (leastEven e)
theorem leadingP (x : B) (e : E x) : P (P x) = ⟨2,by decide⟩ := (leastAgain x).trans (back2 e)
theorem viaQ (x : B) (e : E x) : P (Q x) = ⟨2,by decide⟩ := (leastSquare x).trans (back2 e)
theorem viaF (x : B) (_e : E x) : P (F x) = ⟨2,by decide⟩ := back2 (r18 (factAll x))
theorem viaL (x : B) (_e : E x) : P (L x) = ⟨2,by decide⟩ := back2 (r18 (lcmAll x))
theorem viaD (x : B) (_e : E x) : P (D x) = ⟨2,by decide⟩ := back2 (r17 x)
theorem viaI (x : B) (e : E x) : P x = ⟨2,by decide⟩ := back2 e
theorem evenInput (n : B) : ∃ t : B, G n t ∧ H n t ∧ M n t ∧ E t ∧ W t ∧ C t := by
  have g := r05 (r01 n)
  have h := r04 g
  have m := r13 (factAll n)
  exact ⟨_,r09 h,h,m,r18 m,r25 _,r26 (r25 _)⟩
theorem oddInput (n : B) : ∃ t : B, G n t ∧ H n t ∧ O t ∧ W t ∧ C t ∧ P t = ⟨3,by decide⟩ := by
  let a := S (D n)
  let b : B := ⟨3*a.val, by have := a.property; omega⟩
  have o : O b := by
    have ho : a.val % 2 = 1 := r19 (r17 n)
    change 3*a.val % 2 = 1
    omega
  have g : G n b := by
    change n.val ≤ 3*(2*n.val+1)
    omega
  have eq : P b = ⟨3,by decide⟩ := by
    have le : (P b).val ≤ 3 :=
      (leastSpec b.property).2.2 3 (by decide) (Nat.dvd_mul_right _ _)
    have odd : (P b).val % 2 = 1 := leastOdd o
    have := (P b).property
    apply Subtype.ext
    change (P b).val = 3
    omega
  have h := r04 g
  exact ⟨_,r09 h,h,r22 o,r25 _,r26 (r25 _),(leastSquare b).trans eq⟩
end ProofNodes
