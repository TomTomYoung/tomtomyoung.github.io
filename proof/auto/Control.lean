import Base
namespace AutoSum
-- Equality alone does not imply equality after the inferred updates.
theorem needRelation :
    let x : Int := 2
    let t : Int := 4
    let a : Int := 2
    let b : Int := 2
    t - a*b = 0 ∧
    x^4*t+1+x^2 - (x^2*a+1+x)*(x^2*b+1-x) = -8 := by decide +kernel
end AutoSum
#print axioms AutoSum.needRelation
