import Base
namespace AutoSum
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
namespace g1_2_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^2*t+(1 + x)) (1*a+(0)) (x^2*b+(1)) = x^2 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x + x^2 + x^3) (x^2) (1 + x) k) (seq (1 + x) (1) (0) k) (seq (1 + x^2) (x^2) (1) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^1) (4 + 2*k) : Int) = seq (1 + (y : Int) + (y : Int)^2 + (y : Int)^3) ((y:Int)^2) (1 + (y : Int)) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 2*(k+1) = (4 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^1) (4 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^2*(1 + x^2)+(1)-(1 + x^2)) := by
    apply evaluateBound x (x^2*(1 + x^2)+(1)-(1 + x^2)) 16 (8 + 4*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^2) (x^2) (1) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g1_2_4

namespace g1_4_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^4*t+(1 + x + x^2 + x^3)) (1*a+(0)) (x^4*b+(1 + x^2)) = x^4 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x + x^2 + x^3) (x^4) (1 + x + x^2 + x^3) k) (seq (1 + x) (1) (0) k) (seq (1 + x^2) (x^4) (1 + x^2) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^1) (4 + 4*k) : Int) = seq (1 + (y : Int) + (y : Int)^2 + (y : Int)^3) ((y:Int)^4) (1 + (y : Int) + (y : Int)^2 + (y : Int)^3) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 4*(k+1) = (4 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^1) (4 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^4*(1 + x^2)+(1 + x^2)-(1 + x^2)) := by
    apply evaluateBound x (x^4*(1 + x^2)+(1 + x^2)-(1 + x^2)) 80 (40 + 20*x + 10*x^2 + 5*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^2) (x^4) (1 + x^2) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g1_4_4

namespace g1_4_6
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^4*t+(1 + x + x^2 + x^3)) (1*a+(0)) (x^4*b+(1 + x^2)) = x^4 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x + x^2 + x^3 + x^4 + x^5) (x^4) (1 + x + x^2 + x^3) k) (seq (1 + x) (1) (0) k) (seq (1 + x^2 + x^4) (x^4) (1 + x^2) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^1) (6 + 4*k) : Int) = seq (1 + (y : Int) + (y : Int)^2 + (y : Int)^3 + (y : Int)^4 + (y : Int)^5) ((y:Int)^4) (1 + (y : Int) + (y : Int)^2 + (y : Int)^3) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 6 + 4*(k+1) = (6 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^1) (6 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^2 + x^4) := by
    apply evaluateBound x (1 + x^2 + x^4) 21 (10 + 5*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^4*(1 + x^2 + x^4)+(1 + x^2)-(1 + x^2 + x^4)) := by
    apply evaluateBound x (x^4*(1 + x^2 + x^4)+(1 + x^2)-(1 + x^2 + x^4)) 320 (160 + 80*x + 40*x^2 + 20*x^3 + 10*x^4 + 5*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^2 + x^4) (x^4) (1 + x^2) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g1_4_6

namespace g2_2_3
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^2 + x^3)*a + (-x^2 - x^3)*b + (2*x^2)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^4*t+(1 + x^2)) (x^2*a+(1 + x)) (x^2*b+(1 - x)) = x^4 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^4*t+(1 + x^2)) (x^2*a+(1 + x)) (x^2*b+(1 - x)) = x^2 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4) (x^4) (1 + x^2) k) (seq (1 + x + x^2) (x^2) (1 + x) k) (seq (1 - x + x^2) (x^2) (1 - x) k) = 0 ∧
    R1 x (seq (1 + x^2 + x^4) (x^4) (1 + x^2) k) (seq (1 + x + x^2) (x^2) (1 + x) k) (seq (1 - x + x^2) (x^2) (1 - x) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (3 + 2*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4) ((y:Int)^4) (1 + (y : Int)^2) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 2*(k+1) = (3 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (3 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x + x^2) := by
    apply evaluateBound x (1 + x + x^2) 7 (3 + x) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^2*(1 + x + x^2)+(1 + x)-(1 + x + x^2)) := by
    apply evaluateBound x (x^2*(1 + x + x^2)+(1 + x)-(1 + x + x^2)) 24 (12 + 6*x + 3*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x + x^2) (x^2) (1 + x) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2) := by
    apply evaluateBound x (1 - x + x^2) 3 (1 + x) _ hx
    · omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^2*(1 - x + x^2)+(1 - x)-(1 - x + x^2)) := by
    apply evaluateBound x (x^2*(1 - x + x^2)+(1 - x)-(1 - x + x^2)) 8 (4 + 2*x + x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x + x^2) (x^2) (1 - x) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_2_3

namespace g2_2_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^2)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^4*t+(1 + x^2)) (1*a+(0)) (x^4*b+(1)) = x^4 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4 + x^6) (x^4) (1 + x^2) k) (seq (1 + x^2) (1) (0) k) (seq (1 + x^4) (x^4) (1) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (4 + 2*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6) ((y:Int)^4) (1 + (y : Int)^2) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 2*(k+1) = (4 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (4 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^4) := by
    apply evaluateBound x (1 + x^4) 17 (8 + 4*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^4*(1 + x^4)+(1)-(1 + x^4)) := by
    apply evaluateBound x (x^4*(1 + x^4)+(1)-(1 + x^4)) 256 (128 + 64*x + 32*x^2 + 16*x^3 + 8*x^4 + 4*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^4) (x^4) (1) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_2_4

namespace g2_3_3
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x - x^2)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^6*t+(1 + x^2 + x^4)) (1*a+(0)) (x^6*b+(1 - x + x^2)) = x^6 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4) (x^6) (1 + x^2 + x^4) k) (seq (1 + x + x^2) (1) (0) k) (seq (1 - x + x^2) (x^6) (1 - x + x^2) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (3 + 3*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4) ((y:Int)^6) (1 + (y : Int)^2 + (y : Int)^4) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 3*(k+1) = (3 + 3*k) + 3 by omega,seq,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (3 + 3*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x + x^2) := by
    apply evaluateBound x (1 + x + x^2) 7 (3 + x) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 - x + x^2) := by
    apply evaluateBound x (1 - x + x^2) 3 (1 + x) _ hx
    · omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^6*(1 - x + x^2)+(1 - x + x^2)-(1 - x + x^2)) := by
    apply evaluateBound x (x^6*(1 - x + x^2)+(1 - x + x^2)-(1 - x + x^2)) 192 (96 + 48*x + 24*x^2 + 12*x^3 + 6*x^4 + 3*x^5 + x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x + x^2) (x^6) (1 - x + x^2) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_3_3

namespace g2_4_3
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^4 + x^5 - x^6 + x^7)*a + (-x^4 - x^5 - x^6 - x^7)*b + (2*x^4 + 2*x^6)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^8*t+(1 + x^2 + x^4 + x^6)) (x^4*a+(1 + x + x^2 + x^3)) (x^4*b+(1 - x + x^2 - x^3)) = x^8 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^8*t+(1 + x^2 + x^4 + x^6)) (x^4*a+(1 + x + x^2 + x^3)) (x^4*b+(1 - x + x^2 - x^3)) = x^4 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 + x + x^2) (x^4) (1 + x + x^2 + x^3) k) (seq (1 - x + x^2) (x^4) (1 - x + x^2 - x^3) k) = 0 ∧
    R1 x (seq (1 + x^2 + x^4) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 + x + x^2) (x^4) (1 + x + x^2 + x^3) k) (seq (1 - x + x^2) (x^4) (1 - x + x^2 - x^3) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (3 + 4*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4) ((y:Int)^8) (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 4*(k+1) = (3 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (3 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x + x^2) := by
    apply evaluateBound x (1 + x + x^2) 7 (3 + x) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^4*(1 + x + x^2)+(1 + x + x^2 + x^3)-(1 + x + x^2)) := by
    apply evaluateBound x (x^4*(1 + x + x^2)+(1 + x + x^2 + x^3)-(1 + x + x^2)) 120 (60 + 30*x + 15*x^2 + 7*x^3 + 3*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x + x^2) (x^4) (1 + x + x^2 + x^3) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2) := by
    apply evaluateBound x (1 - x + x^2) 3 (1 + x) _ hx
    · omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^4*(1 - x + x^2)+(1 - x + x^2 - x^3)-(1 - x + x^2)) := by
    apply evaluateBound x (x^4*(1 - x + x^2)+(1 - x + x^2 - x^3)-(1 - x + x^2)) 40 (20 + 10*x + 5*x^2 + 3*x^3 + x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x + x^2) (x^4) (1 - x + x^2 - x^3) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_4_3

namespace g2_4_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^2)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^8*t+(1 + x^2 + x^4 + x^6)) (1*a+(0)) (x^8*b+(1 + x^4)) = x^8 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4 + x^6) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 + x^2) (1) (0) k) (seq (1 + x^4) (x^8) (1 + x^4) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (4 + 4*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6) ((y:Int)^8) (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 4*(k+1) = (4 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (4 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^4) := by
    apply evaluateBound x (1 + x^4) 17 (8 + 4*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^8*(1 + x^4)+(1 + x^4)-(1 + x^4)) := by
    apply evaluateBound x (x^8*(1 + x^4)+(1 + x^4)-(1 + x^4)) 4352 (2176 + 1088*x + 544*x^2 + 272*x^3 + 136*x^4 + 68*x^5 + 34*x^6 + 17*x^7 + 8*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^4) (x^8) (1 + x^4) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_4_4

namespace g2_4_5
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^4 + x^5 - x^6 + x^7)*a + (-x^4 - x^5 - x^6 - x^7)*b + (2*x^4 + 2*x^6)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^8*t+(1 + x^2 + x^4 + x^6)) (x^4*a+(1 + x + x^2 + x^3)) (x^4*b+(1 - x + x^2 - x^3)) = x^8 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^8*t+(1 + x^2 + x^4 + x^6)) (x^4*a+(1 + x + x^2 + x^3)) (x^4*b+(1 - x + x^2 - x^3)) = x^4 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4 + x^6 + x^8) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 + x + x^2 + x^3 + x^4) (x^4) (1 + x + x^2 + x^3) k) (seq (1 - x + x^2 - x^3 + x^4) (x^4) (1 - x + x^2 - x^3) k) = 0 ∧
    R1 x (seq (1 + x^2 + x^4 + x^6 + x^8) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 + x + x^2 + x^3 + x^4) (x^4) (1 + x + x^2 + x^3) k) (seq (1 - x + x^2 - x^3 + x^4) (x^4) (1 - x + x^2 - x^3) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (5 + 4*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6 + (y : Int)^8) ((y:Int)^8) (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 5 + 4*(k+1) = (5 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (5 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x + x^2 + x^3 + x^4) := by
    apply evaluateBound x (1 + x + x^2 + x^3 + x^4) 31 (15 + 7*x + 3*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^4*(1 + x + x^2 + x^3 + x^4)+(1 + x + x^2 + x^3)-(1 + x + x^2 + x^3 + x^4)) := by
    apply evaluateBound x (x^4*(1 + x + x^2 + x^3 + x^4)+(1 + x + x^2 + x^3)-(1 + x + x^2 + x^3 + x^4)) 480 (240 + 120*x + 60*x^2 + 30*x^3 + 15*x^4 + 7*x^5 + 3*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x + x^2 + x^3 + x^4) (x^4) (1 + x + x^2 + x^3) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2 - x^3 + x^4) := by
    apply evaluateBound x (1 - x + x^2 - x^3 + x^4) 11 (5 + 3*x + x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^4*(1 - x + x^2 - x^3 + x^4)+(1 - x + x^2 - x^3)-(1 - x + x^2 - x^3 + x^4)) := by
    apply evaluateBound x (x^4*(1 - x + x^2 - x^3 + x^4)+(1 - x + x^2 - x^3)-(1 - x + x^2 - x^3 + x^4)) 160 (80 + 40*x + 20*x^2 + 10*x^3 + 5*x^4 + 3*x^5 + x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x + x^2 - x^3 + x^4) (x^4) (1 - x + x^2 - x^3) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_4_5

namespace g2_4_6
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^2)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^8*t+(1 + x^2 + x^4 + x^6)) (1*a+(0)) (x^8*b+(1 + x^4)) = x^8 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^2 + x^4 + x^6 + x^8 + x^10) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 + x^2) (1) (0) k) (seq (1 + x^4 + x^8) (x^8) (1 + x^4) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^2) (6 + 4*k) : Int) = seq (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6 + (y : Int)^8 + (y : Int)^10) ((y:Int)^8) (1 + (y : Int)^2 + (y : Int)^4 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 6 + 4*(k+1) = (6 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^2) (6 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^4 + x^8) := by
    apply evaluateBound x (1 + x^4 + x^8) 273 (136 + 68*x + 34*x^2 + 17*x^3 + 8*x^4 + 4*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^8*(1 + x^4 + x^8)+(1 + x^4)-(1 + x^4 + x^8)) := by
    apply evaluateBound x (x^8*(1 + x^4 + x^8)+(1 + x^4)-(1 + x^4 + x^8)) 69632 (34816 + 17408*x + 8704*x^2 + 4352*x^3 + 2176*x^4 + 1088*x^5 + 544*x^6 + 272*x^7 + 136*x^8 + 68*x^9 + 34*x^10 + 17*x^11 + 8*x^12 + 4*x^13 + 2*x^14 + x^15) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^4 + x^8) (x^8) (1 + x^4) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g2_4_6

namespace g3_2_2
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x - x^2)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^6*t+(1 + x^3)) (x^6*a+(1 + x)) (1*b+(0)) = x^6 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^3) (x^6) (1 + x^3) k) (seq (1 + x) (x^6) (1 + x) k) (seq (1 - x + x^2) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^3) (2 + 2*k) : Int) = seq (1 + (y : Int)^3) ((y:Int)^6) (1 + (y : Int)^3) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 2 + 2*(k+1) = (2 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^3) (2 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^6*(1 + x)+(1 + x)-(1 + x)) := by
    apply evaluateBound x (x^6*(1 + x)+(1 + x)-(1 + x)) 192 (96 + 48*x + 24*x^2 + 12*x^3 + 6*x^4 + 3*x^5 + x^6) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x) (x^6) (1 + x) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2) := by
    apply evaluateBound x (1 - x + x^2) 3 (1 + x) _ hx
    · omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g3_2_2

namespace g3_2_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^3)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^6*t+(1 + x^3)) (1*a+(0)) (x^6*b+(1)) = x^6 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^3 + x^6 + x^9) (x^6) (1 + x^3) k) (seq (1 + x^3) (1) (0) k) (seq (1 + x^6) (x^6) (1) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^3) (4 + 2*k) : Int) = seq (1 + (y : Int)^3 + (y : Int)^6 + (y : Int)^9) ((y:Int)^6) (1 + (y : Int)^3) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 2*(k+1) = (4 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^3) (4 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3) := by
    apply evaluateBound x (1 + x^3) 9 (4 + 2*x + x^2) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^6) := by
    apply evaluateBound x (1 + x^6) 65 (32 + 16*x + 8*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^6*(1 + x^6)+(1)-(1 + x^6)) := by
    apply evaluateBound x (x^6*(1 + x^6)+(1)-(1 + x^6)) 4096 (2048 + 1024*x + 512*x^2 + 256*x^3 + 128*x^4 + 64*x^5 + 32*x^6 + 16*x^7 + 8*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^6) (x^6) (1) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g3_2_4

namespace g3_4_2
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x - x^2)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^3 + x^6 + x^9)) (x^12*a+(1 + x + x^6 + x^7)) (1*b+(0)) = x^12 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^3) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 + x) (x^12) (1 + x + x^6 + x^7) k) (seq (1 - x + x^2) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^3) (2 + 4*k) : Int) = seq (1 + (y : Int)^3) ((y:Int)^12) (1 + (y : Int)^3 + (y : Int)^6 + (y : Int)^9) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 2 + 4*(k+1) = (2 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^3) (2 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^12*(1 + x)+(1 + x + x^6 + x^7)-(1 + x)) := by
    apply evaluateBound x (x^12*(1 + x)+(1 + x + x^6 + x^7)-(1 + x)) 12480 (6240 + 3120*x + 1560*x^2 + 780*x^3 + 390*x^4 + 195*x^5 + 97*x^6 + 48*x^7 + 24*x^8 + 12*x^9 + 6*x^10 + 3*x^11 + x^12) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x) (x^12) (1 + x + x^6 + x^7) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2) := by
    apply evaluateBound x (1 - x + x^2) 3 (1 + x) _ hx
    · omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g3_4_2

namespace g3_4_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^3)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^3 + x^6 + x^9)) (1*a+(0)) (x^12*b+(1 + x^6)) = x^12 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^3 + x^6 + x^9) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 + x^3) (1) (0) k) (seq (1 + x^6) (x^12) (1 + x^6) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^3) (4 + 4*k) : Int) = seq (1 + (y : Int)^3 + (y : Int)^6 + (y : Int)^9) ((y:Int)^12) (1 + (y : Int)^3 + (y : Int)^6 + (y : Int)^9) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 4*(k+1) = (4 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^3) (4 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3) := by
    apply evaluateBound x (1 + x^3) 9 (4 + 2*x + x^2) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^6) := by
    apply evaluateBound x (1 + x^6) 65 (32 + 16*x + 8*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^12*(1 + x^6)+(1 + x^6)-(1 + x^6)) := by
    apply evaluateBound x (x^12*(1 + x^6)+(1 + x^6)-(1 + x^6)) 266240 (133120 + 66560*x + 33280*x^2 + 16640*x^3 + 8320*x^4 + 4160*x^5 + 2080*x^6 + 1040*x^7 + 520*x^8 + 260*x^9 + 130*x^10 + 65*x^11 + 32*x^12 + 16*x^13 + 8*x^14 + 4*x^15 + 2*x^16 + x^17) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^6) (x^12) (1 + x^6) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g3_4_4

namespace g3_4_6
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^3)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^3 + x^6 + x^9)) (1*a+(0)) (x^12*b+(1 + x^6)) = x^12 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^3 + x^6 + x^9 + x^12 + x^15) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 + x^3) (1) (0) k) (seq (1 + x^6 + x^12) (x^12) (1 + x^6) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^3) (6 + 4*k) : Int) = seq (1 + (y : Int)^3 + (y : Int)^6 + (y : Int)^9 + (y : Int)^12 + (y : Int)^15) ((y:Int)^12) (1 + (y : Int)^3 + (y : Int)^6 + (y : Int)^9) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 6 + 4*(k+1) = (6 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^3) (6 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3) := by
    apply evaluateBound x (1 + x^3) 9 (4 + 2*x + x^2) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^6 + x^12) := by
    apply evaluateBound x (1 + x^6 + x^12) 4161 (2080 + 1040*x + 520*x^2 + 260*x^3 + 130*x^4 + 65*x^5 + 32*x^6 + 16*x^7 + 8*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^12*(1 + x^6 + x^12)+(1 + x^6)-(1 + x^6 + x^12)) := by
    apply evaluateBound x (x^12*(1 + x^6 + x^12)+(1 + x^6)-(1 + x^6 + x^12)) 17039360 (8519680 + 4259840*x + 2129920*x^2 + 1064960*x^3 + 532480*x^4 + 266240*x^5 + 133120*x^6 + 66560*x^7 + 33280*x^8 + 16640*x^9 + 8320*x^10 + 4160*x^11 + 2080*x^12 + 1040*x^13 + 520*x^14 + 260*x^15 + 130*x^16 + 65*x^17 + 32*x^18 + 16*x^19 + 8*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^6 + x^12) (x^12) (1 + x^6) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g3_4_6

namespace g4_2_3
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^4 + x^6)*a + (-x^4 - x^6)*b + (2*x^4)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^8*t+(1 + x^4)) (x^4*a+(1 + x^2)) (x^4*b+(1 - x^2)) = x^8 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^8*t+(1 + x^4)) (x^4*a+(1 + x^2)) (x^4*b+(1 - x^2)) = x^4 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8) (x^8) (1 + x^4) k) (seq (1 + x^2 + x^4) (x^4) (1 + x^2) k) (seq (1 - x^2 + x^4) (x^4) (1 - x^2) k) = 0 ∧
    R1 x (seq (1 + x^4 + x^8) (x^8) (1 + x^4) k) (seq (1 + x^2 + x^4) (x^4) (1 + x^2) k) (seq (1 - x^2 + x^4) (x^4) (1 - x^2) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (3 + 2*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8) ((y:Int)^8) (1 + (y : Int)^4) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 2*(k+1) = (3 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (3 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2 + x^4) := by
    apply evaluateBound x (1 + x^2 + x^4) 21 (10 + 5*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^4*(1 + x^2 + x^4)+(1 + x^2)-(1 + x^2 + x^4)) := by
    apply evaluateBound x (x^4*(1 + x^2 + x^4)+(1 + x^2)-(1 + x^2 + x^4)) 320 (160 + 80*x + 40*x^2 + 20*x^3 + 10*x^4 + 5*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^2 + x^4) (x^4) (1 + x^2) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^2 + x^4) := by
    apply evaluateBound x (1 - x^2 + x^4) 13 (6 + 3*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^4*(1 - x^2 + x^4)+(1 - x^2)-(1 - x^2 + x^4)) := by
    apply evaluateBound x (x^4*(1 - x^2 + x^4)+(1 - x^2)-(1 - x^2 + x^4)) 192 (96 + 48*x + 24*x^2 + 12*x^3 + 6*x^4 + 3*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^2 + x^4) (x^4) (1 - x^2) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_2_3

namespace g4_2_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^4)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^8*t+(1 + x^4)) (1*a+(0)) (x^8*b+(1)) = x^8 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8 + x^12) (x^8) (1 + x^4) k) (seq (1 + x^4) (1) (0) k) (seq (1 + x^8) (x^8) (1) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (4 + 2*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12) ((y:Int)^8) (1 + (y : Int)^4) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 2*(k+1) = (4 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (4 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^4) := by
    apply evaluateBound x (1 + x^4) 17 (8 + 4*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^8) := by
    apply evaluateBound x (1 + x^8) 257 (128 + 64*x + 32*x^2 + 16*x^3 + 8*x^4 + 4*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^8*(1 + x^8)+(1)-(1 + x^8)) := by
    apply evaluateBound x (x^8*(1 + x^8)+(1)-(1 + x^8)) 65536 (32768 + 16384*x + 8192*x^2 + 4096*x^3 + 2048*x^4 + 1024*x^5 + 512*x^6 + 256*x^7 + 128*x^8 + 64*x^9 + 32*x^10 + 16*x^11 + 8*x^12 + 4*x^13 + 2*x^14 + x^15) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^8) (x^8) (1) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_2_4

namespace g4_3_3
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^2 - x^4)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^4 + x^8)) (1*a+(0)) (x^12*b+(1 - x^2 + x^4)) = x^12 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8) (x^12) (1 + x^4 + x^8) k) (seq (1 + x^2 + x^4) (1) (0) k) (seq (1 - x^2 + x^4) (x^12) (1 - x^2 + x^4) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (3 + 3*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8) ((y:Int)^12) (1 + (y : Int)^4 + (y : Int)^8) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 3*(k+1) = (3 + 3*k) + 3 by omega,seq,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (3 + 3*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2 + x^4) := by
    apply evaluateBound x (1 + x^2 + x^4) 21 (10 + 5*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 - x^2 + x^4) := by
    apply evaluateBound x (1 - x^2 + x^4) 13 (6 + 3*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^12*(1 - x^2 + x^4)+(1 - x^2 + x^4)-(1 - x^2 + x^4)) := by
    apply evaluateBound x (x^12*(1 - x^2 + x^4)+(1 - x^2 + x^4)-(1 - x^2 + x^4)) 53248 (26624 + 13312*x + 6656*x^2 + 3328*x^3 + 1664*x^4 + 832*x^5 + 416*x^6 + 208*x^7 + 104*x^8 + 52*x^9 + 26*x^10 + 13*x^11 + 6*x^12 + 3*x^13 + 2*x^14 + x^15) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^2 + x^4) (x^12) (1 - x^2 + x^4) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_3_3

namespace g4_4_3
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^8 + x^10 - x^12 + x^14)*a + (-x^8 - x^10 - x^12 - x^14)*b + (2*x^8 + 2*x^12)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^16*t+(1 + x^4 + x^8 + x^12)) (x^8*a+(1 + x^2 + x^4 + x^6)) (x^8*b+(1 - x^2 + x^4 - x^6)) = x^16 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^16*t+(1 + x^4 + x^8 + x^12)) (x^8*a+(1 + x^2 + x^4 + x^6)) (x^8*b+(1 - x^2 + x^4 - x^6)) = x^8 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8) (x^16) (1 + x^4 + x^8 + x^12) k) (seq (1 + x^2 + x^4) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 - x^2 + x^4) (x^8) (1 - x^2 + x^4 - x^6) k) = 0 ∧
    R1 x (seq (1 + x^4 + x^8) (x^16) (1 + x^4 + x^8 + x^12) k) (seq (1 + x^2 + x^4) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 - x^2 + x^4) (x^8) (1 - x^2 + x^4 - x^6) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (3 + 4*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8) ((y:Int)^16) (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 4*(k+1) = (3 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (3 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2 + x^4) := by
    apply evaluateBound x (1 + x^2 + x^4) 21 (10 + 5*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^8*(1 + x^2 + x^4)+(1 + x^2 + x^4 + x^6)-(1 + x^2 + x^4)) := by
    apply evaluateBound x (x^8*(1 + x^2 + x^4)+(1 + x^2 + x^4 + x^6)-(1 + x^2 + x^4)) 5440 (2720 + 1360*x + 680*x^2 + 340*x^3 + 170*x^4 + 85*x^5 + 42*x^6 + 21*x^7 + 10*x^8 + 5*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^2 + x^4) (x^8) (1 + x^2 + x^4 + x^6) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^2 + x^4) := by
    apply evaluateBound x (1 - x^2 + x^4) 13 (6 + 3*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^8*(1 - x^2 + x^4)+(1 - x^2 + x^4 - x^6)-(1 - x^2 + x^4)) := by
    apply evaluateBound x (x^8*(1 - x^2 + x^4)+(1 - x^2 + x^4 - x^6)-(1 - x^2 + x^4)) 3264 (1632 + 816*x + 408*x^2 + 204*x^3 + 102*x^4 + 51*x^5 + 26*x^6 + 13*x^7 + 6*x^8 + 3*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^2 + x^4) (x^8) (1 - x^2 + x^4 - x^6) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_4_3

namespace g4_4_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^4)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^16*t+(1 + x^4 + x^8 + x^12)) (1*a+(0)) (x^16*b+(1 + x^8)) = x^16 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8 + x^12) (x^16) (1 + x^4 + x^8 + x^12) k) (seq (1 + x^4) (1) (0) k) (seq (1 + x^8) (x^16) (1 + x^8) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (4 + 4*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12) ((y:Int)^16) (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 4*(k+1) = (4 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (4 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^4) := by
    apply evaluateBound x (1 + x^4) 17 (8 + 4*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^8) := by
    apply evaluateBound x (1 + x^8) 257 (128 + 64*x + 32*x^2 + 16*x^3 + 8*x^4 + 4*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^16*(1 + x^8)+(1 + x^8)-(1 + x^8)) := by
    apply evaluateBound x (x^16*(1 + x^8)+(1 + x^8)-(1 + x^8)) 16842752 (8421376 + 4210688*x + 2105344*x^2 + 1052672*x^3 + 526336*x^4 + 263168*x^5 + 131584*x^6 + 65792*x^7 + 32896*x^8 + 16448*x^9 + 8224*x^10 + 4112*x^11 + 2056*x^12 + 1028*x^13 + 514*x^14 + 257*x^15 + 128*x^16 + 64*x^17 + 32*x^18 + 16*x^19 + 8*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^8) (x^16) (1 + x^8) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_4_4

namespace g4_4_5
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^8 + x^10 - x^12 + x^14)*a + (-x^8 - x^10 - x^12 - x^14)*b + (2*x^8 + 2*x^12)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^16*t+(1 + x^4 + x^8 + x^12)) (x^8*a+(1 + x^2 + x^4 + x^6)) (x^8*b+(1 - x^2 + x^4 - x^6)) = x^16 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^16*t+(1 + x^4 + x^8 + x^12)) (x^8*a+(1 + x^2 + x^4 + x^6)) (x^8*b+(1 - x^2 + x^4 - x^6)) = x^8 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8 + x^12 + x^16) (x^16) (1 + x^4 + x^8 + x^12) k) (seq (1 + x^2 + x^4 + x^6 + x^8) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 - x^2 + x^4 - x^6 + x^8) (x^8) (1 - x^2 + x^4 - x^6) k) = 0 ∧
    R1 x (seq (1 + x^4 + x^8 + x^12 + x^16) (x^16) (1 + x^4 + x^8 + x^12) k) (seq (1 + x^2 + x^4 + x^6 + x^8) (x^8) (1 + x^2 + x^4 + x^6) k) (seq (1 - x^2 + x^4 - x^6 + x^8) (x^8) (1 - x^2 + x^4 - x^6) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (5 + 4*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12 + (y : Int)^16) ((y:Int)^16) (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 5 + 4*(k+1) = (5 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (5 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2 + x^4 + x^6 + x^8) := by
    apply evaluateBound x (1 + x^2 + x^4 + x^6 + x^8) 341 (170 + 85*x + 42*x^2 + 21*x^3 + 10*x^4 + 5*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^8*(1 + x^2 + x^4 + x^6 + x^8)+(1 + x^2 + x^4 + x^6)-(1 + x^2 + x^4 + x^6 + x^8)) := by
    apply evaluateBound x (x^8*(1 + x^2 + x^4 + x^6 + x^8)+(1 + x^2 + x^4 + x^6)-(1 + x^2 + x^4 + x^6 + x^8)) 87040 (43520 + 21760*x + 10880*x^2 + 5440*x^3 + 2720*x^4 + 1360*x^5 + 680*x^6 + 340*x^7 + 170*x^8 + 85*x^9 + 42*x^10 + 21*x^11 + 10*x^12 + 5*x^13 + 2*x^14 + x^15) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^2 + x^4 + x^6 + x^8) (x^8) (1 + x^2 + x^4 + x^6) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^2 + x^4 - x^6 + x^8) := by
    apply evaluateBound x (1 - x^2 + x^4 - x^6 + x^8) 205 (102 + 51*x + 26*x^2 + 13*x^3 + 6*x^4 + 3*x^5 + 2*x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^8*(1 - x^2 + x^4 - x^6 + x^8)+(1 - x^2 + x^4 - x^6)-(1 - x^2 + x^4 - x^6 + x^8)) := by
    apply evaluateBound x (x^8*(1 - x^2 + x^4 - x^6 + x^8)+(1 - x^2 + x^4 - x^6)-(1 - x^2 + x^4 - x^6 + x^8)) 52224 (26112 + 13056*x + 6528*x^2 + 3264*x^3 + 1632*x^4 + 816*x^5 + 408*x^6 + 204*x^7 + 102*x^8 + 51*x^9 + 26*x^10 + 13*x^11 + 6*x^12 + 3*x^13 + 2*x^14 + x^15) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^2 + x^4 - x^6 + x^8) (x^8) (1 - x^2 + x^4 - x^6) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_4_5

namespace g4_4_6
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^4)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^16*t+(1 + x^4 + x^8 + x^12)) (1*a+(0)) (x^16*b+(1 + x^8)) = x^16 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^4 + x^8 + x^12 + x^16 + x^20) (x^16) (1 + x^4 + x^8 + x^12) k) (seq (1 + x^4) (1) (0) k) (seq (1 + x^8 + x^16) (x^16) (1 + x^8) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^4) (6 + 4*k) : Int) = seq (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12 + (y : Int)^16 + (y : Int)^20) ((y:Int)^16) (1 + (y : Int)^4 + (y : Int)^8 + (y : Int)^12) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 6 + 4*(k+1) = (6 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^4) (6 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^4) := by
    apply evaluateBound x (1 + x^4) 17 (8 + 4*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^8 + x^16) := by
    apply evaluateBound x (1 + x^8 + x^16) 65793 (32896 + 16448*x + 8224*x^2 + 4112*x^3 + 2056*x^4 + 1028*x^5 + 514*x^6 + 257*x^7 + 128*x^8 + 64*x^9 + 32*x^10 + 16*x^11 + 8*x^12 + 4*x^13 + 2*x^14 + x^15) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^16*(1 + x^8 + x^16)+(1 + x^8)-(1 + x^8 + x^16)) := by
    apply evaluateBound x (x^16*(1 + x^8 + x^16)+(1 + x^8)-(1 + x^8 + x^16)) 4311744512 (2155872256 + 1077936128*x + 538968064*x^2 + 269484032*x^3 + 134742016*x^4 + 67371008*x^5 + 33685504*x^6 + 16842752*x^7 + 8421376*x^8 + 4210688*x^9 + 2105344*x^10 + 1052672*x^11 + 526336*x^12 + 263168*x^13 + 131584*x^14 + 65792*x^15 + 32896*x^16 + 16448*x^17 + 8224*x^18 + 4112*x^19 + 2056*x^20 + 1028*x^21 + 514*x^22 + 257*x^23 + 128*x^24 + 64*x^25 + 32*x^26 + 16*x^27 + 8*x^28 + 4*x^29 + 2*x^30 + x^31) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      have h24 : 0 ≤ x^24 := Int.pow_nonneg (by omega)
      have h25 : 0 ≤ x^25 := Int.pow_nonneg (by omega)
      have h26 : 0 ≤ x^26 := Int.pow_nonneg (by omega)
      have h27 : 0 ≤ x^27 := Int.pow_nonneg (by omega)
      have h28 : 0 ≤ x^28 := Int.pow_nonneg (by omega)
      have h29 : 0 ≤ x^29 := Int.pow_nonneg (by omega)
      have h30 : 0 ≤ x^30 := Int.pow_nonneg (by omega)
      have h31 : 0 ≤ x^31 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^8 + x^16) (x^16) (1 + x^8) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g4_4_6

namespace g5_2_2
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x - x^2 + x^3 - x^4)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^10*t+(1 + x^5)) (x^10*a+(1 + x)) (1*b+(0)) = x^10 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^5) (x^10) (1 + x^5) k) (seq (1 + x) (x^10) (1 + x) k) (seq (1 - x + x^2 - x^3 + x^4) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^5) (2 + 2*k) : Int) = seq (1 + (y : Int)^5) ((y:Int)^10) (1 + (y : Int)^5) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 2 + 2*(k+1) = (2 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^5) (2 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^10*(1 + x)+(1 + x)-(1 + x)) := by
    apply evaluateBound x (x^10*(1 + x)+(1 + x)-(1 + x)) 3072 (1536 + 768*x + 384*x^2 + 192*x^3 + 96*x^4 + 48*x^5 + 24*x^6 + 12*x^7 + 6*x^8 + 3*x^9 + x^10) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x) (x^10) (1 + x) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2 - x^3 + x^4) := by
    apply evaluateBound x (1 - x + x^2 - x^3 + x^4) 11 (5 + 3*x + x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g5_2_2

namespace g5_2_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^5)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^10*t+(1 + x^5)) (1*a+(0)) (x^10*b+(1)) = x^10 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^5 + x^10 + x^15) (x^10) (1 + x^5) k) (seq (1 + x^5) (1) (0) k) (seq (1 + x^10) (x^10) (1) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^5) (4 + 2*k) : Int) = seq (1 + (y : Int)^5 + (y : Int)^10 + (y : Int)^15) ((y:Int)^10) (1 + (y : Int)^5) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 2*(k+1) = (4 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^5) (4 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^5) := by
    apply evaluateBound x (1 + x^5) 33 (16 + 8*x + 4*x^2 + 2*x^3 + x^4) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^10) := by
    apply evaluateBound x (1 + x^10) 1025 (512 + 256*x + 128*x^2 + 64*x^3 + 32*x^4 + 16*x^5 + 8*x^6 + 4*x^7 + 2*x^8 + x^9) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^10*(1 + x^10)+(1)-(1 + x^10)) := by
    apply evaluateBound x (x^10*(1 + x^10)+(1)-(1 + x^10)) 1048576 (524288 + 262144*x + 131072*x^2 + 65536*x^3 + 32768*x^4 + 16384*x^5 + 8192*x^6 + 4096*x^7 + 2048*x^8 + 1024*x^9 + 512*x^10 + 256*x^11 + 128*x^12 + 64*x^13 + 32*x^14 + 16*x^15 + 8*x^16 + 4*x^17 + 2*x^18 + x^19) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^10) (x^10) (1) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g5_2_4

namespace g5_3_3
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x - x^3 + x^4 - x^5 + x^7 - x^8)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^15*t+(1 + x^5 + x^10)) (x^15*a+(1 + x + x^2)) (1*b+(0)) = x^15 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^5 + x^10) (x^15) (1 + x^5 + x^10) k) (seq (1 + x + x^2) (x^15) (1 + x + x^2) k) (seq (1 - x + x^3 - x^4 + x^5 - x^7 + x^8) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^5) (3 + 3*k) : Int) = seq (1 + (y : Int)^5 + (y : Int)^10) ((y:Int)^15) (1 + (y : Int)^5 + (y : Int)^10) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 3*(k+1) = (3 + 3*k) + 3 by omega,seq,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^5) (3 + 3*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x + x^2) := by
    apply evaluateBound x (1 + x + x^2) 7 (3 + x) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^15*(1 + x + x^2)+(1 + x + x^2)-(1 + x + x^2)) := by
    apply evaluateBound x (x^15*(1 + x + x^2)+(1 + x + x^2)-(1 + x + x^2)) 229376 (114688 + 57344*x + 28672*x^2 + 14336*x^3 + 7168*x^4 + 3584*x^5 + 1792*x^6 + 896*x^7 + 448*x^8 + 224*x^9 + 112*x^10 + 56*x^11 + 28*x^12 + 14*x^13 + 7*x^14 + 3*x^15 + x^16) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x + x^2) (x^15) (1 + x + x^2) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^3 - x^4 + x^5 - x^7 + x^8) := by
    apply evaluateBound x (1 - x + x^3 - x^4 + x^5 - x^7 + x^8) 151 (75 + 38*x + 19*x^2 + 9*x^3 + 5*x^4 + 2*x^5 + x^6 + x^7) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g5_3_3

namespace g5_4_2
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x - x^2 + x^3 - x^4)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^20*t+(1 + x^5 + x^10 + x^15)) (x^20*a+(1 + x + x^10 + x^11)) (1*b+(0)) = x^20 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^5) (x^20) (1 + x^5 + x^10 + x^15) k) (seq (1 + x) (x^20) (1 + x + x^10 + x^11) k) (seq (1 - x + x^2 - x^3 + x^4) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^5) (2 + 4*k) : Int) = seq (1 + (y : Int)^5) ((y:Int)^20) (1 + (y : Int)^5 + (y : Int)^10 + (y : Int)^15) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 2 + 4*(k+1) = (2 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^5) (2 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x) := by
    apply evaluateBound x (1 + x) 3 (1) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^20*(1 + x)+(1 + x + x^10 + x^11)-(1 + x)) := by
    apply evaluateBound x (x^20*(1 + x)+(1 + x + x^10 + x^11)-(1 + x)) 3148800 (1574400 + 787200*x + 393600*x^2 + 196800*x^3 + 98400*x^4 + 49200*x^5 + 24600*x^6 + 12300*x^7 + 6150*x^8 + 3075*x^9 + 1537*x^10 + 768*x^11 + 384*x^12 + 192*x^13 + 96*x^14 + 48*x^15 + 24*x^16 + 12*x^17 + 6*x^18 + 3*x^19 + x^20) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x) (x^20) (1 + x + x^10 + x^11) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x + x^2 - x^3 + x^4) := by
    apply evaluateBound x (1 - x + x^2 - x^3 + x^4) 11 (5 + 3*x + x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g5_4_2

namespace g5_4_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^5)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^20*t+(1 + x^5 + x^10 + x^15)) (1*a+(0)) (x^20*b+(1 + x^10)) = x^20 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^5 + x^10 + x^15) (x^20) (1 + x^5 + x^10 + x^15) k) (seq (1 + x^5) (1) (0) k) (seq (1 + x^10) (x^20) (1 + x^10) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^5) (4 + 4*k) : Int) = seq (1 + (y : Int)^5 + (y : Int)^10 + (y : Int)^15) ((y:Int)^20) (1 + (y : Int)^5 + (y : Int)^10 + (y : Int)^15) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 4*(k+1) = (4 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^5) (4 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^5) := by
    apply evaluateBound x (1 + x^5) 33 (16 + 8*x + 4*x^2 + 2*x^3 + x^4) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^10) := by
    apply evaluateBound x (1 + x^10) 1025 (512 + 256*x + 128*x^2 + 64*x^3 + 32*x^4 + 16*x^5 + 8*x^6 + 4*x^7 + 2*x^8 + x^9) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^20*(1 + x^10)+(1 + x^10)-(1 + x^10)) := by
    apply evaluateBound x (x^20*(1 + x^10)+(1 + x^10)-(1 + x^10)) 1074790400 (537395200 + 268697600*x + 134348800*x^2 + 67174400*x^3 + 33587200*x^4 + 16793600*x^5 + 8396800*x^6 + 4198400*x^7 + 2099200*x^8 + 1049600*x^9 + 524800*x^10 + 262400*x^11 + 131200*x^12 + 65600*x^13 + 32800*x^14 + 16400*x^15 + 8200*x^16 + 4100*x^17 + 2050*x^18 + 1025*x^19 + 512*x^20 + 256*x^21 + 128*x^22 + 64*x^23 + 32*x^24 + 16*x^25 + 8*x^26 + 4*x^27 + 2*x^28 + x^29) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      have h24 : 0 ≤ x^24 := Int.pow_nonneg (by omega)
      have h25 : 0 ≤ x^25 := Int.pow_nonneg (by omega)
      have h26 : 0 ≤ x^26 := Int.pow_nonneg (by omega)
      have h27 : 0 ≤ x^27 := Int.pow_nonneg (by omega)
      have h28 : 0 ≤ x^28 := Int.pow_nonneg (by omega)
      have h29 : 0 ≤ x^29 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^10) (x^20) (1 + x^10) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g5_4_4

namespace g5_4_6
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^5)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^20*t+(1 + x^5 + x^10 + x^15)) (1*a+(0)) (x^20*b+(1 + x^10)) = x^20 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^5 + x^10 + x^15 + x^20 + x^25) (x^20) (1 + x^5 + x^10 + x^15) k) (seq (1 + x^5) (1) (0) k) (seq (1 + x^10 + x^20) (x^20) (1 + x^10) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^5) (6 + 4*k) : Int) = seq (1 + (y : Int)^5 + (y : Int)^10 + (y : Int)^15 + (y : Int)^20 + (y : Int)^25) ((y:Int)^20) (1 + (y : Int)^5 + (y : Int)^10 + (y : Int)^15) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 6 + 4*(k+1) = (6 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^5) (6 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^5) := by
    apply evaluateBound x (1 + x^5) 33 (16 + 8*x + 4*x^2 + 2*x^3 + x^4) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^10 + x^20) := by
    apply evaluateBound x (1 + x^10 + x^20) 1049601 (524800 + 262400*x + 131200*x^2 + 65600*x^3 + 32800*x^4 + 16400*x^5 + 8200*x^6 + 4100*x^7 + 2050*x^8 + 1025*x^9 + 512*x^10 + 256*x^11 + 128*x^12 + 64*x^13 + 32*x^14 + 16*x^15 + 8*x^16 + 4*x^17 + 2*x^18 + x^19) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^20*(1 + x^10 + x^20)+(1 + x^10)-(1 + x^10 + x^20)) := by
    apply evaluateBound x (x^20*(1 + x^10 + x^20)+(1 + x^10)-(1 + x^10 + x^20)) 1100585369600 (550292684800 + 275146342400*x + 137573171200*x^2 + 68786585600*x^3 + 34393292800*x^4 + 17196646400*x^5 + 8598323200*x^6 + 4299161600*x^7 + 2149580800*x^8 + 1074790400*x^9 + 537395200*x^10 + 268697600*x^11 + 134348800*x^12 + 67174400*x^13 + 33587200*x^14 + 16793600*x^15 + 8396800*x^16 + 4198400*x^17 + 2099200*x^18 + 1049600*x^19 + 524800*x^20 + 262400*x^21 + 131200*x^22 + 65600*x^23 + 32800*x^24 + 16400*x^25 + 8200*x^26 + 4100*x^27 + 2050*x^28 + 1025*x^29 + 512*x^30 + 256*x^31 + 128*x^32 + 64*x^33 + 32*x^34 + 16*x^35 + 8*x^36 + 4*x^37 + 2*x^38 + x^39) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      have h24 : 0 ≤ x^24 := Int.pow_nonneg (by omega)
      have h25 : 0 ≤ x^25 := Int.pow_nonneg (by omega)
      have h26 : 0 ≤ x^26 := Int.pow_nonneg (by omega)
      have h27 : 0 ≤ x^27 := Int.pow_nonneg (by omega)
      have h28 : 0 ≤ x^28 := Int.pow_nonneg (by omega)
      have h29 : 0 ≤ x^29 := Int.pow_nonneg (by omega)
      have h30 : 0 ≤ x^30 := Int.pow_nonneg (by omega)
      have h31 : 0 ≤ x^31 := Int.pow_nonneg (by omega)
      have h32 : 0 ≤ x^32 := Int.pow_nonneg (by omega)
      have h33 : 0 ≤ x^33 := Int.pow_nonneg (by omega)
      have h34 : 0 ≤ x^34 := Int.pow_nonneg (by omega)
      have h35 : 0 ≤ x^35 := Int.pow_nonneg (by omega)
      have h36 : 0 ≤ x^36 := Int.pow_nonneg (by omega)
      have h37 : 0 ≤ x^37 := Int.pow_nonneg (by omega)
      have h38 : 0 ≤ x^38 := Int.pow_nonneg (by omega)
      have h39 : 0 ≤ x^39 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^10 + x^20) (x^20) (1 + x^10) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g5_4_6

namespace g6_2_2
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x^2 - x^4)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^6)) (x^12*a+(1 + x^2)) (1*b+(0)) = x^12 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6) (x^12) (1 + x^6) k) (seq (1 + x^2) (x^12) (1 + x^2) k) (seq (1 - x^2 + x^4) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (2 + 2*k) : Int) = seq (1 + (y : Int)^6) ((y:Int)^12) (1 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 2 + 2*(k+1) = (2 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (2 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^12*(1 + x^2)+(1 + x^2)-(1 + x^2)) := by
    apply evaluateBound x (x^12*(1 + x^2)+(1 + x^2)-(1 + x^2)) 20480 (10240 + 5120*x + 2560*x^2 + 1280*x^3 + 640*x^4 + 320*x^5 + 160*x^6 + 80*x^7 + 40*x^8 + 20*x^9 + 10*x^10 + 5*x^11 + 2*x^12 + x^13) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^2) (x^12) (1 + x^2) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^2 + x^4) := by
    apply evaluateBound x (1 - x^2 + x^4) 13 (6 + 3*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_2_2

namespace g6_2_3
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^6 + x^9)*a + (-x^6 - x^9)*b + (2*x^6)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^6)) (x^6*a+(1 + x^3)) (x^6*b+(1 - x^3)) = x^12 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^12*t+(1 + x^6)) (x^6*a+(1 + x^3)) (x^6*b+(1 - x^3)) = x^6 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12) (x^12) (1 + x^6) k) (seq (1 + x^3 + x^6) (x^6) (1 + x^3) k) (seq (1 - x^3 + x^6) (x^6) (1 - x^3) k) = 0 ∧
    R1 x (seq (1 + x^6 + x^12) (x^12) (1 + x^6) k) (seq (1 + x^3 + x^6) (x^6) (1 + x^3) k) (seq (1 - x^3 + x^6) (x^6) (1 - x^3) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (3 + 2*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12) ((y:Int)^12) (1 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 2*(k+1) = (3 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (3 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3 + x^6) := by
    apply evaluateBound x (1 + x^3 + x^6) 73 (36 + 18*x + 9*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^6*(1 + x^3 + x^6)+(1 + x^3)-(1 + x^3 + x^6)) := by
    apply evaluateBound x (x^6*(1 + x^3 + x^6)+(1 + x^3)-(1 + x^3 + x^6)) 4608 (2304 + 1152*x + 576*x^2 + 288*x^3 + 144*x^4 + 72*x^5 + 36*x^6 + 18*x^7 + 9*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^3 + x^6) (x^6) (1 + x^3) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^3 + x^6) := by
    apply evaluateBound x (1 - x^3 + x^6) 57 (28 + 14*x + 7*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^6*(1 - x^3 + x^6)+(1 - x^3)-(1 - x^3 + x^6)) := by
    apply evaluateBound x (x^6*(1 - x^3 + x^6)+(1 - x^3)-(1 - x^3 + x^6)) 3584 (1792 + 896*x + 448*x^2 + 224*x^3 + 112*x^4 + 56*x^5 + 28*x^6 + 14*x^7 + 7*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^3 + x^6) (x^6) (1 - x^3) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_2_3

namespace g6_2_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^6)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^12*t+(1 + x^6)) (1*a+(0)) (x^12*b+(1)) = x^12 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12 + x^18) (x^12) (1 + x^6) k) (seq (1 + x^6) (1) (0) k) (seq (1 + x^12) (x^12) (1) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (4 + 2*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) ((y:Int)^12) (1 + (y : Int)^6) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 2*(k+1) = (4 + 2*k) + 2 by omega,seq,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (4 + 2*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^6) := by
    apply evaluateBound x (1 + x^6) 65 (32 + 16*x + 8*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^12) := by
    apply evaluateBound x (1 + x^12) 4097 (2048 + 1024*x + 512*x^2 + 256*x^3 + 128*x^4 + 64*x^5 + 32*x^6 + 16*x^7 + 8*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^12*(1 + x^12)+(1)-(1 + x^12)) := by
    apply evaluateBound x (x^12*(1 + x^12)+(1)-(1 + x^12)) 16777216 (8388608 + 4194304*x + 2097152*x^2 + 1048576*x^3 + 524288*x^4 + 262144*x^5 + 131072*x^6 + 65536*x^7 + 32768*x^8 + 16384*x^9 + 8192*x^10 + 4096*x^11 + 2048*x^12 + 1024*x^13 + 512*x^14 + 256*x^15 + 128*x^16 + 64*x^17 + 32*x^18 + 16*x^19 + 8*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^12) (x^12) (1) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_2_4

namespace g6_3_3
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^3 - x^6)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^18*t+(1 + x^6 + x^12)) (1*a+(0)) (x^18*b+(1 - x^3 + x^6)) = x^18 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12) (x^18) (1 + x^6 + x^12) k) (seq (1 + x^3 + x^6) (1) (0) k) (seq (1 - x^3 + x^6) (x^18) (1 - x^3 + x^6) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (3 + 3*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12) ((y:Int)^18) (1 + (y : Int)^6 + (y : Int)^12) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 3*(k+1) = (3 + 3*k) + 3 by omega,seq,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (3 + 3*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3 + x^6) := by
    apply evaluateBound x (1 + x^3 + x^6) 73 (36 + 18*x + 9*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 - x^3 + x^6) := by
    apply evaluateBound x (1 - x^3 + x^6) 57 (28 + 14*x + 7*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^18*(1 - x^3 + x^6)+(1 - x^3 + x^6)-(1 - x^3 + x^6)) := by
    apply evaluateBound x (x^18*(1 - x^3 + x^6)+(1 - x^3 + x^6)-(1 - x^3 + x^6)) 14942208 (7471104 + 3735552*x + 1867776*x^2 + 933888*x^3 + 466944*x^4 + 233472*x^5 + 116736*x^6 + 58368*x^7 + 29184*x^8 + 14592*x^9 + 7296*x^10 + 3648*x^11 + 1824*x^12 + 912*x^13 + 456*x^14 + 228*x^15 + 114*x^16 + 57*x^17 + 28*x^18 + 14*x^19 + 7*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^3 + x^6) (x^18) (1 - x^3 + x^6) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_3_3

namespace g6_4_2
def R0 (x t a b : Int) : Int := (1)*t + (-1 + x^2 - x^4)*a
theorem advance0 (x t a b : Int) :
    R0 x (x^24*t+(1 + x^6 + x^12 + x^18)) (x^24*a+(1 + x^2 + x^12 + x^14)) (1*b+(0)) = x^24 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^2) (x^24) (1 + x^2 + x^12 + x^14) k) (seq (1 - x^2 + x^4) (1) (0) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (2 + 4*k) : Int) = seq (1 + (y : Int)^6) ((y:Int)^24) (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 2 + 4*(k+1) = (2 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (2 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^2) := by
    apply evaluateBound x (1 + x^2) 5 (2 + x) _ hx
    · omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^24*(1 + x^2)+(1 + x^2 + x^12 + x^14)-(1 + x^2)) := by
    apply evaluateBound x (x^24*(1 + x^2)+(1 + x^2 + x^12 + x^14)-(1 + x^2)) 83906560 (41953280 + 20976640*x + 10488320*x^2 + 5244160*x^3 + 2622080*x^4 + 1311040*x^5 + 655520*x^6 + 327760*x^7 + 163880*x^8 + 81940*x^9 + 40970*x^10 + 20485*x^11 + 10242*x^12 + 5121*x^13 + 2560*x^14 + 1280*x^15 + 640*x^16 + 320*x^17 + 160*x^18 + 80*x^19 + 40*x^20 + 20*x^21 + 10*x^22 + 5*x^23 + 2*x^24 + x^25) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      have h24 : 0 ≤ x^24 := Int.pow_nonneg (by omega)
      have h25 : 0 ≤ x^25 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^2) (x^24) (1 + x^2 + x^12 + x^14) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^2 + x^4) := by
    apply evaluateBound x (1 - x^2 + x^4) 13 (6 + 3*x + 2*x^2 + x^3) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta2 startb
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_4_2

namespace g6_4_3
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^12 + x^15 - x^18 + x^21)*a + (-x^12 - x^15 - x^18 - x^21)*b + (2*x^12 + 2*x^18)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^24*t+(1 + x^6 + x^12 + x^18)) (x^12*a+(1 + x^3 + x^6 + x^9)) (x^12*b+(1 - x^3 + x^6 - x^9)) = x^24 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^24*t+(1 + x^6 + x^12 + x^18)) (x^12*a+(1 + x^3 + x^6 + x^9)) (x^12*b+(1 - x^3 + x^6 - x^9)) = x^12 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^3 + x^6) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 - x^3 + x^6) (x^12) (1 - x^3 + x^6 - x^9) k) = 0 ∧
    R1 x (seq (1 + x^6 + x^12) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^3 + x^6) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 - x^3 + x^6) (x^12) (1 - x^3 + x^6 - x^9) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (3 + 4*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12) ((y:Int)^24) (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 3 + 4*(k+1) = (3 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (3 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3 + x^6) := by
    apply evaluateBound x (1 + x^3 + x^6) 73 (36 + 18*x + 9*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^12*(1 + x^3 + x^6)+(1 + x^3 + x^6 + x^9)-(1 + x^3 + x^6)) := by
    apply evaluateBound x (x^12*(1 + x^3 + x^6)+(1 + x^3 + x^6 + x^9)-(1 + x^3 + x^6)) 299520 (149760 + 74880*x + 37440*x^2 + 18720*x^3 + 9360*x^4 + 4680*x^5 + 2340*x^6 + 1170*x^7 + 585*x^8 + 292*x^9 + 146*x^10 + 73*x^11 + 36*x^12 + 18*x^13 + 9*x^14 + 4*x^15 + 2*x^16 + x^17) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^3 + x^6) (x^12) (1 + x^3 + x^6 + x^9) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^3 + x^6) := by
    apply evaluateBound x (1 - x^3 + x^6) 57 (28 + 14*x + 7*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^12*(1 - x^3 + x^6)+(1 - x^3 + x^6 - x^9)-(1 - x^3 + x^6)) := by
    apply evaluateBound x (x^12*(1 - x^3 + x^6)+(1 - x^3 + x^6 - x^9)-(1 - x^3 + x^6)) 232960 (116480 + 58240*x + 29120*x^2 + 14560*x^3 + 7280*x^4 + 3640*x^5 + 1820*x^6 + 910*x^7 + 455*x^8 + 228*x^9 + 114*x^10 + 57*x^11 + 28*x^12 + 14*x^13 + 7*x^14 + 4*x^15 + 2*x^16 + x^17) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^3 + x^6) (x^12) (1 - x^3 + x^6 - x^9) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_4_3

namespace g6_4_4
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^6)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^24*t+(1 + x^6 + x^12 + x^18)) (1*a+(0)) (x^24*b+(1 + x^12)) = x^24 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12 + x^18) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^6) (1) (0) k) (seq (1 + x^12) (x^24) (1 + x^12) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (4 + 4*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) ((y:Int)^24) (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 4 + 4*(k+1) = (4 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (4 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^6) := by
    apply evaluateBound x (1 + x^6) 65 (32 + 16*x + 8*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^12) := by
    apply evaluateBound x (1 + x^12) 4097 (2048 + 1024*x + 512*x^2 + 256*x^3 + 128*x^4 + 64*x^5 + 32*x^6 + 16*x^7 + 8*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^24*(1 + x^12)+(1 + x^12)-(1 + x^12)) := by
    apply evaluateBound x (x^24*(1 + x^12)+(1 + x^12)-(1 + x^12)) 68736253952 (34368126976 + 17184063488*x + 8592031744*x^2 + 4296015872*x^3 + 2148007936*x^4 + 1074003968*x^5 + 537001984*x^6 + 268500992*x^7 + 134250496*x^8 + 67125248*x^9 + 33562624*x^10 + 16781312*x^11 + 8390656*x^12 + 4195328*x^13 + 2097664*x^14 + 1048832*x^15 + 524416*x^16 + 262208*x^17 + 131104*x^18 + 65552*x^19 + 32776*x^20 + 16388*x^21 + 8194*x^22 + 4097*x^23 + 2048*x^24 + 1024*x^25 + 512*x^26 + 256*x^27 + 128*x^28 + 64*x^29 + 32*x^30 + 16*x^31 + 8*x^32 + 4*x^33 + 2*x^34 + x^35) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      have h24 : 0 ≤ x^24 := Int.pow_nonneg (by omega)
      have h25 : 0 ≤ x^25 := Int.pow_nonneg (by omega)
      have h26 : 0 ≤ x^26 := Int.pow_nonneg (by omega)
      have h27 : 0 ≤ x^27 := Int.pow_nonneg (by omega)
      have h28 : 0 ≤ x^28 := Int.pow_nonneg (by omega)
      have h29 : 0 ≤ x^29 := Int.pow_nonneg (by omega)
      have h30 : 0 ≤ x^30 := Int.pow_nonneg (by omega)
      have h31 : 0 ≤ x^31 := Int.pow_nonneg (by omega)
      have h32 : 0 ≤ x^32 := Int.pow_nonneg (by omega)
      have h33 : 0 ≤ x^33 := Int.pow_nonneg (by omega)
      have h34 : 0 ≤ x^34 := Int.pow_nonneg (by omega)
      have h35 : 0 ≤ x^35 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^12) (x^24) (1 + x^12) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_4_4

namespace g6_4_5
def R0 (x t a b : Int) : Int := (1)*t + (-1)*a*b
def R1 (x t a b : Int) : Int := (-x^12 + x^15 - x^18 + x^21)*a + (-x^12 - x^15 - x^18 - x^21)*b + (2*x^12 + 2*x^18)*1
theorem advance0 (x t a b : Int) :
    R0 x (x^24*t+(1 + x^6 + x^12 + x^18)) (x^12*a+(1 + x^3 + x^6 + x^9)) (x^12*b+(1 - x^3 + x^6 - x^9)) = x^24 * R0 x t a b + R1 x t a b := by
  unfold R0 R1
  grind only
theorem advance1 (x t a b : Int) :
    R1 x (x^24*t+(1 + x^6 + x^12 + x^18)) (x^12*a+(1 + x^3 + x^6 + x^9)) (x^12*b+(1 - x^3 + x^6 - x^9)) = x^12 * R1 x t a b := by
  unfold R1
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12 + x^18 + x^24) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^3 + x^6 + x^9 + x^12) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 - x^3 + x^6 - x^9 + x^12) (x^12) (1 - x^3 + x^6 - x^9) k) = 0 ∧
    R1 x (seq (1 + x^6 + x^12 + x^18 + x^24) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^3 + x^6 + x^9 + x^12) (x^12) (1 + x^3 + x^6 + x^9) k) (seq (1 - x^3 + x^6 - x^9 + x^12) (x^12) (1 - x^3 + x^6 - x^9) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0 R1
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0, advance1]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (5 + 4*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18 + (y : Int)^24) ((y:Int)^24) (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 5 + 4*(k+1) = (5 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (5 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^3 + x^6 + x^9 + x^12) := by
    apply evaluateBound x (1 + x^3 + x^6 + x^9 + x^12) 4681 (2340 + 1170*x + 585*x^2 + 292*x^3 + 146*x^4 + 73*x^5 + 36*x^6 + 18*x^7 + 9*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffa : 0 ≤ (x^12*(1 + x^3 + x^6 + x^9 + x^12)+(1 + x^3 + x^6 + x^9)-(1 + x^3 + x^6 + x^9 + x^12)) := by
    apply evaluateBound x (x^12*(1 + x^3 + x^6 + x^9 + x^12)+(1 + x^3 + x^6 + x^9)-(1 + x^3 + x^6 + x^9 + x^12)) 19169280 (9584640 + 4792320*x + 2396160*x^2 + 1198080*x^3 + 599040*x^4 + 299520*x^5 + 149760*x^6 + 74880*x^7 + 37440*x^8 + 18720*x^9 + 9360*x^10 + 4680*x^11 + 2340*x^12 + 1170*x^13 + 585*x^14 + 292*x^15 + 146*x^16 + 73*x^17 + 36*x^18 + 18*x^19 + 9*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have starta2 := lower (1 + x^3 + x^6 + x^9 + x^12) (x^12) (1 + x^3 + x^6 + x^9) starta (Int.pow_nonneg (by omega)) (by omega) k
  have startb : 2 ≤ (1 - x^3 + x^6 - x^9 + x^12) := by
    apply evaluateBound x (1 - x^3 + x^6 - x^9 + x^12) 3641 (1820 + 910*x + 455*x^2 + 228*x^3 + 114*x^4 + 57*x^5 + 28*x^6 + 14*x^7 + 7*x^8 + 4*x^9 + 2*x^10 + x^11) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^12*(1 - x^3 + x^6 - x^9 + x^12)+(1 - x^3 + x^6 - x^9)-(1 - x^3 + x^6 - x^9 + x^12)) := by
    apply evaluateBound x (x^12*(1 - x^3 + x^6 - x^9 + x^12)+(1 - x^3 + x^6 - x^9)-(1 - x^3 + x^6 - x^9 + x^12)) 14909440 (7454720 + 3727360*x + 1863680*x^2 + 931840*x^3 + 465920*x^4 + 232960*x^5 + 116480*x^6 + 58240*x^7 + 29120*x^8 + 14560*x^9 + 7280*x^10 + 3640*x^11 + 1820*x^12 + 910*x^13 + 455*x^14 + 228*x^15 + 114*x^16 + 57*x^17 + 28*x^18 + 14*x^19 + 7*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 - x^3 + x^6 - x^9 + x^12) (x^12) (1 - x^3 + x^6 - x^9) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k).1
  unfold R0 at hi
  apply asFactors starta2 startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_4_5

namespace g6_4_6
def R0 (x t a b : Int) : Int := (1)*t + (-1 - x^6)*b
theorem advance0 (x t a b : Int) :
    R0 x (x^24*t+(1 + x^6 + x^12 + x^18)) (1*a+(0)) (x^24*b+(1 + x^12)) = x^24 * R0 x t a b := by
  unfold R0
  grind only
theorem invariant (x : Int) (k : Nat) :
    R0 x (seq (1 + x^6 + x^12 + x^18 + x^24 + x^30) (x^24) (1 + x^6 + x^12 + x^18) k) (seq (1 + x^6) (1) (0) k) (seq (1 + x^12 + x^24) (x^24) (1 + x^12) k) = 0 := by
  induction k with
  | zero =>
    simp only [seq]
    unfold R0
    repeat' apply And.intro
    all_goals grind only
  | succ k ih =>
    simp only [seq]
    rw [advance0]
    grind only
theorem transfer (y : Nat) (k : Nat) :
    (geo (y^6) (6 + 4*k) : Int) = seq (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18 + (y : Int)^24 + (y : Int)^30) ((y:Int)^24) (1 + (y : Int)^6 + (y : Int)^12 + (y : Int)^18) k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,geo,seq,Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow]
    grind only
  | succ k ih =>
    rw [show 6 + 4*(k+1) = (6 + 4*k) + 4 by omega,seq,geo,geo,geo,geo]
    simp only [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Int.natCast_pow,ih]
    grind only
theorem result (y k : Nat) (hy : 2 ≤ y) : Factors (geo (y^6) (6 + 4*k)) := by
  let x : Int := y
  have hx : 2 ≤ x := by unfold x; omega
  have starta : 2 ≤ (1 + x^6) := by
    apply evaluateBound x (1 + x^6) 65 (32 + 16*x + 8*x^2 + 4*x^3 + 2*x^4 + x^5) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb : 2 ≤ (1 + x^12 + x^24) := by
    apply evaluateBound x (1 + x^12 + x^24) 16781313 (8390656 + 4195328*x + 2097664*x^2 + 1048832*x^3 + 524416*x^4 + 262208*x^5 + 131104*x^6 + 65552*x^7 + 32776*x^8 + 16388*x^9 + 8194*x^10 + 4097*x^11 + 2048*x^12 + 1024*x^13 + 512*x^14 + 256*x^15 + 128*x^16 + 64*x^17 + 32*x^18 + 16*x^19 + 8*x^20 + 4*x^21 + 2*x^22 + x^23) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have diffb : 0 ≤ (x^24*(1 + x^12 + x^24)+(1 + x^12)-(1 + x^12 + x^24)) := by
    apply evaluateBound x (x^24*(1 + x^12 + x^24)+(1 + x^12)-(1 + x^12 + x^24)) 281543696187392 (140771848093696 + 70385924046848*x + 35192962023424*x^2 + 17596481011712*x^3 + 8798240505856*x^4 + 4399120252928*x^5 + 2199560126464*x^6 + 1099780063232*x^7 + 549890031616*x^8 + 274945015808*x^9 + 137472507904*x^10 + 68736253952*x^11 + 34368126976*x^12 + 17184063488*x^13 + 8592031744*x^14 + 4296015872*x^15 + 2148007936*x^16 + 1074003968*x^17 + 537001984*x^18 + 268500992*x^19 + 134250496*x^20 + 67125248*x^21 + 33562624*x^22 + 16781312*x^23 + 8390656*x^24 + 4195328*x^25 + 2097664*x^26 + 1048832*x^27 + 524416*x^28 + 262208*x^29 + 131104*x^30 + 65552*x^31 + 32776*x^32 + 16388*x^33 + 8194*x^34 + 4097*x^35 + 2048*x^36 + 1024*x^37 + 512*x^38 + 256*x^39 + 128*x^40 + 64*x^41 + 32*x^42 + 16*x^43 + 8*x^44 + 4*x^45 + 2*x^46 + x^47) _ hx
    · skip
      have h2 : 0 ≤ x^2 := Int.pow_nonneg (by omega)
      have h3 : 0 ≤ x^3 := Int.pow_nonneg (by omega)
      have h4 : 0 ≤ x^4 := Int.pow_nonneg (by omega)
      have h5 : 0 ≤ x^5 := Int.pow_nonneg (by omega)
      have h6 : 0 ≤ x^6 := Int.pow_nonneg (by omega)
      have h7 : 0 ≤ x^7 := Int.pow_nonneg (by omega)
      have h8 : 0 ≤ x^8 := Int.pow_nonneg (by omega)
      have h9 : 0 ≤ x^9 := Int.pow_nonneg (by omega)
      have h10 : 0 ≤ x^10 := Int.pow_nonneg (by omega)
      have h11 : 0 ≤ x^11 := Int.pow_nonneg (by omega)
      have h12 : 0 ≤ x^12 := Int.pow_nonneg (by omega)
      have h13 : 0 ≤ x^13 := Int.pow_nonneg (by omega)
      have h14 : 0 ≤ x^14 := Int.pow_nonneg (by omega)
      have h15 : 0 ≤ x^15 := Int.pow_nonneg (by omega)
      have h16 : 0 ≤ x^16 := Int.pow_nonneg (by omega)
      have h17 : 0 ≤ x^17 := Int.pow_nonneg (by omega)
      have h18 : 0 ≤ x^18 := Int.pow_nonneg (by omega)
      have h19 : 0 ≤ x^19 := Int.pow_nonneg (by omega)
      have h20 : 0 ≤ x^20 := Int.pow_nonneg (by omega)
      have h21 : 0 ≤ x^21 := Int.pow_nonneg (by omega)
      have h22 : 0 ≤ x^22 := Int.pow_nonneg (by omega)
      have h23 : 0 ≤ x^23 := Int.pow_nonneg (by omega)
      have h24 : 0 ≤ x^24 := Int.pow_nonneg (by omega)
      have h25 : 0 ≤ x^25 := Int.pow_nonneg (by omega)
      have h26 : 0 ≤ x^26 := Int.pow_nonneg (by omega)
      have h27 : 0 ≤ x^27 := Int.pow_nonneg (by omega)
      have h28 : 0 ≤ x^28 := Int.pow_nonneg (by omega)
      have h29 : 0 ≤ x^29 := Int.pow_nonneg (by omega)
      have h30 : 0 ≤ x^30 := Int.pow_nonneg (by omega)
      have h31 : 0 ≤ x^31 := Int.pow_nonneg (by omega)
      have h32 : 0 ≤ x^32 := Int.pow_nonneg (by omega)
      have h33 : 0 ≤ x^33 := Int.pow_nonneg (by omega)
      have h34 : 0 ≤ x^34 := Int.pow_nonneg (by omega)
      have h35 : 0 ≤ x^35 := Int.pow_nonneg (by omega)
      have h36 : 0 ≤ x^36 := Int.pow_nonneg (by omega)
      have h37 : 0 ≤ x^37 := Int.pow_nonneg (by omega)
      have h38 : 0 ≤ x^38 := Int.pow_nonneg (by omega)
      have h39 : 0 ≤ x^39 := Int.pow_nonneg (by omega)
      have h40 : 0 ≤ x^40 := Int.pow_nonneg (by omega)
      have h41 : 0 ≤ x^41 := Int.pow_nonneg (by omega)
      have h42 : 0 ≤ x^42 := Int.pow_nonneg (by omega)
      have h43 : 0 ≤ x^43 := Int.pow_nonneg (by omega)
      have h44 : 0 ≤ x^44 := Int.pow_nonneg (by omega)
      have h45 : 0 ≤ x^45 := Int.pow_nonneg (by omega)
      have h46 : 0 ≤ x^46 := Int.pow_nonneg (by omega)
      have h47 : 0 ≤ x^47 := Int.pow_nonneg (by omega)
      omega
    · decide
    · grind only
  have startb2 := lower (1 + x^12 + x^24) (x^24) (1 + x^12) startb (Int.pow_nonneg (by omega)) (by omega) k
  have hi := (invariant x k)
  unfold R0 at hi
  apply asFactors starta startb2
  rw [transfer]
  unfold x at hi ⊢
  grind only
end g6_4_6
end AutoSum
