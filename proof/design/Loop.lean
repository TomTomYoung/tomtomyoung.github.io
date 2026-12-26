import Primitives
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- 2 : 1, P2(1), P2(P2(1)), P2(P2(P2(1)))
-- 3 : 1, P3(1), P3(P3(1)), P3(P3(P3(1)))
-- 5 : 1, P5(1), P5(P5(1)), P5(P5(P5(1)))
theorem liftLoop (x p n u : Nat) (hx : 2 ≤ x) (hp : 2 ≤ p) (hn : 2 ≤ n)
    (hc : Nat.Coprime n p) : Pieces (u+1) (geo (x^(p^u)) n) := by
  induction u with
  | zero =>
    rw [Nat.pow_zero,Nat.pow_one]
    exact single _ (geo_two x n hx hn)
  | succ u ih =>
    have cp : (geo (x^(p^u)) n).Coprime (geo (x^(p^u)) p) := by
      rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
      simp [geo]
    apply extend ih
    · apply cp.dvd_of_dvd_mul_left
      have regroup := geo_times (x^(p^u)) p n
      rw [← Nat.pow_mul,← Nat.pow_succ,Nat.mul_comm p n,geo_times] at regroup
      exact ⟨_,regroup.symm⟩
    · exact geo_grows _ _ n (Nat.pow_lt_pow_right hx (Nat.pow_lt_pow_right hp (by omega))) hn

end AutoSum
