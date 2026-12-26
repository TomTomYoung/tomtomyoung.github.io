import Primitives
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem s6_1_4_3_v1 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) 2) (h := 1)
      · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have splitEq := geo_times (x^3) 3 ((4 + 1*k)/3)
        rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 1) (j := 1) splitEq
        · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
        · exact single _ (geo_two (x^9) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v2 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) 2) (h := 1)
      · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have splitEq := geo_times (x^3) 3 ((4 + 1*k)/3)
        rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 1) (j := 1) splitEq
        · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
        · exact single _ (geo_two (x^9) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 2 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v3 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) 2) (h := 1)
      · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
      rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 2) splitEq
      · exact single _ (geo_two (x^6) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have hc : Nat.Coprime ((4 + 1*k)/3) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^9) ((4 + 1*k)/3)).Coprime (geo (x^9) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^9) ((4 + 1*k)/3)) (h := 1)
        · exact single _ (geo_two (x^9) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^9) 2 ((4 + 1*k)/3)
          rw [← Nat.pow_mul,Nat.mul_comm 2 ((4 + 1*k)/3),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ ((4 + 1*k)/3) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) 2) (h := 1)
      · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
      rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 2) splitEq
      · exact single _ (geo_two (x^6) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have hc : Nat.Coprime ((4 + 1*k)/3) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^9) ((4 + 1*k)/3)).Coprime (geo (x^9) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^9) ((4 + 1*k)/3)) (h := 1)
        · exact single _ (geo_two (x^9) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^9) 2 ((4 + 1*k)/3)
          rw [← Nat.pow_mul,Nat.mul_comm 2 ((4 + 1*k)/3),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ ((4 + 1*k)/3) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 2 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v5 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) 2) (h := 1)
      · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
      rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^3) 3) (h := 1)
        · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^3) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v6 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) 2) (h := 1)
      · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
      rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^3) 3) (h := 1)
        · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^3) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 2 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v7 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD3 : (4 + 1*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
    rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) 3) (h := 1)
      · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 3
        rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD2 : (4 + 1*k) % 2 = 0
    · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
      rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 2) splitEq
      · exact single _ (geo_two (x^6) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have hc : Nat.Coprime ((4 + 1*k)/2) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^4) ((4 + 1*k)/2)).Coprime (geo (x^4) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^4) ((4 + 1*k)/2)) (h := 1)
        · exact single _ (geo_two (x^4) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^4) 3 ((4 + 1*k)/2)
          rw [← Nat.pow_mul,Nat.mul_comm 3 ((4 + 1*k)/2),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ ((4 + 1*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v8 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD3 : (4 + 1*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
    rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) 3) (h := 1)
      · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 3
        rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD2 : (4 + 1*k) % 2 = 0
    · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
      rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 2) splitEq
      · exact single _ (geo_two (x^6) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have hc : Nat.Coprime ((4 + 1*k)/2) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^4) ((4 + 1*k)/2)).Coprime (geo (x^4) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^4) ((4 + 1*k)/2)) (h := 1)
        · exact single _ (geo_two (x^4) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^4) 3 ((4 + 1*k)/2)
          rw [← Nat.pow_mul,Nat.mul_comm 3 ((4 + 1*k)/2),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ ((4 + 1*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 2 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v9 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD3 : (4 + 1*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
    rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) 3) (h := 1)
      · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 3
        rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD2 : (4 + 1*k) % 2 = 0
    · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
      rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) 2) (h := 1)
        · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 3 2
          rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v10 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD3 : (4 + 1*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
    rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) 3) (h := 1)
      · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 3
        rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD2 : (4 + 1*k) % 2 = 0
    · have splitEq := geo_times (x^6) 2 ((4 + 1*k)/2)
      rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) 2).Coprime (geo (x^2) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) 2) (h := 1)
        · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 3 2
          rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^12) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 2 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v11 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD3 : (4 + 1*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
    rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) 3) (h := 1)
      · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 3
        rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD2 : (4 + 1*k) % 2 = 0
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have splitEq := geo_times (x^2) 2 ((4 + 1*k)/2)
        rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 1) (j := 1) splitEq
        · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · exact single _ (geo_two (x^4) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (4 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_1_4_3_v12 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 3 (geo (x^6) (4 + 1*k)) := by
  by_cases hD3 : (4 + 1*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((4 + 1*k)/3)
    rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 1) splitEq
    · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) 3).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) 3) (h := 1)
      · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 3
        rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^18) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD2 : (4 + 1*k) % 2 = 0
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have splitEq := geo_times (x^2) 2 ((4 + 1*k)/2)
        rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 1) (j := 1) splitEq
        · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · exact single _ (geo_two (x^4) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) (4 + 1*k)).Coprime (geo (x^2) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) (4 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (4 + 1*k)).Coprime (geo (x^1) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (4 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 2 (4 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 3 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
end AutoSum
