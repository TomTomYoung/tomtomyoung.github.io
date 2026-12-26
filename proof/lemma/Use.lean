import Found
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem s5_2_4_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^5) (4 + 2*k)) := by
  by_cases hD4 : (4 + 2*k) % 4 = 0
  · by_cases hD5 : (4 + 2*k) % 5 = 0
    · have splitEq := geo_times (x^5) 2 ((4 + 2*k)/2)
      rw [show 2 * ((4 + 2*k)/2) = (4 + 2*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 3) splitEq
      · exact single _ (geo_two (x^5) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have splitEq := geo_times (x^10) 2 (((4 + 2*k)/2)/2)
        rw [show 2 * (((4 + 2*k)/2)/2) = ((4 + 2*k)/2) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 2) (j := 1) splitEq
        · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^2) 2).Coprime (geo (x^2) 5) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^2) 2) (h := 1)
          · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^2) 5 2
            rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · exact single _ (geo_two (x^20) (((4 + 2*k)/2)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have splitEq := geo_times (x^5) 2 ((4 + 2*k)/2)
      rw [show 2 * ((4 + 2*k)/2) = (4 + 2*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 2) splitEq
      · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) 2).Coprime (geo (x^1) 5) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) 2) (h := 1)
        · exact single _ (geo_two (x^1) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 5 2
          rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · have hc : Nat.Coprime ((4 + 2*k)/2) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) ((4 + 2*k)/2)).Coprime (geo (x^2) 5) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) ((4 + 2*k)/2)) (h := 1)
        · exact single _ (geo_two (x^2) ((4 + 2*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 5 ((4 + 2*k)/2)
          rw [← Nat.pow_mul,Nat.mul_comm 5 ((4 + 2*k)/2),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ ((4 + 2*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
  · have splitEq := geo_times (x^5) 2 ((4 + 2*k)/2)
    rw [show 2 * ((4 + 2*k)/2) = (4 + 2*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 2) splitEq
    · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^1) 2).Coprime (geo (x^1) 5) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^1) 2) (h := 1)
      · exact single _ (geo_two (x^1) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^1) 5 2
        rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime ((4 + 2*k)/2) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^5) ((4 + 2*k)/2)).Coprime (geo (x^5) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^5) ((4 + 2*k)/2)) (h := 1)
      · exact single _ (geo_two (x^5) ((4 + 2*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^5) 2 ((4 + 2*k)/2)
        rw [← Nat.pow_mul,Nat.mul_comm 2 ((4 + 2*k)/2),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ ((4 + 2*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s5_4_4_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^5) (4 + 4*k)) := by
  by_cases hD5 : (4 + 4*k) % 5 = 0
  · have splitEq := geo_times (x^5) 2 ((4 + 4*k)/2)
    rw [show 2 * ((4 + 4*k)/2) = (4 + 4*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 1) (j := 3) splitEq
    · exact single _ (geo_two (x^5) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
    · have splitEq := geo_times (x^10) 2 (((4 + 4*k)/2)/2)
      rw [show 2 * (((4 + 4*k)/2)/2) = ((4 + 4*k)/2) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) 2).Coprime (geo (x^2) 5) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) 2) (h := 1)
        · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 5 2
          rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^20) (((4 + 4*k)/2)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · have splitEq := geo_times (x^5) 2 ((4 + 4*k)/2)
    rw [show 2 * ((4 + 4*k)/2) = (4 + 4*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 2) splitEq
    · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^1) 2).Coprime (geo (x^1) 5) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^1) 2) (h := 1)
      · exact single _ (geo_two (x^1) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^1) 5 2
        rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime ((4 + 4*k)/2) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^2) ((4 + 4*k)/2)).Coprime (geo (x^2) 5) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^2) ((4 + 4*k)/2)) (h := 1)
      · exact single _ (geo_two (x^2) ((4 + 4*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^2) 5 ((4 + 4*k)/2)
        rw [← Nat.pow_mul,Nat.mul_comm 5 ((4 + 4*k)/2),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ ((4 + 4*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)

theorem s6_3_4_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^6) (4 + 3*k)) := by
  by_cases hD2 : (4 + 3*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((4 + 3*k)/2)
    rw [show 2 * ((4 + 3*k)/2) = (4 + 3*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 2) splitEq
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
    · have hc : Nat.Coprime ((4 + 3*k)/2) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^4) ((4 + 3*k)/2)).Coprime (geo (x^4) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^4) ((4 + 3*k)/2)) (h := 1)
      · exact single _ (geo_two (x^4) ((4 + 3*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^4) 3 ((4 + 3*k)/2)
        rw [← Nat.pow_mul,Nat.mul_comm 3 ((4 + 3*k)/2),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ ((4 + 3*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
  · have cop2 : Nat.Coprime (4 + 3*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have cop3 : Nat.Coprime (4 + 3*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have h := L6_2_3 (x^1) (4 + 3*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop3)
    have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
    rw [← Nat.pow_mul] at result
    exact result

theorem s6_3_5_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^6) (5 + 3*k)) := by
  by_cases hD2 : (5 + 3*k) % 2 = 0
  · have splitEq := geo_times (x^6) 2 ((5 + 3*k)/2)
    rw [show 2 * ((5 + 3*k)/2) = (5 + 3*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 2) splitEq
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
    · have hc : Nat.Coprime ((5 + 3*k)/2) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^4) ((5 + 3*k)/2)).Coprime (geo (x^4) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^4) ((5 + 3*k)/2)) (h := 1)
      · exact single _ (geo_two (x^4) ((5 + 3*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^4) 3 ((5 + 3*k)/2)
        rw [← Nat.pow_mul,Nat.mul_comm 3 ((5 + 3*k)/2),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ ((5 + 3*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
  · have cop2 : Nat.Coprime (5 + 3*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have cop3 : Nat.Coprime (5 + 3*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have h := L6_2_3 (x^1) (5 + 3*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop3)
    have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
    rw [← Nat.pow_mul] at result
    exact result

theorem s6_4_5_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^6) (5 + 4*k)) := by
  by_cases hD3 : (5 + 4*k) % 3 = 0
  · have splitEq := geo_times (x^6) 3 ((5 + 4*k)/3)
    rw [show 3 * ((5 + 4*k)/3) = (5 + 4*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 2) (j := 2) splitEq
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
    · have hc : Nat.Coprime ((5 + 4*k)/3) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^9) ((5 + 4*k)/3)).Coprime (geo (x^9) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^9) ((5 + 4*k)/3)) (h := 1)
      · exact single _ (geo_two (x^9) ((5 + 4*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^9) 2 ((5 + 4*k)/3)
        rw [← Nat.pow_mul,Nat.mul_comm 2 ((5 + 4*k)/3),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ ((5 + 4*k)/3) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
  · have cop2 : Nat.Coprime (5 + 4*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have cop3 : Nat.Coprime (5 + 4*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have h := L6_2_3 (x^1) (5 + 4*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop3)
    have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
    rw [← Nat.pow_mul] at result
    exact result

theorem s30_1_2_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^30) (2 + 1*k)) := by
  by_cases hD2 : (2 + 1*k) % 2 = 0
  · by_cases hL4 : 4 ≤ (2 + 1*k)
    · have splitEq := geo_times (x^30) 2 ((2 + 1*k)/2)
      rw [show 2 * ((2 + 1*k)/2) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^10) 2).Coprime (geo (x^10) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^10) 2) (h := 2)
        · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^2) 2).Coprime (geo (x^2) 5) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^2) 2) (h := 1)
          · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^2) 5 2
            rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^10) 3 2
          rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^60) ((2 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have cop3 : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cop5 : Nat.Coprime (2 + 1*k) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have h := L15_3_5 (x^2) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop3.mul_right cop5)
      have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
      rw [← Nat.pow_mul] at result
      exact result
  · by_cases hD3 : (2 + 1*k) % 3 = 0
    · by_cases hD5 : (2 + 1*k) % 5 = 0
      · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^15) (2 + 1*k)).Coprime (geo (x^15) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^15) (2 + 1*k)) (h := 3)
        · have splitEq := geo_times (x^15) 3 ((2 + 1*k)/3)
          rw [show 3 * ((2 + 1*k)/3) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
          apply join (h := 2) (j := 1) splitEq
          · have hc : Nat.Coprime 3 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
            have cp : (geo (x^3) 3).Coprime (geo (x^3) 5) := by
              rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
              simp [geo]
            apply extend (a := geo (x^3) 3) (h := 1)
            · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
            · apply cp.dvd_of_dvd_mul_left
              have regroup := geo_times (x^3) 5 3
              rw [← Nat.pow_mul,Nat.mul_comm 5 3,geo_times] at regroup
              exact ⟨_,regroup.symm⟩
            · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
          · exact single _ (geo_two (x^45) ((2 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^15) 2 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · have cop2 : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cop5 : Nat.Coprime (2 + 1*k) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have h := L10_2_5 (x^3) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop5)
        have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
        rw [← Nat.pow_mul] at result
        exact result
    · have cop2 : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cop3 : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have h := L6_2_3 (x^5) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop3)
      have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
      rw [← Nat.pow_mul] at result
      exact result

theorem s30_1_4_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^30) (4 + 1*k)) := by
  by_cases hD2 : (4 + 1*k) % 2 = 0
  · have splitEq := geo_times (x^30) 2 ((4 + 1*k)/2)
    rw [show 2 * ((4 + 1*k)/2) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
    apply join (h := 3) (j := 1) splitEq
    · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^10) 2).Coprime (geo (x^10) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^10) 2) (h := 2)
      · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) 2).Coprime (geo (x^2) 5) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) 2) (h := 1)
        · exact single _ (geo_two (x^2) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 5 2
          rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^10) 3 2
        rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · exact single _ (geo_two (x^60) ((4 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
  · by_cases hD3 : (4 + 1*k) % 3 = 0
    · have hc : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^15) (4 + 1*k)).Coprime (geo (x^15) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^15) (4 + 1*k)) (h := 3)
      · have splitEq := geo_times (x^15) 3 ((4 + 1*k)/3)
        rw [show 3 * ((4 + 1*k)/3) = (4 + 1*k) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 2) (j := 1) splitEq
        · have hc : Nat.Coprime 3 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^3) 3).Coprime (geo (x^3) 5) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^3) 3) (h := 1)
          · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^3) 5 3
            rw [← Nat.pow_mul,Nat.mul_comm 5 3,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · exact single _ (geo_two (x^45) ((4 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^15) 2 (4 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (4 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (4 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have cop2 : Nat.Coprime (4 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cop3 : Nat.Coprime (4 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have h := L6_2_3 (x^5) (4 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop3)
      have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
      rw [← Nat.pow_mul] at result
      exact result

theorem s30_2_3_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^30) (3 + 2*k)) := by
  by_cases hD3 : (3 + 2*k) % 3 = 0
  · by_cases hD5 : (3 + 2*k) % 5 = 0
    · have hc : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^15) (3 + 2*k)).Coprime (geo (x^15) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^15) (3 + 2*k)) (h := 3)
      · have splitEq := geo_times (x^15) 3 ((3 + 2*k)/3)
        rw [show 3 * ((3 + 2*k)/3) = (3 + 2*k) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 2) (j := 1) splitEq
        · have hc : Nat.Coprime 3 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^3) 3).Coprime (geo (x^3) 5) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^3) 3) (h := 1)
          · exact single _ (geo_two (x^3) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^3) 5 3
            rw [← Nat.pow_mul,Nat.mul_comm 5 3,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · exact single _ (geo_two (x^45) ((3 + 2*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^15) 2 (3 + 2*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 2*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have cop2 : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cop5 : Nat.Coprime (3 + 2*k) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have h := L10_2_5 (x^3) (3 + 2*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop5)
      have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
      rw [← Nat.pow_mul] at result
      exact result
  · have cop2 : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have cop3 : Nat.Coprime (3 + 2*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
    have h := L6_2_3 (x^5) (3 + 2*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop2.mul_right cop3)
    have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
    rw [← Nat.pow_mul] at result
    exact result

theorem s60_1_2_4 (x k : Nat) (hx : 2 ≤ x) :
    Pieces 4 (geo (x^60) (2 + 1*k)) := by
  by_cases hD2 : (2 + 1*k) % 2 = 0
  · by_cases hL4 : 4 ≤ (2 + 1*k)
    · have splitEq := geo_times (x^60) 2 ((2 + 1*k)/2)
      rw [show 2 * ((2 + 1*k)/2) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^20) 2).Coprime (geo (x^20) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^20) 2) (h := 2)
        · have hc : Nat.Coprime 2 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^4) 2).Coprime (geo (x^4) 5) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^4) 2) (h := 1)
          · exact single _ (geo_two (x^4) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^4) 5 2
            rw [← Nat.pow_mul,Nat.mul_comm 5 2,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^20) 3 2
          rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^120) ((2 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    · have cop3 : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cop5 : Nat.Coprime (2 + 1*k) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have h := L15_3_5 (x^4) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega) (cop3.mul_right cop5)
      have result := unpack (Nat.one_lt_pow (by decide) hx) (by omega) h
      rw [← Nat.pow_mul] at result
      exact result
  · by_cases hD3 : (2 + 1*k) % 3 = 0
    · by_cases hD5 : (2 + 1*k) % 5 = 0
      · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^30) (2 + 1*k)).Coprime (geo (x^30) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^30) (2 + 1*k)) (h := 3)
        · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^15) (2 + 1*k)).Coprime (geo (x^15) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^15) (2 + 1*k)) (h := 2)
          · have splitEq := geo_times (x^15) 3 ((2 + 1*k)/3)
            rw [show 3 * ((2 + 1*k)/3) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
            apply join (h := 1) (j := 1) splitEq
            · exact single _ (geo_two (x^15) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
            · exact single _ (geo_two (x^45) ((2 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^15) 2 (2 + 1*k)
            rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^30) 2 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^30) (2 + 1*k)).Coprime (geo (x^30) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^30) (2 + 1*k)) (h := 3)
        · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^15) (2 + 1*k)).Coprime (geo (x^15) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^15) (2 + 1*k)) (h := 2)
          · have hc : Nat.Coprime (2 + 1*k) 5 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
            have cp : (geo (x^3) (2 + 1*k)).Coprime (geo (x^3) 5) := by
              rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
              simp [geo]
            apply extend (a := geo (x^3) (2 + 1*k)) (h := 1)
            · exact single _ (geo_two (x^3) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
            · apply cp.dvd_of_dvd_mul_left
              have regroup := geo_times (x^3) 5 (2 + 1*k)
              rw [← Nat.pow_mul,Nat.mul_comm 5 (2 + 1*k),geo_times] at regroup
              exact ⟨_,regroup.symm⟩
            · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^15) 2 (2 + 1*k)
            rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^30) 2 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^30) (2 + 1*k)).Coprime (geo (x^30) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^30) (2 + 1*k)) (h := 3)
      · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^15) (2 + 1*k)).Coprime (geo (x^15) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^15) (2 + 1*k)) (h := 2)
        · have hc : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^5) (2 + 1*k)).Coprime (geo (x^5) 3) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^5) (2 + 1*k)) (h := 1)
          · exact single _ (geo_two (x^5) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^5) 3 (2 + 1*k)
            rw [← Nat.pow_mul,Nat.mul_comm 3 (2 + 1*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^15) 2 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^30) 2 (2 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
end AutoSum
