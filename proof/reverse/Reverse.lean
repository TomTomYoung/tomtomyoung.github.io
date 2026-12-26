import Primitives
namespace AutoSum
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

def AtLength (d n h : Nat) : Prop := ∀ x : Nat, 2 ≤ x → Pieces h (geo (x^d) n)
def Goal (d m r h : Nat) : Prop := ∀ x k : Nat, 2 ≤ x → Pieces h (geo (x^d) (r+m*k))

theorem reduce_s5_3_4_3 : Goal 5 3 4 3 ↔
    ∀ k : Nat, ¬ (((4 + 3*k) % 2 = 0 ∧ 4 ≤ (4 + 3*k))) → AtLength 5 (4 + 3*k) 3 := by
  constructor
  · intro H k _ x hx
    exact H x k hx
  · intro pending x k hx
    by_cases c0 : (4 + 3*k) % 2 = 0 ∧ 4 ≤ (4 + 3*k)
    · have splitEq := geo_times (x^5) 2 ((4 + 3*k)/2)
      rw [show 2 * ((4 + 3*k)/2) = (4 + 3*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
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
      · exact single _ (geo_two (x^10) ((4 + 3*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    exact pending k (by omega) x hx

theorem reduce_s6_1_3_3 : Goal 6 1 3 3 ↔
    AtLength 6 3 3 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : (3 + 1*k) % 2 = 0 ∧ 4 ≤ (3 + 1*k)
    · have splitEq := geo_times (x^6) 2 ((3 + 1*k)/2)
      rw [show 2 * ((3 + 1*k)/2) = (3 + 1*k) by omega,← Nat.pow_mul] at splitEq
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
      · exact single _ (geo_two (x^12) ((3 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    by_cases c1 : 2 ≤ (3 + 1*k) ∧ (3 + 1*k) % 2 ≠ 0 ∧ (3 + 1*k) % 3 ≠ 0
    · have hc : Nat.Coprime (3 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (3 + 1*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (3 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (3 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (3 + 1*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (3 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^1) (3 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (3 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (3 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (3 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c2 : (3 + 1*k) % 3 = 0 ∧ 6 ≤ (3 + 1*k)
    · have splitEq := geo_times (x^6) 3 ((3 + 1*k)/3)
      rw [show 3 * ((3 + 1*k)/3) = (3 + 1*k) by omega,← Nat.pow_mul] at splitEq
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
      · exact single _ (geo_two (x^18) ((3 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 1*k) = 3 by omega]
    exact pending x hx

theorem reduce_s6_2_3_3 : Goal 6 2 3 3 ↔
    AtLength 6 3 3 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (3 + 2*k) ∧ (3 + 2*k) % 2 ≠ 0 ∧ (3 + 2*k) % 3 ≠ 0
    · have hc : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (3 + 2*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (3 + 2*k)) (h := 2)
      · have hc : Nat.Coprime (3 + 2*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (3 + 2*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (3 + 2*k)) (h := 1)
        · exact single _ (geo_two (x^1) (3 + 2*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (3 + 2*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 2*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (3 + 2*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 2*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (3 + 2*k) % 3 = 0 ∧ 6 ≤ (3 + 2*k)
    · have splitEq := geo_times (x^6) 3 ((3 + 2*k)/3)
      rw [show 3 * ((3 + 2*k)/3) = (3 + 2*k) by omega,← Nat.pow_mul] at splitEq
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
      · exact single _ (geo_two (x^18) ((3 + 2*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 2*k) = 3 by omega]
    exact pending x hx

theorem reduce_s6_3_3_3 : Goal 6 3 3 3 ↔
    AtLength 6 3 3 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : (3 + 3*k) % 3 = 0 ∧ 6 ≤ (3 + 3*k)
    · have splitEq := geo_times (x^6) 3 ((3 + 3*k)/3)
      rw [show 3 * ((3 + 3*k)/3) = (3 + 3*k) by omega,← Nat.pow_mul] at splitEq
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
      · exact single _ (geo_two (x^18) ((3 + 3*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 3*k) = 3 by omega]
    exact pending x hx

theorem reduce_s6_4_3_3 : Goal 6 4 3 3 ↔
    AtLength 6 3 3 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (3 + 4*k) ∧ (3 + 4*k) % 2 ≠ 0 ∧ (3 + 4*k) % 3 ≠ 0
    · have hc : Nat.Coprime (3 + 4*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^3) (3 + 4*k)).Coprime (geo (x^3) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^3) (3 + 4*k)) (h := 2)
      · have hc : Nat.Coprime (3 + 4*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^1) (3 + 4*k)).Coprime (geo (x^1) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^1) (3 + 4*k)) (h := 1)
        · exact single _ (geo_two (x^1) (3 + 4*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^1) 3 (3 + 4*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 4*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (3 + 4*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^3) 2 (3 + 4*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 4*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 4*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (3 + 4*k) % 3 = 0 ∧ 6 ≤ (3 + 4*k)
    · have splitEq := geo_times (x^6) 3 ((3 + 4*k)/3)
      rw [show 3 * ((3 + 4*k)/3) = (3 + 4*k) by omega,← Nat.pow_mul] at splitEq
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
      · exact single _ (geo_two (x^18) ((3 + 4*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 4*k) = 3 by omega]
    exact pending x hx

theorem reduce_s4_4_5_4 : Goal 4 4 5 4 ↔
    ∀ k : Nat, ¬ (((5 + 4*k) % 3 = 0 ∧ 6 ≤ (5 + 4*k)) ∨ ((5 + 4*k) % 5 = 0 ∧ 10 ≤ (5 + 4*k))) → AtLength 4 (5 + 4*k) 4 := by
  constructor
  · intro H k _ x hx
    exact H x k hx
  · intro pending x k hx
    by_cases c0 : (5 + 4*k) % 3 = 0 ∧ 6 ≤ (5 + 4*k)
    · have splitEq := geo_times (x^4) 3 ((5 + 4*k)/3)
      rw [show 3 * ((5 + 4*k)/3) = (5 + 4*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) 3).Coprime (geo (x^2) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) 3) (h := 2)
        · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^1) 3).Coprime (geo (x^1) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^1) 3) (h := 1)
          · exact single _ (geo_two (x^1) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^1) 2 3
            rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^12) ((5 + 4*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    by_cases c1 : (5 + 4*k) % 5 = 0 ∧ 10 ≤ (5 + 4*k)
    · have splitEq := geo_times (x^4) 5 ((5 + 4*k)/5)
      rw [show 5 * ((5 + 4*k)/5) = (5 + 4*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 5 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) 5).Coprime (geo (x^2) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) 5) (h := 2)
        · have hc : Nat.Coprime 5 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^1) 5).Coprime (geo (x^1) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^1) 5) (h := 1)
          · exact single _ (geo_two (x^1) 5 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^1) 2 5
            rw [← Nat.pow_mul,Nat.mul_comm 2 5,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 5 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 2 5
          rw [← Nat.pow_mul,Nat.mul_comm 2 5,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 5 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^20) ((5 + 4*k)/5) (Nat.one_lt_pow (by decide) hx) (by omega))
    exact pending k (by omega) x hx

theorem reduce_s8_1_6_4 : Goal 8 1 6 4 ↔
    AtLength 8 8 4 := by
  constructor
  · intro H
    exact fun x hx => H x 2 hx
  · intro pending x k hx
    by_cases c0 : (6 + 1*k) % 2 = 0 ∧ 4 ≤ (6 + 1*k) ∧ (6 + 1*k) % 4 ≠ 0
    · have splitEq := geo_times (x^8) 2 ((6 + 1*k)/2)
      rw [show 2 * ((6 + 1*k)/2) = (6 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 3) splitEq
      · exact single _ (geo_two (x^8) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have hc : Nat.Coprime ((6 + 1*k)/2) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^8) ((6 + 1*k)/2)).Coprime (geo (x^8) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^8) ((6 + 1*k)/2)) (h := 2)
        · have hc : Nat.Coprime ((6 + 1*k)/2) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^4) ((6 + 1*k)/2)).Coprime (geo (x^4) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^4) ((6 + 1*k)/2)) (h := 1)
          · exact single _ (geo_two (x^4) ((6 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^4) 2 ((6 + 1*k)/2)
            rw [← Nat.pow_mul,Nat.mul_comm 2 ((6 + 1*k)/2),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ ((6 + 1*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^8) 2 ((6 + 1*k)/2)
          rw [← Nat.pow_mul,Nat.mul_comm 2 ((6 + 1*k)/2),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ ((6 + 1*k)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : 2 ≤ (6 + 1*k) ∧ (6 + 1*k) % 2 ≠ 0
    · have hc : Nat.Coprime (6 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^4) (6 + 1*k)).Coprime (geo (x^4) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^4) (6 + 1*k)) (h := 3)
      · have hc : Nat.Coprime (6 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) (6 + 1*k)).Coprime (geo (x^2) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) (6 + 1*k)) (h := 2)
        · have hc : Nat.Coprime (6 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^1) (6 + 1*k)).Coprime (geo (x^1) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^1) (6 + 1*k)) (h := 1)
          · exact single _ (geo_two (x^1) (6 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^1) 2 (6 + 1*k)
            rw [← Nat.pow_mul,Nat.mul_comm 2 (6 + 1*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (6 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 2 (6 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (6 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (6 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^4) 2 (6 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (6 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (6 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c2 : (6 + 1*k) % 2 = 0 ∧ (6 + 1*k) % 4 = 0 ∧ 8 ≤ (6 + 1*k) ∧ (6 + 1*k) % 8 ≠ 0
    · have splitEq := geo_times (x^8) 2 ((6 + 1*k)/2)
      rw [show 2 * ((6 + 1*k)/2) = (6 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 3) splitEq
      · exact single _ (geo_two (x^8) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have splitEq := geo_times (x^16) 2 (((6 + 1*k)/2)/2)
        rw [show 2 * (((6 + 1*k)/2)/2) = ((6 + 1*k)/2) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 1) (j := 2) splitEq
        · exact single _ (geo_two (x^16) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · have hc : Nat.Coprime (((6 + 1*k)/2)/2) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^16) (((6 + 1*k)/2)/2)).Coprime (geo (x^16) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^16) (((6 + 1*k)/2)/2)) (h := 1)
          · exact single _ (geo_two (x^16) (((6 + 1*k)/2)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^16) 2 (((6 + 1*k)/2)/2)
            rw [← Nat.pow_mul,Nat.mul_comm 2 (((6 + 1*k)/2)/2),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (((6 + 1*k)/2)/2) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c3 : (6 + 1*k) % 2 = 0 ∧ (6 + 1*k) % 4 = 0 ∧ (6 + 1*k) % 8 = 0 ∧ 16 ≤ (6 + 1*k)
    · have splitEq := geo_times (x^8) 2 ((6 + 1*k)/2)
      rw [show 2 * ((6 + 1*k)/2) = (6 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 1) (j := 3) splitEq
      · exact single _ (geo_two (x^8) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
      · have splitEq := geo_times (x^16) 2 (((6 + 1*k)/2)/2)
        rw [show 2 * (((6 + 1*k)/2)/2) = ((6 + 1*k)/2) by omega,← Nat.pow_mul] at splitEq
        apply join (h := 1) (j := 2) splitEq
        · exact single _ (geo_two (x^16) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · have splitEq := geo_times (x^32) 2 ((((6 + 1*k)/2)/2)/2)
          rw [show 2 * ((((6 + 1*k)/2)/2)/2) = (((6 + 1*k)/2)/2) by omega,← Nat.pow_mul] at splitEq
          apply join (h := 1) (j := 1) splitEq
          · exact single _ (geo_two (x^32) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
          · exact single _ (geo_two (x^64) ((((6 + 1*k)/2)/2)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (6 + 1*k) = 8 by omega]
    exact pending x hx

theorem reduce_s12_2_3_4 : Goal 12 2 3 4 ↔
    AtLength 12 3 4 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (3 + 2*k) ∧ (3 + 2*k) % 2 ≠ 0 ∧ (3 + 2*k) % 3 ≠ 0
    · have hc : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^6) (3 + 2*k)).Coprime (geo (x^6) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^6) (3 + 2*k)) (h := 3)
      · have hc : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^3) (3 + 2*k)).Coprime (geo (x^3) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^3) (3 + 2*k)) (h := 2)
        · have hc : Nat.Coprime (3 + 2*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^1) (3 + 2*k)).Coprime (geo (x^1) 3) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^1) (3 + 2*k)) (h := 1)
          · exact single _ (geo_two (x^1) (3 + 2*k) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^1) 3 (3 + 2*k)
            rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 2*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^3) 2 (3 + 2*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 2*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^6) 2 (3 + 2*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 2*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (3 + 2*k) % 3 = 0 ∧ 6 ≤ (3 + 2*k)
    · have splitEq := geo_times (x^12) 3 ((3 + 2*k)/3)
      rw [show 3 * ((3 + 2*k)/3) = (3 + 2*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^6) 3).Coprime (geo (x^6) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^6) 3) (h := 2)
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
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^6) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^36) ((3 + 2*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 2*k) = 3 by omega]
    exact pending x hx

theorem reduce_s18_1_2_3 : Goal 18 1 2 3 ↔
    AtLength 18 3 3 := by
  constructor
  · intro H
    exact fun x hx => H x 1 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (2 + 1*k) ∧ (2 + 1*k) % 3 ≠ 0
    · have hc : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^6) (2 + 1*k)).Coprime (geo (x^6) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^6) (2 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) (2 + 1*k)).Coprime (geo (x^2) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) (2 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^2) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 3 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^6) 3 (2 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (2 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (2 + 1*k) % 3 = 0 ∧ 6 ≤ (2 + 1*k)
    · have splitEq := geo_times (x^18) 3 ((2 + 1*k)/3)
      rw [show 3 * ((2 + 1*k)/3) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^9) 3).Coprime (geo (x^9) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^9) 3) (h := 1)
        · exact single _ (geo_two (x^9) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^9) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^54) ((2 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (2 + 1*k) = 3 by omega]
    exact pending x hx

theorem reduce_s18_2_3_3 : Goal 18 2 3 3 ↔
    AtLength 18 3 3 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (3 + 2*k) ∧ (3 + 2*k) % 3 ≠ 0
    · have hc : Nat.Coprime (3 + 2*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^6) (3 + 2*k)).Coprime (geo (x^6) 3) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^6) (3 + 2*k)) (h := 2)
      · have hc : Nat.Coprime (3 + 2*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^2) (3 + 2*k)).Coprime (geo (x^2) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^2) (3 + 2*k)) (h := 1)
        · exact single _ (geo_two (x^2) (3 + 2*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^2) 3 (3 + 2*k)
          rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 2*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^6) 3 (3 + 2*k)
        rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 2*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (3 + 2*k) % 3 = 0 ∧ 6 ≤ (3 + 2*k)
    · have splitEq := geo_times (x^18) 3 ((3 + 2*k)/3)
      rw [show 3 * ((3 + 2*k)/3) = (3 + 2*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^9) 3).Coprime (geo (x^9) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^9) 3) (h := 1)
        · exact single _ (geo_two (x^9) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^9) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^54) ((3 + 2*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 2*k) = 3 by omega]
    exact pending x hx

theorem reduce_s24_1_2_3 : Goal 24 1 2 3 ↔
    AtLength 24 2 3 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (2 + 1*k) ∧ (2 + 1*k) % 2 ≠ 0
    · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^12) (2 + 1*k)).Coprime (geo (x^12) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^12) (2 + 1*k)) (h := 2)
      · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^6) (2 + 1*k)).Coprime (geo (x^6) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^6) (2 + 1*k)) (h := 1)
        · exact single _ (geo_two (x^6) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^6) 2 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^12) 2 (2 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (2 + 1*k) % 2 = 0 ∧ 4 ≤ (2 + 1*k)
    · have splitEq := geo_times (x^24) 2 ((2 + 1*k)/2)
      rw [show 2 * ((2 + 1*k)/2) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 2) (j := 1) splitEq
      · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^8) 2).Coprime (geo (x^8) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^8) 2) (h := 1)
        · exact single _ (geo_two (x^8) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^8) 3 2
          rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^48) ((2 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (2 + 1*k) = 2 by omega]
    exact pending x hx

theorem reduce_s36_1_2_4 : Goal 36 1 2 4 ↔
    AtLength 36 2 4 ∧ AtLength 36 3 4 := by
  constructor
  · intro H
    exact ⟨fun x hx => H x 0 hx, fun x hx => H x 1 hx⟩
  · intro pending x k hx
    by_cases c0 : (2 + 1*k) % 2 = 0 ∧ 4 ≤ (2 + 1*k)
    · have splitEq := geo_times (x^36) 2 ((2 + 1*k)/2)
      rw [show 2 * ((2 + 1*k)/2) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^12) 2).Coprime (geo (x^12) 3) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^12) 2) (h := 2)
        · have hc : Nat.Coprime 2 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^4) 2).Coprime (geo (x^4) 3) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^4) 2) (h := 1)
          · exact single _ (geo_two (x^4) 2 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^4) 3 2
            rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^12) 3 2
          rw [← Nat.pow_mul,Nat.mul_comm 3 2,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 2 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^72) ((2 + 1*k)/2) (Nat.one_lt_pow (by decide) hx) (by omega))
    by_cases c1 : 2 ≤ (2 + 1*k) ∧ (2 + 1*k) % 2 ≠ 0 ∧ (2 + 1*k) % 3 ≠ 0
    · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^18) (2 + 1*k)).Coprime (geo (x^18) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^18) (2 + 1*k)) (h := 3)
      · have hc : Nat.Coprime (2 + 1*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^9) (2 + 1*k)).Coprime (geo (x^9) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^9) (2 + 1*k)) (h := 2)
        · have hc : Nat.Coprime (2 + 1*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^3) (2 + 1*k)).Coprime (geo (x^3) 3) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^3) (2 + 1*k)) (h := 1)
          · exact single _ (geo_two (x^3) (2 + 1*k) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^3) 3 (2 + 1*k)
            rw [← Nat.pow_mul,Nat.mul_comm 3 (2 + 1*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^9) 2 (2 + 1*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^18) 2 (2 + 1*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (2 + 1*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (2 + 1*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c2 : (2 + 1*k) % 3 = 0 ∧ 6 ≤ (2 + 1*k)
    · have splitEq := geo_times (x^36) 3 ((2 + 1*k)/3)
      rw [show 3 * ((2 + 1*k)/3) = (2 + 1*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^18) 3).Coprime (geo (x^18) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^18) 3) (h := 2)
        · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^9) 3).Coprime (geo (x^9) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^9) 3) (h := 1)
          · exact single _ (geo_two (x^9) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^9) 2 3
            rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^18) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^108) ((2 + 1*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    have tail : (2 + 1*k) = 2 ∨ (2 + 1*k) = 3 := by omega
    rcases tail with e|e
    · rw [e]
      exact pending.1 x hx
    · rw [e]
      exact pending.2 x hx

theorem reduce_s36_2_3_4 : Goal 36 2 3 4 ↔
    AtLength 36 3 4 := by
  constructor
  · intro H
    exact fun x hx => H x 0 hx
  · intro pending x k hx
    by_cases c0 : 2 ≤ (3 + 2*k) ∧ (3 + 2*k) % 2 ≠ 0 ∧ (3 + 2*k) % 3 ≠ 0
    · have hc : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
      have cp : (geo (x^18) (3 + 2*k)).Coprime (geo (x^18) 2) := by
        rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
        simp [geo]
      apply extend (a := geo (x^18) (3 + 2*k)) (h := 3)
      · have hc : Nat.Coprime (3 + 2*k) 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^9) (3 + 2*k)).Coprime (geo (x^9) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^9) (3 + 2*k)) (h := 2)
        · have hc : Nat.Coprime (3 + 2*k) 3 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^3) (3 + 2*k)).Coprime (geo (x^3) 3) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^3) (3 + 2*k)) (h := 1)
          · exact single _ (geo_two (x^3) (3 + 2*k) (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^3) 3 (3 + 2*k)
            rw [← Nat.pow_mul,Nat.mul_comm 3 (3 + 2*k),geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^9) 2 (3 + 2*k)
          rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 2*k),geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · apply cp.dvd_of_dvd_mul_left
        have regroup := geo_times (x^18) 2 (3 + 2*k)
        rw [← Nat.pow_mul,Nat.mul_comm 2 (3 + 2*k),geo_times] at regroup
        exact ⟨_,regroup.symm⟩
      · exact geo_grows _ _ (3 + 2*k) (Nat.pow_lt_pow_right hx (by decide)) (by omega)
    by_cases c1 : (3 + 2*k) % 3 = 0 ∧ 6 ≤ (3 + 2*k)
    · have splitEq := geo_times (x^36) 3 ((3 + 2*k)/3)
      rw [show 3 * ((3 + 2*k)/3) = (3 + 2*k) by omega,← Nat.pow_mul] at splitEq
      apply join (h := 3) (j := 1) splitEq
      · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
        have cp : (geo (x^18) 3).Coprime (geo (x^18) 2) := by
          rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
          simp [geo]
        apply extend (a := geo (x^18) 3) (h := 2)
        · have hc : Nat.Coprime 3 2 := copOfRem _ _ (by decide) (by decide +kernel) (by omega)
          have cp : (geo (x^9) 3).Coprime (geo (x^9) 2) := by
            rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,hc.gcd_eq_one]
            simp [geo]
          apply extend (a := geo (x^9) 3) (h := 1)
          · exact single _ (geo_two (x^9) 3 (Nat.one_lt_pow (by decide) hx) (by omega))
          · apply cp.dvd_of_dvd_mul_left
            have regroup := geo_times (x^9) 2 3
            rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
            exact ⟨_,regroup.symm⟩
          · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
        · apply cp.dvd_of_dvd_mul_left
          have regroup := geo_times (x^18) 2 3
          rw [← Nat.pow_mul,Nat.mul_comm 2 3,geo_times] at regroup
          exact ⟨_,regroup.symm⟩
        · exact geo_grows _ _ 3 (Nat.pow_lt_pow_right hx (by decide)) (by omega)
      · exact single _ (geo_two (x^108) ((3 + 2*k)/3) (Nat.one_lt_pow (by decide) hx) (by omega))
    rw [show (3 + 2*k) = 3 by omega]
    exact pending x hx
end AutoSum
