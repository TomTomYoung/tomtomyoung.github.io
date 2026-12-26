import Direct

import Strategies

import Big

namespace AutoSum

set_option maxHeartbeats 4000000

theorem example_2 : Factors (geo (2^5) 5) := ⟨601,1801,by decide,by decide,by decide +kernel⟩

theorem example_3 : Factors (geo (3^5) 5) := ⟨8951,391151,by decide,by decide,by decide +kernel⟩

theorem example_4 : Factors (geo (4^5) 5) := ⟨251,4384806451,by decide,by decide,by decide +kernel⟩

theorem example_5 : Factors (geo (5^5) 5) := ⟨101,944534247401,by decide,by decide,by decide +kernel⟩

theorem example_6 : Factors (geo (6^5) 5) := ⟨5,731325737104301,by decide,by decide,by decide +kernel⟩

theorem example_7 : Factors (geo (7^5) 5) := ⟨2551,31280679788951,by decide,by decide,by decide +kernel⟩

theorem example_8 : Factors (geo (8^5) 5) := ⟨601,1918397154829801,by decide,by decide,by decide +kernel⟩

theorem example_9 : Factors (geo (9^5) 5) := ⟨151,80515704328979251,by decide,by decide,by decide +kernel⟩

theorem example_10 : Factors (geo (10^5) 5) := ⟨21401,4672725574038601,by decide,by decide,by decide +kernel⟩

theorem example_11 : Factors (geo (11^5) 5) := ⟨5,134550834441333402101,by decide,by decide,by decide +kernel⟩

theorem example_12 : Factors (geo (12^5) 5) := ⟨303551,12629757106815551,by decide,by decide,by decide +kernel⟩

theorem example_13 : Factors (geo (13^5) 5) := ⟨701,27111290957077992001,by decide,by decide,by decide +kernel⟩

theorem example_14 : Factors (geo (14^5) 5) := ⟨110256001,758855846709601,by decide,by decide,by decide +kernel⟩

theorem example_15 : Factors (geo (15^5) 5) := ⟨46751,7112705843777290751,by decide,by decide,by decide +kernel⟩

theorem example_16 : Factors (geo (16^5) 5) := ⟨5,241785394507446658845901,by decide,by decide,by decide +kernel⟩

theorem example_17 : Factors (geo (17^5) 5) := ⟨2551,1593192579017107027651,by decide,by decide,by decide +kernel⟩

theorem example_18 : Factors (geo (18^5) 5) := ⟨602401,21162386787273369601,by decide,by decide,by decide +kernel⟩

theorem example_19 : Factors (geo (19^5) 5) := ⟨101,372178105333456625117701,by decide,by decide,by decide +kernel⟩

theorem example_20 : Factors (geo (20^5) 5) := ⟨151,694421409059670463597351,by decide,by decide,by decide +kernel⟩

theorem example_21 : Factors (geo (21^5) 5) := ⟨5,55643699513857362294788201,by decide,by decide,by decide +kernel⟩

theorem small_3 : ¬ Factors 3 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 3 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 3 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 3 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem small_5 : ¬ Factors 5 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 5 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 5 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 5 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem small_7 : ¬ Factors 7 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 7 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 7 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 7 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem small_17 : ¬ Factors 17 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 17 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 17 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 17 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem small_31 : ¬ Factors 31 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 31 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 31 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 31 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem small_73 : ¬ Factors 73 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 73 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 73 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 73 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem small_127 : ¬ Factors 127 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 127 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 127 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 127 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem divisors_2 (n : Nat) (hn : 2 ≤ n) (h : n ∣ 2) :
    n = 2 := by
  have le := Nat.le_of_dvd (by decide) h
  have opts : n = 2 := by omega
  rcases opts with rfl <;> revert h <;> decide

theorem divisors_3 (n : Nat) (hn : 2 ≤ n) (h : n ∣ 3) :
    n = 3 := by
  have le := Nat.le_of_dvd (by decide) h
  have opts : n = 2 ∨ n = 3 := by omega
  rcases opts with rfl|rfl <;> revert h <;> decide

theorem divisors_4 (n : Nat) (hn : 2 ≤ n) (h : n ∣ 4) :
    n = 2 ∨ n = 4 := by
  have le := Nat.le_of_dvd (by decide) h
  have opts : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases opts with rfl|rfl|rfl <;> revert h <;> decide

theorem divisors_5 (n : Nat) (hn : 2 ≤ n) (h : n ∣ 5) :
    n = 5 := by
  have le := Nat.le_of_dvd (by decide) h
  have opts : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases opts with rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem divisors_6 (n : Nat) (hn : 2 ≤ n) (h : n ∣ 6) :
    n = 2 ∨ n = 3 ∨ n = 6 := by
  have le := Nat.le_of_dvd (by decide) h
  have opts : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl <;> revert h <;> decide

theorem route_g1_1_2 : ¬ Route 1 1 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (2 + 1*0) = 3 by decide +kernel] at hbad
  exact small_3 hbad

theorem route_g1_1_3 : ¬ Route 1 1 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (3 + 1*0) = 7 by decide +kernel] at hbad
  exact small_7 hbad

theorem route_g1_2_2 : ¬ Route 1 2 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (2 + 2*0) = 3 by decide +kernel] at hbad
  exact small_3 hbad

theorem route_g1_2_3 : ¬ Route 1 2 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (3 + 2*0) = 7 by decide +kernel] at hbad
  exact small_7 hbad

theorem route_g1_2_4 : Route 1 2 4 := by
  intro x k hx
  exact g1_2_4.result x k hx

theorem route_g1_3_2 : ¬ Route 1 3 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (2 + 3*0) = 3 by decide +kernel] at hbad
  exact small_3 hbad

theorem route_g1_3_3 : ¬ Route 1 3 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (3 + 3*0) = 7 by decide +kernel] at hbad
  exact small_7 hbad

theorem route_g1_3_4 : ¬ Route 1 3 4 := by
  intro h
  have hbad := h 2 1 (by decide)
  rw [show geo (2^1) (4 + 3*1) = 127 by decide +kernel] at hbad
  exact small_127 hbad

theorem route_g1_3_5 : ¬ Route 1 3 5 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (5 + 3*0) = 31 by decide +kernel] at hbad
  exact small_31 hbad

theorem route_g1_4_2 : ¬ Route 1 4 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (2 + 4*0) = 3 by decide +kernel] at hbad
  exact small_3 hbad

theorem route_g1_4_3 : ¬ Route 1 4 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (3 + 4*0) = 7 by decide +kernel] at hbad
  exact small_7 hbad

theorem route_g1_4_4 : Route 1 4 4 := by
  intro x k hx
  exact g1_4_4.result x k hx

theorem route_g1_4_5 : ¬ Route 1 4 5 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^1) (5 + 4*0) = 31 by decide +kernel] at hbad
  exact small_31 hbad

theorem route_g1_4_6 : Route 1 4 6 := by
  intro x k hx
  exact g1_4_6.result x k hx

theorem route_g2_1_2 : ¬ Route 2 1 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^2) (2 + 1*0) = 5 by decide +kernel] at hbad
  exact small_5 hbad

theorem route_g2_1_3 : Route 2 1 3 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (3 + 1*k) = 3 + 2*(((3 + 1*k)-3)/2) := by omega
    rw [step]
    exact g2_2_3.result x _ hx
  · have step : (3 + 1*k) = 4 + 2*(((3 + 1*k)-4)/2) := by omega
    rw [step]
    exact g2_2_4.result x _ hx

theorem route_g2_2_2 : ¬ Route 2 2 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^2) (2 + 2*0) = 5 by decide +kernel] at hbad
  exact small_5 hbad

theorem route_g2_2_3 : Route 2 2 3 := by
  intro x k hx
  exact g2_2_3.result x k hx

theorem route_g2_2_4 : Route 2 2 4 := by
  intro x k hx
  exact g2_2_4.result x k hx

theorem route_g2_3_2 : ¬ Route 2 3 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^2) (2 + 3*0) = 5 by decide +kernel] at hbad
  exact small_5 hbad

theorem route_g2_3_3 : Route 2 3 3 := by
  intro x k hx
  exact g2_3_3.result x k hx

theorem route_g2_3_4 : Route 2 3 4 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (4 + 3*k) = 4 + 2*(((4 + 3*k)-4)/2) := by omega
    rw [step]
    exact g2_2_4.result x _ hx
  · have step : (4 + 3*k) = 3 + 2*(((4 + 3*k)-3)/2) := by omega
    rw [step]
    exact g2_2_3.result x _ hx

theorem route_g2_3_5 : Route 2 3 5 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (5 + 3*k) = 3 + 2*(((5 + 3*k)-3)/2) := by omega
    rw [step]
    exact g2_2_3.result x _ hx
  · have step : (5 + 3*k) = 4 + 2*(((5 + 3*k)-4)/2) := by omega
    rw [step]
    exact g2_2_4.result x _ hx

theorem route_g2_4_2 : ¬ Route 2 4 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^2) (2 + 4*0) = 5 by decide +kernel] at hbad
  exact small_5 hbad

theorem route_g2_4_3 : Route 2 4 3 := by
  intro x k hx
  exact g2_4_3.result x k hx

theorem route_g2_4_4 : Route 2 4 4 := by
  intro x k hx
  exact g2_4_4.result x k hx

theorem route_g2_4_5 : Route 2 4 5 := by
  intro x k hx
  exact g2_4_5.result x k hx

theorem route_g2_4_6 : Route 2 4 6 := by
  intro x k hx
  exact g2_4_6.result x k hx

theorem route_g3_1_2 : ¬ Route 3 1 2 := by
  intro h
  have hbad := h 2 1 (by decide)
  rw [show geo (2^3) (2 + 1*1) = 73 by decide +kernel] at hbad
  exact small_73 hbad

theorem route_g3_1_3 : ¬ Route 3 1 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^3) (3 + 1*0) = 73 by decide +kernel] at hbad
  exact small_73 hbad

theorem route_g3_2_2 : Route 3 2 2 := by
  intro x k hx
  exact g3_2_2.result x k hx

theorem route_g3_2_3 : ¬ Route 3 2 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^3) (3 + 2*0) = 73 by decide +kernel] at hbad
  exact small_73 hbad

theorem route_g3_2_4 : Route 3 2 4 := by
  intro x k hx
  exact g3_2_4.result x k hx

theorem route_g3_3_2 : Route 3 3 2 := by
  intro x k hx
  apply exchange x 3 (2 + 3*k) hx (by decide) (by omega)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show (2 + 3*k) % 3 = 2 by omega]
  decide

theorem route_g3_3_3 : ¬ Route 3 3 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^3) (3 + 3*0) = 73 by decide +kernel] at hbad
  exact small_73 hbad

theorem route_g3_3_4 : Route 3 3 4 := by
  intro x k hx
  apply exchange x 3 (4 + 3*k) hx (by decide) (by omega)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show (4 + 3*k) % 3 = 1 by omega]
  decide

theorem route_g3_3_5 : Route 3 3 5 := by
  intro x k hx
  apply exchange x 3 (5 + 3*k) hx (by decide) (by omega)
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,show (5 + 3*k) % 3 = 2 by omega]
  decide

theorem route_g3_4_2 : Route 3 4 2 := by
  intro x k hx
  exact g3_4_2.result x k hx

theorem route_g3_4_3 : ¬ Route 3 4 3 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^3) (3 + 4*0) = 73 by decide +kernel] at hbad
  exact small_73 hbad

theorem route_g3_4_4 : Route 3 4 4 := by
  intro x k hx
  exact g3_4_4.result x k hx

theorem route_g3_4_5 : Route 3 4 5 := by
  intro x k hx
  apply liftEscape x 3 (5 + 4*k) 3 hx (by decide) (by omega) (by decide) (by decide)
  intro h
  have := divisors_3 (5 + 4*k) (by omega) h
  omega

theorem route_g3_4_6 : Route 3 4 6 := by
  intro x k hx
  exact g3_4_6.result x k hx

theorem route_g4_1_2 : ¬ Route 4 1 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^4) (2 + 1*0) = 17 by decide +kernel] at hbad
  exact small_17 hbad

theorem route_g4_1_3 : Route 4 1 3 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (3 + 1*k) = 3 + 2*(((3 + 1*k)-3)/2) := by omega
    rw [step]
    exact g4_2_3.result x _ hx
  · have step : (3 + 1*k) = 4 + 2*(((3 + 1*k)-4)/2) := by omega
    rw [step]
    exact g4_2_4.result x _ hx

theorem route_g4_2_2 : ¬ Route 4 2 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^4) (2 + 2*0) = 17 by decide +kernel] at hbad
  exact small_17 hbad

theorem route_g4_2_3 : Route 4 2 3 := by
  intro x k hx
  exact g4_2_3.result x k hx

theorem route_g4_2_4 : Route 4 2 4 := by
  intro x k hx
  exact g4_2_4.result x k hx

theorem route_g4_3_2 : ¬ Route 4 3 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^4) (2 + 3*0) = 17 by decide +kernel] at hbad
  exact small_17 hbad

theorem route_g4_3_3 : Route 4 3 3 := by
  intro x k hx
  exact g4_3_3.result x k hx

theorem route_g4_3_4 : Route 4 3 4 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (4 + 3*k) = 4 + 2*(((4 + 3*k)-4)/2) := by omega
    rw [step]
    exact g4_2_4.result x _ hx
  · have step : (4 + 3*k) = 3 + 2*(((4 + 3*k)-3)/2) := by omega
    rw [step]
    exact g4_2_3.result x _ hx

theorem route_g4_3_5 : Route 4 3 5 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (5 + 3*k) = 3 + 2*(((5 + 3*k)-3)/2) := by omega
    rw [step]
    exact g4_2_3.result x _ hx
  · have step : (5 + 3*k) = 4 + 2*(((5 + 3*k)-4)/2) := by omega
    rw [step]
    exact g4_2_4.result x _ hx

theorem route_g4_4_2 : ¬ Route 4 4 2 := by
  intro h
  have hbad := h 2 0 (by decide)
  rw [show geo (2^4) (2 + 4*0) = 17 by decide +kernel] at hbad
  exact small_17 hbad

theorem route_g4_4_3 : Route 4 4 3 := by
  intro x k hx
  exact g4_4_3.result x k hx

theorem route_g4_4_4 : Route 4 4 4 := by
  intro x k hx
  exact g4_4_4.result x k hx

theorem route_g4_4_5 : Route 4 4 5 := by
  intro x k hx
  exact g4_4_5.result x k hx

theorem route_g4_4_6 : Route 4 4 6 := by
  intro x k hx
  exact g4_4_6.result x k hx

theorem route_g5_1_2 : ¬ Route 5 1 2 := by
  intro h
  have hbad := h 22 3 (by decide)
  rw [show geo (22^5) (2 + 1*3) = 705429635566498619547944801 by decide +kernel] at hbad
  exact bigCheck hbad

theorem route_g5_1_3 : ¬ Route 5 1 3 := by
  intro h
  have hbad := h 22 2 (by decide)
  rw [show geo (22^5) (3 + 1*2) = 705429635566498619547944801 by decide +kernel] at hbad
  exact bigCheck hbad

theorem route_g5_2_2 : Route 5 2 2 := by
  intro x k hx
  exact g5_2_2.result x k hx

theorem route_g5_2_3 : ¬ Route 5 2 3 := by
  intro h
  have hbad := h 22 1 (by decide)
  rw [show geo (22^5) (3 + 2*1) = 705429635566498619547944801 by decide +kernel] at hbad
  exact bigCheck hbad

theorem route_g5_2_4 : Route 5 2 4 := by
  intro x k hx
  exact g5_2_4.result x k hx

theorem route_g5_3_2 : ¬ Route 5 3 2 := by
  intro h
  have hbad := h 22 1 (by decide)
  rw [show geo (22^5) (2 + 3*1) = 705429635566498619547944801 by decide +kernel] at hbad
  exact bigCheck hbad

theorem route_g5_3_3 : Route 5 3 3 := by
  intro x k hx
  exact g5_3_3.result x k hx

theorem route_g5_3_4 : Route 5 3 4 := by
  intro x k hx
  apply liftEscape x 5 (4 + 3*k) 5 hx (by decide) (by omega) (by decide) (by decide)
  intro h
  have := divisors_5 (4 + 3*k) (by omega) h
  omega

theorem route_g5_3_5 : ¬ Route 5 3 5 := by
  intro h
  have hbad := h 22 0 (by decide)
  rw [show geo (22^5) (5 + 3*0) = 705429635566498619547944801 by decide +kernel] at hbad
  exact bigCheck hbad

theorem route_g5_4_2 : Route 5 4 2 := by
  intro x k hx
  exact g5_4_2.result x k hx

theorem route_g5_4_3 : Route 5 4 3 := by
  intro x k hx
  apply liftEscape x 5 (3 + 4*k) 5 hx (by decide) (by omega) (by decide) (by decide)
  intro h
  have := divisors_5 (3 + 4*k) (by omega) h
  omega

theorem route_g5_4_4 : Route 5 4 4 := by
  intro x k hx
  exact g5_4_4.result x k hx

theorem route_g5_4_5 : ¬ Route 5 4 5 := by
  intro h
  have hbad := h 22 0 (by decide)
  rw [show geo (22^5) (5 + 4*0) = 705429635566498619547944801 by decide +kernel] at hbad
  exact bigCheck hbad

theorem route_g5_4_6 : Route 5 4 6 := by
  intro x k hx
  exact g5_4_6.result x k hx

theorem route_g6_1_2 : Route 6 1 2 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (2 + 1*k) = 2 + 2*(((2 + 1*k)-2)/2) := by omega
    rw [step]
    exact g6_2_2.result x _ hx
  · have step : (2 + 1*k) = 3 + 2*(((2 + 1*k)-3)/2) := by omega
    rw [step]
    exact g6_2_3.result x _ hx

theorem route_g6_1_3 : Route 6 1 3 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (3 + 1*k) = 3 + 2*(((3 + 1*k)-3)/2) := by omega
    rw [step]
    exact g6_2_3.result x _ hx
  · have step : (3 + 1*k) = 2 + 2*(((3 + 1*k)-2)/2) := by omega
    rw [step]
    exact g6_2_2.result x _ hx

theorem route_g6_2_2 : Route 6 2 2 := by
  intro x k hx
  exact g6_2_2.result x k hx

theorem route_g6_2_3 : Route 6 2 3 := by
  intro x k hx
  exact g6_2_3.result x k hx

theorem route_g6_2_4 : Route 6 2 4 := by
  intro x k hx
  exact g6_2_4.result x k hx

theorem route_g6_3_2 : Route 6 3 2 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (2 + 3*k) = 2 + 2*(((2 + 3*k)-2)/2) := by omega
    rw [step]
    exact g6_2_2.result x _ hx
  · have step : (2 + 3*k) = 3 + 2*(((2 + 3*k)-3)/2) := by omega
    rw [step]
    exact g6_2_3.result x _ hx

theorem route_g6_3_3 : Route 6 3 3 := by
  intro x k hx
  exact g6_3_3.result x k hx

theorem route_g6_3_4 : Route 6 3 4 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (4 + 3*k) = 2 + 2*(((4 + 3*k)-2)/2) := by omega
    rw [step]
    exact g6_2_2.result x _ hx
  · have step : (4 + 3*k) = 3 + 2*(((4 + 3*k)-3)/2) := by omega
    rw [step]
    exact g6_2_3.result x _ hx

theorem route_g6_3_5 : Route 6 3 5 := by
  intro x k hx
  by_cases h0 : k % 2 = 0
  · have step : (5 + 3*k) = 3 + 2*(((5 + 3*k)-3)/2) := by omega
    rw [step]
    exact g6_2_3.result x _ hx
  · have step : (5 + 3*k) = 2 + 2*(((5 + 3*k)-2)/2) := by omega
    rw [step]
    exact g6_2_2.result x _ hx

theorem route_g6_4_2 : Route 6 4 2 := by
  intro x k hx
  exact g6_4_2.result x k hx

theorem route_g6_4_3 : Route 6 4 3 := by
  intro x k hx
  exact g6_4_3.result x k hx

theorem route_g6_4_4 : Route 6 4 4 := by
  intro x k hx
  exact g6_4_4.result x k hx

theorem route_g6_4_5 : Route 6 4 5 := by
  intro x k hx
  exact g6_4_5.result x k hx

theorem route_g6_4_6 : Route 6 4 6 := by
  intro x k hx
  exact g6_4_6.result x k hx

theorem exact_2 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^2) n)) ↔ 2 ≤ n ∧ n ≠ 2 := by
  constructor
  · intro all
    have low := edge _ _ (all 2 (by decide))
    refine ⟨low,?_⟩
    intro eq
    subst n
    have h := all 2 (by decide)
    rw [show geo (2^2) 2 = 5 by decide +kernel] at h
    exact small_5 h
  · rintro ⟨hn,ne⟩ x hx
    apply liftEscape x 2 n 2 hx (by decide) hn (by decide) (by decide)
    intro h
    exact ne (divisors_2 n hn h)

theorem exact_3 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^3) n)) ↔ 2 ≤ n ∧ n ≠ 3 := by
  constructor
  · intro all
    have low := edge _ _ (all 2 (by decide))
    refine ⟨low,?_⟩
    intro eq
    subst n
    have h := all 2 (by decide)
    rw [show geo (2^3) 3 = 73 by decide +kernel] at h
    exact small_73 h
  · rintro ⟨hn,ne⟩ x hx
    apply liftEscape x 3 n 3 hx (by decide) hn (by decide) (by decide)
    intro h
    exact ne (divisors_3 n hn h)

theorem exact_4 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^4) n)) ↔ 2 ≤ n ∧ n ≠ 2 := by
  constructor
  · intro all
    have low := edge _ _ (all 2 (by decide))
    refine ⟨low,?_⟩
    intro eq
    subst n
    have h := all 2 (by decide)
    rw [show geo (2^4) 2 = 17 by decide +kernel] at h
    exact small_17 h
  · rintro ⟨hn,ne⟩ x hx
    apply liftEscape x 4 n 2 hx (by decide) hn (by decide) (by decide)
    intro h
    exact ne (divisors_2 n hn h)

theorem exact_5 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^5) n)) ↔ 2 ≤ n ∧ n ≠ 5 := by
  constructor
  · intro all
    have low := edge _ _ (all 2 (by decide))
    refine ⟨low,?_⟩
    intro eq
    subst n
    have h := all 22 (by decide)
    rw [show geo (22^5) 5 = 705429635566498619547944801 by decide +kernel] at h
    exact bigCheck h
  · rintro ⟨hn,ne⟩ x hx
    apply liftEscape x 5 n 5 hx (by decide) hn (by decide) (by decide)
    intro h
    exact ne (divisors_5 n hn h)

theorem exact_6 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^6) n)) ↔ 2 ≤ n := by
  constructor
  · intro all
    have low := edge _ _ (all 2 (by decide))
    exact low
  · intro hn x hx
    exact twoWays x 6 n 2 3 hx (by decide) hn (by decide) (by decide) (by decide) (by decide) (by decide)

end AutoSum
