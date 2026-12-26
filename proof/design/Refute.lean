import Big
import Count
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem no3 : ¬ Factors 3 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 3 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 3 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 3 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem no5 : ¬ Factors 5 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 5 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 5 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 5 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem no7 : ¬ Factors 7 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 7 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 7 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 7 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem no17 : ¬ Factors 17 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 17 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 17 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 17 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem no31 : ¬ Factors 31 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 31 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 31 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 31 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem no73 : ¬ Factors 73 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 73 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 73 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 73 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem no127 : ¬ Factors 127 := by
  rintro ⟨a,b,ha,hb,h⟩
  have hlt : a < 127 := by have := Nat.mul_le_mul_left a hb;omega
  have hs : Evidence.small 127 = true := by decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp hs a (List.mem_range.mpr hlt))
  have hz : 127 % a = 0 := Nat.mod_eq_zero_of_dvd (by rw [h];exact Nat.dvd_mul_right _ _)
  omega

theorem s1_1_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (2+1*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_1_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (3+1*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_2_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (2+2*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_2_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (3+2*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_3_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (2+3*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_3_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (3+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (3+3*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_3_4_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (4+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 1 (by decide))
  rw [show geo (2^1) (4+3*1) = 127 by decide +kernel] at bad
  exact no127 bad

theorem s1_3_5_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (5+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (5+3*0) = 31 by decide +kernel] at bad
  exact no31 bad

theorem s1_4_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (2+4*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_4_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (3+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (3+4*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_4_5_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^1) (5+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^1) (5+4*0) = 31 by decide +kernel] at bad
  exact no31 bad

theorem s2_1_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^2) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^2) (2+1*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_2_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^2) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^2) (2+2*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_3_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^2) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^2) (2+3*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_4_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^2) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^2) (2+4*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s3_1_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^3) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 1 (by decide))
  rw [show geo (2^3) (2+1*1) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_1_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^3) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^3) (3+1*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_2_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^3) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^3) (3+2*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_3_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^3) (3+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^3) (3+3*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_4_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^3) (3+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^3) (3+4*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s4_1_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^4) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^4) (2+1*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_2_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^4) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^4) (2+2*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_3_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^4) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^4) (2+3*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_4_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^4) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 2 0 (by decide))
  rw [show geo (2^4) (2+4*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s5_1_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^5) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 22 3 (by decide))
  rw [show geo (22^5) (2+1*3) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_1_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^5) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 22 2 (by decide))
  rw [show geo (22^5) (3+1*2) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_2_3_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^5) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 22 1 (by decide))
  rw [show geo (22^5) (3+2*1) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_3_2_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^5) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 22 1 (by decide))
  rw [show geo (22^5) (2+3*1) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_3_5_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^5) (5+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 22 0 (by decide))
  rw [show geo (22^5) (5+3*0) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_4_5_2 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 2 (geo (x^5) (5+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 2) (all 22 0 (by decide))
  rw [show geo (22^5) (5+4*0) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s1_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (2+1*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_1_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (3+1*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_2_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (2+2*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_2_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (3+2*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_2_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (4+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (4+2*0) = 15 by decide +kernel] at bad
  exact tooFew [3, 5] 3 15 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_3_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (2+3*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_3_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (3+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (3+3*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_3_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (4+3*0) = 15 by decide +kernel] at bad
  exact tooFew [3, 5] 3 15 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_3_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (5+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (5+3*0) = 31 by decide +kernel] at bad
  exact no31 bad

theorem s1_4_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (2+4*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_4_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (3+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (3+4*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_4_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (4+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (4+4*0) = 15 by decide +kernel] at bad
  exact tooFew [3, 5] 3 15 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_4_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^1) (5+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^1) (5+4*0) = 31 by decide +kernel] at bad
  exact no31 bad

theorem s2_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^2) (2+1*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_1_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (3+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+1*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 3 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_2_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^2) (2+2*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_2_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+2*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 3 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_2_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (4+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (4+2*0) = 85 by decide +kernel] at bad
  exact tooFew [5, 17] 3 85 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_3_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^2) (2+3*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_3_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (3+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+3*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 3 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_3_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (4+3*0) = 85 by decide +kernel] at bad
  exact tooFew [5, 17] 3 85 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_3_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (5+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (5+3*0) = 341 by decide +kernel] at bad
  exact tooFew [11, 31] 3 341 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_4_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^2) (2+4*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_4_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (3+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+4*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 3 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_4_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (4+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (4+4*0) = 85 by decide +kernel] at bad
  exact tooFew [5, 17] 3 85 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_4_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^2) (5+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (5+4*0) = 341 by decide +kernel] at bad
  exact tooFew [11, 31] 3 341 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+1*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 3 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_1_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^3) (3+1*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_2_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (2+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+2*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 3 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_2_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^3) (3+2*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_3_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (2+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+3*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 3 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_3_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (3+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^3) (3+3*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_3_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (5+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (5+3*0) = 4681 by decide +kernel] at bad
  exact tooFew [31, 151] 3 4681 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_4_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (2+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+4*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 3 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_4_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (3+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^3) (3+4*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_4_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (5+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (5+4*0) = 4681 by decide +kernel] at bad
  exact tooFew [31, 151] 3 4681 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^4) (2+1*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_1_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (3+1*k))) := by
  intro all
  have bad := all 2 1 (by decide)
  rw [show geo (2^4) (3+1*1) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 3 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_2_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^4) (2+2*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_2_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (4+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (4+2*0) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 3 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_3_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^4) (2+3*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_3_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (4+3*0) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 3 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_4_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 2 0 (by decide))
  rw [show geo (2^4) (2+4*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_4_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^4) (4+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (4+4*0) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 3 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+1*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 3 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_1_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (3+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+1*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 3 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_2_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (2+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+2*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 3 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_2_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+2*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 3 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_3_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (2+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+3*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 3 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_3_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (3+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+3*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 3 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_3_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (5+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 22 0 (by decide))
  rw [show geo (22^5) (5+3*0) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_4_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (2+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+4*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 3 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_4_3_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (3+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+4*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 3 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_4_5_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^5) (5+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 3) (all 22 0 (by decide))
  rw [show geo (22^5) (5+4*0) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s6_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^6) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+1*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 3 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_2_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^6) (2+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+2*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 3 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_3_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^6) (2+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+3*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 3 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_4_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^6) (2+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+4*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 3 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (2+1*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_1_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (3+1*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_2_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (2+2*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (3+2*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_2_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (4+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (4+2*0) = 15 by decide +kernel] at bad
  exact tooFew [3, 5] 4 15 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_3_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (2+3*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_3_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (3+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (3+3*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_3_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (4+3*0) = 15 by decide +kernel] at bad
  exact tooFew [3, 5] 4 15 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_3_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (5+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (5+3*0) = 31 by decide +kernel] at bad
  exact no31 bad

theorem s1_4_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (2+4*0) = 3 by decide +kernel] at bad
  exact no3 bad

theorem s1_4_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (3+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (3+4*0) = 7 by decide +kernel] at bad
  exact no7 bad

theorem s1_4_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (4+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (4+4*0) = 15 by decide +kernel] at bad
  exact tooFew [3, 5] 4 15 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s1_4_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (5+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^1) (5+4*0) = 31 by decide +kernel] at bad
  exact no31 bad

theorem s1_4_6_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^1) (6+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^1) (6+4*0) = 63 by decide +kernel] at bad
  exact tooFew [3, 3, 7] 4 63 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^2) (2+1*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_1_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (3+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+1*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 4 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_2_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^2) (2+2*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+2*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 4 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_2_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (4+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (4+2*0) = 85 by decide +kernel] at bad
  exact tooFew [5, 17] 4 85 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_3_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^2) (2+3*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_3_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (3+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+3*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 4 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_3_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (4+3*0) = 85 by decide +kernel] at bad
  exact tooFew [5, 17] 4 85 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_3_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (5+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (5+3*0) = 341 by decide +kernel] at bad
  exact tooFew [11, 31] 4 341 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_4_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^2) (2+4*0) = 5 by decide +kernel] at bad
  exact no5 bad

theorem s2_4_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (3+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (3+4*0) = 21 by decide +kernel] at bad
  exact tooFew [3, 7] 4 21 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_4_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (4+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (4+4*0) = 85 by decide +kernel] at bad
  exact tooFew [5, 17] 4 85 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s2_4_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^2) (5+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^2) (5+4*0) = 341 by decide +kernel] at bad
  exact tooFew [11, 31] 4 341 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+1*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 4 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_1_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (3+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^3) (3+1*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_2_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (2+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+2*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 4 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (3+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^3) (3+2*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_3_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (2+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+3*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 4 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_3_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (3+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^3) (3+3*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_3_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (5+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (5+3*0) = 4681 by decide +kernel] at bad
  exact tooFew [31, 151] 4 4681 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_4_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (2+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (2+4*0) = 9 by decide +kernel] at bad
  exact tooFew [3, 3] 4 9 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s3_4_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (3+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^3) (3+4*0) = 73 by decide +kernel] at bad
  exact no73 bad

theorem s3_4_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (5+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^3) (5+4*0) = 4681 by decide +kernel] at bad
  exact tooFew [31, 151] 4 4681 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (2+1*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^4) (2+1*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_1_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (3+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (3+1*0) = 273 by decide +kernel] at bad
  exact tooFew [3, 7, 13] 4 273 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_2_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (2+2*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^4) (2+2*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (3+2*0) = 273 by decide +kernel] at bad
  exact tooFew [3, 7, 13] 4 273 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_2_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (4+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (4+2*0) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 4 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_3_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (2+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^4) (2+3*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_3_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (3+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (3+3*0) = 273 by decide +kernel] at bad
  exact tooFew [3, 7, 13] 4 273 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_3_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (4+3*0) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 4 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_4_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (2+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 2 0 (by decide))
  rw [show geo (2^4) (2+4*0) = 17 by decide +kernel] at bad
  exact no17 bad

theorem s4_4_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (3+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (3+4*0) = 273 by decide +kernel] at bad
  exact tooFew [3, 7, 13] 4 273 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s4_4_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (4+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^4) (4+4*0) = 4369 by decide +kernel] at bad
  exact tooFew [17, 257] 4 4369 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+1*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 4 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_1_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (3+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+1*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 4 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_2_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (2+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+2*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 4 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+2*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 4 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_3_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (2+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+3*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 4 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_3_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (3+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+3*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 4 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_3_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (5+3*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 22 0 (by decide))
  rw [show geo (22^5) (5+3*0) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s5_4_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (2+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (2+4*0) = 33 by decide +kernel] at bad
  exact tooFew [3, 11] 4 33 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_4_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (3+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^5) (3+4*0) = 1057 by decide +kernel] at bad
  exact tooFew [7, 151] 4 1057 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s5_4_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (5+4*k))) := by
  intro all
  have bad := nontrivial (by decide : 2 ≤ 4) (all 22 0 (by decide))
  rw [show geo (22^5) (5+4*0) = 705429635566498619547944801 by decide +kernel] at bad
  exact bigCheck bad

theorem s6_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+1*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 4 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_1_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (3+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (3+1*0) = 4161 by decide +kernel] at bad
  exact tooFew [3, 19, 73] 4 4161 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_2_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (2+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+2*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 4 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (3+2*0) = 4161 by decide +kernel] at bad
  exact tooFew [3, 19, 73] 4 4161 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_3_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (2+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+3*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 4 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_3_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (3+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (3+3*0) = 4161 by decide +kernel] at bad
  exact tooFew [3, 19, 73] 4 4161 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_4_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (2+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (2+4*0) = 65 by decide +kernel] at bad
  exact tooFew [5, 13] 4 65 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s6_4_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^6) (3+4*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^6) (3+4*0) = 4161 by decide +kernel] at bad
  exact tooFew [3, 19, 73] 4 4161 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s8_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^8) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^8) (2+1*0) = 257 by decide +kernel] at bad
  exact tooFew [257] 3 257 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s8_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^8) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^8) (2+1*0) = 257 by decide +kernel] at bad
  exact tooFew [257] 4 257 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s12_1_2_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^12) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^12) (2+1*0) = 4097 by decide +kernel] at bad
  exact tooFew [17, 241] 3 4097 (by decide +kernel) (by decide +kernel) (by decide) bad

theorem s12_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^12) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^12) (2+1*0) = 4097 by decide +kernel] at bad
  exact tooFew [17, 241] 4 4097 (by decide +kernel) (by decide +kernel) (by decide) bad
end AutoSum
