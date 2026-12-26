import Small
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem s3_3_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^3) (4+3*k))) := by
  intro all
  have bad := all 3 1 (by decide)
  rw [show geo (3^3) (4+3*1) = 402321277 by decide +kernel] at bad
  refine tooFew [1093, 368089] 3 402321277 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 1093 33 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 368089 606 (by decide) (by decide) (by decide +kernel)⟩⟩

theorem s3_3_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^3) (4+3*k))) := by
  intro all
  have bad := all 2 1 (by decide)
  rw [show geo (2^3) (4+3*1) = 299593 by decide +kernel] at bad
  refine tooFew [7, 127, 337] 4 299593 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 7 2 (by decide) (by decide) (by decide +kernel)⟩, ⟨⟨by decide,checkToSmall 127 11 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 337 18 (by decide) (by decide) (by decide +kernel)⟩⟩⟩

theorem s4_3_5_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^4) (5+3*k))) := by
  intro all
  have bad := all 2 1 (by decide)
  rw [show geo (2^4) (5+3*1) = 286331153 by decide +kernel] at bad
  refine tooFew [17, 257, 65537] 4 286331153 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 17 4 (by decide) (by decide) (by decide +kernel)⟩, ⟨⟨by decide,checkToSmall 257 16 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 65537 256 (by decide) (by decide) (by decide +kernel)⟩⟩⟩

theorem s5_3_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^5) (4+3*k))) := by
  intro all
  have bad := all 2 1 (by decide)
  rw [show geo (2^5) (4+3*1) = 1108378657 by decide +kernel] at bad
  refine tooFew [71, 127, 122921] 4 1108378657 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 71 8 (by decide) (by decide) (by decide +kernel)⟩, ⟨⟨by decide,checkToSmall 127 11 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 122921 350 (by decide) (by decide) (by decide +kernel)⟩⟩⟩

theorem s8_1_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^8) (4+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^8) (4+1*0) = 16843009 by decide +kernel] at bad
  refine tooFew [257, 65537] 3 16843009 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 257 16 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 65537 256 (by decide) (by decide) (by decide +kernel)⟩⟩

theorem s8_1_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^8) (4+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^8) (4+1*0) = 16843009 by decide +kernel] at bad
  refine tooFew [257, 65537] 4 16843009 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 257 16 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 65537 256 (by decide) (by decide) (by decide +kernel)⟩⟩

theorem s8_3_4_3 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 3 (geo (x^8) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^8) (4+3*0) = 16843009 by decide +kernel] at bad
  refine tooFew [257, 65537] 3 16843009 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 257 16 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 65537 256 (by decide) (by decide) (by decide +kernel)⟩⟩

theorem s8_3_4_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^8) (4+3*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^8) (4+3*0) = 16843009 by decide +kernel] at bad
  refine tooFew [257, 65537] 4 16843009 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 257 16 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 65537 256 (by decide) (by decide) (by decide +kernel)⟩⟩

theorem s18_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^18) (2+1*k))) := by
  intro all
  have bad := all 2 1 (by decide)
  rw [show geo (2^18) (2+1*1) = 68719738881 by decide +kernel] at bad
  refine tooFew [3, 87211, 262657] 4 68719738881 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 3 1 (by decide) (by decide) (by decide +kernel)⟩, ⟨⟨by decide,checkToSmall 87211 295 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 262657 512 (by decide) (by decide) (by decide +kernel)⟩⟩⟩

theorem s18_2_3_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^18) (3+2*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^18) (3+2*0) = 68719738881 by decide +kernel] at bad
  refine tooFew [3, 87211, 262657] 4 68719738881 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 3 1 (by decide) (by decide) (by decide +kernel)⟩, ⟨⟨by decide,checkToSmall 87211 295 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 262657 512 (by decide) (by decide) (by decide +kernel)⟩⟩⟩

theorem s24_1_2_4 : ¬ (∀ x k : Nat, 2 ≤ x → Pieces 4 (geo (x^24) (2+1*k))) := by
  intro all
  have bad := all 2 0 (by decide)
  rw [show geo (2^24) (2+1*0) = 16777217 by decide +kernel] at bad
  refine tooFew [97, 257, 673] 4 16777217 ?_ (by decide +kernel) (by decide) bad
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checkToSmall 97 9 (by decide) (by decide) (by decide +kernel)⟩, ⟨⟨by decide,checkToSmall 257 16 (by decide) (by decide) (by decide +kernel)⟩, ⟨by decide,checkToSmall 673 25 (by decide) (by decide) (by decide +kernel)⟩⟩⟩
end AutoSum
