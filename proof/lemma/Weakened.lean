import Found
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem L6_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 6 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 6 2 3) z

theorem L6_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 6 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 6 2 3) z

theorem L10_2_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 5 → Witness x n 10 2 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 10 2 5) z

theorem L10_2_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 10 2 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 10 2 5) z

theorem L12_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 12 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 12 2 3) z

theorem L12_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 12 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 12 2 3) z

theorem L12_3_4_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 12 3 4) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 12 3 4) z

theorem L12_3_4_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 12 3 4) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 12 3 4) z

theorem L15_3_5_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 5 → Witness x n 15 3 5) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 15 3 5) z

theorem L15_3_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 15 3 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 15 3 5) z

theorem L18_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 18 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 18 2 3) z

theorem L18_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 18 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 18 2 3) z

theorem L18_2_9_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 18 2 9) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 18 2 9) z

theorem L18_2_9_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 18 2 9) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 18 2 9) z

theorem L20_2_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 5 → Witness x n 20 2 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 20 2 5) z

theorem L20_2_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 20 2 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 20 2 5) z

theorem L20_4_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 5 → Witness x n 20 4 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 20 4 5) z

theorem L20_4_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 20 4 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 20 4 5) z

theorem L24_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 24 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 24 2 3) z

theorem L24_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 24 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 24 2 3) z

theorem L24_3_4_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 24 3 4) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 24 3 4) z

theorem L24_3_4_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 24 3 4) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 24 3 4) z

theorem L24_3_8_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 24 3 8) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 24 3 8) z

theorem L24_3_8_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 24 3 8) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 24 3 8) z

theorem L30_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 30 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 30 2 3) z

theorem L30_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 30 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 30 2 3) z

theorem L30_2_3_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 30 2 3) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 30 2 3) z

theorem L30_2_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 30 2 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 30 2 5) z

theorem L30_2_5_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 30 2 5) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 30 2 5) z

theorem L30_2_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 30 2 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 30 2 5) z

theorem L30_2_15_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 30 2 15) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 30 2 15) z

theorem L30_2_15_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 30 2 15) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 30 2 15) z

theorem L30_2_15_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 30 2 15) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 30 2 15) z

theorem L30_3_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 30 3 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 30 3 5) z

theorem L30_3_5_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 30 3 5) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 30 3 5) z

theorem L30_3_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 30 3 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 30 3 5) z

theorem L30_3_10_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 30 3 10) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 30 3 10) z

theorem L30_3_10_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 30 3 10) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 30 3 10) z

theorem L30_3_10_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 30 3 10) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 30 3 10) z

theorem L30_5_6_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 30 5 6) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 30 5 6) z

theorem L30_5_6_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 30 5 6) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 30 5 6) z

theorem L30_5_6_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 30 5 6) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 30 5 6) z

theorem L36_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 36 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 36 2 3) z

theorem L36_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 36 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 36 2 3) z

theorem L36_2_9_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 36 2 9) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 36 2 9) z

theorem L36_2_9_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 36 2 9) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 36 2 9) z

theorem L36_3_4_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 36 3 4) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 36 3 4) z

theorem L36_3_4_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 36 3 4) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 36 3 4) z

theorem L36_4_9_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 3 → Witness x n 36 4 9) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 36 4 9) z

theorem L36_4_9_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 2 → Witness x n 36 4 9) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 36 4 9) z

theorem L60_2_3_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 2 3) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 2 3) z

theorem L60_2_3_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 2 3) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 2 3) z

theorem L60_2_3_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 2 3) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 2 3) z

theorem L60_2_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 2 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 2 5) z

theorem L60_2_5_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 2 5) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 2 5) z

theorem L60_2_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 2 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 2 5) z

theorem L60_2_15_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 2 15) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 2 15) z

theorem L60_2_15_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 2 15) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 2 15) z

theorem L60_2_15_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 2 15) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 2 15) z

theorem L60_3_4_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 3 4) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 3 4) z

theorem L60_3_4_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 3 4) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 3 4) z

theorem L60_3_4_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 3 4) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 3 4) z

theorem L60_3_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 3 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 3 5) z

theorem L60_3_5_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 3 5) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 3 5) z

theorem L60_3_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 3 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 3 5) z

theorem L60_3_10_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 3 10) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 3 10) z

theorem L60_3_10_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 3 10) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 3 10) z

theorem L60_3_10_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 3 10) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 3 10) z

theorem L60_3_20_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 3 20) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 3 20) z

theorem L60_3_20_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 3 20) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 3 20) z

theorem L60_3_20_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 3 20) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 3 20) z

theorem L60_4_5_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 4 5) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 4 5) z

theorem L60_4_5_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 4 5) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 4 5) z

theorem L60_4_5_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 4 5) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 4 5) z

theorem L60_4_15_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 4 15) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 4 15) z

theorem L60_4_15_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 4 15) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 4 15) z

theorem L60_4_15_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 4 15) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 4 15) z

theorem L60_5_6_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 5 6) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 5 6) z

theorem L60_5_6_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 5 6) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 5 6) z

theorem L60_5_6_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 5 6) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 5 6) z

theorem L60_5_12_without2 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 15 → Witness x n 60 5 12) := by
  intro h
  have z := necessary (h 2 2 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 2 60 5 12) z

theorem L60_5_12_without3 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 10 → Witness x n 60 5 12) := by
  intro h
  have z := necessary (h 2 3 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 3 60 5 12) z

theorem L60_5_12_without5 :
    ¬ (∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime 6 → Witness x n 60 5 12) := by
  intro h
  have z := necessary (h 2 5 (by decide) (by decide) (by decide))
  exact (by decide +kernel : ¬ consistent 2 5 60 5 12) z
end AutoSum
