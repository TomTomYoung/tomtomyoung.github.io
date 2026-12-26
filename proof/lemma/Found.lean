import Bridge
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem learned (x n a i j : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (ha : 1 ≤ a)
    (hi : 2 ≤ i) (hij : i < j) (di : i ∣ a) (dj : j ∣ a) (co : i.Coprime j)
    (hc : n.Coprime a) : Witness x n a i j := by
  have room' := gapFromProduct i j a ha hi hij di dj co
  exact combine x n a i j hx hn hi (by omega) di dj room' co hc

theorem L6_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 6 2 3 := by
  apply learned x n 6 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L10_2_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 10) : Witness x n 10 2 5 := by
  apply learned x n 10 2 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((hc.coprime_dvd_right (by decide : 2 ∣ 10)).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 10)))

theorem L12_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 12 2 3 := by
  apply learned x n 12 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L12_3_4 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 12 3 4 := by
  apply learned x n 12 3 4 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L15_3_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 15) : Witness x n 15 3 5 := by
  apply learned x n 15 3 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((hc.coprime_dvd_right (by decide : 3 ∣ 15)).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 15)))

theorem L18_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 18 2 3 := by
  apply learned x n 18 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L18_2_9 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 18 2 9 := by
  apply learned x n 18 2 9 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L20_2_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 10) : Witness x n 20 2 5 := by
  apply learned x n 20 2 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 10)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 10))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 10)))

theorem L20_4_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 10) : Witness x n 20 4 5 := by
  apply learned x n 20 4 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 10)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 10))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 10)))

theorem L24_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 24 2 3 := by
  apply learned x n 24 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L24_3_4 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 24 3 4 := by
  apply learned x n 24 3 4 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L24_3_8 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 24 3 8 := by
  apply learned x n 24 3 8 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L30_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 30 2 3 := by
  apply learned x n 30 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L30_2_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 30 2 5 := by
  apply learned x n 30 2 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L30_2_15 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 30 2 15 := by
  apply learned x n 30 2 15 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L30_3_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 30 3 5 := by
  apply learned x n 30 3 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L30_3_10 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 30 3 10 := by
  apply learned x n 30 3 10 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L30_5_6 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 30 5 6 := by
  apply learned x n 30 5 6 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact (((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L36_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 36 2 3 := by
  apply learned x n 36 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L36_2_9 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 36 2 9 := by
  apply learned x n 36 2 9 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L36_3_4 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 36 3 4 := by
  apply learned x n 36 3 4 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L36_4_9 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 6) : Witness x n 36 4 9 := by
  apply learned x n 36 4 9 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 6)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 6)))

theorem L60_2_3 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 2 3 := by
  apply learned x n 60 2 3 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_2_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 2 5 := by
  apply learned x n 60 2 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_2_15 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 2 15 := by
  apply learned x n 60 2 15 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_3_4 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 3 4 := by
  apply learned x n 60 3 4 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_3_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 3 5 := by
  apply learned x n 60 3 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_3_10 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 3 10 := by
  apply learned x n 60 3 10 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_3_20 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 3 20 := by
  apply learned x n 60 3 20 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_4_5 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 4 5 := by
  apply learned x n 60 4 5 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_4_15 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 4 15 := by
  apply learned x n 60 4 15 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_5_6 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 5 6 := by
  apply learned x n 60 5 6 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))

theorem L60_5_12 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hc : n.Coprime 30) : Witness x n 60 5 12 := by
  apply learned x n 60 5 12 hx hn (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ((((hc.coprime_dvd_right (by decide : 2 ∣ 30)).mul_right (hc.coprime_dvd_right (by decide : 2 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 3 ∣ 30))).mul_right (hc.coprime_dvd_right (by decide : 5 ∣ 30)))
end AutoSum
