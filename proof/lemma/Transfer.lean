import Found
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

set_option exponentiation.threshold 2048

theorem held35 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (hc : n.Coprime 35) :
    Pieces 4 (geo (x^35) n) := by
  exact unpack hx hn (learned x n 35 5 7 hx hn (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc)

theorem held42 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (hc : n.Coprime 42) :
    Pieces 4 (geo (x^42) n) := by
  exact unpack hx hn (learned x n 42 6 7 hx hn (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc)

theorem held77 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (hc : n.Coprime 77) :
    Pieces 4 (geo (x^77) n) := by
  exact unpack hx hn (learned x n 77 7 11 hx hn (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc)

theorem held143 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (hc : n.Coprime 143) :
    Pieces 4 (geo (x^143) n) := by
  exact unpack hx hn (learned x n 143 11 13 hx hn (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc)

theorem held1001 (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) (hc : n.Coprime 1001) :
    Pieces 4 (geo (x^1001) n) := by
  exact unpack hx hn (learned x n 1001 7 11 hx hn (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hc)
end AutoSum
