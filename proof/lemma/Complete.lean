import Batch
import Found
namespace AutoSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def domain : List Nat := [4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 60]

theorem swept : domain.all sweep = true := by decide +kernel

-- An equivalence for every member of the finite search, with unbounded x and n.
theorem classification (a i j c : Nat) (ha : a ∈ domain)
    (hi : 2 ≤ i) (hij : i < j) (hj : j < a) (hc : c ∈ guards) :
    usable a i j c ↔ i ∣ a ∧ j ∣ a ∧ i.Coprime j ∧ a ∣ c^4 := by
  constructor
  · exact required a i j c hi hij hj hc (List.all_eq_true.mp swept a ha)
  · rintro ⟨di,dj,co,cover⟩ x n hx hn h
    exact learned x n a i j hx hn (by omega) hi hij di dj co
      ((h.pow_right 4).coprime_dvd_right cover)

def pairs (a : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap fun i =>
    if i < 2 then [] else ((List.range a).filter fun j => i < j).map fun j => (i,j)

def countPairs : Nat := (domain.map (fun a => (pairs a).length)).sum
def survivors (a : Nat) := (pairs a).filter fun (i,j) => goodPair a i j
def countForms : Nat := (domain.map (fun a => (survivors a).length)).sum
def countTrue : Nat := (domain.map (fun a => (survivors a).length *
  (guards.filter fun c => a ∣ c^4).length)).sum

theorem totals : countPairs = 3293 ∧ countPairs * guards.length = 26344 ∧
    countForms = 33 ∧ countTrue = 49 ∧ countPairs * guards.length - countTrue = 26295 := by
  decide +kernel
end AutoSum
