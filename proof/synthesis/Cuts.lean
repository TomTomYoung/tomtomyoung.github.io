import Remainder
namespace ProofNodes
-- The middle statement may mention only the remainder at this cut.
def covers (m : Nat) (u v : Nat → Nat) (P : Nat → Prop) : Prop :=
  (∀ n, 2 ≤ n → P (u n % m)) ∧
  (∀ r, r < m → P r → v r % m = 0)
def attained (m : Nat) (u : Nat → Nat) (r : Nat) : Prop :=
  ∃ n, 2 ≤ n ∧ u n % m = r

theorem criterion (m : Nat) (u v : Nat → Nat) (P : Nat → Prop) :
    covers m u v P ↔
    ((∀ r, attained m u r → P r) ∧ (∀ r, r < m → P r → v r % m = 0)) := by
  constructor
  · rintro ⟨enter,exit⟩
    refine ⟨?_,exit⟩
    rintro r ⟨n,h,rfl⟩
    exact enter n h
  · rintro ⟨enter,exit⟩
    exact ⟨fun n h => enter _ ⟨n,h,rfl⟩,exit⟩
#print axioms criterion

theorem tightest (m : Nat) (u v : Nat → Nat) (P : Nat → Prop) (h : covers m u v P) :
    covers m u v (attained m u) ∧ (∀ r, attained m u r → P r) := by
  have a := (criterion m u v P).mp h
  exact ⟨⟨fun n h => ⟨n,h,rfl⟩,fun r lt hr => a.2 r lt (a.1 r hr)⟩,a.1⟩
#print axioms tightest

def prefix3 (t : Nat) := (t*t+1)*(t*t+1)
theorem forced (P : Nat → Prop) (h : covers 3 prefix3 (fun r => r+2) P) :
    ∀ r, r < 3 → (P r ↔ r = 1) := by
  intro r lt
  constructor
  · intro pr
    have z : (r+2)%3=0 := h.2 r lt pr
    omega
  · rintro rfl
    exact h.1 2 (by decide)
#print axioms forced
end ProofNodes
