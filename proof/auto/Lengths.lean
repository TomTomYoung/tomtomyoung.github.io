import Branches
namespace AutoSum
theorem edge_2_0 : ¬ Factors (geo (2^2) 0) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 0 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  omega
theorem edge_2_1 : ¬ Factors (geo (2^2) 1) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 1 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  omega
theorem edge_2_2 : ¬ Factors (geo (2^2) 2) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 5 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  have choices : a=2 := by omega
  rcases choices with rfl <;> omega
theorem lengths_2 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^2) n)) ↔ 3 ≤ n := by
  constructor
  · intro valid
    by_cases hn : 3 ≤ n
    · exact hn
    have h : n=0 ∨ n=1 ∨ n=2 := by omega
    specialize valid 2 (by decide)
    rcases h with rfl|rfl|rfl
    · exact (edge_2_0 valid).elim
    · exact (edge_2_1 valid).elim
    · exact (edge_2_2 valid).elim
  · intro hn x hx
    by_cases h0 : 3 ≤ n ∧ n % 2 = 1
    · have eq : n = 3 + 2*((n-3)/2) := by omega
      rw [eq]
      exact g2_2_3.result x _ hx
    · have eq : n = 4 + 2*((n-4)/2) := by omega
      rw [eq]
      exact g2_2_4.result x _ hx
#print axioms lengths_2
theorem substitute_2 (x u n : Nat) (hx : 2 ≤ x) (hu : 1 ≤ u) (hn : 3 ≤ n) :
    Factors (geo (x^(u*2)) n) := by
  have big : 2 ≤ x^u := Nat.le_trans hx (Nat.le_self_pow (by omega) x)
  rw [Nat.pow_mul]
  exact (lengths_2 n).mpr hn _ big
#print axioms substitute_2
theorem edge_4_0 : ¬ Factors (geo (2^4) 0) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 0 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  omega
theorem edge_4_1 : ¬ Factors (geo (2^4) 1) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 1 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  omega
theorem edge_4_2 : ¬ Factors (geo (2^4) 2) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 17 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  have choices : a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
theorem lengths_4 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^4) n)) ↔ 3 ≤ n := by
  constructor
  · intro valid
    by_cases hn : 3 ≤ n
    · exact hn
    have h : n=0 ∨ n=1 ∨ n=2 := by omega
    specialize valid 2 (by decide)
    rcases h with rfl|rfl|rfl
    · exact (edge_4_0 valid).elim
    · exact (edge_4_1 valid).elim
    · exact (edge_4_2 valid).elim
  · intro hn x hx
    by_cases h0 : 3 ≤ n ∧ n % 2 = 1
    · have eq : n = 3 + 2*((n-3)/2) := by omega
      rw [eq]
      exact g4_2_3.result x _ hx
    · have eq : n = 4 + 2*((n-4)/2) := by omega
      rw [eq]
      exact g4_2_4.result x _ hx
#print axioms lengths_4
theorem substitute_4 (x u n : Nat) (hx : 2 ≤ x) (hu : 1 ≤ u) (hn : 3 ≤ n) :
    Factors (geo (x^(u*4)) n) := by
  have big : 2 ≤ x^u := Nat.le_trans hx (Nat.le_self_pow (by omega) x)
  rw [Nat.pow_mul]
  exact (lengths_4 n).mpr hn _ big
#print axioms substitute_4
theorem edge_6_0 : ¬ Factors (geo (2^6) 0) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 0 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  omega
theorem edge_6_1 : ¬ Factors (geo (2^6) 1) := by
  intro h
  obtain ⟨a,b,ha,hb,e⟩ := h
  have eq : 1 = a*b := e
  have hl := Nat.mul_le_mul ha hb
  have hu := Nat.mul_le_mul_left a hb
  omega
theorem lengths_6 (n : Nat) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^6) n)) ↔ 2 ≤ n := by
  constructor
  · intro valid
    by_cases hn : 2 ≤ n
    · exact hn
    have h : n=0 ∨ n=1 := by omega
    specialize valid 2 (by decide)
    rcases h with rfl|rfl
    · exact (edge_6_0 valid).elim
    · exact (edge_6_1 valid).elim
  · intro hn x hx
    by_cases h0 : 2 ≤ n ∧ n % 2 = 0
    · have eq : n = 2 + 2*((n-2)/2) := by omega
      rw [eq]
      exact g6_2_2.result x _ hx
    · have eq : n = 3 + 2*((n-3)/2) := by omega
      rw [eq]
      exact g6_2_3.result x _ hx
#print axioms lengths_6
theorem substitute_6 (x u n : Nat) (hx : 2 ≤ x) (hu : 1 ≤ u) (hn : 2 ≤ n) :
    Factors (geo (x^(u*6)) n) := by
  have big : 2 ≤ x^u := Nat.le_trans hx (Nat.le_self_pow (by omega) x)
  rw [Nat.pow_mul]
  exact (lengths_6 n).mpr hn _ big
#print axioms substitute_6
theorem all_multiples_6 (u n : Nat) (hu : 1 ≤ u) :
    (∀ x : Nat, 2 ≤ x → Factors (geo (x^(u*6)) n)) ↔ 2 ≤ n := by
  refine ⟨?_,fun hn x hx => substitute_6 x u n hx hu hn⟩
  intro h
  by_cases hn : 2 ≤ n
  · exact hn
  obtain ⟨a,b,ha,hb,e⟩ := h 2 (by decide)
  have hab := Nat.mul_le_mul ha hb
  have t : n=0 ∨ n=1 := by omega
  rcases t with rfl|rfl <;> simp [geo] at e <;> omega
#print axioms all_multiples_6
end AutoSum
