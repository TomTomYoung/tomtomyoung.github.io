import Bound
namespace ProofNodes.Forest.Extension

def tail17 : List Action := [.sq,.sq,.twice,.sq,.sq,.inc]

theorem tail17_iff (t : B) : 17 ∣ (run tail17 t).val ↔ ¬ 17 ∣ t.val := by
  constructor
  · intro divides hz
    have h0 : OK 17 [0] t := List.mem_singleton.mpr (Nat.mod_eq_zero_of_dvd hz)
    have h1 := land (w := tail17) (us := [1]) (by decide +kernel) h0
    have he := List.mem_singleton.mp h1
    rw [Nat.mod_eq_zero_of_dvd divides] at he
    contradiction
  · intro h
    have ht := Nat.mod_lt t.val (by decide : 0 < 17)
    have hn : t.val % 17 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    have hs : OK 17 ((List.range 16).map Nat.succ) t :=
      List.mem_map.mpr ⟨t.val%17-1,List.mem_range.mpr (by omega),by omega⟩
    have hout := land (w := tail17) (us := [0]) (by decide +kernel) hs
    exact Nat.dvd_of_mod_eq_zero (List.mem_singleton.mp hout)

theorem tail17_product (t : B) (h : ¬ 17 ∣ t.val) : C (run tail17 t) := by
  have lo := floorSafe 17 2 tail17 t t.property
  have gap : 17 < floorRun 17 2 tail17 := by decide
  exact ⟨17,by decide,Nat.lt_of_lt_of_le gap lo,(tail17_iff t).mpr h⟩

#print axioms tail17_iff
#print axioms tail17_product
end ProofNodes.Forest.Extension
