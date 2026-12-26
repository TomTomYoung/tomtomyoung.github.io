import Kernel
namespace ProofNodes
inductive Action where
  | inc | twice | sq

def act : Action → B → B
  | .inc => S
  | .twice => D
  | .sq => Q

def stepN : Action → Nat → Nat
  | .inc, x => x+1
  | .twice, x => 2*x
  | .sq, x => x*x

def OK (m : Nat) (rs : List Nat) (x : B) : Prop := x.val % m ∈ rs
def sends (m : Nat) (op : Action) (rs us : List Nat) : Bool :=
  rs.all fun r => us.contains (stepN op r % m)

theorem firstOK (m : Nat) (hm : 0 < m) (x : B) : OK m (List.range m) x :=
  List.mem_range.mpr (Nat.mod_lt _ hm)

theorem move (op : Action) (us : List Nat) {m : Nat} {rs : List Nat} {x : B}
    (hx : OK m rs x) (h : sends m op rs us = true) : OK m us (act op x) := by
  have eq : (act op x).val % m = stepN op (x.val % m) % m := by
    cases op with
    | inc => exact (Nat.mod_add_mod _ _ _).symm
    | twice => exact (Nat.mul_mod_mod _ _ _).symm
    | sq => exact Nat.mul_mod _ _ _
  unfold OK
  rw [eq]
  have b := List.all_eq_true.mp h (x.val % m) hx
  simpa using b

def run : List Action → B → B
  | [], x => x
  | op :: os, x => run os (act op x)
theorem monoRun (os : List Action) {x y : B} (h : x.val ≤ y.val) :
    (run os x).val ≤ (run os y).val := by
  induction os generalizing x y with
  | nil => exact h
  | cons o os ih =>
    apply ih (x := act o x) (y := act o y)
    cases o with
    | inc => exact Nat.succ_le_succ h
    | twice => exact Nat.mul_le_mul_left 2 h
    | sq => exact Nat.mul_le_mul h h

theorem finish (os : List Action) (x : B) (m : Nat) (lo : 2 ≤ m)
    (gap : m < (run os ⟨2,by decide⟩).val)
    (h : OK m [0] (run os x)) : C (run os x) := by
  have eq : (run os x).val % m = 0 := List.mem_singleton.mp h
  have ge := monoRun os (x := ⟨2,by decide⟩) (y := x) x.property
  exact ⟨m,lo,Nat.lt_of_lt_of_le gap ge,Nat.dvd_of_mod_eq_zero eq⟩

theorem fromSquare (t : B) (h : W t) : ∃ a : B, t = Q a := by
  obtain ⟨x,hx⟩ := squareCoordinates t h
  exact ⟨⟨x+2, by omega⟩,Subtype.ext hx⟩
end ProofNodes
