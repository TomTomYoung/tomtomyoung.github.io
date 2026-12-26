import Bridge
namespace AutoSum
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def ready (x n a i j : Nat) : Bool :=
  decide (consistent x n a i j) &&
    decide ((geo (x^i) n / geo x n).Coprime (geo (x^j) n / geo x n))

theorem must {x n a i j : Nat} (hn : 2 ≤ n) (h : Witness x n a i j) :
    ready x n a i j = true := by
  unfold ready
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true (necessary h),?_⟩
  obtain ⟨u,v,w,_,_,_,co,eu,ev,_⟩ := h
  apply decide_eq_true
  have pos := geo_pos x n (by omega)
  rwa [eu,ev,Nat.mul_div_cancel_left _ pos,Nat.mul_div_cancel_left _ pos]

def usable (a i j c : Nat) : Prop :=
  ∀ x n : Nat, 2 ≤ x → 2 ≤ n → n.Coprime c → Witness x n a i j

def obstruct (a i j : Nat) : Bool :=
  !(ready 2 7 a i j)

theorem blocked (a i j c : Nat) (hc : c ∣ 30) (h : obstruct a i j = true) :
    ¬ usable a i j c := by
  intro ok
  have cop : Nat.Coprime 7 30 := by decide
  have eq := must (by decide : 2 ≤ 7) (ok 2 7 (by decide) (by decide) (cop.coprime_dvd_right hc))
  simp [obstruct,eq] at h

def goodPair (a i j : Nat) : Bool :=
  decide (i ∣ a ∧ j ∣ a ∧ i.Coprime j)


def missing (a i j c : Nat) : Bool :=
  [2,3,5].any fun n => decide (2 ≤ n ∧ n.Coprime c) && !(ready 2 n a i j)

theorem guardFailure {a i j c : Nat} (h : missing a i j c = true) :
    ¬ usable a i j c := by
  intro ok
  obtain ⟨n,_,eq⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at eq
  have facts := of_decide_eq_true eq.1
  have v := must facts.1 (ok 2 n (by decide) facts.1 facts.2)
  have z := eq.2
  simp [v] at z

def guards : List Nat := [1,2,3,5,6,10,15,30]

def screen (a i : Nat) : Bool :=
  (List.range a).all fun j => decide (j ≤ i) ||
    if goodPair a i j then
      guards.all fun c => decide (a ∣ c^4) || missing a i j c
    else obstruct a i j

def sweep (a : Nat) : Bool :=
  (List.range a).all fun i => decide (i < 2) || screen a i

theorem required (a i j c : Nat) (hi : 2 ≤ i) (hij : i < j) (hj : j < a)
    (hc : c ∈ guards) (cert : sweep a = true) (ok : usable a i j c) :
    i ∣ a ∧ j ∣ a ∧ i.Coprime j ∧ a ∣ c^4 := by
  have t := List.all_eq_true.mp cert i (List.mem_range.mpr (Nat.lt_trans hij hj))
  have row : screen a i = true := by simpa [Nat.not_lt_of_ge hi] using t
  have cell := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  simp only [decide_eq_false (Nat.not_le_of_lt hij),Bool.false_or] at cell
  split at cell
  next yes =>
    have h := List.all_eq_true.mp cell c hc
    have p := of_decide_eq_true (show decide (i ∣ a ∧ j ∣ a ∧ i.Coprime j) = true from yes)
    refine ⟨p.1,p.2.1,p.2.2,?_⟩
    rcases Bool.or_eq_true_iff.mp h with d|z
    · exact of_decide_eq_true d
    · exact False.elim (guardFailure z ok)
  next =>
    have dv : c ∣ 30 := by
      simp [guards] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact False.elim (blocked a i j c dv cell ok)
end AutoSum
