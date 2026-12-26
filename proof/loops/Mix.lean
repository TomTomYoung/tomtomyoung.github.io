import Sound
namespace ProofNodes.Forest

-- A Boolean certificate for a whole block of actions.
def transport (m : Nat) (rs : List Nat) : List Action → List Nat
  | [] => rs
  | o :: w => transport m (rs.map fun x => stepN o x % m) w

def fits (m : Nat) (r : List Nat) (w : List Action) (s : List Nat) : Bool :=
  (transport m r w).all (fun x => s.contains x)

theorem carryAll (m : Nat) (rs : List Nat) (w : List Action) (t : B) (h : OK m rs t) :
    OK m (transport m rs w) (run w t) := by
  induction w generalizing t rs with
  | nil => exact h
  | cons o w ih =>
    have step : sends m o rs (rs.map fun x => stepN o x % m) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact ih _ _ (move o _ h step)

theorem land {m : Nat} {rs us : List Nat} {w : List Action} {t : B}
    (cert : fits m rs w us = true) (h : OK m rs t) : OK m us (run w t) := by
  have a := carryAll _ _ w _ h
  unfold fits at cert
  exact List.contains_iff_mem.mp (List.all_eq_true.mp cert _ a)

theorem joinRun (u v : List Action) (t : B) :
    run (u ++ v) t = run v (run u t) := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih => exact ih (act a t)

theorem keep {m : Nat} {rs : List Nat} (chunks : List (List Action))
    (good : ∀ part ∈ chunks, fits m rs part rs = true)
    (t : B) (h : OK m rs t) : OK m rs (run chunks.flatten t) := by
  induction chunks generalizing t with
  | nil => exact h
  | cons v rest ih =>
    rw [List.flatten_cons,joinRun]
    exact ih (fun p hp => good p (List.mem_cons_of_mem _ hp)) _
      (land (good v (List.mem_cons_self ..)) h)

theorem mix (m : Nat) (rs : List Nat) (u w : List Action)
    (hm : 2 ≤ m) (bound : m < 2 + u.length + w.length)
    (into : fits m (List.range m) u rs = true)
    (exit : fits m rs w [0] = true)
    (chunks : List (List Action)) (good : ∀ part ∈ chunks, fits m rs part rs = true)
    (t : B) : C (run (u ++ chunks.flatten ++ w) t) := by
  apply finish _ _ m hm
  · have := growth (u ++ chunks.flatten ++ w) ⟨2,by decide⟩
    simp only [List.length_append] at this
    omega
  · rw [joinRun,joinRun]
    exact land exit (keep chunks good _ (land into (firstOK m (by omega) t)))

theorem menu (m : Nat) (rs : List Nat) (u w : List Action)
    (choices : List (List Action)) (hm : 2 ≤ m) (bound : m < 2 + u.length + w.length)
    (into : fits m (List.range m) u rs = true)
    (exit : fits m rs w [0] = true)
    (tested : choices.all (fun v => fits m rs v rs) = true)
    (pre : List Action) (chunks : List (List Action)) (allowed : ∀ v ∈ chunks, v ∈ choices)
    (t : B) : C (run (pre ++ (u ++ chunks.flatten ++ w)) t) :=
  anyPrefix pre _ (mix m rs u w hm bound into exit chunks
    (fun v hv => List.all_eq_true.mp tested v (allowed v hv))) t

theorem fixedMod (m : Nat) (w : List Action) (hm : 2 ≤ m)
    (bound : m < 2 + w.length) (ok : fits m (List.range m) w [0] = true)
    (t : B) : C (run w t) := by
  apply finish _ _ m hm
  · exact Nat.lt_of_lt_of_le bound (growth w ⟨2,by decide⟩)
  · exact land ok (firstOK m (by omega) t)

#print axioms carryAll
#print axioms land
#print axioms keep
#print axioms mix
#print axioms menu
#print axioms fixedMod
end ProofNodes.Forest
