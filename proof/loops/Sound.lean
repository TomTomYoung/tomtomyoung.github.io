import Machine
namespace ProofNodes.Forest

def walk : Tag → List Action → Tag
  | s, [] => s
  | s, op :: w => walk (next s op) w

def accepts (s : Tag) (w : List Action) : Bool :=
  let r := rank (walk s w)
  decide (0 < r ∧ r < 2 + w.length)

def checkWord (w : List Action) : Bool := start.any (fun s => accepts s w)

theorem carry (s : Tag) (w : List Action) (t : B) (h : Holds s t) :
    Holds (walk s w) (run w t) := by
  induction w generalizing s t with
  | nil => exact h
  | cons op w ih => exact ih _ _ (advance s op t h)

theorem growth (w : List Action) (t : B) :
    t.val + w.length ≤ (run w t).val := by
  induction w generalizing t with
  | nil => simp [run]
  | cons op w ih =>
    have h : t.val < (act op t).val := by
      cases op with
      | inc => exact Nat.lt_succ_self _
      | twice => change t.val < 2*t.val; have := t.property; omega
      | sq => exact squareGt t
    have := ih (act op t)
    simp only [run,List.length_cons]
    omega

theorem byTag (s : Tag) (w : List Action) (hs : s ∈ start)
    (ok : accepts s w = true) (t : B) : C (run w t) := by
  have good : 0 < rank (walk s w) ∧ rank (walk s w) < 2 + w.length :=
    of_decide_eq_true ok
  have := growth w t
  have := t.property
  exact close _ _ (carry s w t (initial t s hs)) good.1 (by omega)

theorem sound (w : List Action) (ok : checkWord w = true) (t : B) : C (run w t) := by
  obtain ⟨s,hs,yes⟩ := List.any_eq_true.mp ok
  exact byTag s w hs yes t

theorem soundW (w : List Action) (ok : checkWord (.sq :: w) = true)
    (t : B) (ht : W t) : C (run w t) := by
  obtain ⟨a,rfl⟩ := fromSquare t ht
  exact sound (.sq :: w) ok a

theorem walkJoin (s : Tag) (u v : List Action) :
    walk s (u ++ v) = walk (walk s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons op u ih => exact ih (next s op)

def copies (v : List Action) : Nat → List Action
  | 0 => []
  | k+1 => v ++ copies v k

theorem returns (q : Tag) (v : List Action) (back : walk q v = q) (k : Nat) :
    walk q (copies v k) = q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [copies,walkJoin,back,ih]

theorem pump (s : Tag) (u v w : List Action) (hs : s ∈ start)
    (back : walk (walk s u) v = walk s u)
    (ok : accepts s (u ++ w) = true) (k : Nat) (t : B) :
    C (run (u ++ copies v k ++ w) t) := by
  apply byTag s _ hs
  have h : 0 < rank (walk s (u ++ w)) ∧ rank (walk s (u ++ w)) < 2 + (u ++ w).length :=
    of_decide_eq_true ok
  rw [walkJoin,List.length_append] at h
  unfold accepts
  simp only [walkJoin,returns _ _ back,List.length_append,decide_eq_true_eq]
  omega

theorem anyPrefix (u w : List Action) (h : ∀ a : B, C (run w a)) (t : B) :
    C (run (u ++ w) t) := by
  induction u generalizing t with
  | nil => exact h t
  | cons op u ih => exact ih (act op t)

#print axioms carry
#print axioms growth
#print axioms sound
#print axioms soundW
#print axioms pump
#print axioms anyPrefix
end ProofNodes.Forest
