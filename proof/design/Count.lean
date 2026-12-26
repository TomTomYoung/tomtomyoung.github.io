import Evidence
import Primitives
namespace AutoSum

def ProperList (xs : List Nat) : Prop := ∀ a ∈ xs, 2 ≤ a

theorem lowerProduct (xs : List Nat) (h : ProperList xs) : 1 ≤ product xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := Nat.mul_le_mul (h a (by simp)) (ih (fun t ht => h t (by simp [ht])))
    rw [product];omega

-- Removing a prime costs at most one member of any list of factors.
theorem removeOne (p : Nat) (hp : 2 ≤ p) (test : Evidence.small p = true)
    (xs : List Nat) (h : ProperList xs) (dv : p ∣ product xs) :
    ∃ ys, ProperList ys ∧ product xs = p * product ys ∧ xs.length ≤ ys.length+1 := by
  induction xs with
  | nil =>
    have := Nat.eq_one_of_dvd_one dv
    omega
  | cons a xs ih =>
    have t : ProperList xs := fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    rw [product] at dv ⊢
    by_cases d : p ∣ a
    · obtain ⟨b,eq⟩ := d
      by_cases b1 : b = 1
      · rw [b1,Nat.mul_one] at eq
        exact ⟨xs,t,by rw [eq],by simp⟩
      · have hb : 2 ≤ b := by
          by_cases bz : b = 0
          · rw [bz,Nat.mul_zero] at eq;omega
          · omega
        refine ⟨b::xs,?_,by rw [product,eq,Nat.mul_assoc],by simp⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|ht
        · exact hb
        · exact t x ht
    · have c := (Evidence.cop a p hp test d).symm
      obtain ⟨ys,u,e,l⟩ := ih t (c.dvd_of_dvd_mul_left dv)
      refine ⟨a::ys,?_,by rw [product,e,Nat.mul_left_comm],by simp;omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact ha
      · exact u x ht

theorem few (ps : List Nat)
    (tests : ps.all (fun p => decide (2 ≤ p) && Evidence.small p) = true)
    (xs : List Nat) (h : ProperList xs) (eq : product xs = product ps) :
    xs.length ≤ ps.length := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons a xs =>
      have := Nat.mul_le_mul (h a (by simp)) (lowerProduct xs (fun t ht => h t (by simp [ht])))
      simp only [product] at eq
      omega
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at tests
    rw [product] at eq
    obtain ⟨ys,ht,ey,l⟩ := removeOne p tests.1.1 tests.1.2 xs h ⟨_,eq⟩
    have le := ih tests.2 ys ht (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (ey.symm.trans eq))
    rw [List.length_cons];omega

theorem tooFew (ps : List Nat) (h v : Nat)
    (tests : ps.all (fun p => decide (2 ≤ p) && Evidence.small p) = true)
    (eq : v = product ps) (lt : ps.length < h) : ¬ Pieces h v := by
  rintro ⟨xs,l,hx,e⟩
  have := few ps tests xs hx (e.symm.trans eq)
  omega
end AutoSum
