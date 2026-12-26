import Std
namespace Series
abbrev Poly := List Int

def val (x : Int) : Poly → Int
  | [] => 0
  | a::t => a+x*val x t

def plus : Poly → Poly → Poly
  | [],b => b
  | a,[] => a
  | a::as', b::bs => (a+b)::plus as' bs

def mul : Poly → Poly → Poly
  | [],_ => []
  | a::t, b => plus (b.map (fun z => a*z)) (0 :: mul t b)

def product : List Poly → Poly
  | [] => [1]
  | a::t => mul a (product t)

def G (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => 1+x*G x n

def coeff (d : Nat) : Nat → Poly
  | 0 => []
  | 1 => [1]
  | n+2 => 1 :: (List.replicate (d-1) 0 ++ coeff d (n+1))

theorem val_plus (x : Int) (a b : Poly) :
    val x (plus a b) = val x a + val x b := by
  induction a generalizing b with
  | nil => simp [val,plus]
  | cons h t ih =>
    cases b with
    | nil => simp [val,plus]
    | cons v w => rw [plus, val, val, val, ih, Int.mul_add]; omega

theorem val_scale (x k : Int) (b : Poly) :
    val x (b.map fun v => k*v) = k*val x b := by
  induction b with
  | nil => simp [val]
  | cons a t ih =>
    rw [List.map_cons,val,val,ih,Int.mul_add,Int.mul_left_comm x k]

theorem val_mul (x : Int) (a b : Poly) :
    val x (mul a b) = val x a * val x b := by
  induction a with
  | nil => simp [mul,val]
  | cons u t ih =>
    rw [mul,val_plus,val_scale,val,Int.zero_add,ih,val,Int.add_mul,Int.mul_assoc]

def values : List Int → Int
  | [] => 1
  | a::t => a*values t

theorem val_many (x : Int) (ps : List Poly) :
    val x (product ps) = values (ps.map (val x)) := by
  induction ps with
  | nil => simp [product,val,values]
  | cons a t ih => rw [product,val_mul,ih,List.map_cons,values]

theorem pad (x : Int) (p : Poly) (n : Nat) :
    val x (List.replicate n 0 ++ p) = x^n * val x p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,val,Int.zero_add,ih,
        Int.pow_succ,Int.mul_comm (x^n) x,Int.mul_assoc]

theorem readG (x : Int) (d n : Nat) (hd : 0 < d) :
    val x (coeff d n) = G (x^d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [coeff,val,G]
    | succ n =>
      rw [coeff,val,pad,ih,← Int.mul_assoc,
          Int.mul_comm x (x^(d-1)),← Int.pow_succ,show d-1+1=d by omega]
      rfl

def safe : Poly → Bool
  | [] => true
  | a::t => decide (0 ≤ val 2 (a::t)) && safe t

def good (p : Poly) : Bool := safe p && decide (3 ≤ val 2 p)

theorem bound (x : Int) (hx : 2 ≤ x) (p : Poly) (hp : safe p = true) :
    0 ≤ val 2 p ∧ val 2 p ≤ val x p := by
  induction p with
  | nil => simp [val]
  | cons a t ih =>
    rw [safe,Bool.and_eq_true,decide_eq_true_eq] at hp
    have prev := ih hp.2
    have left := Int.mul_le_mul_of_nonneg_right hx prev.1
    have right := Int.mul_le_mul_of_nonneg_left prev.2 (show 0 ≤ x by omega)
    refine ⟨hp.1,?_⟩
    rw [val,val]
    omega

theorem lower (x : Int) (hx : 2 ≤ x) (p : Poly) (hp : good p = true) :
    3 ≤ val x p := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq] at hp
  exact Int.le_trans hp.2 (bound x hx p hp.1).2

def Decomposition (d n : Nat) (ps : List Poly) : Prop :=
  (∀ x : Int, G (x^d) n = values (ps.map (val x))) ∧
  (∀ x : Int, 2 ≤ x → ∀ p ∈ ps, 3 ≤ val x p)

theorem certify (d n : Nat) (ps : List Poly) (hd : 0 < d)
    (expand : product ps = coeff d n) (ok : ps.all good = true) :
    Decomposition d n ps := by
  constructor
  · intro x
    rw [← val_many,expand,readG x d n hd]
  · intro x hx p mem
    exact lower x hx p (List.all_eq_true.mp ok p mem)
end Series

namespace Series
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem geom_6_3 : Decomposition 6 3
    [
    [1, 0, 0, 1, 0, 0, 1],
    [1, 0, 0, -1, 0, 0, 1]] := by
  apply certify
  · decide
  · decide +kernel
  · decide +kernel
end Series
