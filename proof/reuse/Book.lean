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

theorem pow_times (x y : Int) (m : Nat) : (x*y)^m = x^m*y^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Int.pow_succ,ih,Int.pow_succ x,Int.pow_succ y]; ac_rfl

theorem delta (x : Int) (n : Nat) : (1-x)*G x n = 1-x^n := by
  induction n with
  | zero => simp [G]
  | succ k ih =>
    rw [G,Int.pow_succ]
    calc
      _ = (1-x) + x*((1-x)*G x k) := by grind
      _ = _ := by rw [ih]; grind

theorem oddPower (x : Int) (k : Nat) : (-x)^(2*k+1) = -(x^(2*k+1)) := by
  induction k with
  | zero => simp [Int.pow_succ]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,
        Int.pow_succ,Int.pow_succ,ih,Int.pow_succ x,Int.pow_succ x]
    grind

theorem altEven (k : Nat) : G (-1) (2*k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,G,G,ih];decide

theorem altOdd (k : Nat) : G (-1) (2*k+1) = 1 := by
  rw [G,altEven];decide

theorem atOne (n : Nat) : G 1 n = (n:Int) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [G,ih,Int.one_mul];omega

theorem oddProduct (x : Int) (k : Nat) :
    G (x*x) (2*k+1) = G x (2*k+1)*G (-x) (2*k+1) := by
  by_cases z : (1-x)*(1-(-x)) = 0
  · rcases Int.mul_eq_zero.mp z with h|h
    · rw [show x = 1 by omega]
      simp [altOdd]
    · rw [show x = -1 by omega]
      simp [altOdd]
  apply Int.eq_of_mul_eq_mul_left z
  have power := oddPower x k
  calc
    _ = (1-x*x)*G (x*x) (2*k+1) := by grind
    _ = 1 - x^(2*k+1)*x^(2*k+1) := by rw [delta,pow_times]
    _ = (1-x^(2*k+1))*(1-(-x)^(2*k+1)) := by rw [power];grind
    _ = _ := by rw [← delta,← delta]; ac_rfl

def Sign (s : Int) : Prop := s = 1 ∨ s = -1

def At (n u v : Nat) (s t x : Int) : Prop :=
  G (x^(u+v)) n = G (s*x^u) n * G (t*x^v) n

def Match (n u v : Nat) (s t : Int) : Prop :=
  ∀ x : Int, At n u v s t x

theorem swapAt {n u v : Nat} {s t x : Int} (eq : At n u v s t x) :
    At n v u t s x := by
  unfold At at *
  rw [Nat.add_comm,eq,Int.mul_comm (G _ n)]

-- Comparing the smallest nonconstant powers at x = 2.
theorem highStep (p w : Int) (k : Nat) :
    ∃ z : Int, G (p*(2*w)) (k+1) = 1+p*(2*z) := by
  refine ⟨w*G (p*(2*w)) k,?_⟩
  rw [G];grind

theorem lowStep (p s : Int) (even : ∃ u : Int, p = 2*u) (hs : Sign s) (k : Nat) :
    ∃ z : Int, G (s*p) (k+2) = 1+p*(1+2*z) := by
  obtain ⟨u,rfl⟩ := even
  rcases hs with rfl|rfl
  · refine ⟨u * G (1*(2*u)) k,?_⟩
    rw [G,G];grind
  · refine ⟨u * G (-1*(2*u)) k - 1,?_⟩
    rw [G,G];grind

theorem gap {n u v : Nat} {s t : Int} (hn : 2 ≤ n) (hu : 1 ≤ u)
    (h : u < v) (hs : Sign s) (eq : At n u v s t 2) : False := by
  obtain ⟨k,hk⟩ : ∃ k, n = (k+1)+1 := ⟨n-2,by omega⟩
  subst n
  have step (z : Nat) (hz : u < z) (a : Int) :
      ∃ b : Int, G (a*2^z) (k+1+1) = 1+2^u*(2*b) := by
    obtain ⟨b,hb⟩ := highStep (2^u) (a*2^(z-u-1)) (k+1)
    refine ⟨b,?_⟩
    have e : (2:Int)^z = 2^u * (2^(z-u-1)*2) := by
      conv => lhs; rw [show z=u+(z-u-1+1) by omega,Int.pow_add,Int.pow_succ]
    have e' : a*(2:Int)^z = 2^u*(2*(a*2^(z-u-1))) := by rw [e];ac_rfl
    rwa [e']
  obtain ⟨b,hb⟩ := step v h t
  obtain ⟨c,hc⟩ := step (u+v) (by omega) 1
  rw [Int.one_mul] at hc
  have ev : ∃ y : Int, (2:Int)^u = 2*y := by
    refine ⟨2^(u-1),?_⟩
    rw [Int.mul_comm,← Int.pow_succ,show u-1+1 = u by omega]
  obtain ⟨a,ha⟩ := lowStep (2^u) s ev hs k
  have e := eq
  unfold At at e
  rw [hc,ha,hb] at e
  have odd : 2*c = 1+2*(a+b+2^u*b*(1+2*a)) := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (m:=u) (show (0:Int)<2 by decide)))
    grind
  omega

theorem sizeSigns {n : Nat} {s t : Int} (hn : 2 ≤ n) (hs : Sign s) (ht : Sign t)
    (e : (n:Int) = G s n * G t n) : n % 2 = 1 ∧ s = -t := by
  have big : (n:Int) < n*n := by
    have := Int.mul_le_mul_of_nonneg_right (show (2:Int) ≤ (n:Int) by omega)
      (show 0 ≤ (n:Int) by omega)
    omega
  by_cases odd : n%2 = 1
  · have h : G (-1) n = 1 := by
      rw [show n=2*(n/2)+1 by omega];exact altOdd _
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [atOne,h,Int.one_mul,Int.mul_one] at e <;> omega
  · have h : G (-1) n = 0 := by
      rw [show n=2*(n/2) by omega];exact altEven _
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;>
      simp only [atOne,h,Int.zero_mul,Int.mul_zero] at e <;> omega

theorem necessary (n u v : Nat) (s t : Int) (hn : 2 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Sign s) (ht : Sign t) (e : At n u v s t 1) (eq : At n u v s t 2) :
    n % 2 = 1 ∧ u = v ∧ s = -t := by
  simp only [At,Int.one_pow,Int.mul_one,atOne] at e
  have signs := sizeSigns hn hs ht e
  refine ⟨signs.1,?_,signs.2⟩
  by_cases h : u < v
  · exact False.elim (gap hn hu h hs eq)
  by_cases g : v < u
  · exact False.elim (gap hn hv g ht (swapAt eq))
  omega

theorem sufficient (n u v : Nat) (s t : Int) (hs : Sign s)
    (h : n % 2 = 1 ∧ u = v ∧ s = -t) : Match n u v s t := by
  intro x
  unfold At
  rcases h with ⟨odd,rfl,op⟩
  rw [show n=2*(n/2)+1 by omega,Int.pow_add,oddProduct]
  rcases hs with rfl|rfl
  · rw [show t = -1 by omega,Int.one_mul,Int.neg_one_mul]
  · rw [show t = 1 by omega,Int.one_mul,Int.neg_one_mul,Int.mul_comm (G _ _)]

theorem twoTests (n u v : Nat) (s t : Int) (hn : 2 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Sign s) (ht : Sign t) :
    Match n u v s t ↔ At n u v s t 1 ∧ At n u v s t 2 := by
  constructor
  · exact fun h => ⟨h 1,h 2⟩
  · exact fun h => sufficient n u v s t hs (necessary n u v s t hn hu hv hs ht h.1 h.2)
end Series

namespace Series
set_option maxHeartbeats 1000000

theorem splice (x : Int) (i j : Nat) :
    G x (i+j) = G x i + x^(i) * G x j := by
  induction i with
  | zero => simp [G]
  | succ i ih =>
    rw [Nat.succ_add,G,ih,show G x (i+1) = 1 + x * G x i by rfl,Int.pow_succ]
    grind

theorem tile (x : Int) (i j : Nat) : G x (i*j) = G x i * G (x^i) j := by
  induction j with
  | zero => simp [G]
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (i*j) i,splice,show G (x^i) (j+1) = 1 + x^i * G (x^i) j by rfl,ih]
    grind

theorem alternate (x : Int) (k : Nat) :
    G (x^(2*k+1)) 2 = G x 2 * G (-x) (2*k+1) := by
  have h := delta (-x) (2*k+1)
  rw [oddPower] at h
  have two (z : Int) : G z 2 = 1+z := by simp [G]
  rw [two,two]
  grind
end Series

namespace Series
set_option maxHeartbeats 1600000

def Lead (u : Nat) (w : Int) : Prop := ∃ k : Int, w = 1+2^u*(1+2*k)

theorem pow_comp (x : Int) (u a : Nat) : x^(u*a) = (x^u)^a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.mul_succ,Int.pow_add,ih,Int.pow_succ]

theorem evenPow {u : Nat} (h : 1 ≤ u) : ∃ k : Int, (2 : Int)^u = 2*k := by
  refine ⟨2^(u-1),?_⟩
  rw [Int.mul_comm,← Int.pow_succ,show u-1+1 = u by omega]

theorem upper {u v : Nat} (h : u < v) {w : Int} (p : Lead v w) :
    ∃ k : Int, w = 1+2^u*(2*k) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := evenPow (show 1 ≤ v-u by omega)
  refine ⟨b*(1+2*a),?_⟩
  rw [ha,show v=u+(v-u) by omega,Int.pow_add,hb]
  ac_rfl

theorem apart {u v : Nat} (h : u < v) {w : Int} (p : Lead u w) (q : Lead v w) : False := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := upper h q
  have he := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (m:=u) (show (0:Int)<2 by decide)))
    (show (2:Int)^u*(1+2*a) = 2^u*(2*b) by omega)
  omega

theorem uniqueLead {u v : Nat} {w : Int} (p : Lead u w) (q : Lead v w) : u = v := by
  by_cases lt : u < v
  · exact False.elim (apart lt p q)
  by_cases gt : v < u
  · exact False.elim (apart gt q p)
  omega

theorem stepLead {u n : Nat} {s : Int} (hu : 1 ≤ u) (hn : 2 ≤ n) (hs : Sign s) :
    Lead u (G (s*2^u) n) := by
  rw [show n = n-2+2 by omega]
  exact lowStep _ _ (evenPow hu) hs _

theorem posLead {u n : Nat} (hu : 1 ≤ u) (hn : 2 ≤ n) : Lead u (G (2^u) n) := by
  simpa only [Int.one_mul] using stepLead hu hn (Or.inl rfl : Sign 1)

theorem negLead {u n : Nat} (hu : 1 ≤ u) (hn : 2 ≤ n) : Lead u (G (-(2^u)) n) := by
  simpa only [Int.neg_one_mul] using stepLead hu hn (Or.inr rfl : Sign (-1))

theorem combine {u v : Nat} {w z : Int} (huv : u < v) (p : Lead u w) (q : Lead v z) :
    Lead u (w*z) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := upper huv q
  refine ⟨a+b*w,?_⟩
  rw [ha,hb];grind

theorem bigPow {y : Int} (hy : 1 < y) {a : Nat} (ha : 1 ≤ a) : 1 < y^a := by
  have t := Int.pow_lt_pow_of_lt hy (show 0 < a by omega)
  simpa using t

theorem twoBig {u : Nat} (hu : 1 ≤ u) : (1:Int) < 2^u := bigPow (by decide) hu

theorem sumPos {y : Int} (hy : 1 < y) {a : Nat} (ha : 1 ≤ a) : 0 < G y a := by
  have e := delta y a
  have p := bigPow hy ha
  apply Classical.byContradiction; intro hh
  have g := Int.mul_nonneg_of_nonpos_of_nonpos (show 1-y ≤ 0 by omega) (show G y a ≤ 0 by omega)
  omega

theorem sumStrict {y z : Int} (hy : 1 < y) (h : y < z) {a : Nat} (ha : 2 ≤ a) :
    G y a < G z a := by
  induction a with
  | zero => omega
  | succ n ih =>
    by_cases H : n = 1
    · subst n; simp [G];omega
    have lt := ih (by omega)
    have p := sumPos hy (show 1 ≤ n by omega)
    have e := Int.mul_lt_mul_of_pos_right h p
    have f := Int.mul_lt_mul_of_pos_left lt (show 0 < z by omega)
    simp only [G];omega

theorem powInject {y : Int} (hy : 1 < y) {u v : Nat} (e : y^u=y^v) : u = v := by
  by_cases lt : u < v
  · have := Int.pow_lt_pow_of_lt hy lt;omega
  by_cases gt : v < u
  · have := Int.pow_lt_pow_of_lt hy gt;omega
  omega
end Series

namespace Series
set_option maxHeartbeats 1500000

inductive Atom where
  | P (n d : Nat)
  | M (n d : Nat)
  deriving DecidableEq, Repr

open Atom

def read (x : Int) : Atom → Int
  | P n d => G (x^d) n
  | M n d => G (-(x^d)) n

def total (x : Int) (xs : List Atom) := values (xs.map (read x))

theorem appendTotal (x : Int) (xs ys : List Atom) :
    total x (xs ++ ys) = total x xs * total x ys := by
  unfold total
  induction xs with
  | nil => simp [values]
  | cons a t ih => rw [List.cons_append,List.map_cons,values,ih,List.map_cons,values,Int.mul_assoc]

theorem permTotal {xs ys : List Atom} (x : Int) (p : xs.Perm ys) :
    total x xs = total x ys := by
  induction p with
  | nil => rfl
  | cons a h ih => unfold total at *;simp only [List.map_cons,values];rw [ih]
  | swap a b t => simp only [total,List.map_cons,values];ac_rfl
  | trans h g e f => exact e.trans f

theorem negativeTile (y : Int) (i j : Nat) :
    G (-y) ((2*i+1)*j) = G (-y) (2*i+1) * G (-(y^(2*i+1))) j := by
  rw [tile,oddPower]

inductive Move where
  | block (a b d : Nat)
  | split (a b d : Nat)
  | alt (k d : Nat)
  | twin (k d : Nat)
  | neg (i j d : Nat)
  deriving Repr

def lhs : Move → List Atom
  | .block a b d => [P a d,P b (d*a)]
  | .split a b d => [P (a*b) d]
  | .alt k d => [P 2 d,M (2*k+1) d]
  | .twin k d => [P (2*k+1) d,M (2*k+1) d]
  | .neg i j d => [M (2*i+1) d,M (2*j+1) (d*(2*i+1))]

def rhs : Move → List Atom
  | .block a b d => [P (a*b) d]
  | .split a b d => [P a d,P b (d*a)]
  | .alt k d => [P 2 (d*(2*k+1))]
  | .twin k d => [P (2*k+1) (d+d)]
  | .neg i j d => [M ((2*i+1)*(2*j+1)) d]

theorem moveSound (x : Int) (r : Move) : total x (lhs r) = total x (rhs r) := by
  cases r <;> simp only [lhs,rhs,total,List.map_cons,List.map_nil,values,read,Int.mul_one]
  · rw [tile,pow_comp]
  · rw [tile,pow_comp]
  · rw [pow_comp,alternate]
  · rw [Int.pow_add,oddProduct]
  · rw [negativeTile,pow_comp]

def extra : Move → Nat
  | .split .. => 1
  | _ => 0

def splits : List Move → Nat
  | [] => 0
  | r::rs => extra r + splits rs

def rest (xs : List Atom) (r : Move) := (lhs r).foldl (fun u a => u.erase a) xs
def checkPlan (goal : Atom) (xs : List Atom) : List Move → Bool
  | [] => decide (xs = [goal])
  | r::rs =>
      xs.isPerm (lhs r ++ rest xs r) &&
      checkPlan goal (rhs r ++ rest xs r) rs

theorem planSound (goal : Atom) (xs : List Atom) (path : List Move)
    (ok : checkPlan goal xs path = true) :
    (∀ x : Int, total x xs = read x goal) ∧ path.length + 1 = xs.length + 2 * splits path := by
  induction path generalizing xs with
  | nil =>
    rw [checkPlan,decide_eq_true_eq] at ok
    subst xs
    simp [total,values,splits]
  | cons r rs ih =>
    rw [checkPlan,Bool.and_eq_true,List.isPerm_iff] at ok
    obtain ⟨eq,size⟩ := ih _ ok.2
    constructor
    · intro x
      rw [permTotal x ok.1,appendTotal,moveSound,← appendTotal,eq]
    · have l := ok.1.length_eq
      rw [List.length_append] at l size
      have rel : (rhs r).length + 1 = (lhs r).length + 2 * extra r := by
        cases r <;> simp [lhs,rhs,extra]
      rw [List.length_cons,splits]
      omega

def Checked (goal : Atom) (xs : List Atom) (ps : List (List Move)) : Prop :=
  ∀ path ∈ ps, (∀ x : Int, total x xs = read x goal) ∧
    path.length + 1 = xs.length + 2 * splits path

theorem certifyBatch (goal : Atom) (xs : List Atom) (ps : List (List Move))
    (ok : ps.all (checkPlan goal xs) = true) : Checked goal xs ps := by
  exact fun p h => planSound goal xs p (List.all_eq_true.mp ok p h)

end Series

namespace Series
open Atom
set_option maxHeartbeats 1800000

def stretch (d : Nat) : Atom → Atom
  | .P n u => .P n (d*u)
  | .M n u => .M n (d*u)

theorem stretchRead (x : Int) (d : Nat) (a : Atom) :
    read x (stretch d a) = read (x^d) a := by
  cases a <;> simp only [stretch,read,pow_comp]

theorem stretchTotal (x : Int) (d : Nat) (xs : List Atom) :
    total x (xs.map (stretch d)) = total (x^d) xs := by
  simp [total,List.map_map,Function.comp_def,stretchRead]

structure Learned where
  input : List Atom
  output : Atom
  recipe : List Move
  valid : checkPlan output input recipe = true

theorem useLearned (l : Learned) (d : Nat) (x : Int) :
    total x (l.input.map (stretch d)) = read x (stretch d l.output) := by
  rw [stretchTotal,stretchRead]
  exact (planSound _ _ _ l.valid).1 _

inductive Action where
  | basic (m : Move)
  | reuse (l : Learned) (d : Nat)

def beforeA : Action → List Atom
  | .basic m => lhs m
  | .reuse l d => l.input.map (stretch d)

def afterA : Action → List Atom
  | .basic m => rhs m
  | .reuse l d => [stretch d l.output]

def cost : Action → Nat
  | .basic _ => 1
  | .reuse l _ => l.recipe.length

def fee : Action → Nat
  | .basic m => extra m
  | .reuse l _ => splits l.recipe

def expanded (p : List Action) := (p.map cost).sum
def spent (p : List Action) := (p.map fee).sum

theorem actionSound (a : Action) (x : Int) : total x (beforeA a) = total x (afterA a) := by
  cases a with
  | basic m => exact moveSound x m
  | reuse l d =>
    rw [beforeA,afterA,useLearned]
    simp [total,values]

theorem actionCost (a : Action) :
    (afterA a).length + cost a = (beforeA a).length + 2 * fee a := by
  cases a with
  | basic m => cases m <;> simp [beforeA,afterA,lhs,rhs,cost,fee,extra]
  | reuse l d =>
    have rel := (planSound _ _ _ l.valid).2
    simp only [afterA,beforeA,List.length_map,List.length_cons,List.length_nil,cost,fee]
    omega

def remain (xs : List Atom) (r : Action) := (beforeA r).foldl (fun u a => u.erase a) xs

def replay (goal : Atom) (xs : List Atom) : List Action → Bool
  | [] => decide (xs = [goal])
  | r::rs => xs.isPerm (beforeA r ++ remain xs r) &&
             replay goal (afterA r ++ remain xs r) rs

theorem replaySound (goal : Atom) (xs : List Atom) (p : List Action)
    (ok : replay goal xs p = true) :
    (∀ x : Int, total x xs = read x goal) ∧ expanded p + 1 = xs.length + 2 * spent p := by
  induction p generalizing xs with
  | nil =>
    rw [replay,decide_eq_true_eq] at ok
    subst xs
    simp [total,values,expanded,spent]
  | cons r rs ih =>
    rw [replay,Bool.and_eq_true,List.isPerm_iff] at ok
    obtain ⟨eq,size⟩ := ih _ ok.2
    constructor
    · intro x
      rw [permTotal x ok.1,appendTotal,actionSound,← appendTotal,eq]
    · have l := ok.1.length_eq
      rw [List.length_append] at l size
      have rel := actionCost r
      simp only [expanded,spent,List.map_cons,List.sum_cons] at size ⊢
      omega

def accept (g : Atom) (xs : List Atom) (p : List Action) :=
  decide (spent p ≤ 1) && replay g xs p

theorem accepted (g : Atom) (xs : List Atom) (p : List Action) (ok : accept g xs p = true) :
    (∀ x : Int, total x xs = read x g) ∧ spent p ≤ 1 ∧ expanded p + 1 = xs.length + 2 * spent p := by
  rw [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨eq,sz⟩ := replaySound g xs p ok.2
  exact ⟨eq,ok.1,sz⟩
def Result (g : Atom) (xs : List Atom) (p : List Action) (n k : Nat) : Prop :=
  (∀ x : Int, total x xs = read x g) ∧ spent p ≤ 1 ∧ p.length = n ∧ expanded p = k

theorem verified (g : Atom) (xs : List Atom) (p : List Action) (n k : Nat)
    (h : (accept g xs p && decide (p.length = n ∧ expanded p = k)) = true) :
    Result g xs p n k := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have ok := accepted g xs p h.1
  exact ⟨ok.1,ok.2.1,h.2⟩
end Series

namespace Series
open Atom
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def L001 : Learned where
  input := [P 2 1, P 2 2, P 2 4]
  output := P 8 1
  recipe := [.block 2 2 1, .block 4 2 1]
  valid := by decide +kernel

theorem use_L001 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 2, P 2 4].map (stretch d)) = read x (stretch d (P 8 1)) := by
  exact useLearned L001 d x

def L002 : Learned where
  input := [P 2 1, P 2 2, P 3 4]
  output := P 12 1
  recipe := [.block 2 2 1, .block 4 3 1]
  valid := by decide +kernel

theorem use_L002 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 2, P 3 4].map (stretch d)) = read x (stretch d (P 12 1)) := by
  exact useLearned L002 d x

def L004 : Learned where
  input := [P 2 1, P 2 2, P 5 4]
  output := P 20 1
  recipe := [.block 2 2 1, .block 4 5 1]
  valid := by decide +kernel

theorem use_L004 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 2, P 5 4].map (stretch d)) = read x (stretch d (P 20 1)) := by
  exact useLearned L004 d x

def L009 : Learned where
  input := [P 2 1, P 2 6, M 3 1]
  output := P 4 3
  recipe := [.alt 1 1, .block 2 2 3]
  valid := by decide +kernel

theorem use_L009 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 6, M 3 1].map (stretch d)) = read x (stretch d (P 4 3)) := by
  exact useLearned L009 d x

def L010 : Learned where
  input := [P 2 1, P 2 6, P 3 2]
  output := P 12 1
  recipe := [.block 2 3 1, .block 6 2 1]
  valid := by decide +kernel

theorem use_L010 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 6, P 3 2].map (stretch d)) = read x (stretch d (P 12 1)) := by
  exact useLearned L010 d x

def L012 : Learned where
  input := [P 2 1, P 2 10, M 5 1]
  output := P 4 5
  recipe := [.alt 2 1, .block 2 2 5]
  valid := by decide +kernel

theorem use_L012 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 10, M 5 1].map (stretch d)) = read x (stretch d (P 4 5)) := by
  exact useLearned L012 d x

def L013 : Learned where
  input := [P 2 1, P 2 10, P 5 2]
  output := P 20 1
  recipe := [.block 2 5 1, .block 10 2 1]
  valid := by decide +kernel

theorem use_L013 (d : Nat) (x : Int) :
    total x ([P 2 1, P 2 10, P 5 2].map (stretch d)) = read x (stretch d (P 20 1)) := by
  exact useLearned L013 d x

def L016 : Learned where
  input := [P 2 1, M 3 1, P 3 1]
  output := P 6 1
  recipe := [.alt 1 1, .block 3 2 1]
  valid := by decide +kernel

theorem use_L016 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 1, P 3 1].map (stretch d)) = read x (stretch d (P 6 1)) := by
  exact useLearned L016 d x

def L017 : Learned where
  input := [P 2 1, M 3 1, M 3 3]
  output := P 2 9
  recipe := [.alt 1 1, .alt 1 3]
  valid := by decide +kernel

theorem use_L017 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 1, M 3 3].map (stretch d)) = read x (stretch d (P 2 9)) := by
  exact useLearned L017 d x

def L018 : Learned where
  input := [P 2 1, M 3 1, P 3 6]
  output := P 6 3
  recipe := [.alt 1 1, .block 2 3 3]
  valid := by decide +kernel

theorem use_L018 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 1, P 3 6].map (stretch d)) = read x (stretch d (P 6 3)) := by
  exact useLearned L018 d x

def L019 : Learned where
  input := [P 2 1, M 3 1, P 4 6]
  output := P 8 3
  recipe := [.alt 1 1, .block 2 4 3]
  valid := by decide +kernel

theorem use_L019 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 1, P 4 6].map (stretch d)) = read x (stretch d (P 8 3)) := by
  exact useLearned L019 d x

def L020 : Learned where
  input := [P 2 1, M 3 1, M 5 3]
  output := P 2 15
  recipe := [.alt 1 1, .alt 2 3]
  valid := by decide +kernel

theorem use_L020 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 1, M 5 3].map (stretch d)) = read x (stretch d (P 2 15)) := by
  exact useLearned L020 d x

def L021 : Learned where
  input := [P 2 1, M 3 1, P 5 6]
  output := P 10 3
  recipe := [.alt 1 1, .block 2 5 3]
  valid := by decide +kernel

theorem use_L021 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 1, P 5 6].map (stretch d)) = read x (stretch d (P 10 3)) := by
  exact useLearned L021 d x

def L022 : Learned where
  input := [P 2 1, P 3 2, P 3 6]
  output := P 18 1
  recipe := [.block 2 3 1, .block 6 3 1]
  valid := by decide +kernel

theorem use_L022 (d : Nat) (x : Int) :
    total x ([P 2 1, P 3 2, P 3 6].map (stretch d)) = read x (stretch d (P 18 1)) := by
  exact useLearned L022 d x

def L023 : Learned where
  input := [P 2 1, P 3 2, P 4 6]
  output := P 24 1
  recipe := [.block 2 3 1, .block 6 4 1]
  valid := by decide +kernel

theorem use_L023 (d : Nat) (x : Int) :
    total x ([P 2 1, P 3 2, P 4 6].map (stretch d)) = read x (stretch d (P 24 1)) := by
  exact useLearned L023 d x

def L024 : Learned where
  input := [P 2 1, P 3 2, P 5 6]
  output := P 30 1
  recipe := [.block 2 3 1, .block 6 5 1]
  valid := by decide +kernel

theorem use_L024 (d : Nat) (x : Int) :
    total x ([P 2 1, P 3 2, P 5 6].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L024 d x

def L025 : Learned where
  input := [P 2 1, P 3 3, M 9 1]
  output := P 6 3
  recipe := [.alt 4 1, .block 3 2 3]
  valid := by decide +kernel

theorem use_L025 (d : Nat) (x : Int) :
    total x ([P 2 1, P 3 3, M 9 1].map (stretch d)) = read x (stretch d (P 6 3)) := by
  exact useLearned L025 d x

def L026 : Learned where
  input := [P 2 1, M 3 5, M 5 1]
  output := P 2 15
  recipe := [.alt 2 1, .alt 1 5]
  valid := by decide +kernel

theorem use_L026 (d : Nat) (x : Int) :
    total x ([P 2 1, M 3 5, M 5 1].map (stretch d)) = read x (stretch d (P 2 15)) := by
  exact useLearned L026 d x

def L027 : Learned where
  input := [P 2 1, P 3 5, M 15 1]
  output := P 6 5
  recipe := [.alt 7 1, .block 3 2 5]
  valid := by decide +kernel

theorem use_L027 (d : Nat) (x : Int) :
    total x ([P 2 1, P 3 5, M 15 1].map (stretch d)) = read x (stretch d (P 6 5)) := by
  exact useLearned L027 d x

def L034 : Learned where
  input := [P 2 1, M 5 1, P 5 1]
  output := P 10 1
  recipe := [.alt 2 1, .block 5 2 1]
  valid := by decide +kernel

theorem use_L034 (d : Nat) (x : Int) :
    total x ([P 2 1, M 5 1, P 5 1].map (stretch d)) = read x (stretch d (P 10 1)) := by
  exact useLearned L034 d x

def L035 : Learned where
  input := [P 2 1, M 5 1, M 5 5]
  output := P 2 25
  recipe := [.alt 2 1, .alt 2 5]
  valid := by decide +kernel

theorem use_L035 (d : Nat) (x : Int) :
    total x ([P 2 1, M 5 1, M 5 5].map (stretch d)) = read x (stretch d (P 2 25)) := by
  exact useLearned L035 d x

def L038 : Learned where
  input := [P 2 1, P 5 3, M 15 1]
  output := P 10 3
  recipe := [.alt 7 1, .block 5 2 3]
  valid := by decide +kernel

theorem use_L038 (d : Nat) (x : Int) :
    total x ([P 2 1, P 5 3, M 15 1].map (stretch d)) = read x (stretch d (P 10 3)) := by
  exact useLearned L038 d x

def L041 : Learned where
  input := [P 2 2, P 2 3, M 3 2]
  output := P 4 3
  recipe := [.alt 1 2, .block 2 2 3]
  valid := by decide +kernel

theorem use_L041 (d : Nat) (x : Int) :
    total x ([P 2 2, P 2 3, M 3 2].map (stretch d)) = read x (stretch d (P 4 3)) := by
  exact useLearned L041 d x

def L042 : Learned where
  input := [P 2 2, P 2 5, M 5 2]
  output := P 4 5
  recipe := [.alt 2 2, .block 2 2 5]
  valid := by decide +kernel

theorem use_L042 (d : Nat) (x : Int) :
    total x ([P 2 2, P 2 5, M 5 2].map (stretch d)) = read x (stretch d (P 4 5)) := by
  exact useLearned L042 d x

def L043 : Learned where
  input := [P 2 2, M 3 2, P 6 1]
  output := P 12 1
  recipe := [.alt 1 2, .block 6 2 1]
  valid := by decide +kernel

theorem use_L043 (d : Nat) (x : Int) :
    total x ([P 2 2, M 3 2, P 6 1].map (stretch d)) = read x (stretch d (P 12 1)) := by
  exact useLearned L043 d x

def L044 : Learned where
  input := [P 2 2, M 5 2, P 10 1]
  output := P 20 1
  recipe := [.alt 2 2, .block 10 2 1]
  valid := by decide +kernel

theorem use_L044 (d : Nat) (x : Int) :
    total x ([P 2 2, M 5 2, P 10 1].map (stretch d)) = read x (stretch d (P 20 1)) := by
  exact useLearned L044 d x

def L045 : Learned where
  input := [P 2 3, P 2 6, P 3 1]
  output := P 12 1
  recipe := [.block 2 2 3, .block 3 4 1]
  valid := by decide +kernel

theorem use_L045 (d : Nat) (x : Int) :
    total x ([P 2 3, P 2 6, P 3 1].map (stretch d)) = read x (stretch d (P 12 1)) := by
  exact useLearned L045 d x

def L046 : Learned where
  input := [P 2 3, P 3 1, P 3 6]
  output := P 18 1
  recipe := [.block 3 2 1, .block 6 3 1]
  valid := by decide +kernel

theorem use_L046 (d : Nat) (x : Int) :
    total x ([P 2 3, P 3 1, P 3 6].map (stretch d)) = read x (stretch d (P 18 1)) := by
  exact useLearned L046 d x

def L047 : Learned where
  input := [P 2 3, P 3 1, P 4 6]
  output := P 24 1
  recipe := [.block 3 2 1, .block 6 4 1]
  valid := by decide +kernel

theorem use_L047 (d : Nat) (x : Int) :
    total x ([P 2 3, P 3 1, P 4 6].map (stretch d)) = read x (stretch d (P 24 1)) := by
  exact useLearned L047 d x

def L048 : Learned where
  input := [P 2 3, P 3 1, P 5 6]
  output := P 30 1
  recipe := [.block 3 2 1, .block 6 5 1]
  valid := by decide +kernel

theorem use_L048 (d : Nat) (x : Int) :
    total x ([P 2 3, P 3 1, P 5 6].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L048 d x

def L051 : Learned where
  input := [P 2 3, M 3 3, P 9 1]
  output := P 18 1
  recipe := [.alt 1 3, .block 9 2 1]
  valid := by decide +kernel

theorem use_L051 (d : Nat) (x : Int) :
    total x ([P 2 3, M 3 3, P 9 1].map (stretch d)) = read x (stretch d (P 18 1)) := by
  exact useLearned L051 d x

def L052 : Learned where
  input := [P 2 3, P 3 5, M 5 3]
  output := P 6 5
  recipe := [.alt 2 3, .block 3 2 5]
  valid := by decide +kernel

theorem use_L052 (d : Nat) (x : Int) :
    total x ([P 2 3, P 3 5, M 5 3].map (stretch d)) = read x (stretch d (P 6 5)) := by
  exact useLearned L052 d x

def L053 : Learned where
  input := [P 2 3, M 5 3, P 15 1]
  output := P 30 1
  recipe := [.alt 2 3, .block 15 2 1]
  valid := by decide +kernel

theorem use_L053 (d : Nat) (x : Int) :
    total x ([P 2 3, M 5 3, P 15 1].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L053 d x

def L055 : Learned where
  input := [P 2 4, M 3 4, P 4 3]
  output := P 8 3
  recipe := [.alt 1 4, .block 4 2 3]
  valid := by decide +kernel

theorem use_L055 (d : Nat) (x : Int) :
    total x ([P 2 4, M 3 4, P 4 3].map (stretch d)) = read x (stretch d (P 8 3)) := by
  exact useLearned L055 d x

def L056 : Learned where
  input := [P 2 4, M 3 4, P 12 1]
  output := P 24 1
  recipe := [.alt 1 4, .block 12 2 1]
  valid := by decide +kernel

theorem use_L056 (d : Nat) (x : Int) :
    total x ([P 2 4, M 3 4, P 12 1].map (stretch d)) = read x (stretch d (P 24 1)) := by
  exact useLearned L056 d x

def L059 : Learned where
  input := [P 2 4, P 4 5, M 5 4]
  output := P 8 5
  recipe := [.alt 2 4, .block 4 2 5]
  valid := by decide +kernel

theorem use_L059 (d : Nat) (x : Int) :
    total x ([P 2 4, P 4 5, M 5 4].map (stretch d)) = read x (stretch d (P 8 5)) := by
  exact useLearned L059 d x

def L060 : Learned where
  input := [P 2 4, M 5 4, P 20 1]
  output := P 40 1
  recipe := [.alt 2 4, .block 20 2 1]
  valid := by decide +kernel

theorem use_L060 (d : Nat) (x : Int) :
    total x ([P 2 4, M 5 4, P 20 1].map (stretch d)) = read x (stretch d (P 40 1)) := by
  exact useLearned L060 d x

def L062 : Learned where
  input := [P 2 5, M 3 5, P 5 3]
  output := P 10 3
  recipe := [.alt 1 5, .block 5 2 3]
  valid := by decide +kernel

theorem use_L062 (d : Nat) (x : Int) :
    total x ([P 2 5, M 3 5, P 5 3].map (stretch d)) = read x (stretch d (P 10 3)) := by
  exact useLearned L062 d x

def L063 : Learned where
  input := [P 2 5, M 3 5, P 15 1]
  output := P 30 1
  recipe := [.alt 1 5, .block 15 2 1]
  valid := by decide +kernel

theorem use_L063 (d : Nat) (x : Int) :
    total x ([P 2 5, M 3 5, P 15 1].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L063 d x

def L069 : Learned where
  input := [P 2 6, M 3 1, P 3 1]
  output := P 6 2
  recipe := [.twin 1 1, .block 3 2 2]
  valid := by decide +kernel

theorem use_L069 (d : Nat) (x : Int) :
    total x ([P 2 6, M 3 1, P 3 1].map (stretch d)) = read x (stretch d (P 6 2)) := by
  exact useLearned L069 d x

def L075 : Learned where
  input := [P 2 9, P 3 1, P 3 3]
  output := P 18 1
  recipe := [.block 3 2 3, .block 3 6 1]
  valid := by decide +kernel

theorem use_L075 (d : Nat) (x : Int) :
    total x ([P 2 9, P 3 1, P 3 3].map (stretch d)) = read x (stretch d (P 18 1)) := by
  exact useLearned L075 d x

def L077 : Learned where
  input := [P 2 10, M 5 1, P 5 1]
  output := P 10 2
  recipe := [.twin 2 1, .block 5 2 2]
  valid := by decide +kernel

theorem use_L077 (d : Nat) (x : Int) :
    total x ([P 2 10, M 5 1, P 5 1].map (stretch d)) = read x (stretch d (P 10 2)) := by
  exact useLearned L077 d x

def L080 : Learned where
  input := [P 2 15, P 3 1, P 5 3]
  output := P 30 1
  recipe := [.block 5 2 3, .block 3 10 1]
  valid := by decide +kernel

theorem use_L080 (d : Nat) (x : Int) :
    total x ([P 2 15, P 3 1, P 5 3].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L080 d x

def L081 : Learned where
  input := [P 2 15, P 3 5, P 5 1]
  output := P 30 1
  recipe := [.block 3 2 5, .block 5 6 1]
  valid := by decide +kernel

theorem use_L081 (d : Nat) (x : Int) :
    total x ([P 2 15, P 3 5, P 5 1].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L081 d x

def L089 : Learned where
  input := [M 3 1, P 3 1, M 3 2]
  output := P 3 4
  recipe := [.twin 1 1, .twin 1 2]
  valid := by decide +kernel

theorem use_L089 (d : Nat) (x : Int) :
    total x ([M 3 1, P 3 1, M 3 2].map (stretch d)) = read x (stretch d (P 3 4)) := by
  exact useLearned L089 d x

def L090 : Learned where
  input := [M 3 1, P 3 1, P 3 6]
  output := P 9 2
  recipe := [.twin 1 1, .block 3 3 2]
  valid := by decide +kernel

theorem use_L090 (d : Nat) (x : Int) :
    total x ([M 3 1, P 3 1, P 3 6].map (stretch d)) = read x (stretch d (P 9 2)) := by
  exact useLearned L090 d x

def L091 : Learned where
  input := [M 3 1, P 3 1, P 4 6]
  output := P 12 2
  recipe := [.twin 1 1, .block 3 4 2]
  valid := by decide +kernel

theorem use_L091 (d : Nat) (x : Int) :
    total x ([M 3 1, P 3 1, P 4 6].map (stretch d)) = read x (stretch d (P 12 2)) := by
  exact useLearned L091 d x

def L092 : Learned where
  input := [M 3 1, P 3 1, P 5 6]
  output := P 15 2
  recipe := [.twin 1 1, .block 3 5 2]
  valid := by decide +kernel

theorem use_L092 (d : Nat) (x : Int) :
    total x ([M 3 1, P 3 1, P 5 6].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L092 d x

def L093 : Learned where
  input := [M 3 1, M 3 2, P 4 1]
  output := P 4 3
  recipe := [.split 2 2 1, .alt 1 1, .alt 1 2, .block 2 2 3]
  valid := by decide +kernel

theorem use_L093 (d : Nat) (x : Int) :
    total x ([M 3 1, M 3 2, P 4 1].map (stretch d)) = read x (stretch d (P 4 3)) := by
  exact useLearned L093 d x

def L094 : Learned where
  input := [M 3 1, M 3 3, P 9 1]
  output := P 9 2
  recipe := [.neg 1 1 1, .twin 4 1]
  valid := by decide +kernel

theorem use_L094 (d : Nat) (x : Int) :
    total x ([M 3 1, M 3 3, P 9 1].map (stretch d)) = read x (stretch d (P 9 2)) := by
  exact useLearned L094 d x

def L095 : Learned where
  input := [M 3 1, M 5 3, P 15 1]
  output := P 15 2
  recipe := [.neg 1 2 1, .twin 7 1]
  valid := by decide +kernel

theorem use_L095 (d : Nat) (x : Int) :
    total x ([M 3 1, M 5 3, P 15 1].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L095 d x

def L097 : Learned where
  input := [P 3 1, P 3 3, M 9 1]
  output := P 9 2
  recipe := [.block 3 3 1, .twin 4 1]
  valid := by decide +kernel

theorem use_L097 (d : Nat) (x : Int) :
    total x ([P 3 1, P 3 3, M 9 1].map (stretch d)) = read x (stretch d (P 9 2)) := by
  exact useLearned L097 d x

def L101 : Learned where
  input := [P 3 1, P 5 3, M 15 1]
  output := P 15 2
  recipe := [.block 3 5 1, .twin 7 1]
  valid := by decide +kernel

theorem use_L101 (d : Nat) (x : Int) :
    total x ([P 3 1, P 5 3, M 15 1].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L101 d x

def L102 : Learned where
  input := [M 3 2, P 3 2, P 4 1]
  output := P 12 1
  recipe := [.twin 1 2, .block 4 3 1]
  valid := by decide +kernel

theorem use_L102 (d : Nat) (x : Int) :
    total x ([M 3 2, P 3 2, P 4 1].map (stretch d)) = read x (stretch d (P 12 1)) := by
  exact useLearned L102 d x

def L103 : Learned where
  input := [P 3 2, M 3 3, P 3 3]
  output := P 9 2
  recipe := [.twin 1 3, .block 3 3 2]
  valid := by decide +kernel

theorem use_L103 (d : Nat) (x : Int) :
    total x ([P 3 2, M 3 3, P 3 3].map (stretch d)) = read x (stretch d (P 9 2)) := by
  exact useLearned L103 d x

def L104 : Learned where
  input := [P 3 2, M 5 3, P 5 3]
  output := P 15 2
  recipe := [.twin 2 3, .block 3 5 2]
  valid := by decide +kernel

theorem use_L104 (d : Nat) (x : Int) :
    total x ([P 3 2, M 5 3, P 5 3].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L104 d x

def L105 : Learned where
  input := [M 3 3, P 3 3, P 6 1]
  output := P 18 1
  recipe := [.twin 1 3, .block 6 3 1]
  valid := by decide +kernel

theorem use_L105 (d : Nat) (x : Int) :
    total x ([M 3 3, P 3 3, P 6 1].map (stretch d)) = read x (stretch d (P 18 1)) := by
  exact useLearned L105 d x

def L106 : Learned where
  input := [M 3 4, P 3 4, P 8 1]
  output := P 24 1
  recipe := [.twin 1 4, .block 8 3 1]
  valid := by decide +kernel

theorem use_L106 (d : Nat) (x : Int) :
    total x ([M 3 4, P 3 4, P 8 1].map (stretch d)) = read x (stretch d (P 24 1)) := by
  exact useLearned L106 d x

def L109 : Learned where
  input := [M 3 5, P 3 5, P 5 2]
  output := P 15 2
  recipe := [.twin 1 5, .block 5 3 2]
  valid := by decide +kernel

theorem use_L109 (d : Nat) (x : Int) :
    total x ([M 3 5, P 3 5, P 5 2].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L109 d x

def L110 : Learned where
  input := [M 3 5, P 3 5, P 10 1]
  output := P 30 1
  recipe := [.twin 1 5, .block 10 3 1]
  valid := by decide +kernel

theorem use_L110 (d : Nat) (x : Int) :
    total x ([M 3 5, P 3 5, P 10 1].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L110 d x

def L111 : Learned where
  input := [M 3 5, M 5 1, P 15 1]
  output := P 15 2
  recipe := [.neg 2 1 1, .twin 7 1]
  valid := by decide +kernel

theorem use_L111 (d : Nat) (x : Int) :
    total x ([M 3 5, M 5 1, P 15 1].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L111 d x

def L112 : Learned where
  input := [P 3 5, P 5 1, M 15 1]
  output := P 15 2
  recipe := [.block 5 3 1, .twin 7 1]
  valid := by decide +kernel

theorem use_L112 (d : Nat) (x : Int) :
    total x ([P 3 5, P 5 1, M 15 1].map (stretch d)) = read x (stretch d (P 15 2)) := by
  exact useLearned L112 d x

def L113 : Learned where
  input := [M 3 6, P 3 6, P 12 1]
  output := P 36 1
  recipe := [.twin 1 6, .block 12 3 1]
  valid := by decide +kernel

theorem use_L113 (d : Nat) (x : Int) :
    total x ([M 3 6, P 3 6, P 12 1].map (stretch d)) = read x (stretch d (P 36 1)) := by
  exact useLearned L113 d x

def L116 : Learned where
  input := [P 4 1, M 5 1, M 5 2]
  output := P 4 5
  recipe := [.split 2 2 1, .alt 2 1, .alt 2 2, .block 2 2 5]
  valid := by decide +kernel

theorem use_L116 (d : Nat) (x : Int) :
    total x ([P 4 1, M 5 1, M 5 2].map (stretch d)) = read x (stretch d (P 4 5)) := by
  exact useLearned L116 d x

def L117 : Learned where
  input := [P 4 1, M 5 2, P 5 2]
  output := P 20 1
  recipe := [.twin 2 2, .block 4 5 1]
  valid := by decide +kernel

theorem use_L117 (d : Nat) (x : Int) :
    total x ([P 4 1, M 5 2, P 5 2].map (stretch d)) = read x (stretch d (P 20 1)) := by
  exact useLearned L117 d x

def L118 : Learned where
  input := [M 5 1, P 5 1, M 5 2]
  output := P 5 4
  recipe := [.twin 2 1, .twin 2 2]
  valid := by decide +kernel

theorem use_L118 (d : Nat) (x : Int) :
    total x ([M 5 1, P 5 1, M 5 2].map (stretch d)) = read x (stretch d (P 5 4)) := by
  exact useLearned L118 d x

def L122 : Learned where
  input := [P 5 2, M 5 5, P 5 5]
  output := P 25 2
  recipe := [.twin 2 5, .block 5 5 2]
  valid := by decide +kernel

theorem use_L122 (d : Nat) (x : Int) :
    total x ([P 5 2, M 5 5, P 5 5].map (stretch d)) = read x (stretch d (P 25 2)) := by
  exact useLearned L122 d x

def L123 : Learned where
  input := [M 5 3, P 5 3, P 6 1]
  output := P 30 1
  recipe := [.twin 2 3, .block 6 5 1]
  valid := by decide +kernel

theorem use_L123 (d : Nat) (x : Int) :
    total x ([M 5 3, P 5 3, P 6 1].map (stretch d)) = read x (stretch d (P 30 1)) := by
  exact useLearned L123 d x

def L124 : Learned where
  input := [M 5 4, P 5 4, P 8 1]
  output := P 40 1
  recipe := [.twin 2 4, .block 8 5 1]
  valid := by decide +kernel

theorem use_L124 (d : Nat) (x : Int) :
    total x ([M 5 4, P 5 4, P 8 1].map (stretch d)) = read x (stretch d (P 40 1)) := by
  exact useLearned L124 d x

def L125 : Learned where
  input := [M 5 5, P 5 5, P 10 1]
  output := P 50 1
  recipe := [.twin 2 5, .block 10 5 1]
  valid := by decide +kernel

theorem use_L125 (d : Nat) (x : Int) :
    total x ([M 5 5, P 5 5, P 10 1].map (stretch d)) = read x (stretch d (P 50 1)) := by
  exact useLearned L125 d x

def L126 : Learned where
  input := [M 5 6, P 5 6, P 12 1]
  output := P 60 1
  recipe := [.twin 2 6, .block 12 5 1]
  valid := by decide +kernel

theorem use_L126 (d : Nat) (x : Int) :
    total x ([M 5 6, P 5 6, P 12 1].map (stretch d)) = read x (stretch d (P 60 1)) := by
  exact useLearned L126 d x

def library : List Learned := [L001, L002, L004, L009, L010, L012, L013, L016, L017, L018, L019, L020, L021, L022, L023, L024, L025, L026, L027, L034, L035, L038, L041, L042, L043, L044, L045, L046, L047, L048, L051, L052, L053, L055, L056, L059, L060, L062, L063, L069, L075, L077, L080, L081, L089, L090, L091, L092, L093, L094, L095, L097, L101, L102, L103, L104, L105, L106, L109, L110, L111, L112, L113, L116, L117, L118, L122, L123, L124, L125, L126]

theorem librarySize : library.length = 71 ∧
    (library.filter (fun r => 0 < splits r.recipe)).length = 2 := by decide +kernel

end Series
