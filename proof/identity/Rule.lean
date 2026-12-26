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
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem inferred (n u v : Nat) (s t : Int) (hn : 2 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Sign s) (ht : Sign t) :
    Match n u v s t ↔ n % 2 = 1 ∧ u = v ∧ s = -t := by
  constructor
  · exact fun h => necessary n u v s t hn hu hv hs ht (h 1) (h 2)
  · exact sufficient n u v s t hs

theorem outside (x : Int) : G (x^22) 101 = G (x^11) 101 * G (-(x^11)) 101 := by
  have r := (inferred 101 11 11 1 (-1) (by decide) (by decide) (by decide)
    (Or.inl rfl) (Or.inr rfl)).mpr (by decide)
  simpa only [At,Int.one_mul,Int.neg_one_mul] using r x
end Series

namespace Series

-- 0 proves the identity. A positive answer is an explicit witness to failure.
def route (n u v : Nat) (s t : Int) : Nat :=
  if n % 2 = 1 ∧ s = -t then (if u = v then 0 else 2) else 1

def Result (n u v : Nat) (s t : Int) (r : Nat) : Prop :=
  if r = 0 then Match n u v s t
  else (r = 1 ∨ r = 2) ∧ ¬ At n u v s t (r : Int)

theorem routeCorrect (n u v : Nat) (s t : Int) (hn : 2 ≤ n) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : Sign s) (ht : Sign t) :
    Result n u v s t (route n u v s t) := by
  unfold route
  split
  · rename_i ok
    split
    · rename_i same
      exact (inferred n u v s t hn hu hv hs ht).mpr ⟨ok.1,same,ok.2⟩
    · rename_i ne
      change (2 = 1 ∨ 2 = 2) ∧ ¬ At n u v s t 2
      refine ⟨Or.inr rfl,fun h => ?_⟩
      rcases Nat.lt_or_gt_of_ne ne with lt|gt
      · exact gap hn hu lt hs h
      · exact gap hn hv gt ht (swapAt h)
  · rename_i fail
    change (1 = 1 ∨ 1 = 2) ∧ ¬ At n u v s t 1
    refine ⟨Or.inl rfl,fun h => ?_⟩
    simp only [At,Int.one_pow,Int.mul_one,atOne] at h
    exact fail (sizeSigns hn hs ht h)
end Series
