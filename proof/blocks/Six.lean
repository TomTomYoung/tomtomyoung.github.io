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
set_option maxHeartbeats 2400000

theorem noEarlier {d u : Nat} {w z : Int} (p : Lead u w) (q : Lead u z) (e : Lead d (w*z)) : u ≤ d := by
  by_cases h : d < u
  · obtain ⟨a,ha⟩ := upper h p
    obtain ⟨b,hb⟩ := upper h q
    obtain ⟨c,hc⟩ := e
    have eq : 1+2*c = 2*(a+b*w) := by
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos (m:=d) (show (0:Int)<2 by decide)))
      rw [ha,hb] at hc
      rw [ha];grind
    omega
  omega

theorem blocks {d u v a b : Nat} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (le : u ≤ v)
    (e : G (2^d) (a*b) = G (2^u) a * G (2^v) b) : d = u ∧ v = u*a := by
  have hab : 2 ≤ a*b := by
    have := Nat.mul_le_mul ha hb;omega
  have l := posLead hu ha
  have r := posLead hv hb
  have h := posLead hd hab
  rw [e] at h
  have low : u ≤ d := by
    by_cases lt : u < v
    · exact Nat.le_of_eq (uniqueLead (combine lt l r) h)
    rw [show v=u by omega] at r e h
    exact noEarlier l r h
  have du : d = u := by
    by_cases lt : u < v
    · exact uniqueLead h (combine lt l r)
    have same : v=u := by omega
    have hi : v < u*a := by
      have h1 := Nat.mul_le_mul_left u ha
      omega
    have less := sumStrict (twoBig hv) (Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) hi) hb
    have strict := Int.mul_lt_mul_of_pos_left less (sumPos (twoBig hu) (show 1 ≤ a by omega))
    have ee := tile (2^u) a b
    rw [← pow_comp] at ee
    by_cases gt : u < d
    · have := sumStrict (twoBig hu) (Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) gt) hab
      omega
    omega
  subst d
  rw [tile,← pow_comp] at e
  have ee := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (sumPos (twoBig hu) (show 1 ≤ a by omega))) e
  have g := posLead (show 1 ≤ u*a by have := Nat.mul_le_mul hu ha; omega) hb
  rw [ee] at g
  exact ⟨rfl,uniqueLead (posLead hv hb) g⟩

theorem quadraticLead {u a b : Nat} (hu : 1 ≤ u) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Lead (u+u) (G (2^u) a * G (-(2^u)) b) := by
  have expand (z : Int) (n : Nat) (h : 3 ≤ n) :
      G z n = 1+z+z*z+z*z*z*G z (n-3) := by
    conv => lhs;rw [show n=n-3+1+1+1 by omega,G,G,G]
    grind
  obtain ⟨k,hk⟩ := evenPow hu
  let y : Int := 2^u
  let A := G y (a-3)
  let B := G (-y) (b-3)
  refine ⟨k*(y + A*(1-y+y*y)-B*G y a),?_⟩
  rw [Int.pow_add]
  change G y a * G (-y) b = 1+y*y*(1+2*(k*(y+A*(1-y+y*y)-B*G y a)))
  have hy : y = 2*k := hk
  rw [expand y a ha,expand (-y) b hb]
  unfold A B
  grind

theorem twin {d u v a b : Nat} (hd : 1 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (odd : b%2=1)
    (e : G (2^d) a = G (2^u) a * G (-(2^v)) b) :
    u=v ∧ ((a=2 ∧ d=u*b) ∨ (a=b ∧ d=u+u)) := by
  have neg (z : Int) : (1+z)*G (-z) b = 1+z^b := by
    have eq := delta (-z) b
    have t : (-z)^b = -(z^b) := by
      rw [show b=2*(b/2)+1 by omega,oddPower]
    rw [t] at eq
    grind
  have strong : 1 < G (-(2^v)) b := by
    have h := neg (2^v)
    have gt := Int.pow_lt_pow_of_lt (twoBig hv) (show 1 < b by omega)
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at gt
    apply Int.lt_of_mul_lt_mul_left (a:=1+(2:Int)^v)
    · rw [Int.mul_one,h];omega
    · have := twoBig hv;omega
  have more := Int.mul_lt_mul_of_pos_left strong (sumPos (twoBig hu) (show 1 ≤ a by omega))
  rw [Int.mul_one,←e] at more
  have gt : u < d := by
    by_cases lt : d < u
    · have := sumStrict (twoBig hd) (Int.pow_lt_pow_of_lt (show (1:Int)<2 by decide) lt) ha
      omega
    by_cases eq : d = u
    · rw [eq] at more;omega
    omega
  have h := posLead hd ha
  rw [e] at h
  have same : u = v := by
    by_cases lt : u < v
    · have := uniqueLead h (combine lt (posLead hu ha) (negLead hv hb));omega
    by_cases lt' : v < u
    · rw [Int.mul_comm] at h
      have := uniqueLead h (combine lt' (negLead hv hb) (posLead hu ha));omega
    omega
  subst v
  refine ⟨rfl,?_⟩
  by_cases short : a=2
  · left
    subst a
    have nn := neg (2^u)
    simp only [G,Int.mul_zero,Int.add_zero,Int.mul_one] at e
    rw [nn,← pow_comp] at e
    exact ⟨rfl,powInject (by decide : (1:Int)<2) (by omega)⟩
  right
  have dd := uniqueLead h (quadraticLead hu (by omega) (show 3 ≤ b by omega))
  subst d
  rw [Int.pow_add] at e
  let y : Int := 2^u
  have large : 1 < y := twoBig hu
  have ha' := bigPow large (show 1 ≤ a by omega)
  have key : 1-y^a*y^a = (1-y^a)*(1+y^b) := by
    calc
      _ = (1-y*y)*G (y*y) a := by rw [delta,pow_times]
      _ = (1-y)*G y a * ((1+y)*G (-y) b) := by
        change G (y*y) a = G y a * G (-y) b at e
        rw [e];grind
      _ = _ := by rw [delta,neg]
  have k : 1+y^a = 1+y^b := by
    apply Int.eq_of_mul_eq_mul_left (show 1-y^a ≠ 0 by omega)
    rw [← key];grind
  exact ⟨powInject large (by omega),rfl⟩
end Series

namespace Series
set_option maxHeartbeats 2000000

def Holds (n d a u b v : Nat) (s t x : Int) : Prop :=
  G (x^d) n = G (s*x^u) a * G (t*x^v) b

def Identity (n d a u b v : Nat) (s t : Int) : Prop :=
  ∀ x : Int, Holds n d a u b v s t x

def Mixed (n d a u b v : Nat) : Prop :=
  n=a ∧ b%2=1 ∧ u=v ∧ ((a=2 ∧ d=u*b) ∨ (a=b ∧ d=u+u))

def Shape (n d a u b v : Nat) (s t : Int) : Prop :=
  (s=1 ∧ t=1 ∧ n=a*b ∧ ((d=u ∧ v=u*a) ∨ (d=v ∧ u=v*b))) ∨
  (s=1 ∧ t= -1 ∧ Mixed n d a u b v) ∨
  (s= -1 ∧ t=1 ∧ Mixed n d b v a u)

theorem atNeg (a : Nat) : G (-1) a = if a%2=1 then 1 else 0 := by
  split
  · rw [show a=2*(a/2)+1 by omega,altOdd]
  · rw [show a=2*(a/2) by omega,altEven]

theorem mixedForward {n d a u b v : Nat} (hn : 2 ≤ n) (hd : 1 ≤ d) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (one : (n:Int) = (a:Int)*G (-1) b)
    (two : G (2^d) n = G (2^u) a * G (-(2^v)) b) : Mixed n d a u b v := by
  rw [atNeg] at one
  split at one
  · rename_i odd
    rw [Int.mul_one,Int.ofNat_inj] at one
    subst n
    exact ⟨rfl,odd,twin hd hu hv ha hb odd two⟩
  · rw [Int.mul_zero] at one;omega

theorem recognize {n d a u b v : Nat} {s t : Int} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ha : 2 ≤ a) (hu : 1 ≤ u) (hb : 2 ≤ b) (hv : 1 ≤ v) (hs : Sign s) (ht : Sign t)
    (one : Holds n d a u b v s t 1) (two : Holds n d a u b v s t 2) :
    Shape n d a u b v s t := by
  simp only [Holds,Int.one_pow,Int.mul_one,atOne] at one
  unfold Holds at two
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · simp only [atOne,← Int.natCast_mul,Int.ofNat_inj] at one
    subst n
    simp only [Int.one_mul] at two
    refine Or.inl ⟨rfl,rfl,rfl,?_⟩
    by_cases le : u ≤ v
    · exact Or.inl (blocks hd hu hv ha hb le two)
    · rw [Nat.mul_comm,Int.mul_comm (G _ a)] at two
      exact Or.inr (blocks hd hv hu hb ha (by omega) two)
  · rw [atOne] at one
    rw [Int.one_mul,Int.neg_one_mul] at two
    exact Or.inr (Or.inl ⟨rfl,rfl,mixedForward hn hd hu hv ha hb one two⟩)
  · rw [atOne,Int.mul_comm] at one
    rw [Int.one_mul,Int.neg_one_mul,Int.mul_comm (G _ a)] at two
    exact Or.inr (Or.inr ⟨rfl,rfl,mixedForward hn hd hv hu hb ha one two⟩)
  · rw [atNeg,atNeg] at one
    split at one <;> split at one <;> simp at one <;> omega

theorem mixedBack {n d a u b v : Nat} (ok : Mixed n d a u b v) (x : Int) :
    G (x^d) n = G (x^u) a * G (-(x^v)) b := by
  rcases ok with ⟨rfl,odd,rfl,short|long⟩
  · rcases short with ⟨rfl,rfl⟩
    rw [pow_comp,show b=2*(b/2)+1 by omega,alternate]
  · rcases long with ⟨rfl,rfl⟩
    rw [Int.pow_add,show n=2*(n/2)+1 by omega,oddProduct]

theorem construct {n d a u b v : Nat} {s t : Int} (h : Shape n d a u b v s t) :
    Identity n d a u b v s t := by
  intro x;unfold Holds
  rcases h with ⟨rfl,rfl,rfl,h|h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · rcases h with ⟨rfl,rfl⟩
    rw [Int.one_mul,Int.one_mul,tile,pow_comp]
  · rcases h with ⟨rfl,rfl⟩
    rw [Int.one_mul,Int.one_mul,Nat.mul_comm,tile,pow_comp,Int.mul_comm (G _ b)]
  · rw [Int.one_mul,Int.neg_one_mul]
    exact mixedBack h x
  · rw [Int.one_mul,Int.neg_one_mul,Int.mul_comm (G _ a)]
    exact mixedBack h x

theorem twoPoints {n d a u b v : Nat} {s t : Int} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ha : 2 ≤ a) (hu : 1 ≤ u) (hb : 2 ≤ b) (hv : 1 ≤ v) (hs : Sign s) (ht : Sign t) :
    Identity n d a u b v s t ↔ (Holds n d a u b v s t 1 ∧ Holds n d a u b v s t 2) := by
  exact ⟨fun e => ⟨e 1,e 2⟩, fun h => construct (recognize hn hd ha hu hb hv hs ht h.1 h.2)⟩

theorem classification {n d a u b v : Nat} {s t : Int} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ha : 2 ≤ a) (hu : 1 ≤ u) (hb : 2 ≤ b) (hv : 1 ≤ v) (hs : Sign s) (ht : Sign t) :
    Identity n d a u b v s t ↔ Shape n d a u b v s t := by
  exact ⟨fun e => recognize hn hd ha hu hb hv hs ht (e 1) (e 2),construct⟩
end Series

namespace Series

instance holdsDec (n d a u b v : Nat) (s t x : Int) : Decidable (Holds n d a u b v s t x) := by
  unfold Holds;infer_instance

instance shapeDec (n d a u b v : Nat) (s t : Int) : Decidable (Shape n d a u b v s t) := by
  unfold Shape Mixed;infer_instance

def select (n d a u b v : Nat) (s t : Int) : Nat :=
  if Holds n d a u b v s t 1 then
    if Shape n d a u b v s t then 0 else 2
  else 1

def Answer (n d a u b v : Nat) (s t : Int) (c : Nat) : Prop :=
  if c=0 then Identity n d a u b v s t
  else (c=1 ∨ c=2) ∧ ¬ Holds n d a u b v s t (c : Int)

theorem guardCorrect {n d a u b v : Nat} {s t : Int} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (ha : 2 ≤ a) (hu : 1 ≤ u) (hb : 2 ≤ b) (hv : 1 ≤ v) (hs : Sign s) (ht : Sign t) :
    Answer n d a u b v s t (select n d a u b v s t) := by
  unfold select
  split
  · rename_i one
    split
    · rename_i yes
      exact construct yes
    · rename_i no
      change (2=1 ∨ 2=2) ∧ ¬ Holds n d a u b v s t 2
      exact ⟨Or.inr rfl,fun two => no (recognize hn hd ha hu hb hv hs ht one two)⟩
  · rename_i no
    change (1=1 ∨ 1=2) ∧ ¬ Holds n d a u b v s t 1
    exact ⟨Or.inl rfl,no⟩

theorem needSecond : Holds 6 1 2 1 3 3 1 1 1 ∧ ¬ Holds 6 1 2 1 3 3 1 1 2 := by
  decide +kernel
theorem needFirst : Holds 2 3 2 1 2 1 1 1 2 ∧ ¬ Holds 2 3 2 1 2 1 1 1 1 := by
  decide +kernel
end Series

namespace Series
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem myCase : Identity 6 1 2 1 3 2 (1) (1) := by
  apply construct
  decide +kernel
end Series
