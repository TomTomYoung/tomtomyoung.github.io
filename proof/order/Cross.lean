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
set_option maxHeartbeats 1200000

def twists (x : Int) (m : Nat) : Nat → Int
  | 0 => 1
  | k+1 => G (-x) (2*m+1) * twists (x*x) m k

theorem tower (x : Int) (m k : Nat) :
    G x (2^k) * twists x m k = G (x^(2*m+1)) (2^k) := by
  induction k generalizing x with
  | zero => simp [G,twists]
  | succ k ih =>
    rw [show (2:Nat)^(k+1) = 2*2^k by rw [Nat.pow_succ,Nat.mul_comm],twists,
        tile x 2,tile (x^(2*m+1)) 2]
    have sq (z : Int) : z^2=z*z := by simp [Int.pow_succ]
    rw [sq x,sq (x^(2*m+1)),← pow_times,← ih (x*x),alternate]
    ac_rfl

theorem cross (x : Int) (i j : Nat) :
    G x (2*i+1) * G (x^(2*i+1)) (2*j+1) *
    (G (-x) (2*j+1) * G (-(x^(2*j+1))) (2*i+1)) =
    G (x*x) ((2*i+1)*(2*j+1)) := by
  rw [← tile,← negativeTile,Nat.mul_comm (2*j+1)]
  have odd : (2*i+1)*(2*j+1) = 2*(2*i*j+i+j)+1 := by grind
  rw [odd,oddProduct]

theorem three (x : Int) :
    G (-x) 3 * G (-(x^2)) 3 * G x 4 = G (x^3) 4 := by
  have h := tower x 1 2
  simp only [twists,Int.mul_one] at h
  rw [show x^2=x*x by simp [Int.pow_succ],Int.mul_comm _ (G x 4)]
  exact h
end Series

namespace Series
open Atom
set_option maxHeartbeats 1200000

theorem missingPair (n d b u : Nat) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hb : 2 ≤ b) (hu : 1 ≤ u) : ¬ Identity n d 4 1 b u 1 (-1) := by
  intro p
  have h := (classification hn hd (by decide) (by decide) hb hu (Or.inl rfl) (Or.inr rfl)).mp p
  unfold Shape Mixed at h
  omega

theorem missingNegatives (n d b : Nat) (hn : 2 ≤ n) (hd : 1 ≤ d) (hb : 2 ≤ b) :
    ¬ Identity n d b 1 b 2 (-1) (-1) := by
  intro p
  have h := (classification hn hd hb (by decide) hb (by decide) (Or.inr rfl) (Or.inr rfl)).mp p
  unfold Shape at h
  omega

def example47 := [M 3 1,M 3 2,P 4 1]

theorem needSplit (r : Move) (h : ∀ a ∈ lhs r, a ∈ example47) : extra r = 1 := by
  cases r with
  | split => rfl
  | block a b d =>
    have f := h (P a d) (by simp [lhs])
    have g := h (P b (d*a)) (by simp [lhs])
    simp [example47] at f g
    obtain ⟨rfl,rfl⟩ := f
    simp at g
  | alt k d =>
    have f := h (P 2 d) (by simp [lhs])
    simp [example47] at f
  | twin k d =>
    have f := h (P (2*k+1) d) (by simp [lhs])
    simp [example47] at f
    omega
  | neg i j d =>
    have f := h (M (2*i+1) d) (by simp [lhs])
    have g := h (M (2*j+1) (d*(2*i+1))) (by simp [lhs])
    simp [example47] at f g
    have e : 2*i+1=3 := by omega
    rw [e] at g
    omega

theorem minFour (p : List Move) (ok : checkPlan (P 4 3) example47 p = true) : 4 ≤ p.length := by
  have size := (planSound _ _ _ ok).2
  have cnt : example47.length = 3 := rfl
  cases p with
  | nil => simp [example47,splits] at size
  | cons r rs =>
    rw [checkPlan,Bool.and_eq_true,List.isPerm_iff] at ok
    have s := needSplit r (fun a ha => ok.1.mem_iff.mpr (List.mem_append.mpr (Or.inl ha)))
    rw [splits,s] at size
    omega

theorem fourWorks :
    checkPlan (P 4 3) example47 [.split 2 2 1,.alt 1 1,.alt 1 2,.block 2 2 3] = true := by
  decide +kernel
end Series

namespace Series
set_option maxHeartbeats 1600000

-- Integer coefficients, starting with the constant coefficient.
def seriesPoly (q : Poly) : Nat → Poly
  | 0 => []
  | n+1 => plus [1] (mul q (seriesPoly q n))

theorem evalSeries (q : Poly) (n : Nat) (x : Int) :
    val x (seriesPoly q n) = G (val x q) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seriesPoly,val_plus,val_mul,ih,G]
    simp [val]

def coefficients : Atom → Poly
  | .P n d => seriesPoly (List.replicate d 0 ++ [1]) n
  | .M n d => seriesPoly (List.replicate d 0 ++ [-1]) n

theorem evalAtom (x : Int) (f : Atom) : val x (coefficients f) = read x f := by
  cases f <;> simp only [coefficients,evalSeries,pad,read] <;> simp [val]

def difference (xs : List Atom) (goal : Atom) : Poly :=
  plus (product (xs.map coefficients)) ((coefficients goal).map (fun c => (-1:Int)*c))

theorem evalDiff (x : Int) (xs : List Atom) (goal : Atom) :
    val x (difference xs goal) = total x xs - read x goal := by
  rw [difference,val_plus,val_many,val_scale,evalAtom,List.map_map]
  simp [Function.comp_def,evalAtom,total,Int.sub_eq_add_neg]

def height : Poly → Int
  | [] => 0
  | c::cs => max (max c (-c)) (height cs)

theorem zeroDigits (p : Poly) (b : Int) (big : height p < b)
    (zero : val b p = 0) (x : Int) : val x p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    rw [height] at big
    rw [val] at zero
    have hp : 0 ≤ b := by omega
    have hv : val b cs = 0 := by
      by_cases more : 1 ≤ val b cs
      · have := Int.mul_le_mul_of_nonneg_left more hp
        rw [Int.mul_one] at this;omega
      by_cases less : val b cs ≤ -1
      · have := Int.mul_le_mul_of_nonneg_left less hp
        simp only [Int.mul_neg_one] at this;omega
      omega
    rw [val,ih (by omega) hv,Int.mul_zero]
    rw [hv,Int.mul_zero] at zero
    omega

def probe (xs : List Atom) (goal : Atom) : Int := height (difference xs goal)+2

theorem oneTest (xs : List Atom) (goal : Atom) :
    (∀ x : Int, total x xs = read x goal) ↔
    total (probe xs goal) xs = read (probe xs goal) goal := by
  refine ⟨fun h => h _,?_⟩
  intro eq x
  have h := zeroDigits (difference xs goal) (probe xs goal) (by unfold probe;omega)
    (by rw [evalDiff,eq];omega) x
  rw [evalDiff] at h
  omega
end Series

namespace Series
open Atom
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem myCase (x : Int) : total x [P 3 1, M 3 5, M 5 1, P 5 3] = read x (P 15 2) := by
  exact (planSound (P 15 2) [P 3 1, M 3 5, M 5 1, P 5 3]
    [.block 3 5 1, .neg 2 1 1, .twin 7 1] (by decide +kernel)).1 x
end Series
