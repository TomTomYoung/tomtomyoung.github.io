import Std
namespace AutoSum

def Factors (v : Nat) : Prop := ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ v = a*b
def geo (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + x * geo x k

end AutoSum

namespace AutoSum

def Route (d m r : Nat) : Prop :=
  ∀ x k : Nat, 2 ≤ x → Factors (geo (x^d) (r + m*k))

theorem geo_plus (x n m : Nat) :
    geo x (n+m) = geo x n + x^n * geo x m := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [Nat.succ_add,geo,ih,geo,Nat.pow_succ]
    grind only

theorem geo_times (x n m : Nat) :
    geo x (n*m) = geo x n * geo (x^n) m := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm,geo_plus,ih,geo]
    grind only

theorem geo_gcd (x n m : Nat) :
    (geo x n).gcd (geo x m) = geo x (n.gcd m) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn,geo]
    have red : (geo x n).gcd (geo x m) = (geo x n).gcd (geo x (m%n)) := by
      conv => lhs; arg 2; rw [← Nat.mod_add_div m n,geo_plus,geo_times]
      rw [← Nat.mul_assoc,Nat.mul_comm (x^(m%n)),Nat.mul_assoc,Nat.gcd_add_mul_left_right]
    rw [red,Nat.gcd_comm,ih (m%n) (Nat.mod_lt _ (by omega)),← Nat.gcd_rec]

theorem geo_pos (x n : Nat) (hn : 1 ≤ n) : 1 ≤ geo x n := by
  cases n with
  | zero => omega
  | succ n => rw [geo]; omega

theorem geo_two (x n : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n) : 2 ≤ geo x n := by
  cases n with
  | zero => omega
  | succ n =>
    have := Nat.mul_le_mul hx (geo_pos x n (by omega))
    rw [geo]; omega

theorem geo_grows (x y n : Nat) (h : x < y) (hn : 2 ≤ n) : geo x n < geo y n := by
  have mono (m : Nat) : geo x m ≤ geo y m := by
    induction m with
    | zero => simp [geo]
    | succ m ih =>
      have := Nat.mul_le_mul (Nat.le_of_lt h) ih
      rw [geo,geo]; omega
  cases n with
  | zero => omega
  | succ n =>
    have h₁ := Nat.mul_lt_mul_of_pos_right h (geo_pos x n (by omega))
    have h₂ := Nat.mul_le_mul_left y (mono n)
    rw [geo,geo]; omega

@[simp] def product : List Nat → Nat
  | [] => 1
  | a :: xs => a * product xs

theorem app (xs ys : List Nat) : product (xs ++ ys) = product xs * product ys := by
  induction xs with
  | nil => simp
  | cons a xs h => simp [h,Nat.mul_assoc]

-- A list of exactly h factors, each at least two. Repetitions are allowed.
def Pieces (h v : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = h ∧ (∀ a ∈ xs, 2 ≤ a) ∧ v = product xs

theorem single (v : Nat) (hv : 2 ≤ v) : Pieces 1 v := by
  exact ⟨[v],rfl,by simpa using hv,by simp⟩

theorem join {a b h j v : Nat} (e : v = a*b) (ha : Pieces h a) (hb : Pieces j b) :
    Pieces (h+j) v := by
  obtain ⟨xs,lx,px,ex⟩ := ha
  obtain ⟨ys,ly,py,ey⟩ := hb
  refine ⟨xs ++ ys,by simp [lx,ly],?_,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact px t h
    · exact py t h
  · rw [app,← ex,← ey,e]

theorem extend {a b h : Nat} (ha : Pieces h a) (hd : a ∣ b) (lt : a < b) :
    Pieces (h+1) b := by
  obtain ⟨c,hc⟩ := hd
  apply join hc ha
  apply single
  by_cases le : c ≤ 1
  · have := Nat.mul_le_mul_left a le
    omega
  · omega

theorem pair {v : Nat} (h : Pieces 2 v) : Factors v := by
  obtain ⟨xs,hl,hg,he⟩ := h
  match xs with
  | [a,b] => exact ⟨a,b,hg a (by simp),hg b (by simp),by simpa using he⟩
  | [] | [_] | _::_::_::_ => simp at hl

theorem copOfRem (n p : Nat) (hp : 2 ≤ p)
    (test : (List.range p).all (fun i => decide (i < 2 ∨ p % i ≠ 0)) = true)
    (no : n % p ≠ 0) : n.Coprime p := by
  let g := n.gcd p
  have hg : g ∣ p := Nat.gcd_dvd_right _ _
  have ht : g ∣ n := Nat.gcd_dvd_left _ _
  have pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have lt : g < p := by
    have le := Nat.le_of_dvd (by omega) hg
    have ne : g ≠ p := by
      intro e
      rw [e] at ht
      exact no (Nat.mod_eq_zero_of_dvd ht)
    omega
  have t := of_decide_eq_true (List.all_eq_true.mp test g (List.mem_range.mpr lt))
  have hz := Nat.mod_eq_zero_of_dvd hg
  change g = 1
  omega

end AutoSum

namespace AutoSum
theorem nontrivial {v h : Nat} (hc : 2 ≤ h) (hv : Pieces h v) : Factors v := by
  have aux (ys : List Nat) (hs : ∀ a ∈ ys, 2 ≤ a) : 1 ≤ product ys := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have hh := Nat.mul_le_mul (hs a (by simp)) (ih (fun t ht => hs t (by simp [ht])))
      rw [product]
      omega
  obtain ⟨xs,hl,hs,hp⟩ := hv
  match xs with
  | [] | [_] => simp at hl; omega
  | a :: b :: ys =>
    have hb := Nat.mul_le_mul (hs b (by simp)) (aux ys (fun t ht => hs t (by simp [ht])))
    exact ⟨a,b * product ys,hs a (by simp),by omega,hp⟩
end AutoSum

namespace AutoSum
namespace Evidence

theorem fewer (f : Nat → Nat) (n : Nat) (l : List Nat)
    (inside : ∀ i, i < n → f i ∈ l)
    (distinct : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := inside n (by omega)
    have hn' := List.length_erase_of_mem hn
    have hpos : 0 < l.length := List.length_pos_of_mem hn
    have h := ih (l.erase (f n)) (fun i hi =>
      (List.mem_erase_of_ne (distinct i n hi (by omega))).mpr (inside i (by omega)))
      (fun i j hij hj => distinct i j hij (by omega))
    omega

theorem first (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ d, d ≤ n ∧ P d ∧ ∀ j, j < d → ¬ P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases t : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,pj⟩ := t
      obtain ⟨d,hd,pd,small⟩ := ih j hj pj
      exact ⟨d,by omega,pd,small⟩
    · exact ⟨n,by omega,h,fun j hj pj => t ⟨j,hj,pj⟩⟩

theorem shiftPow (a u k i : Nat) (h : a^k % u = 1) :
    a^(k+i) % u = a^i % u := by
  rw [Nat.pow_add, ← Nat.mod_mul_mod, h, Nat.one_mul]

theorem period (a u F : Nat) (hu : 2 ≤ u) (hf : 0 < F)
    (h : a^F % u = 1) :
    ∃ d, 0 < d ∧ d ≤ u ∧ d ∣ F ∧ a^d % u = 1 := by
  obtain ⟨d,_,⟨hd,hp⟩,mini⟩ := first (fun k => 0 < k ∧ a^k % u = 1) F ⟨hf,h⟩
  have repeatD (l : Nat) : a^(d*l) % u = 1 := by
    induction l with
    | zero => simp only [Nat.mul_zero,Nat.pow_zero,Nat.mod_eq_of_lt (show 1 < u by omega)]
    | succ l ih => rw [Nat.mul_succ,Nat.add_comm,shiftPow _ _ _ _ hp,ih]
  have dvd : d ∣ F := by
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction
    intro hn
    apply mini (F%d) (Nat.mod_lt F hd)
    refine ⟨by omega,?_⟩
    rw [← shiftPow _ _ _ _ (repeatD (F/d)),Nat.add_comm,Nat.mod_add_div,h]
  have bound := fewer (fun i => a^i % u) d (List.range u)
    (fun i _ => List.mem_range.mpr (Nat.mod_lt _ (by omega))) (by
      intro i j hij hj eq
      apply mini (j-i) (by omega)
      refine ⟨by omega,?_⟩
      change a^i % u = a^j % u at eq
      rw [← shiftPow a u d _ hp,show d+(j-i)=j+(d-i) by omega,Nat.pow_add,
          ← Nat.mod_mul_mod,← eq,Nat.mod_mul_mod,← Nat.pow_add,
          show i+(d-i)=d by omega,hp])
  rw [List.length_range] at bound
  exact ⟨d,hd,bound,dvd,hp⟩

def small (p : Nat) : Bool :=
  (List.range p).all fun i => decide (i < 2 ∨ p % i ≠ 0)

theorem cop (t p : Nat) (hp : 2 ≤ p) (hs : small p = true)
    (hn : ¬ p ∣ t) : t.Coprime p := by
  let g := t.gcd p
  have hg : g ∣ p := Nat.gcd_dvd_right _ _
  have gt : g ∣ t := Nat.gcd_dvd_left _ _
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have lt : g < p := by
    have hle := Nat.le_of_dvd (by omega) hg
    apply Classical.byContradiction
    intro h
    rw [show g = p by omega] at gt
    exact hn gt
  have h := of_decide_eq_true (List.all_eq_true.mp hs g (List.mem_range.mpr lt))
  have h0 := Nat.mod_eq_zero_of_dvd hg
  change g = 1
  omega

def remPower (a n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | i+1, e =>
      let z := remPower a n i (e/2)
      (z * z * (if e % 2 = 0 then 1 else a)) % n

theorem calc_eq (a n i e : Nat) (hn : 2 ≤ n) (he : e < 2^i) :
    remPower a n i e = a^e % n := by
  induction i generalizing e with
  | zero =>
    rw [Nat.pow_zero] at he
    rw [remPower,show e=0 by omega,Nat.pow_zero,Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    rw [Nat.pow_succ] at he
    simp only [remPower, ih (e/2) (by omega)]
    have aux (v : Nat) : (v%n * (v%n)) % n = (v*v)%n := by rw [Nat.mod_mul_mod,Nat.mul_mod_mod]
    rw [← Nat.mod_mul_mod (a^(e/2)%n * (a^(e/2)%n)),aux,Nat.mod_mul_mod,← Nat.pow_add]
    split
    · rw [Nat.mul_one,show e/2 + e/2 = e by omega]
    · rw [← Nat.pow_succ,show (e/2 + e/2).succ = e by omega]

theorem avoid (a n F d t u p : Nat) (hn : 2 ≤ n) (hu : 2 ≤ u)
    (dvd : u ∣ n) (prod : F = d*t) (per : a^d % u = 1)
    (hp : 2 ≤ p) (hs : small p = true)
    (he : F/p < 2^48)
    (hc : (remPower a n 48 (F/p) - 1).Coprime n) : t.Coprime p := by
  apply cop t p hp hs
  intro bad
  have hd : d ∣ F/p := by
    obtain ⟨b,hb⟩ := bad
    rw [prod,hb,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.dvd_mul_right _ _
  have pow1 : a^(F/p) % u = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.pow_mul,Nat.pow_mod _ k,per,Nat.one_pow,Nat.mod_eq_of_lt (by omega)]
  let v := remPower a n 48 (F/p)
  have hv : v % u = 1 := by
    unfold v
    rw [calc_eq _ _ _ _ hn he,Nat.mod_mod_of_dvd _ dvd,pow1]
  have hdiv : u ∣ v-1 := by
    exact ⟨v/u,by have := Nat.mod_add_div v u; omega⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by omega) hdiv dvd hc

theorem sufficient (n F a : Nat) (hn : 2 ≤ n) (hf : 0 < F) (smallF : F < 2^48)
    (sq : n < F*F) (eq : remPower a n 48 F = 1)
    (steps : ∀ d t u, 2 ≤ u → u ∣ n → F = d*t → a^d % u = 1 → t.Coprime F) :
    ¬ Factors n := by
  have bound (u : Nat) (hu : 2 ≤ u) (dvd : u ∣ n) : F ≤ u := by
    have hpow : a^F % u = 1 := by
      rw [calc_eq _ _ _ _ hn smallF] at eq
      rw [← Nat.mod_mod_of_dvd _ dvd,eq,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨d,_,le,⟨t,prod⟩,per⟩ := period a u F hu hf hpow
    have hcop := steps d t u hu dvd prod per
    have ht := hcop.eq_one_of_dvd (by rw [prod];exact Nat.dvd_mul_left _ _)
    rw [ht,Nat.mul_one] at prod
    omega
  rintro ⟨x,y,hx,hy,h⟩
  have hxy := Nat.mul_le_mul (bound x hx (by rw [h];exact Nat.dvd_mul_right _ _))
    (bound y hy (by rw [h];exact Nat.dvd_mul_left _ _))
  omega
end Evidence
end AutoSum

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

namespace AutoSum

def shortCheck (p b : Nat) : Bool :=
  ((List.range (b+1)).all fun i => decide (i < 2 ∨ p ≤ i ∨ p % i ≠ 0))

theorem checkToSmall (p b : Nat) (hp : 2 ≤ p) (cap : p ≤ (b+1)*(b+1)-1)
    (checked : shortCheck p b = true) : Evidence.small p = true := by
  have no (a : Nat) (ha : 2 ≤ a) (hlt : a < p) (dv : a ∣ p) : b < a := by
    by_cases hb : a ≤ b
    · have t := of_decide_eq_true (List.all_eq_true.mp checked a (List.mem_range.mpr (by omega)))
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    · omega
  apply List.all_eq_true.mpr
  intro i mem
  have lt := List.mem_range.mp mem
  apply decide_eq_true
  by_cases hi : i < 2
  · exact Or.inl hi
  right
  intro div
  have dvd := Nat.dvd_of_mod_eq_zero div
  obtain ⟨j,e⟩ := dvd
  have hj : 2 ≤ j := by
    by_cases le : j ≤ 1
    · have := Nat.mul_le_mul_left i le
      omega
    · omega
  have lj : j < p := by
    have := Nat.mul_le_mul_right j (show 2 ≤ i by omega)
    omega
  have bi := no i (by omega) lt ⟨j,e⟩
  have bj := no j hj lj ⟨i,by rw [e,Nat.mul_comm]⟩
  have : (b+1)*(b+1) ≤ i*j := Nat.mul_le_mul bi bj
  omega

end AutoSum

namespace AutoSum

theorem checked (p : Nat) (cert : ¬ Factors p) : Evidence.small p = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  apply decide_eq_true
  by_cases low : i < 2
  · exact Or.inl low
  right
  intro h
  obtain ⟨j,e⟩ := Nat.dvd_of_mod_eq_zero h
  apply cert
  refine ⟨i,j,by omega,?_,e⟩
  by_cases h : j ≤ 1
  · have := Nat.mul_le_mul_left i h
    omega
  · omega

namespace Evidence
theorem byOrder (b : Nat) (a n F d t u p : Nat) (hn : 2 ≤ n) (hu : 2 ≤ u)
    (dvd : u ∣ n) (prod : F = d*t) (per : a^d % u = 1)
    (hp : 2 ≤ p) (hs : small p = true)
    (he : F/p < 2^b)
    (hc : (remPower a n b (F/p) - 1).Coprime n) : t.Coprime p := by
  apply cop t p hp hs
  intro bad
  have hd : d ∣ F/p := by
    obtain ⟨k,hb⟩ := bad
    rw [prod,hb,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.dvd_mul_right _ _
  have pow1 : a^(F/p) % u = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.pow_mul,Nat.pow_mod _ k,per,Nat.one_pow,Nat.mod_eq_of_lt (by omega)]
  let v := remPower a n b (F/p)
  have hv : v % u = 1 := by
    unfold v
    rw [calc_eq _ _ _ _ hn he,Nat.mod_mod_of_dvd _ dvd,pow1]
  have hdiv : u ∣ v-1 := by
    exact ⟨v/u,by have := Nat.mod_add_div v u; omega⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by omega) hdiv dvd hc

theorem bySize (b : Nat) (n F a : Nat) (hn : 2 ≤ n) (hf : 0 < F) (smallF : F < 2^b)
    (sq : n < F*F) (eq : remPower a n b F = 1)
    (steps : ∀ d t u, 2 ≤ u → u ∣ n → F = d*t → a^d % u = 1 → t.Coprime F) :
    ¬ Factors n := by
  have bound (u : Nat) (hu : 2 ≤ u) (dvd : u ∣ n) : F ≤ u := by
    have hpow : a^F % u = 1 := by
      rw [calc_eq _ _ _ _ hn smallF] at eq
      rw [← Nat.mod_mod_of_dvd _ dvd,eq,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨d,_,le,⟨t,prod⟩,per⟩ := period a u F hu hf hpow
    have hcop := steps d t u hu dvd prod per
    have ht := hcop.eq_one_of_dvd (by rw [prod];exact Nat.dvd_mul_left _ _)
    rw [ht,Nat.mul_one] at prod
    omega
  rintro ⟨x,y,hx,hy,h⟩
  have hxy := Nat.mul_le_mul (bound x hx (by rw [h];exact Nat.dvd_mul_right _ _))
    (bound y hy (by rw [h];exact Nat.dvd_mul_left _ _))
  omega
end Evidence
end AutoSum

namespace AutoSum
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

theorem g6_3_3p1 : ¬ Factors 191102989824001 := by
  apply Evidence.bySize 28 191102989824001 262656000 37818077663666 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro d t u hu dvd he per
  have h2 := Evidence.byOrder 28 37818077663666 191102989824001 262656000 d t u 2 (by decide) hu dvd he per
    (by decide) (checkToSmall 2 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h3 := Evidence.byOrder 28 37818077663666 191102989824001 262656000 d t u 3 (by decide) hu dvd he per
    (by decide) (checkToSmall 3 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h5 := Evidence.byOrder 28 37818077663666 191102989824001 262656000 d t u 5 (by decide) hu dvd he per
    (by decide) (checkToSmall 5 2 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h19 := Evidence.byOrder 28 37818077663666 191102989824001 262656000 d t u 19 (by decide) hu dvd he per
    (by decide) (checkToSmall 19 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  change t.Coprime (2^12 * 3^3 * 5^3 * 19^1)
  exact ((((h2.pow_right 12).mul_right (h3.pow_right 3)).mul_right (h5.pow_right 3)).mul_right (h19.pow_right 1))

theorem g6_3_3p2 : ¬ Factors 191102962176001 := by
  apply Evidence.bySize 24 191102962176001 13824000 57380595794126 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro d t u hu dvd he per
  have h2 := Evidence.byOrder 24 57380595794126 191102962176001 13824000 d t u 2 (by decide) hu dvd he per
    (by decide) (checkToSmall 2 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h3 := Evidence.byOrder 24 57380595794126 191102962176001 13824000 d t u 3 (by decide) hu dvd he per
    (by decide) (checkToSmall 3 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h5 := Evidence.byOrder 24 57380595794126 191102962176001 13824000 d t u 5 (by decide) hu dvd he per
    (by decide) (checkToSmall 5 2 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  change t.Coprime (2^12 * 3^3 * 5^3)
  exact (((h2.pow_right 12).mul_right (h3.pow_right 3)).mul_right (h5.pow_right 3))

theorem g6_3_3 : ¬ Pieces 3 (geo (240^6) 3) := by
  refine tooFew [191102989824001, 191102962176001] 3 _ ?_ (by decide +kernel) (by decide)
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checked _ g6_3_3p1⟩, ⟨by decide,checked _ g6_3_3p2⟩⟩
end AutoSum

namespace AutoSum
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

abbrev Three := Nat × Nat × Nat

def checkTriples (x : Nat) : List Three → Bool
  | [] => true
  | (b,c,d)::rest =>
    decide (2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d ∧ geo (x^6) 3 = b*c*d) && checkTriples (x+1) rest

theorem coverTriples (l : List Three) (start x : Nat)
    (good : checkTriples start l = true)
    (lo : start ≤ x) (hi : x < start + l.length) : Pieces 3 (geo (x^6) 3) := by
  induction l generalizing start with
  | nil => simp at hi; omega
  | cons item rest ih =>
    obtain ⟨b,c,d⟩ := item
    rw [checkTriples,Bool.and_eq_true] at good
    rw [List.length_cons] at hi
    by_cases same : start = x
    · subst start
      obtain ⟨hb,hc,hd,e⟩ := of_decide_eq_true good.1
      refine ⟨[b,c,d],rfl,?_,?_⟩
      · intro a mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl <;> assumption
      · simpa [product,Nat.mul_assoc] using e
    · exact ih (start+1) good.2 (by omega) (by omega)

def earlier : List Three := [
  (73,3,19),
  (757,19,37),
  (4033,3,1387),
  (15751,3,5167),
  (46441,19,2467),
  (117307,3,39331),
  (262657,3,87211),
  (530713,19,28009),
  (999001,3,333667),
  (1772893,3,590077),
  (2984257,37,80749),
  (4824613,3,1609669),
  (7532281,3,2508931),
  (11394001,19,599329),
  (16773121,3,5593771),
  (24142483,3,8044219),
  (34018057,73,465841),
  (47039023,3,15684247),
  (64008001,3,21330667),
  (85775383,19,4513519),
  (113369257,3,37796851),
  (148048057,3,49341241),
  (191089153,19,10058779),
  (244125001,3,81385417),
  (308933353,3,102966067),
  (387400807,109,3554497),
  (481868353,3,160637419),
  (594847711,3,198266311),
  (729027001,37,19701973),
  (887473891,3,295844491),
  (1073774593,3,357903019),
  (1291503907,19,67970107),
  (1544765113,3,514947907),
  (1838308501,3,612740917),
  (2176735681,19,114569947),
  (2565675757,3,855259021),
  (3010991257,3,1003627171),
  (3518684443,181,19440901),
  (4095936001,3,1365354667),
  (4750173163,3,1583345107),
  (5488957657,19,288900307),
  (6321283543,3,2107147519),
  (7256399041,3,2418742891),
  (8303856751,7309,1136089),
  (9474199561,3,3158131411),
  (10779319153,3,3593037169),
  (12230701057,19,643709467),
  (13841169553,3,4613801617),
  (15625125001,3,5208291667),
  (17596420453,19,926113429),
  (19770469057,3,6590250091),
  (22164510007,3,7388070751),
  (24794753833,19,1305003619),
  (27680474251,3,9226935667),
  (30841155073,3,10280267947),
  (34296632443,73,469811809),
  (38068497433,3,12689629219),
  (42180739021,3,14060109421),
  (46656216001,19,2455567579),
  (51520147381,3,17173533781),
  (56800473913,3,18933332419),
  (62523252163,19,3290723803),
  (68719214593,3,22906579627),
  (75419165251,3,25139538667),
  (82653662521,19,4350223027),
  (90458081407,3,30152894311),
  (98867797057,3,32955722731),
  (107918491591,73,1478326501),
  (117648657001,3,39216447667),
  (128100641833,3,42699975337),
  (139314442753,19,7332299803),
  (151333837273,3,50444871769),
  (164206895401,3,54735361651),
  (177978093751,73,2438067637),
  (192699489601,3,64233455851),
  (208422836623,3,69473974519),
  (225200075257,19,11852585587),
  (243086962483,3,81029316187),
  (262144512001,3,87381162667),
  (282429005041,19,14864740417),
  (304006120057,3,101335740931),
  (326940945157,3,108979933861),
  (351297438913,379,926909299),
  (377148901501,3,125716709917),
  (404567871193,3,134855533027),
  (433626859513,1009,429757723),
  (464403405313,3,154801589419),
  (496981995931,3,165660195331),
  (531441729001,19,27970540579),
  (567868498471,3,189290001871),
  (606355780033,3,202118074219),
  (646989379093,19,34052157253),
  (689868950473,3,229956870547),
  (735092748001,3,245030344417),
  (782756904961,25867,30260899),
  (832971092257,3,277657639201),
  (885843322057,3,295280479891),
  (941479179103,19,49551637879),
  (999999000001,3,333333666667),
  (1061521180903,3,353839706767),
  (1126163480473,37,30436793461),
  (1194051203803,3,398017796419),
  (1265320143361,3,421772631211),
  (1340096798251,19,70531288579),
  (1418517921241,3,472840101091),
  (1500731576893,3,500243042269),
  (1586875582657,19,83519634907),
  (1677098815813,3,559033801957),
  (1771562331001,3,590519889667),
  (1870413184531,19,98442943147),
  (1973821280257,3,657941363371),
  (2081953195507,3,693983436571),
  (2194974105481,37,59323544389),
  (2313059244751,3,771020762167),
  (2436397883713,3,812131587307),
  (2565165803383,19,135008557903),
  (2699552509993,3,899851932019),
  (2839762540441,3,946586390041),
  (2985982272001,19,157157143579),
  (3138426605161,3,1046143382761),
  (3297305774953,3,1099100714419),
  (3462824130823,19,182254097503),
  (3635213170753,3,1211738994667),
  (3814699218751,3,1271565104167),
  (4001502141001,140401,28500553),
  (4195870866307,3,1398624987691),
  (4398048608257,3,1466014804651),
  (4608275809411,19,242540606107),
  (4826806803001,3,1608937065667),
  (5053915392373,3,1684636965397),
  (5289855100993,37,142968932461),
  (5534898501133,3,1844967735469),
  (5789338864921,3,1929778017571),
  (6053447601001,19,318602246329),
  (6327516372481,3,2109173801131),
  (6611858821963,3,2203951226419),
  (6906759809113,19,363513950803),
  (7212546727543,3,2404184032927),
  (7529538744001,3,2509844418667),
  (7858050778063,37,212379599233),
  (8198415307657,3,2732807011411),
  (8550989503057,3,2850327884881),
  (8916097462273,37,240975768493),
  (9294111342001,3,3098039146417),
  (9685393594633,3,3228462456787),
  (10090301546053,19,531068168053),
  (10509212129473,3,3503072871019),
  (10942529894551,3,3647507759551),
  (11390621625001,19,599506756579),
  (11853908145451,3,3951305010451),
  (12332798940673,3,4110930639019),
  (12827690225353,433,29625167179),
  (13339028673433,3,4446345325987),
  (13867248739501,3,4622413763917),
  (14412770648641,19,758567275867),
  (14976067961557,3,4992025233781),
  (15557601097657,3,5185864403011),
  (16157823282721,65179,247899097),
  (16777211904001,3,5592406698667),
  (17416278478243,3,5805423377227),
  (18075494586313,19,951341372803),
  (18755365247263,3,6251791302919),
  (19456431382081,3,6485474186731),
  (20179191507751,19,1062062238079),
  (20924179321321,3,6974729489971),
  (21691966253833,3,7230652312969),
  (22483069281793,19,1183319935003),
  (23298080295673,3,7766029983097),
  (24137573913001,3,8045854695667),
  (25002115044733,17839,1401541849),
  (25892297960257,3,8630769379051),
  (26808758509807,3,8936249384791),
  (27752082132601,19,1460635347187),
  (28722895031251,3,9574301916667),
  (29721867005953,3,9907285367467),
  (30749603479057,19,1618400766817),
  (31806796981753,3,10602269420419),
  (32894119180261,3,10964702569861),
  (34012218168001,19,1790117359579),
  (35161822397341,3,11720611418941),
  (36343638159193,3,12114542034019),
  (37558346780683,73,514498069009),
  (38806713856513,3,12935575438507),
  (40089481472251,3,13363156269667),
  (41407378175593,19,2179335016099),
  (42761169336007,3,14253727471471),
  (44151672632257,3,14717219780971),
  (45579639861631,37,1231881793489),
  (47045874141001,3,15681962619667),
  (48551233240513,3,16183739768257),
  (50096505618433,19,2636657445403),
  (51682533360193,3,17227515912769),
  (53310215616841,3,17770067004691),
  (54980363850751,19,2893704141079),
  (56693904845761,3,18897973301611),
  (58451735954503,3,19483906887919),
  (60254737324057,16921,3560943313),
  (62103832718203,3,20701282826467),
  (64000008000001,3,21333330666667),
  (65944152480601,37,1782274830319),
  (67937281396057,3,22645765960291),
  (69980377257757,3,23326786842301),
  (72074403322561,19,3793388754907),
  (74220370150501,3,24740129126917),
  (76419355719673,3,25473112745347),
  (78672332016307,19,4140649987147),
  (80980408184833,3,26993475394219),
  (83344657119571,3,27781546286971),
  (85766130261001,37,2318003019973),
  (88245930238831,3,29415316342231),
  (90785232712513,3,30261737885419),
  (93385097314813,19,4915006139053),
  (96046732717993,3,32015584106227),
  (98771307579001,3,32923762567417),
  (101559946590721,163,623067280651),
  (104413910347657,3,34804643594761),
  (107334417454057,3,35778132244531),
  (110322661468141,19,5806454761117),
  (113379893352001,3,37793304882667),
  (116507446081183,3,38835808164487),
  (119706542279353,19,6300343178803),
  (122978485157923,3,40992835779019),
  (126324663091201,3,42108213537451),
  (129746326500001,19,6828755225329),
  (133244900623801,3,44414974570051),
  (136821762405973,3,45607246337269),
  (140478259784257,487,288456336919),
  (144215804793133,3,48071942937037),
  (148035901167001,3,49345292277667),
  (151939927411273,19,7996836987289),
  (155929352173057,3,51976459049131),
  (160005739188907,3,53335237963411),
  (164170496100313,19,8640553775059),
  (168425226537751,3,56141750831167),
  (172771478937793,3,57590484216427),
  (177210741762757,19,9326882546677),
  (181744681256713,3,60581569406419),
  (186374906034481,3,62124959576881)]

theorem first240 :
    (∀ x : Nat, 2 ≤ x → x < 240 → Pieces 3 (geo (x^6) 3)) ∧
    ¬ Pieces 3 (geo (240^6) 3) := by
  refine ⟨?_,g6_3_3⟩
  intro x lo hi
  have len : earlier.length = 238 := by decide +kernel
  exact coverTriples earlier 2 x (by decide +kernel) lo (by omega)

end AutoSum

#print axioms AutoSum.first240
