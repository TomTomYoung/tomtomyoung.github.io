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

theorem g36_2_4p1 : ¬ Factors 14518416572417 := by
  apply Evidence.bySize 44 14518416572417 14518416572416 3 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro d t u hu dvd he per
  have h2 := Evidence.byOrder 44 3 14518416572417 14518416572416 d t u 2 (by decide) hu dvd he per
    (by decide) (checkToSmall 2 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h61 := Evidence.byOrder 44 3 14518416572417 14518416572416 d t u 61 (by decide) hu dvd he per
    (by decide) (checkToSmall 61 7 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  change t.Coprime (2^20 * 61^4)
  exact ((h2.pow_right 20).mul_right (h61.pow_right 4))

theorem g36_2_4p2 : ¬ Factors 210784419770189035355504641 := by
  apply Evidence.bySize 57 210784419770189035355504641 141772337829642240 134047812279250439536097268 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro d t u hu dvd he per
  have h2 := Evidence.byOrder 57 134047812279250439536097268 210784419770189035355504641 141772337829642240 d t u 2 (by decide) hu dvd he per
    (by decide) (checkToSmall 2 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h3 := Evidence.byOrder 57 134047812279250439536097268 210784419770189035355504641 141772337829642240 d t u 3 (by decide) hu dvd he per
    (by decide) (checkToSmall 3 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h5 := Evidence.byOrder 57 134047812279250439536097268 210784419770189035355504641 141772337829642240 d t u 5 (by decide) hu dvd he per
    (by decide) (checkToSmall 5 2 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h7 := Evidence.byOrder 57 134047812279250439536097268 210784419770189035355504641 141772337829642240 d t u 7 (by decide) hu dvd he per
    (by decide) (checkToSmall 7 2 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h31 := Evidence.byOrder 57 134047812279250439536097268 210784419770189035355504641 141772337829642240 d t u 31 (by decide) hu dvd he per
    (by decide) (checkToSmall 31 5 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h61 := Evidence.byOrder 57 134047812279250439536097268 210784419770189035355504641 141772337829642240 d t u 61 (by decide) hu dvd he per
    (by decide) (checkToSmall 61 7 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  change t.Coprime (2^20 * 3^2 * 5^1 * 7^1 * 31^1 * 61^4)
  exact ((((((h2.pow_right 20).mul_right (h3.pow_right 2)).mul_right (h5.pow_right 1)).mul_right (h7.pow_right 1)).mul_right (h31.pow_right 1)).mul_right (h61.pow_right 4))

theorem g36_2_4p3 : ¬ Factors 9365166866319499803185753530288067024578805420671286559340537345237540216504321 := by
  apply Evidence.bySize 150 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 8491345446025678925457839435994607954767028012611720177943706679511705136373835 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  intro d t u hu dvd he per
  have h2 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 2 (by decide) hu dvd he per
    (by decide) (checkToSmall 2 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h3 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 3 (by decide) hu dvd he per
    (by decide) (checkToSmall 3 1 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h5 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 5 (by decide) hu dvd he per
    (by decide) (checkToSmall 5 2 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h7 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 7 (by decide) hu dvd he per
    (by decide) (checkToSmall 7 2 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h13 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 13 (by decide) hu dvd he per
    (by decide) (checkToSmall 13 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h31 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 31 (by decide) hu dvd he per
    (by decide) (checkToSmall 31 5 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  have h61 := Evidence.byOrder 150 8491345446025678925457839435994607954767028012611720177943706679511705136373835 9365166866319499803185753530288067024578805420671286559340537345237540216504321 1165452598786570339409755156044426877505372160 d t u 61 (by decide) hu dvd he per
    (by decide) (checkToSmall 61 7 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)
  change t.Coprime (2^60 * 3^3 * 5^1 * 7^1 * 13^1 * 31^1 * 61^12)
  exact (((((((h2.pow_right 60).mul_right (h3.pow_right 3)).mul_right (h5.pow_right 1)).mul_right (h7.pow_right 1)).mul_right (h13.pow_right 1)).mul_right (h31.pow_right 1)).mul_right (h61.pow_right 12))

theorem g36_2_4 : ¬ Pieces 4 (geo (1952^36) 2) := by
  refine tooFew [14518416572417, 210784419770189035355504641, 9365166866319499803185753530288067024578805420671286559340537345237540216504321] 4 _ ?_ (by decide +kernel) (by decide)
  simp only [List.all_cons, Bool.and_eq_true,decide_eq_true_eq,List.all_nil,and_true]
  exact ⟨⟨by decide,checked _ g36_2_4p1⟩, ⟨⟨by decide,checked _ g36_2_4p2⟩, ⟨by decide,checked _ g36_2_4p3⟩⟩⟩
end AutoSum

#print axioms AutoSum.g36_2_4
