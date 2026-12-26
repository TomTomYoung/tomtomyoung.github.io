import Base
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
