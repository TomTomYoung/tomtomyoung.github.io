import Primitives
namespace AutoSum

-- The bounds also hold for a one-term sum.
theorem lastBounds (x m : Nat) (hx : 2 ≤ x) :
    x^m ≤ geo x (m+1) ∧ geo x (m+1) < 2*x^m := by
  induction m with
  | zero => simp [geo]
  | succ m ih =>
    have lo := Nat.mul_le_mul_left x ih.1
    have hi := Nat.mul_le_mul_left x (show geo x (m+1)+1 ≤ 2*x^m from ih.2)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm x 2] at hi
    rw [geo,Nat.pow_succ,Nat.mul_comm (x^m)]
    omega

theorem room (x n i j a : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (ha : i+j+1 ≤ a) :
    geo (x^i) n * geo (x^j) n < geo x n * geo (x^a) n := by
  cases n with
  | zero => omega
  | succ m =>
    have li := lastBounds (x^i) m (Nat.one_lt_pow (by omega) hx)
    have lj := lastBounds (x^j) m (Nat.one_lt_pow (by omega) hx)
    have la := lastBounds (x^a) m (Nat.one_lt_pow (by omega) hx)
    have l := lastBounds x m hx
    have gap := Nat.mul_le_mul_right m ha
    have shift : 2+(i*m+j*m) ≤ m+a*m := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at gap
      omega
    have h4 : 4 ≤ x^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hx hx
    calc
      _ < (2*(x^i)^m)*geo (x^j) (m+1) :=
        Nat.mul_lt_mul_of_pos_right li.2 (geo_pos _ _ (by omega))
      _ < (2*(x^i)^m)*(2*(x^j)^m) :=
        Nat.mul_lt_mul_of_pos_left lj.2 (by have := li.2; omega)
      _ = 4*x^(i*m+j*m) := by
        rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul,show 4 = 2*2 by rfl]
        ac_rfl
      _ ≤ x^2*x^(i*m+j*m) := Nat.mul_le_mul_right _ h4
      _ ≤ x^m*(x^a)^m := by
        rw [← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) shift
      _ ≤ _ := Nat.mul_le_mul l.1 la.1

theorem transit (x n i : Nat) (co : n.Coprime i) :
    geo x n ∣ geo (x^i) n := by
  have small : (geo x n).Coprime (geo x i) := by
    rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,co.gcd_eq_one]
    simp [geo]
  apply small.dvd_of_dvd_mul_left
  rw [← geo_times,Nat.mul_comm,geo_times]
  exact Nat.dvd_mul_right _ _

theorem stepQuot (x n i : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hi : 2 ≤ i) (co : n.Coprime i) :
    ∃ u, 2 ≤ u ∧ geo (x^i) n = geo x n * u ∧ u ∣ geo (x^n) i := by
  obtain ⟨u,eq⟩ := transit x n i co
  have lt := geo_grows x (x^i) n (by
    simpa using Nat.pow_lt_pow_right hx (show 1 < i by omega)) hn
  have hu : 2 ≤ u := by
    by_cases h : u ≤ 1
    · have := Nat.mul_le_mul_left (geo x n) h
      omega
    · omega
  refine ⟨u,hu,eq,geo x i,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (geo_pos x n (by omega))
  rw [← geo_times,Nat.mul_comm n i,geo_times,eq]
  ac_rfl

theorem upperDvd (x n i a : Nat) (co : n.Coprime a) (h : i ∣ a) :
    geo (x^i) n ∣ geo (x^a) n := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.pow_mul]
  exact transit _ _ _ (co.coprime_dvd_right (Nat.dvd_mul_left _ _))

-- The factors are the initial sum, two independent quotients and the remainder.
def Witness (x n a i j : Nat) : Prop :=
  ∃ u v w : Nat, 2 ≤ u ∧ 2 ≤ v ∧ 2 ≤ w ∧ u.Coprime v ∧
    geo (x^i) n = geo x n * u ∧ geo (x^j) n = geo x n * v ∧
    geo (x^a) n = geo x n * (u*v) * w

theorem combine (x n a i j : Nat) (hx : 2 ≤ x) (hn : 2 ≤ n)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (di : i ∣ a) (dj : j ∣ a)
    (gap : i+j+1 ≤ a) (ij : i.Coprime j) (co : n.Coprime a) :
    Witness x n a i j := by
  have pos := geo_pos x n (by omega)
  obtain ⟨u,hu,eu,du⟩ := stepQuot x n i hx hn hi (co.coprime_dvd_right di)
  obtain ⟨v,hv,ev,dv⟩ := stepQuot x n j hx hn hj (co.coprime_dvd_right dj)
  have cop : (geo (x^n) i).Coprime (geo (x^n) j) := by
    rw [Nat.coprime_iff_gcd_eq_one,geo_gcd,ij.gcd_eq_one]
    simp [geo]
  have uv := (cop.coprime_dvd_left du).coprime_dvd_right dv
  obtain ⟨z,ez⟩ := transit x n a co
  have ui := upperDvd x n i a co di
  have vj := upperDvd x n j a co dj
  rw [eu,ez] at ui
  rw [ev,ez] at vj
  obtain ⟨w,ew⟩ := uv.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left pos ui) (Nat.dvd_of_mul_dvd_mul_left pos vj)
  have e : geo (x^a) n = geo x n * (u*v) * w := by rw [ez,ew,← Nat.mul_assoc]
  have lt := room x n i j a hx hn hi hj gap
  rw [eu,ev,show geo x n * u * (geo x n * v) = geo x n * (geo x n * (u*v)) by ac_rfl] at lt
  have strict := Nat.lt_of_mul_lt_mul_left lt
  refine ⟨u,v,w,hu,hv,?_,uv,eu,ev,e⟩
  by_cases small : w ≤ 1
  · have := Nat.mul_le_mul_left (geo x n * (u*v)) small
    omega
  · omega

theorem unpack {x n a i j : Nat} (hx : 2 ≤ x) (hn : 2 ≤ n)
    (h : Witness x n a i j) : Pieces 4 (geo (x^a) n) := by
  obtain ⟨u,v,w,hu,hv,hw,_,_,_,e⟩ := h
  refine ⟨[geo x n,u,v,w],rfl,?_,?_⟩
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact geo_two x n hx hn
    all_goals assumption
  · simpa [product,Nat.mul_assoc] using e

end AutoSum
