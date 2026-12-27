import Std
set_option autoImplicit false
/- Lv.0–9. The chosen metalanguage is Lean. Input text and human intent are not axioms. -/
namespace Ground

-- 0. Occurrence identifiers and labels are different fields.
inductive Mark where | x | mul | eq | nine
structure Occ where
  key : Nat
  label : Mark
def left : Occ := ⟨1,.x⟩
def right : Occ := ⟨2,.x⟩
def row : List Occ := [left, ⟨3,.mul⟩, right, ⟨4,.eq⟩, ⟨5,.nine⟩]
theorem occurrence : left ≠ right ∧ left.label = right.label ∧ row.length = 5 :=
  ⟨fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Occ.key h), rfl, rfl⟩
def edges {α : Type} : List α → Nat
  | [] => 0
  | [_] => 0
  | _::y::ys => edges (y::ys) + 1
theorem consecutive {α : Type} (x : α) (xs : List α) :
    edges (x::xs) = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons a t ih => exact congrArg Nat.succ (ih a)

-- 1. Either reference choice can coexist with the very same labels.
abbrev Link := Nat → Nat
def linked (f : Link) : Prop := f left.key = f right.key
theorem bothLinks : (∃ f, linked f) ∧ (∃ f, ¬linked f) :=
  ⟨⟨fun _ => 0, rfl⟩, ⟨fun n => n, fun h => (by decide : (1 : Nat) ≠ 2) h⟩⟩
theorem linkedValue {D : Type} (ρ : Nat → D) (f : Link) (h : linked f) :
    ρ (f left.key) = ρ (f right.key) := congrArg ρ h

-- 2–4. A small, explicitly typed fragment. One total binary operation, one constant and equality.
inductive Term where
  | slot (id : Nat)
  | nine
  | times (a b : Term)
structure Interpretation (D : Type) where
  ref : Link
  env : Nat → D
  nine : D
  times : D → D → D
def eval {D : Type} (m : Interpretation D) : Term → D
  | .slot k => m.env (m.ref k)
  | .nine => m.nine
  | .times a b => m.times (eval m a) (eval m b)
def lhs := Term.times (.slot left.key) (.slot right.key)
def statement {D : Type} (m : Interpretation D) : Prop := eval m lhs = eval m .nine
def integers (x : Int) : Interpretation Int := ⟨fun _ => 0, fun _ => x, 9, Int.mul⟩
theorem decode (x : Int) : statement (integers x) ↔ x*x = 9 := Iff.rfl
theorem sameSyntax : statement (integers 3) ∧ statement (integers (-3)) ∧
    ¬statement (integers 1) :=
  ⟨rfl, rfl, fun h => (by decide : ¬ ((1:Int)*1 = 9)) ((decode 1).mp h)⟩

-- 5. Node schemas on interpreted propositions. Binders are Lean functions.
-- The assumption context and conclusion outside a binder do not depend on its local witness.
inductive Tree (c : Bool) : List Prop → Prop → Type 1 where
  | hyp {Γ : List Prop} {P : Prop} : P ∈ Γ → Tree c Γ P
  | pair {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c Γ P → Tree c Γ Q → Tree c Γ (P ∧ Q)
  | fst {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c Γ (P ∧ Q) → Tree c Γ P
  | snd {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c Γ (P ∧ Q) → Tree c Γ Q
  | inl {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c Γ P → Tree c Γ (P ∨ Q)
  | inr {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c Γ Q → Tree c Γ (P ∨ Q)
  | casesOr {Γ : List Prop} {P : Prop} {Q : Prop} {R : Prop} : Tree c Γ (P ∨ Q) → Tree c (P::Γ) R → Tree c (Q::Γ) R → Tree c Γ R
  | imp {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c (P::Γ) Q → Tree c Γ (P → Q)
  | app {Γ : List Prop} {P : Prop} {Q : Prop} : Tree c Γ (P → Q) → Tree c Γ P → Tree c Γ Q
  | absurd {Γ : List Prop} {P : Prop} : Tree c Γ False → Tree c Γ P
  | dne {Γ : List Prop} {P : Prop} : c = true → Tree c Γ (¬¬P) → Tree c Γ P
  | gen {Γ : List Prop} {D : Type} {F : D → Prop} : (∀ x : D, Tree c Γ (F x)) → Tree c Γ (∀ x : D, F x)
  | inst {Γ : List Prop} {D : Type} {F : D → Prop} : Tree c Γ (∀ x : D, F x) → (x : D) → Tree c Γ (F x)
  | witness {Γ : List Prop} {D : Type} {F : D → Prop} : (x : D) → Tree c Γ (F x) → Tree c Γ (∃ y : D, F y)
  | unpack {Γ : List Prop} {R : Prop} {D : Type} {F : D → Prop} : Tree c Γ (∃ x : D, F x) → (∀ x : D, Tree c (F x::Γ) R) → Tree c Γ R
  | refl {Γ : List Prop} {D : Type} : (x : D) → Tree c Γ (x = x)
  | subst {Γ : List Prop} {D : Type} {s t : D} : (A : D → Prop) → Tree c Γ (s = t) → Tree c Γ (A s) → Tree c Γ (A t)

variable {Γ : List Prop} {P : Prop}
def Holds (g : List Prop) := ∀ A, A ∈ g → A
def Policy (c : Bool) := c = true → ∀ A : Prop, (¬¬A) → A
theorem extend (g : Holds Γ) (h : P) : Holds (P::Γ) := by
  intro B hb
  cases hb with
  | head => exact h
  | tail _ mem => exact g B mem

-- 6–7. Every supported derivation preserves truth under its displayed premises.
theorem sound {c : Bool} (d : Tree c Γ P) (policy : Policy c) (g : Holds Γ) : P := by
  induction d with
  | hyp mem => exact g _ mem
  | pair _ _ ih jh => exact ⟨ih g, jh g⟩
  | fst _ ih => exact (ih g).1
  | snd _ ih => exact (ih g).2
  | inl _ ih => exact .inl (ih g)
  | inr _ ih => exact .inr (ih g)
  | casesOr _ _ _ ih jh kh =>
    exact Or.elim (ih g) (fun h => jh (extend g h)) (fun h => kh (extend g h))
  | imp _ ih => exact fun p => ih (extend g p)
  | app _ _ ih jh => exact ih g (jh g)
  | absurd _ ih => exact False.elim (ih g)
  | dne flag _ ih => exact policy flag _ (ih g)
  | gen _ ih => exact fun x => ih x g
  | inst _ x ih => exact ih g x
  | witness x _ ih => exact ⟨x, ih g⟩
  | unpack _ _ ih jh =>
    exact Exists.elim (ih g) (fun x h => jh x (extend g h))
  | refl _ => rfl
  | subst A _ _ ih jh => exact Eq.subst (motive := A) (ih g) (jh g)

theorem coreSound (d : Tree false Γ P) (g : Holds Γ) : P :=
  sound d (fun h => by cases h) g
theorem closed (d : Tree false [] P) : P :=
  coreSound d (fun _ h => by cases h)
theorem noClosedFalse (d : Tree false [] False) : False := closed d
def useBoth (A B : Prop) : Tree false [] (((A → B) ∧ A) → B) :=
  .imp (.app (.fst (.hyp (.head _))) (.snd (.hyp (.head _))))
theorem applyBoth (A B : Prop) : ((A → B) ∧ A) → B := closed (useBoth A B)
end Ground

namespace Ground
-- 8. These variables explicitly list all arithmetic hypotheses for the following argument.
-- No square root function and no completeness of the reals are assumed.
structure Laws (D : Type) where
  z : D
  e : D
  add : D → D → D
  neg : D → D
  mul : D → D → D
  lt : D → D → Prop
  aa : ∀ a b c, add (add a b) c = add a (add b c)
  ac : ∀ a b, add a b = add b a
  az : ∀ a, add a z = a
  an : ∀ a, add a (neg a) = z
  mc : ∀ a b, mul a b = mul b a
  me : ∀ a, mul a e = a
  dist : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ir : ∀ a, ¬lt a a
  tr : ∀ {a b c}, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  shift : ∀ {a b}, lt a b → ∀ c, lt (add a c) (add b c)
  pos : ∀ {a b}, lt z a → lt z b → lt z (mul a b)
  onePos : lt z e
namespace Laws
variable {D : Type} (m : Laws D)
def three := m.add (m.add m.e m.e) m.e
def nine := m.add (m.add m.three m.three) m.three
theorem zadd (a : D) : m.add m.z a = a := (m.ac _ _).trans (m.az _)
theorem undo (a b : D) : m.add (m.add b (m.neg a)) a = b := by
  rw [m.aa, m.ac (m.neg a) a, m.an, m.az]
theorem posAdd {a b : D} (h : m.lt m.z a) (k : m.lt m.z b) : m.lt m.z (m.add a b) := by
  have w := m.shift h b
  rw [m.zadd] at w
  exact m.tr k w
theorem posThree : m.lt m.z m.three :=
  m.posAdd (m.posAdd m.onePos m.onePos) m.onePos
theorem squareThree : m.mul m.three m.three = m.nine := by
  let t := m.three
  calc
    m.mul t m.three = m.add (m.add (m.mul t m.e) (m.mul t m.e)) (m.mul t m.e) :=
      (m.dist t (m.add m.e m.e) m.e).trans
        (congrArg (fun v => m.add v (m.mul t m.e)) (m.dist t m.e m.e))
    _ = m.nine := congrArg (fun v => m.add (m.add v v) v) (m.me t)
theorem increase {a b c : D} (lt : m.lt a b) (hc : m.lt m.z c) :
    m.lt (m.mul c a) (m.mul c b) := by
  have h := m.shift lt (m.neg a)
  rw [m.an] at h
  have k := m.shift (m.pos hc h) (m.mul c a)
  rw [m.zadd, ← m.dist, m.undo] at k
  exact k
theorem incSquare {a b : D} (ha : m.lt m.z a) (h : m.lt a b) :
    m.lt (m.mul a a) (m.mul b b) := by
  have u := m.increase h ha
  have v := m.increase h (m.tr ha h)
  rw [m.mc a b] at u
  exact m.tr u v
theorem injectPos {a b : D} (ha : m.lt m.z a) (hb : m.lt m.z b)
    (e : m.mul a a = m.mul b b) : a = b := by
  cases m.tri a b with
  | inl h =>
    have k := m.incSquare ha h
    rw [e] at k
    exact False.elim (m.ir _ k)
  | inr h =>
    cases h with
    | inl eq => exact eq
    | inr h =>
      have k := m.incSquare hb h
      rw [e] at k
      exact False.elim (m.ir _ k)
theorem positiveRoot (x : D) (h : m.mul x x = m.nine) (hx : m.lt m.z x) :
    x = m.three := m.injectPos hx m.posThree (h.trans m.squareThree.symm)
def scene (x : D) : Interpretation D := ⟨fun _ => 0, fun _ => x, m.nine, m.mul⟩
-- Apply the earlier proof tree to the interpreted formula.
theorem fromNodes (x : D) (h : statement (m.scene x)) (hx : m.lt m.z x) : x = m.three :=
  applyBoth (statement (m.scene x)) (x = m.three) ⟨fun w => m.positiveRoot x w hx, h⟩
end Laws

-- 9. Which assumptions cannot simply be erased?
theorem negativeThree : statement (integers (-3)) ∧ (-3 : Int) ≠ 3 :=
  ⟨rfl, by decide⟩
theorem wrongRef : ∃ x y : Int, x*x = 9 ∧ y > 0 ∧ x ≠ 3 :=
  ⟨-3,1,rfl,by decide,by decide⟩
theorem missingEq : ∃ x : Int, x > 0 ∧ x ≠ 3 := ⟨1, by decide, by decide⟩
def pmul (a b : Int × Int) := (a.1*b.1, a.2*b.2)
theorem pairBreak :
    pmul (3,-3) (3,-3) = (9,9) ∧ ((3,-3) : Int × Int) ≠ (3,3) ∧
    ((3,-3) : Int × Int) ≠ (-3,-3) ∧
    pmul (0,-6) (6,0) = (0,0) ∧ ((0,-6) : Int × Int) ≠ (0,0) ∧
    ((6,0) : Int × Int) ≠ (0,0) := by decide
end Ground

namespace Ground
theorem natRoot (k : Nat) (h : k*k=9) : k = 3 := by
  cases Nat.lt_trichotomy k 3 with
  | inl small =>
    have w : k*k ≤ 2*2 := Nat.mul_le_mul (Nat.le_of_lt_succ small) (Nat.le_of_lt_succ small)
    rw [h] at w
    exact False.elim ((by decide : ¬ ((9:Nat) ≤ 2*2)) w)
  | inr other =>
    cases other with
    | inl found => exact found
    | inr large =>
      have w : 4*4 ≤ k*k := Nat.mul_le_mul large large
      rw [h] at w
      exact False.elim ((by decide : ¬ ((4:Nat)*4 ≤ 9)) w)
theorem bothRoots (x : Int) : statement (integers x) ↔ x = 3 ∨ x = -3 := by
  constructor
  · intro s
    have h := (decode x).mp s
    cases x with
    | ofNat k => exact Or.inl (congrArg Int.ofNat (natRoot k (Int.ofNat.inj h)))
    | negSucc n =>
      have e := natRoot (n+1) (Int.ofNat.inj h)
      exact Or.inr (congrArg Int.negSucc (Nat.succ.inj e))
  · intro h
    cases h with
    | inl t => rw [t]; rfl
    | inr t => rw [t]; rfl
theorem integerSolution (x : Int) (h : x*x = 9) (positive : x > 0) : x = 3 := by
  cases (bothRoots x).mp ((decode x).mpr h) with
  | inl t => exact t
  | inr t =>
    rw [t] at positive
    exact False.elim ((by decide : ¬((-3 : Int)>0)) positive)
end Ground

namespace Minimal
-- The same definition as in the prime chapter.
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

-- A bounded scan. Even the negative case retains what was checked.
theorem scan (T : Nat → Prop) (test : ∀ i, T i ∨ ¬T i) (n : Nat) :
    (∃ i, i ≤ n ∧ T i ∧ ∀ j, T j → i ≤ j) ∨ (∀ j, T j → n < j) := by
  induction n with
  | zero =>
    cases test 0 with
    | inl h => exact Or.inl ⟨0,Nat.le_refl _,h,fun j _ => Nat.zero_le j⟩
    | inr h =>
      right
      intro j v
      cases j with
      | zero => exact False.elim (h v)
      | succ j => exact Nat.succ_pos j
  | succ n ih =>
    cases ih with
    | inl s =>
      obtain ⟨i,le,t,b⟩ := s
      exact Or.inl ⟨i,Nat.le_trans le (Nat.le_succ n),t,b⟩
    | inr none =>
      cases test (n+1) with
      | inl h => exact Or.inl ⟨n+1,Nat.le_refl _,h,none⟩
      | inr h =>
        right
        intro j t
        cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (none j t)) with
        | inl eq => exact False.elim (h (Eq.subst (motive := T) eq.symm t))
        | inr lt => exact lt

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    exact (congrArg (fun z => z+a*b) ih).trans (Nat.mul_add a (b*c) b).symm

theorem chain {i j k : Nat} (a : i ∣ j) (b : j ∣ k) : i ∣ k := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨x*y,hy.trans ((congrArg (fun z => z*y) hx).trans (assoc i x y))⟩

theorem factorBound {d n : Nat} (h : 0 < n) (v : d ∣ n) : d ≤ n := by
  obtain ⟨q,eq⟩ := v
  cases q with
  | zero => exact False.elim (Nat.lt_irrefl 0 (eq ▸ h : 0 < d*0))
  | succ q => exact eq.symm ▸ (Nat.le_add_left d (d*q) : d ≤ d*q.succ)

theorem testFactor (n : Nat) (hn : 0 < n) (d : Nat) :
    (2 ≤ d ∧ d ∣ n) ∨ ¬(2 ≤ d ∧ d ∣ n) := by
  cases Nat.lt_or_ge d 2 with
  | inl low => exact Or.inr (fun h => Nat.not_le_of_gt low h.1)
  | inr ge =>
    cases scan (fun q => n = d*q) (fun q => Decidable.em _) n with
    | inl got =>
      obtain ⟨q,_,eq,_⟩ := got
      exact Or.inl ⟨ge,q,eq⟩
    | inr missed =>
      right
      intro h
      obtain ⟨q,eq⟩ := h.2
      have le := factorBound hn (show q ∣ n from ⟨d,eq.trans (Nat.mul_comm d q)⟩)
      exact Nat.not_le_of_gt (missed q eq) le

theorem primeFactor (n : Nat) (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  have hn : 0 < n := Nat.le_trans (Nat.le_succ 1) h
  cases scan (fun d => 2 ≤ d ∧ d ∣ n) (testFactor n hn) n with
  | inr none =>
    exact False.elim (Nat.lt_irrefl n (none n ⟨h,1,(Nat.mul_one n).symm⟩))
  | inl some =>
    obtain ⟨p,_,⟨hp,v⟩,least⟩ := some
    refine ⟨p,⟨hp,?_⟩,v⟩
    intro d dv
    have pos : 0 < p := Nat.le_trans (Nat.le_succ 1) hp
    cases d with
    | zero =>
      obtain ⟨q,eq⟩ := dv
      have e : p = 0 := eq.trans (Nat.zero_mul q)
      exact False.elim (Nat.lt_irrefl 0 (e ▸ pos))
    | succ d =>
      cases d with
      | zero => exact Or.inl rfl
      | succ k =>
        exact Or.inr (Nat.le_antisymm (factorBound pos dv)
          (least _ ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)),chain dv v⟩))

theorem cover (n : Nat) : ∃ m, 0 < m ∧ ∀ d, 0 < d → d ≤ n → d ∣ m := by
  induction n with
  | zero =>
    exact ⟨1,Nat.succ_pos _,fun _ pos le => False.elim (Nat.not_le_of_gt pos le)⟩
  | succ n ih =>
    obtain ⟨m,pos,all⟩ := ih
    refine ⟨m*(n+1),Nat.mul_pos pos (Nat.succ_pos _),?_⟩
    intro d hd le
    cases Nat.lt_or_eq_of_le le with
    | inl lt => exact chain (all d hd (Nat.le_of_lt_succ lt)) (Nat.dvd_mul_right m (n+1))
    | inr same => exact same.symm ▸ Nat.dvd_mul_left (n+1) m

theorem separate (p m : Nat) (hp : 2 ≤ p) (a : p ∣ m) (b : p ∣ m+1) : False := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  cases Nat.lt_or_ge i j with
  | inl lt =>
    have e : p*i+1 = p*j := (congrArg Nat.succ hi.symm).trans hj
    have h : p*i+1 < p*i+p := Nat.add_lt_add_left hp _
    have le : p*i+p ≤ p*j := Nat.mul_le_mul_left p lt
    exact Nat.lt_irrefl (p*j) (Eq.subst (motive := fun a => a < p*j) e (Nat.lt_of_lt_of_le h le))
  | inr le =>
    have w := Nat.mul_le_mul_left p le
    rw [← hj,← hi] at w
    exact Nat.not_succ_le_self _ w

theorem above (n : Nat) : ∃ p : Nat, n < p ∧ Prime p := by
  obtain ⟨m,hm,c⟩ := cover n
  obtain ⟨p,hp,dv⟩ := primeFactor (m+1) (Nat.succ_le_succ hm)
  refine ⟨p,Nat.lt_of_not_ge (fun le => ?_),hp⟩
  exact separate p m hp.1 (c p (Nat.le_trans (Nat.le_succ 1) hp.1) le) dv

theorem bound (xs : List Nat) : ∃ n, ∀ p, p ∈ xs → p ≤ n := by
  induction xs with
  | nil => exact ⟨0,fun _ v => by cases v⟩
  | cons a xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨a+n,?_⟩
    intro p mem
    cases mem with
    | head => exact Nat.le_add_right _ _
    | tail _ prev => exact Nat.le_trans (h p prev) (Nat.le_add_left _ _)

theorem infinite (xs : List Nat) : ∃ p : Nat, Prime p ∧ p ∉ xs := by
  obtain ⟨n,h⟩ := bound xs
  obtain ⟨p,gt,prime⟩ := above n
  exact ⟨p,prime,fun hp => Nat.not_le_of_gt gt (h p hp)⟩
end Minimal

namespace Minimal
open Ground
-- Represent the proof via actual assumption, ∀, ∃, ∧, → nodes.
-- Each of the four open premises is separately proved below.
def Covered (n m : Nat) := 0 < m ∧ ∀ d, 0 < d → d ≤ n → d ∣ m
def Factor (m p : Nat) := Prime p ∧ p ∣ m+1
def Outside (xs : List Nat) (p : Nat) := Prime p ∧ p ∉ xs
def Ceiling (xs : List Nat) (n : Nat) := ∀ p, p ∈ xs → p ≤ n
def First (xs : List Nat) := ∃ n, Ceiling xs n
def Second := ∀ n, ∃ m, Covered n m
def Third := ∀ n m, Covered n m → ∃ p, Factor m p
def Fourth (xs : List Nat) :=
  ∀ n m p, Ceiling xs n → Covered n m → Factor m p → p ∉ xs
def Facts (xs : List Nat) : List Prop := [First xs,Second,Third,Fourth xs]
theorem thirdProof : Third := fun _ m h => primeFactor (m+1) (Nat.succ_le_succ h.1)
theorem fourthProof (xs : List Nat) : Fourth xs := by
  intro n m p top cov fac mem
  have hp := fac.1.1
  exact separate p m hp (cov.2 p (Nat.le_trans (Nat.le_succ 1) hp) (top p mem)) fac.2
theorem factsHold (xs : List Nat) : Holds (Facts xs) := by
  apply extend _ (show First xs from bound xs)
  apply extend _ (show Second from cover)
  apply extend _ thirdProof
  apply extend _ (fourthProof xs)
  intro _ h
  cases h

def primeTree (xs : List Nat) : Tree false (Facts xs) (∃ p, Outside xs p) := by
  let A : Tree false (Facts xs) (∃ n, Ceiling xs n) :=
    .hyp (.head _)
  refine Tree.unpack A (fun n => ?_)
  let g := Ceiling xs n :: Facts xs
  let B : Tree false g Second := .hyp (.tail _ (.tail _ (.head _)))
  let b : Tree false g (∃ m, Covered n m) :=
    Tree.inst (F := fun v => ∃ m, Covered v m) B n
  refine Tree.unpack b (fun m => ?_)
  let h := Covered n m :: g
  let C : Tree false h Third := .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  let c : Tree false h (∃ p, Factor m p) :=
    Tree.app (Tree.inst (Tree.inst C n) m) (.hyp (.head _))
  refine Tree.unpack c (fun p => ?_)
  let k := Factor m p :: h
  let D : Tree false k (Fourth xs) :=
    .hyp (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  let known : Tree false k (Ceiling xs n) := .hyp (.tail _ (.tail _ (.head _)))
  let cov : Tree false k (Covered n m) := .hyp (.tail _ (.head _))
  let fac : Tree false k (Prime p ∧ p ∣ m+1) := .hyp (.head _)
  let d : Tree false k (p ∉ xs) :=
    Tree.app (Tree.app (Tree.app (Tree.inst (Tree.inst (Tree.inst D n) m) p) known) cov) fac
  exact Tree.witness (F := Outside xs) p (.pair (.fst fac) d)

theorem infiniteFromNodes (xs : List Nat) : ∃ p : Nat, Prime p ∧ p ∉ xs :=
  coreSound (primeTree xs) (factsHold xs)
end Minimal

namespace Exact
def up : Int → Int
  | Int.ofNat a => Int.ofNat (a+1)
  | .negSucc 0 => 0
  | .negSucc (a+1) => .negSucc a
def down : Int → Int
  | Int.ofNat 0 => .negSucc 0
  | Int.ofNat (a+1) => Int.ofNat a
  | .negSucc a => .negSucc (a+1)
theorem downUp (a : Int) : down (up a) = a := by
  cases a with
  | ofNat _ => rfl
  | negSucc n => cases n <;> rfl
theorem upDown (a : Int) : up (down a) = a := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl
theorem stepBoth (a b : Nat) : Int.subNatNat (a+1) (b+1) = Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
theorem zeroR (a : Nat) : Int.subNatNat a 0 = Int.ofNat a := by
  unfold Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]
theorem zeroL (b : Nat) : Int.subNatNat 0 (b+1) = .negSucc b := rfl
theorem subUp (a b : Nat) : Int.subNatNat (a+1) b = up (Int.subNatNat a b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [stepBoth]; cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [zeroR,zeroR];rfl
    | succ b => rw [stepBoth,stepBoth,ih]
theorem subDown (a b : Nat) : Int.subNatNat a (b+1) = down (Int.subNatNat a b) := by
  have p := subUp a (b+1)
  rw [stepBoth] at p
  exact ((congrArg down p).trans (downUp _)).symm
theorem aComm (a b : Int) : a+b = b+a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact congrArg Int.ofNat (Nat.add_comm x y)
    | negSucc _ => rfl
  | negSucc x =>
    cases b with
    | ofNat _ => rfl
    | negSucc y => exact congrArg (fun k => Int.negSucc (k+1)) (Nat.add_comm x y)
theorem aZero (a : Int) : a + 0 = a := by cases a <;> rfl
theorem zeroA (a : Int) : 0 + a = a := (aComm _ _).trans (aZero _)
theorem aUp (a b : Int) : a + up b = up (a+b) := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat _ => rfl
    | negSucc y =>
      cases y with
      | zero => exact (zeroR x).symm.trans ((stepBoth x 0).symm.trans (subUp x 1))
      | succ y => exact (stepBoth x (y+1)).symm.trans (subUp x (y+2))
  | negSucc x =>
    cases b with
    | ofNat y => exact subUp y (x+1)
    | negSucc y => cases y <;> rfl
theorem aDown (a b : Int) : a + down b = down (a+b) := by
  have h := aUp a (down b)
  rw [upDown] at h
  exact ((congrArg down h).trans (downUp _)).symm
theorem aAssoc (a b c : Int) : (a+b)+c = a+(b+c) := by
  cases c with
  | ofNat n =>
    induction n with
    | zero => exact (aZero _).trans (congrArg (fun z => a+z) (aZero _).symm)
    | succ n ih =>
      change a+b+up (Int.ofNat n) = a+(b+up (Int.ofNat n))
      rw [aUp,aUp,aUp,ih]
  | negSucc n =>
    induction n with
    | zero =>
      change a+b+down 0 = a+(b+down 0)
      rw [aDown,aDown,aDown,aZero,aZero]
    | succ n ih =>
      change a+b+down (.negSucc n) = a+(b+down (.negSucc n))
      rw [aDown,aDown,aDown,ih]
theorem shuffle (a b c d : Int) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [aAssoc,← aAssoc b c d,aComm b c,aAssoc c b d,← aAssoc]
theorem subSelf (a : Nat) : Int.subNatNat a a = 0 := by
  induction a with
  | zero => rfl
  | succ n ih => exact (stepBoth n n).trans ih
theorem opposite (a : Int) : a + -a = 0 := by
  cases a with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact subSelf (n+1)
  | negSucc n => exact subSelf (n+1)
theorem cancel {a b c : Int} (h : a+c = b+c) : a = b := by
  have e := congrArg (fun x => x + -c) h
  change a+c + -c = b+c + -c at e
  rw [aAssoc,aAssoc,opposite,aZero,aZero] at e
  exact e
theorem negAdd (a b : Int) : -(a+b) = -a + -b := by
  apply cancel (c:=a+b)
  rw [aComm (-(a+b)),opposite,shuffle,aComm (-a),aComm (-b),opposite,opposite,aZero]
theorem mComm (a b : Int) : a*b = b*a := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => exact congrArg Int.ofNat (Nat.mul_comm x y)
    | negSucc y => exact congrArg Int.negOfNat (Nat.mul_comm x (y+1))
  | negSucc x =>
    cases b with
    | ofNat y => exact congrArg Int.negOfNat (Nat.mul_comm (x+1) y)
    | negSucc y => exact congrArg Int.ofNat (Nat.mul_comm (x+1) (y+1))
theorem mOne (a : Int) : a * 1 = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))
theorem oneM (a : Int) : 1*a = a := (mComm _ _).trans (mOne _)
theorem zeroM (a : Int) : 0*a = 0 := (mComm _ _).trans (Int.mul_zero _)
theorem negM (a b : Int) : (-a)*b = -(a*b) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => change 0*b = -(0*b);rw [zeroM];rfl
    | succ n =>
      cases b with
      | ofNat m => rfl
      | negSucc m => exact (Int.neg_neg (Int.ofNat ((n+1)*(m+1)))).symm
  | negSucc n =>
    cases b with
    | ofNat m => exact (Int.neg_neg (Int.ofNat ((n+1)*m))).symm
    | negSucc _ => rfl
theorem mNeg (a b : Int) : a*(-b) = -(a*b) := by
  rw [mComm,negM,mComm]
theorem signs (T : Int → Prop) (pos : ∀ n : Nat, T (Int.ofNat n))
    (neg : ∀ x, T x → T (-x)) (v : Int) : T v := by
  cases v with
  | ofNat n => exact pos n
  | negSucc n => exact neg (Int.ofNat (n+1)) (pos _)
theorem mAssoc (a b c : Int) : a*b*c = a*(b*c) := by
  induction a using signs with
  | neg a ih => rw [negM,negM,negM,ih]
  | pos a =>
    induction b using signs with
    | neg b ih => rw [mNeg,negM,negM,mNeg,ih]
    | pos b =>
      induction c using signs with
      | neg c ih => rw [mNeg,mNeg,mNeg,ih]
      | pos c => exact congrArg Int.ofNat (Minimal.assoc a b c)
theorem distPos (a : Int) (n m : Nat) :
    a * (Int.ofNat n + Int.ofNat m) = a * Int.ofNat n + a * Int.ofNat m := by
  induction a using signs with
  | pos a => exact congrArg Int.ofNat (Nat.mul_add a n m)
  | neg a ih => rw [negM,negM,negM,ih,negAdd]
theorem distSmall (a : Int) (n m : Nat) (le : m ≤ n) :
    a*(Int.ofNat n + -(Int.ofNat m)) = a*Int.ofNat n + -(a*Int.ofNat m) := by
  obtain ⟨r,e⟩ := Nat.le.dest le
  rw [← e, Nat.add_comm]
  change a*((Int.ofNat r + Int.ofNat m) + -(Int.ofNat m)) =
    a*(Int.ofNat r + Int.ofNat m) + -(a*Int.ofNat m)
  rw [aAssoc,opposite,aZero,distPos,aAssoc,opposite,aZero]
theorem distMixed (a : Int) (n m : Nat) :
    a*(Int.ofNat n + -(Int.ofNat m)) = a*Int.ofNat n + -(a*Int.ofNat m) := by
  cases Nat.le_total m n with
  | inl le => exact distSmall a n m le
  | inr le =>
    have e := congrArg Int.neg (distSmall a m n le)
    change -(a*(Int.ofNat m + -(Int.ofNat n))) = -(a*Int.ofNat m + -(a*Int.ofNat n)) at e
    rw [← mNeg,negAdd,Int.neg_neg,negAdd,Int.neg_neg,aComm (-Int.ofNat m),aComm (-(a*Int.ofNat m))] at e
    exact e
theorem dist (a b c : Int) : a * (b+c) = a*b + a*c := by
  cases b with
  | ofNat n =>
    cases c with
    | ofNat m => exact distPos a n m
    | negSucc m => exact (distMixed a n (m+1)).trans (congrArg (fun z => a*Int.ofNat n + z) (mNeg a (Int.ofNat (m+1))).symm)
  | negSucc n =>
    cases c with
    | ofNat m =>
      rw [aComm, aComm (a*Int.negSucc n)]
      exact (distMixed a m (n+1)).trans (congrArg (fun z => a*Int.ofNat m + z) (mNeg a (Int.ofNat (n+1))).symm)
    | negSucc m =>
      change a * (-Int.ofNat (n+1) + -Int.ofNat (m+1)) =
        a * (-Int.ofNat (n+1)) + a * (-Int.ofNat (m+1))
      rw [← negAdd,mNeg,distPos,negAdd,mNeg,mNeg]
theorem distR (a b c : Int) : (a+b)*c = a*c+b*c := by
  rw [mComm,dist,mComm c a,mComm c b]
end Exact

namespace Series
open Exact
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
def values : List Int → Int
  | [] => 1
  | a::t => a*values t
inductive Atom where
  | P (n d : Nat)
  | M (n d : Nat)
  deriving DecidableEq, Repr

open Atom

def read (x : Int) : Atom → Int
  | P n d => G (x^d) n
  | M n d => G (-(x^d)) n

def total (x : Int) (xs : List Atom) := values (xs.map (read x))
def signedCoeffs (s : Int) (d : Nat) : Nat → Poly
  | 0 => []
  | 1 => [1]
  | n+2 => 1 :: (List.replicate (d-1) 0 ++ (signedCoeffs s d (n+1)).map (fun v => s*v))
def enc : Atom → Poly
  | P n d => signedCoeffs 1 d n
  | M n d => signedCoeffs (-1) d n

def proper : Atom → Bool
  | P n d | M n d => decide (n ≥ 2 ∧ d ≥ 1)
def agrees (a b : List Atom) : Bool :=
  a.all proper && b.all proper && decide (product (a.map enc) = product (b.map enc))

theorem unpair (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => exact False.elim ((by decide : false ≠ true) h)
  | true => exact ⟨rfl,h⟩
theorem vPlus (x : Int) (a b : Poly) :
    val x (plus a b) = val x a + val x b := by
  induction a generalizing b with
  | nil => cases b <;> exact (zeroA _).symm
  | cons h t ih =>
    cases b with
    | nil => exact (aZero _).symm
    | cons v w =>
      change (h+v)+x*val x (plus t w) = (h+x*val x t)+(v+x*val x w)
      rw [ih,dist,shuffle]
theorem vScale (x k : Int) (b : Poly) :
    val x (b.map fun v => k*v) = k*val x b := by
  induction b with
  | nil => exact (Int.mul_zero k).symm
  | cons a t ih =>
    change k*a + x*val x (t.map fun v => k*v) = k*(a+x*val x t)
    rw [ih,dist,← mAssoc,← mAssoc k x,mComm x k]
theorem vMul (x : Int) (a b : Poly) :
    val x (mul a b) = val x a * val x b := by
  induction a with
  | nil => exact (zeroM _).symm
  | cons u t ih =>
    change val x (plus (b.map fun z => u*z) (0::mul t b)) = (u + x*val x t)*val x b
    rw [vPlus,vScale]
    change u * val x b + (0+x*val x (mul t b)) = _
    rw [zeroA,ih,distR,mAssoc]
theorem padding (x : Int) (p : Poly) (n : Nat) :
    val x (List.replicate n 0 ++ p) = x^n * val x p := by
  induction n with
  | zero => exact (oneM _).symm
  | succ n ih =>
    change 0+x*val x (List.replicate n 0 ++ p) = _
    rw [zeroA,ih,Int.pow_succ,mComm (x^n) x,mAssoc]
theorem signed (x s : Int) (d n : Nat) (hd : 0 < d) :
    val x (signedCoeffs s d n) = G (s*x^d) n := by
  cases d with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hd)
  | succ k =>
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero =>
        change 1+x*0 = 1+(s*x^(k+1))*0
        rw [Int.mul_zero,Int.mul_zero]
      | succ n =>
        change 1+x*val x (List.replicate k 0 ++ (signedCoeffs s (k+1) (n+1)).map (fun v => s*v)) =
          1+(s*x^(k+1))*G (s*x^(k+1)) (n+1)
        rw [padding,vScale,ih,← mAssoc x, mComm x (x^k), ← Int.pow_succ, ← mAssoc,mComm (x^(k+1)) s]
theorem encOK (x : Int) (a : Atom) (h : proper a = true) : val x (enc a) = read x a := by
  cases a with
  | P n d =>
    have ok : n ≥ 2 ∧ d ≥ 1 := of_decide_eq_true h
    have u := signed x 1 d n ok.2
    rw [oneM] at u
    exact u
  | M n d =>
    have ok : n ≥ 2 ∧ d ≥ 1 := of_decide_eq_true h
    have u := signed x (-1) d n ok.2
    rw [negM,oneM] at u
    exact u
theorem listOK (x : Int) (as : List Atom) (ok : as.all proper = true) :
    val x (product (as.map enc)) = total x as := by
  induction as with
  | nil =>
    change 1+x*0 = 1
    rw [Int.mul_zero,aZero]
  | cons a as ih =>
    have both := unpair (proper a) (as.all proper) ok
    change val x (mul (enc a) (product (as.map enc))) = read x a * total x as
    rw [vMul,encOK x a both.1,ih both.2]
theorem agreesSound (a b : List Atom) (h : agrees a b = true) :
    ∀ x : Int, total x a = total x b := by
  have hk := unpair (a.all proper && b.all proper)
    (decide (product (a.map enc) = product (b.map enc))) h
  have hab := unpair _ _ hk.1
  have e := of_decide_eq_true hk.2
  intro x
  exact (listOK x a hab.1).symm.trans ((congrArg (val x) e).trans (listOK x b hab.2))
theorem counterexample (l r : List Atom) (x : Int)
    (h : total x l ≠ total x r) : ¬ (∀ y : Int, total y l = total y r) :=
  fun H => h (H x)
end Series

#print axioms Ground.left
#print axioms Ground.right
#print axioms Ground.row
#print axioms Ground.occurrence
#print axioms Ground.edges
#print axioms Ground.consecutive
#print axioms Ground.Link
#print axioms Ground.linked
#print axioms Ground.bothLinks
#print axioms Ground.linkedValue
#print axioms Ground.eval
#print axioms Ground.lhs
#print axioms Ground.statement
#print axioms Ground.integers
#print axioms Ground.decode
#print axioms Ground.sameSyntax
#print axioms Ground.Holds
#print axioms Ground.Policy
#print axioms Ground.extend
#print axioms Ground.sound
#print axioms Ground.coreSound
#print axioms Ground.closed
#print axioms Ground.noClosedFalse
#print axioms Ground.useBoth
#print axioms Ground.applyBoth
#print axioms Ground.Laws.three
#print axioms Ground.Laws.nine
#print axioms Ground.Laws.zadd
#print axioms Ground.Laws.undo
#print axioms Ground.Laws.posAdd
#print axioms Ground.Laws.posThree
#print axioms Ground.Laws.squareThree
#print axioms Ground.Laws.increase
#print axioms Ground.Laws.incSquare
#print axioms Ground.Laws.injectPos
#print axioms Ground.Laws.positiveRoot
#print axioms Ground.Laws.scene
#print axioms Ground.Laws.fromNodes
#print axioms Ground.negativeThree
#print axioms Ground.wrongRef
#print axioms Ground.missingEq
#print axioms Ground.pmul
#print axioms Ground.pairBreak
#print axioms Ground.natRoot
#print axioms Ground.bothRoots
#print axioms Ground.integerSolution
#print axioms Minimal.Prime
#print axioms Minimal.scan
#print axioms Minimal.assoc
#print axioms Minimal.chain
#print axioms Minimal.factorBound
#print axioms Minimal.testFactor
#print axioms Minimal.primeFactor
#print axioms Minimal.cover
#print axioms Minimal.separate
#print axioms Minimal.above
#print axioms Minimal.bound
#print axioms Minimal.infinite
#print axioms Minimal.Covered
#print axioms Minimal.Factor
#print axioms Minimal.Outside
#print axioms Minimal.Ceiling
#print axioms Minimal.First
#print axioms Minimal.Second
#print axioms Minimal.Third
#print axioms Minimal.Fourth
#print axioms Minimal.Facts
#print axioms Minimal.thirdProof
#print axioms Minimal.fourthProof
#print axioms Minimal.factsHold
#print axioms Minimal.primeTree
#print axioms Minimal.infiniteFromNodes
#print axioms Exact.up
#print axioms Exact.down
#print axioms Exact.downUp
#print axioms Exact.upDown
#print axioms Exact.stepBoth
#print axioms Exact.zeroR
#print axioms Exact.zeroL
#print axioms Exact.subUp
#print axioms Exact.subDown
#print axioms Exact.aComm
#print axioms Exact.aZero
#print axioms Exact.zeroA
#print axioms Exact.aUp
#print axioms Exact.aDown
#print axioms Exact.aAssoc
#print axioms Exact.shuffle
#print axioms Exact.subSelf
#print axioms Exact.opposite
#print axioms Exact.cancel
#print axioms Exact.negAdd
#print axioms Exact.mComm
#print axioms Exact.mOne
#print axioms Exact.oneM
#print axioms Exact.zeroM
#print axioms Exact.negM
#print axioms Exact.mNeg
#print axioms Exact.signs
#print axioms Exact.mAssoc
#print axioms Exact.distPos
#print axioms Exact.distSmall
#print axioms Exact.distMixed
#print axioms Exact.dist
#print axioms Exact.distR
#print axioms Series.Poly
#print axioms Series.val
#print axioms Series.plus
#print axioms Series.mul
#print axioms Series.product
#print axioms Series.G
#print axioms Series.values
#print axioms Series.read
#print axioms Series.total
#print axioms Series.signedCoeffs
#print axioms Series.enc
#print axioms Series.proper
#print axioms Series.agrees
#print axioms Series.unpair
#print axioms Series.vPlus
#print axioms Series.vScale
#print axioms Series.vMul
#print axioms Series.padding
#print axioms Series.signed
#print axioms Series.encOK
#print axioms Series.listOK
#print axioms Series.agreesSound
#print axioms Series.counterexample
