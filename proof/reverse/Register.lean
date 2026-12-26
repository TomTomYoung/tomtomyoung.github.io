import Proofs2_1
import Proofs2_2
import Proofs2_3
import Proofs3_1
import Proofs3_2
import Proofs3_3
import Proofs4_1
import Proofs4_2
import Refute
import Use
import No
import Close
namespace AutoSum
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1024

abbrev Entry := Nat × Nat × Nat × Nat
def statement (e : Entry) : Prop := Goal e.1 e.2.1 e.2.2.1 e.2.2.2
def RightAnswers (xs : List (Entry × Bool)) : Prop :=
  ∀ item ∈ xs, statement item.1 ↔ item.2 = true

theorem yes (d m r h : Nat) (p : Goal d m r h) {xs : List (Entry × Bool)}
    (tail : RightAnswers xs) : RightAnswers (((d,m,r,h),true)::xs) := by
  intro item mem
  rcases List.mem_cons.mp mem with rfl|rest
  · exact ⟨fun _ => rfl,fun _ => p⟩
  · exact tail _ rest

theorem no (d m r h : Nat) (p : ¬ Goal d m r h) {xs : List (Entry × Bool)}
    (tail : RightAnswers xs) : RightAnswers (((d,m,r,h),false)::xs) := by
  intro item mem
  rcases List.mem_cons.mp mem with rfl|rest
  · exact ⟨fun h => False.elim (p h),fun h => by contradiction⟩
  · exact tail _ rest

theorem emptyRight : RightAnswers [] := by
  intro item mem
  simp at mem

theorem appendRight {xs ys : List (Entry × Bool)} (l : RightAnswers xs)
    (r : RightAnswers ys) : RightAnswers (xs ++ ys) := by
  intro item mem
  rcases List.mem_append.mp mem with h|h
  · exact l _ h
  · exact r _ h

-- Define the original problem set independently of all answers.
def expected : List Entry :=
  ([2,3,4].flatMap fun h => (List.range' 1 6).flatMap fun d =>
    (List.range' 1 4).flatMap fun m =>
    (List.range' 2 (m+1)).map fun r => (d,m,r,h)) ++
  ([8,12,18,24,30,36,60].flatMap fun d =>
    [(1,2),(1,4),(1,6),(2,3),(3,4),(6,6)].flatMap fun z =>
    [3,4].map fun h => (d,z.1,z.2,h))


def part0 : List (Entry × Bool) := [
  ((1, 1, 2, 2),false),
  ((1, 1, 3, 2),false),
  ((1, 2, 2, 2),false),
  ((1, 2, 3, 2),false),
  ((1, 2, 4, 2),true),
  ((1, 3, 2, 2),false),
  ((1, 3, 3, 2),false),
  ((1, 3, 4, 2),false),
  ((1, 3, 5, 2),false),
  ((1, 4, 2, 2),false),
  ((1, 4, 3, 2),false),
  ((1, 4, 4, 2),true),
  ((1, 4, 5, 2),false),
  ((1, 4, 6, 2),true),
  ((2, 1, 2, 2),false),
  ((2, 1, 3, 2),true)]

theorem valid_part0 : RightAnswers part0 := by
  unfold part0
  apply no 1 1 2 2 s1_1_2_2
  apply no 1 1 3 2 s1_1_3_2
  apply no 1 2 2 2 s1_2_2_2
  apply no 1 2 3 2 s1_2_3_2
  apply yes 1 2 4 2 s1_2_4_2
  apply no 1 3 2 2 s1_3_2_2
  apply no 1 3 3 2 s1_3_3_2
  apply no 1 3 4 2 s1_3_4_2
  apply no 1 3 5 2 s1_3_5_2
  apply no 1 4 2 2 s1_4_2_2
  apply no 1 4 3 2 s1_4_3_2
  apply yes 1 4 4 2 s1_4_4_2
  apply no 1 4 5 2 s1_4_5_2
  apply yes 1 4 6 2 s1_4_6_2
  apply no 2 1 2 2 s2_1_2_2
  apply yes 2 1 3 2 s2_1_3_2
  exact emptyRight

def part1 : List (Entry × Bool) := [
  ((2, 2, 2, 2),false),
  ((2, 2, 3, 2),true),
  ((2, 2, 4, 2),true),
  ((2, 3, 2, 2),false),
  ((2, 3, 3, 2),true),
  ((2, 3, 4, 2),true),
  ((2, 3, 5, 2),true),
  ((2, 4, 2, 2),false),
  ((2, 4, 3, 2),true),
  ((2, 4, 4, 2),true),
  ((2, 4, 5, 2),true),
  ((2, 4, 6, 2),true),
  ((3, 1, 2, 2),false),
  ((3, 1, 3, 2),false),
  ((3, 2, 2, 2),true),
  ((3, 2, 3, 2),false)]

theorem valid_part1 : RightAnswers part1 := by
  unfold part1
  apply no 2 2 2 2 s2_2_2_2
  apply yes 2 2 3 2 s2_2_3_2
  apply yes 2 2 4 2 s2_2_4_2
  apply no 2 3 2 2 s2_3_2_2
  apply yes 2 3 3 2 s2_3_3_2
  apply yes 2 3 4 2 s2_3_4_2
  apply yes 2 3 5 2 s2_3_5_2
  apply no 2 4 2 2 s2_4_2_2
  apply yes 2 4 3 2 s2_4_3_2
  apply yes 2 4 4 2 s2_4_4_2
  apply yes 2 4 5 2 s2_4_5_2
  apply yes 2 4 6 2 s2_4_6_2
  apply no 3 1 2 2 s3_1_2_2
  apply no 3 1 3 2 s3_1_3_2
  apply yes 3 2 2 2 s3_2_2_2
  apply no 3 2 3 2 s3_2_3_2
  exact emptyRight

def part2 : List (Entry × Bool) := [
  ((3, 2, 4, 2),true),
  ((3, 3, 2, 2),true),
  ((3, 3, 3, 2),false),
  ((3, 3, 4, 2),true),
  ((3, 3, 5, 2),true),
  ((3, 4, 2, 2),true),
  ((3, 4, 3, 2),false),
  ((3, 4, 4, 2),true),
  ((3, 4, 5, 2),true),
  ((3, 4, 6, 2),true),
  ((4, 1, 2, 2),false),
  ((4, 1, 3, 2),true),
  ((4, 2, 2, 2),false),
  ((4, 2, 3, 2),true),
  ((4, 2, 4, 2),true),
  ((4, 3, 2, 2),false)]

theorem valid_part2 : RightAnswers part2 := by
  unfold part2
  apply yes 3 2 4 2 s3_2_4_2
  apply yes 3 3 2 2 s3_3_2_2
  apply no 3 3 3 2 s3_3_3_2
  apply yes 3 3 4 2 s3_3_4_2
  apply yes 3 3 5 2 s3_3_5_2
  apply yes 3 4 2 2 s3_4_2_2
  apply no 3 4 3 2 s3_4_3_2
  apply yes 3 4 4 2 s3_4_4_2
  apply yes 3 4 5 2 s3_4_5_2
  apply yes 3 4 6 2 s3_4_6_2
  apply no 4 1 2 2 s4_1_2_2
  apply yes 4 1 3 2 s4_1_3_2
  apply no 4 2 2 2 s4_2_2_2
  apply yes 4 2 3 2 s4_2_3_2
  apply yes 4 2 4 2 s4_2_4_2
  apply no 4 3 2 2 s4_3_2_2
  exact emptyRight

def part3 : List (Entry × Bool) := [
  ((4, 3, 3, 2),true),
  ((4, 3, 4, 2),true),
  ((4, 3, 5, 2),true),
  ((4, 4, 2, 2),false),
  ((4, 4, 3, 2),true),
  ((4, 4, 4, 2),true),
  ((4, 4, 5, 2),true),
  ((4, 4, 6, 2),true),
  ((5, 1, 2, 2),false),
  ((5, 1, 3, 2),false),
  ((5, 2, 2, 2),true),
  ((5, 2, 3, 2),false),
  ((5, 2, 4, 2),true),
  ((5, 3, 2, 2),false),
  ((5, 3, 3, 2),true),
  ((5, 3, 4, 2),true)]

theorem valid_part3 : RightAnswers part3 := by
  unfold part3
  apply yes 4 3 3 2 s4_3_3_2
  apply yes 4 3 4 2 s4_3_4_2
  apply yes 4 3 5 2 s4_3_5_2
  apply no 4 4 2 2 s4_4_2_2
  apply yes 4 4 3 2 s4_4_3_2
  apply yes 4 4 4 2 s4_4_4_2
  apply yes 4 4 5 2 s4_4_5_2
  apply yes 4 4 6 2 s4_4_6_2
  apply no 5 1 2 2 s5_1_2_2
  apply no 5 1 3 2 s5_1_3_2
  apply yes 5 2 2 2 s5_2_2_2
  apply no 5 2 3 2 s5_2_3_2
  apply yes 5 2 4 2 s5_2_4_2
  apply no 5 3 2 2 s5_3_2_2
  apply yes 5 3 3 2 s5_3_3_2
  apply yes 5 3 4 2 s5_3_4_2
  exact emptyRight

def part4 : List (Entry × Bool) := [
  ((5, 3, 5, 2),false),
  ((5, 4, 2, 2),true),
  ((5, 4, 3, 2),true),
  ((5, 4, 4, 2),true),
  ((5, 4, 5, 2),false),
  ((5, 4, 6, 2),true),
  ((6, 1, 2, 2),true),
  ((6, 1, 3, 2),true),
  ((6, 2, 2, 2),true),
  ((6, 2, 3, 2),true),
  ((6, 2, 4, 2),true),
  ((6, 3, 2, 2),true),
  ((6, 3, 3, 2),true),
  ((6, 3, 4, 2),true),
  ((6, 3, 5, 2),true),
  ((6, 4, 2, 2),true)]

theorem valid_part4 : RightAnswers part4 := by
  unfold part4
  apply no 5 3 5 2 s5_3_5_2
  apply yes 5 4 2 2 s5_4_2_2
  apply yes 5 4 3 2 s5_4_3_2
  apply yes 5 4 4 2 s5_4_4_2
  apply no 5 4 5 2 s5_4_5_2
  apply yes 5 4 6 2 s5_4_6_2
  apply yes 6 1 2 2 s6_1_2_2
  apply yes 6 1 3 2 s6_1_3_2
  apply yes 6 2 2 2 s6_2_2_2
  apply yes 6 2 3 2 s6_2_3_2
  apply yes 6 2 4 2 s6_2_4_2
  apply yes 6 3 2 2 s6_3_2_2
  apply yes 6 3 3 2 s6_3_3_2
  apply yes 6 3 4 2 s6_3_4_2
  apply yes 6 3 5 2 s6_3_5_2
  apply yes 6 4 2 2 s6_4_2_2
  exact emptyRight

def part5 : List (Entry × Bool) := [
  ((6, 4, 3, 2),true),
  ((6, 4, 4, 2),true),
  ((6, 4, 5, 2),true),
  ((6, 4, 6, 2),true),
  ((1, 1, 2, 3),false),
  ((1, 1, 3, 3),false),
  ((1, 2, 2, 3),false),
  ((1, 2, 3, 3),false),
  ((1, 2, 4, 3),false),
  ((1, 3, 2, 3),false),
  ((1, 3, 3, 3),false),
  ((1, 3, 4, 3),false),
  ((1, 3, 5, 3),false),
  ((1, 4, 2, 3),false),
  ((1, 4, 3, 3),false),
  ((1, 4, 4, 3),false)]

theorem valid_part5 : RightAnswers part5 := by
  unfold part5
  apply yes 6 4 3 2 s6_4_3_2
  apply yes 6 4 4 2 s6_4_4_2
  apply yes 6 4 5 2 s6_4_5_2
  apply yes 6 4 6 2 s6_4_6_2
  apply no 1 1 2 3 s1_1_2_3
  apply no 1 1 3 3 s1_1_3_3
  apply no 1 2 2 3 s1_2_2_3
  apply no 1 2 3 3 s1_2_3_3
  apply no 1 2 4 3 s1_2_4_3
  apply no 1 3 2 3 s1_3_2_3
  apply no 1 3 3 3 s1_3_3_3
  apply no 1 3 4 3 s1_3_4_3
  apply no 1 3 5 3 s1_3_5_3
  apply no 1 4 2 3 s1_4_2_3
  apply no 1 4 3 3 s1_4_3_3
  apply no 1 4 4 3 s1_4_4_3
  exact emptyRight

def part6 : List (Entry × Bool) := [
  ((1, 4, 5, 3),false),
  ((1, 4, 6, 3),true),
  ((2, 1, 2, 3),false),
  ((2, 1, 3, 3),false),
  ((2, 2, 2, 3),false),
  ((2, 2, 3, 3),false),
  ((2, 2, 4, 3),false),
  ((2, 3, 2, 3),false),
  ((2, 3, 3, 3),false),
  ((2, 3, 4, 3),false),
  ((2, 3, 5, 3),false),
  ((2, 4, 2, 3),false),
  ((2, 4, 3, 3),false),
  ((2, 4, 4, 3),false),
  ((2, 4, 5, 3),false),
  ((2, 4, 6, 3),true)]

theorem valid_part6 : RightAnswers part6 := by
  unfold part6
  apply no 1 4 5 3 s1_4_5_3
  apply yes 1 4 6 3 s1_4_6_3
  apply no 2 1 2 3 s2_1_2_3
  apply no 2 1 3 3 s2_1_3_3
  apply no 2 2 2 3 s2_2_2_3
  apply no 2 2 3 3 s2_2_3_3
  apply no 2 2 4 3 s2_2_4_3
  apply no 2 3 2 3 s2_3_2_3
  apply no 2 3 3 3 s2_3_3_3
  apply no 2 3 4 3 s2_3_4_3
  apply no 2 3 5 3 s2_3_5_3
  apply no 2 4 2 3 s2_4_2_3
  apply no 2 4 3 3 s2_4_3_3
  apply no 2 4 4 3 s2_4_4_3
  apply no 2 4 5 3 s2_4_5_3
  apply yes 2 4 6 3 s2_4_6_3
  exact emptyRight

def part7 : List (Entry × Bool) := [
  ((3, 1, 2, 3),false),
  ((3, 1, 3, 3),false),
  ((3, 2, 2, 3),false),
  ((3, 2, 3, 3),false),
  ((3, 2, 4, 3),true),
  ((3, 3, 2, 3),false),
  ((3, 3, 3, 3),false),
  ((3, 3, 4, 3),false),
  ((3, 3, 5, 3),false),
  ((3, 4, 2, 3),false),
  ((3, 4, 3, 3),false),
  ((3, 4, 4, 3),true),
  ((3, 4, 5, 3),false),
  ((3, 4, 6, 3),true),
  ((4, 1, 2, 3),false),
  ((4, 1, 3, 3),false)]

theorem valid_part7 : RightAnswers part7 := by
  unfold part7
  apply no 3 1 2 3 s3_1_2_3
  apply no 3 1 3 3 s3_1_3_3
  apply no 3 2 2 3 s3_2_2_3
  apply no 3 2 3 3 s3_2_3_3
  apply yes 3 2 4 3 s3_2_4_3
  apply no 3 3 2 3 s3_3_2_3
  apply no 3 3 3 3 s3_3_3_3
  apply no 3 3 4 3 s3_3_4_3
  apply no 3 3 5 3 s3_3_5_3
  apply no 3 4 2 3 s3_4_2_3
  apply no 3 4 3 3 s3_4_3_3
  apply yes 3 4 4 3 s3_4_4_3
  apply no 3 4 5 3 s3_4_5_3
  apply yes 3 4 6 3 s3_4_6_3
  apply no 4 1 2 3 s4_1_2_3
  apply no 4 1 3 3 s4_1_3_3
  exact emptyRight

def part8 : List (Entry × Bool) := [
  ((4, 2, 2, 3),false),
  ((4, 2, 3, 3),true),
  ((4, 2, 4, 3),false),
  ((4, 3, 2, 3),false),
  ((4, 3, 3, 3),true),
  ((4, 3, 4, 3),false),
  ((4, 3, 5, 3),true),
  ((4, 4, 2, 3),false),
  ((4, 4, 3, 3),true),
  ((4, 4, 4, 3),false),
  ((4, 4, 5, 3),true),
  ((4, 4, 6, 3),true),
  ((5, 1, 2, 3),false),
  ((5, 1, 3, 3),false),
  ((5, 2, 2, 3),false),
  ((5, 2, 3, 3),false)]

theorem valid_part8 : RightAnswers part8 := by
  unfold part8
  apply no 4 2 2 3 s4_2_2_3
  apply yes 4 2 3 3 s4_2_3_3
  apply no 4 2 4 3 s4_2_4_3
  apply no 4 3 2 3 s4_3_2_3
  apply yes 4 3 3 3 s4_3_3_3
  apply no 4 3 4 3 s4_3_4_3
  apply yes 4 3 5 3 s4_3_5_3
  apply no 4 4 2 3 s4_4_2_3
  apply yes 4 4 3 3 s4_4_3_3
  apply no 4 4 4 3 s4_4_4_3
  apply yes 4 4 5 3 s4_4_5_3
  apply yes 4 4 6 3 s4_4_6_3
  apply no 5 1 2 3 s5_1_2_3
  apply no 5 1 3 3 s5_1_3_3
  apply no 5 2 2 3 s5_2_2_3
  apply no 5 2 3 3 s5_2_3_3
  exact emptyRight

def part9 : List (Entry × Bool) := [
  ((5, 2, 4, 3),true),
  ((5, 3, 2, 3),false),
  ((5, 3, 3, 3),false),
  ((5, 3, 4, 3),false),
  ((5, 3, 5, 3),false),
  ((5, 4, 2, 3),false),
  ((5, 4, 3, 3),false),
  ((5, 4, 4, 3),true),
  ((5, 4, 5, 3),false),
  ((5, 4, 6, 3),true),
  ((6, 1, 2, 3),false),
  ((6, 1, 3, 3),false),
  ((6, 2, 2, 3),false),
  ((6, 2, 3, 3),false),
  ((6, 2, 4, 3),true),
  ((6, 3, 2, 3),false)]

theorem valid_part9 : RightAnswers part9 := by
  unfold part9
  apply yes 5 2 4 3 s5_2_4_3
  apply no 5 3 2 3 s5_3_2_3
  apply no 5 3 3 3 s5_3_3_3
  apply no 5 3 4 3 s5_3_4_3
  apply no 5 3 5 3 s5_3_5_3
  apply no 5 4 2 3 s5_4_2_3
  apply no 5 4 3 3 s5_4_3_3
  apply yes 5 4 4 3 s5_4_4_3
  apply no 5 4 5 3 s5_4_5_3
  apply yes 5 4 6 3 s5_4_6_3
  apply no 6 1 2 3 s6_1_2_3
  apply no 6 1 3 3 s6_1_3_3
  apply no 6 2 2 3 s6_2_2_3
  apply no 6 2 3 3 s6_2_3_3
  apply yes 6 2 4 3 s6_2_4_3
  apply no 6 3 2 3 s6_3_2_3
  exact emptyRight

def part10 : List (Entry × Bool) := [
  ((6, 3, 3, 3),false),
  ((6, 3, 4, 3),true),
  ((6, 3, 5, 3),true),
  ((6, 4, 2, 3),false),
  ((6, 4, 3, 3),false),
  ((6, 4, 4, 3),true),
  ((6, 4, 5, 3),true),
  ((6, 4, 6, 3),true),
  ((1, 1, 2, 4),false),
  ((1, 1, 3, 4),false),
  ((1, 2, 2, 4),false),
  ((1, 2, 3, 4),false),
  ((1, 2, 4, 4),false),
  ((1, 3, 2, 4),false),
  ((1, 3, 3, 4),false),
  ((1, 3, 4, 4),false)]

theorem valid_part10 : RightAnswers part10 := by
  unfold part10
  apply no 6 3 3 3 s6_3_3_3
  apply yes 6 3 4 3 s6_3_4_3
  apply yes 6 3 5 3 s6_3_5_3
  apply no 6 4 2 3 s6_4_2_3
  apply no 6 4 3 3 s6_4_3_3
  apply yes 6 4 4 3 s6_4_4_3
  apply yes 6 4 5 3 s6_4_5_3
  apply yes 6 4 6 3 s6_4_6_3
  apply no 1 1 2 4 s1_1_2_4
  apply no 1 1 3 4 s1_1_3_4
  apply no 1 2 2 4 s1_2_2_4
  apply no 1 2 3 4 s1_2_3_4
  apply no 1 2 4 4 s1_2_4_4
  apply no 1 3 2 4 s1_3_2_4
  apply no 1 3 3 4 s1_3_3_4
  apply no 1 3 4 4 s1_3_4_4
  exact emptyRight

def part11 : List (Entry × Bool) := [
  ((1, 3, 5, 4),false),
  ((1, 4, 2, 4),false),
  ((1, 4, 3, 4),false),
  ((1, 4, 4, 4),false),
  ((1, 4, 5, 4),false),
  ((1, 4, 6, 4),false),
  ((2, 1, 2, 4),false),
  ((2, 1, 3, 4),false),
  ((2, 2, 2, 4),false),
  ((2, 2, 3, 4),false),
  ((2, 2, 4, 4),false),
  ((2, 3, 2, 4),false),
  ((2, 3, 3, 4),false),
  ((2, 3, 4, 4),false),
  ((2, 3, 5, 4),false),
  ((2, 4, 2, 4),false)]

theorem valid_part11 : RightAnswers part11 := by
  unfold part11
  apply no 1 3 5 4 s1_3_5_4
  apply no 1 4 2 4 s1_4_2_4
  apply no 1 4 3 4 s1_4_3_4
  apply no 1 4 4 4 s1_4_4_4
  apply no 1 4 5 4 s1_4_5_4
  apply no 1 4 6 4 s1_4_6_4
  apply no 2 1 2 4 s2_1_2_4
  apply no 2 1 3 4 s2_1_3_4
  apply no 2 2 2 4 s2_2_2_4
  apply no 2 2 3 4 s2_2_3_4
  apply no 2 2 4 4 s2_2_4_4
  apply no 2 3 2 4 s2_3_2_4
  apply no 2 3 3 4 s2_3_3_4
  apply no 2 3 4 4 s2_3_4_4
  apply no 2 3 5 4 s2_3_5_4
  apply no 2 4 2 4 s2_4_2_4
  exact emptyRight

def part12 : List (Entry × Bool) := [
  ((2, 4, 3, 4),false),
  ((2, 4, 4, 4),false),
  ((2, 4, 5, 4),false),
  ((2, 4, 6, 4),true),
  ((3, 1, 2, 4),false),
  ((3, 1, 3, 4),false),
  ((3, 2, 2, 4),false),
  ((3, 2, 3, 4),false),
  ((3, 2, 4, 4),true),
  ((3, 3, 2, 4),false),
  ((3, 3, 3, 4),false),
  ((3, 3, 4, 4),false),
  ((3, 3, 5, 4),false),
  ((3, 4, 2, 4),false),
  ((3, 4, 3, 4),false),
  ((3, 4, 4, 4),true)]

theorem valid_part12 : RightAnswers part12 := by
  unfold part12
  apply no 2 4 3 4 s2_4_3_4
  apply no 2 4 4 4 s2_4_4_4
  apply no 2 4 5 4 s2_4_5_4
  apply yes 2 4 6 4 s2_4_6_4
  apply no 3 1 2 4 s3_1_2_4
  apply no 3 1 3 4 s3_1_3_4
  apply no 3 2 2 4 s3_2_2_4
  apply no 3 2 3 4 s3_2_3_4
  apply yes 3 2 4 4 s3_2_4_4
  apply no 3 3 2 4 s3_3_2_4
  apply no 3 3 3 4 s3_3_3_4
  apply no 3 3 4 4 s3_3_4_4
  apply no 3 3 5 4 s3_3_5_4
  apply no 3 4 2 4 s3_4_2_4
  apply no 3 4 3 4 s3_4_3_4
  apply yes 3 4 4 4 s3_4_4_4
  exact emptyRight

def part13 : List (Entry × Bool) := [
  ((3, 4, 5, 4),false),
  ((3, 4, 6, 4),true),
  ((4, 1, 2, 4),false),
  ((4, 1, 3, 4),false),
  ((4, 2, 2, 4),false),
  ((4, 2, 3, 4),false),
  ((4, 2, 4, 4),false),
  ((4, 3, 2, 4),false),
  ((4, 3, 3, 4),false),
  ((4, 3, 4, 4),false),
  ((4, 3, 5, 4),false),
  ((4, 4, 2, 4),false),
  ((4, 4, 3, 4),false),
  ((4, 4, 4, 4),false),
  ((4, 4, 5, 4),false),
  ((4, 4, 6, 4),true)]

theorem valid_part13 : RightAnswers part13 := by
  unfold part13
  apply no 3 4 5 4 s3_4_5_4
  apply yes 3 4 6 4 s3_4_6_4
  apply no 4 1 2 4 s4_1_2_4
  apply no 4 1 3 4 s4_1_3_4
  apply no 4 2 2 4 s4_2_2_4
  apply no 4 2 3 4 s4_2_3_4
  apply no 4 2 4 4 s4_2_4_4
  apply no 4 3 2 4 s4_3_2_4
  apply no 4 3 3 4 s4_3_3_4
  apply no 4 3 4 4 s4_3_4_4
  apply no 4 3 5 4 s4_3_5_4
  apply no 4 4 2 4 s4_4_2_4
  apply no 4 4 3 4 s4_4_3_4
  apply no 4 4 4 4 s4_4_4_4
  apply no 4 4 5 4 s4_4_5_4
  apply yes 4 4 6 4 s4_4_6_4
  exact emptyRight

def part14 : List (Entry × Bool) := [
  ((5, 1, 2, 4),false),
  ((5, 1, 3, 4),false),
  ((5, 2, 2, 4),false),
  ((5, 2, 3, 4),false),
  ((5, 2, 4, 4),true),
  ((5, 3, 2, 4),false),
  ((5, 3, 3, 4),false),
  ((5, 3, 4, 4),false),
  ((5, 3, 5, 4),false),
  ((5, 4, 2, 4),false),
  ((5, 4, 3, 4),false),
  ((5, 4, 4, 4),true),
  ((5, 4, 5, 4),false),
  ((5, 4, 6, 4),true),
  ((6, 1, 2, 4),false),
  ((6, 1, 3, 4),false)]

theorem valid_part14 : RightAnswers part14 := by
  unfold part14
  apply no 5 1 2 4 s5_1_2_4
  apply no 5 1 3 4 s5_1_3_4
  apply no 5 2 2 4 s5_2_2_4
  apply no 5 2 3 4 s5_2_3_4
  apply yes 5 2 4 4 s5_2_4_4
  apply no 5 3 2 4 s5_3_2_4
  apply no 5 3 3 4 s5_3_3_4
  apply no 5 3 4 4 s5_3_4_4
  apply no 5 3 5 4 s5_3_5_4
  apply no 5 4 2 4 s5_4_2_4
  apply no 5 4 3 4 s5_4_3_4
  apply yes 5 4 4 4 s5_4_4_4
  apply no 5 4 5 4 s5_4_5_4
  apply yes 5 4 6 4 s5_4_6_4
  apply no 6 1 2 4 s6_1_2_4
  apply no 6 1 3 4 s6_1_3_4
  exact emptyRight

def part15 : List (Entry × Bool) := [
  ((6, 2, 2, 4),false),
  ((6, 2, 3, 4),false),
  ((6, 2, 4, 4),true),
  ((6, 3, 2, 4),false),
  ((6, 3, 3, 4),false),
  ((6, 3, 4, 4),true),
  ((6, 3, 5, 4),true),
  ((6, 4, 2, 4),false),
  ((6, 4, 3, 4),false),
  ((6, 4, 4, 4),true),
  ((6, 4, 5, 4),true),
  ((6, 4, 6, 4),true),
  ((8, 1, 2, 3),false),
  ((8, 1, 2, 4),false),
  ((8, 1, 4, 3),false),
  ((8, 1, 4, 4),false)]

theorem valid_part15 : RightAnswers part15 := by
  unfold part15
  apply no 6 2 2 4 s6_2_2_4
  apply no 6 2 3 4 s6_2_3_4
  apply yes 6 2 4 4 s6_2_4_4
  apply no 6 3 2 4 s6_3_2_4
  apply no 6 3 3 4 s6_3_3_4
  apply yes 6 3 4 4 s6_3_4_4
  apply yes 6 3 5 4 s6_3_5_4
  apply no 6 4 2 4 s6_4_2_4
  apply no 6 4 3 4 s6_4_3_4
  apply yes 6 4 4 4 s6_4_4_4
  apply yes 6 4 5 4 s6_4_5_4
  apply yes 6 4 6 4 s6_4_6_4
  apply no 8 1 2 3 s8_1_2_3
  apply no 8 1 2 4 s8_1_2_4
  apply no 8 1 4 3 s8_1_4_3
  apply no 8 1 4 4 s8_1_4_4
  exact emptyRight

def part16 : List (Entry × Bool) := [
  ((8, 1, 6, 3),true),
  ((8, 1, 6, 4),false),
  ((8, 2, 3, 3),true),
  ((8, 2, 3, 4),true),
  ((8, 3, 4, 3),false),
  ((8, 3, 4, 4),false),
  ((8, 6, 6, 3),true),
  ((8, 6, 6, 4),true),
  ((12, 1, 2, 3),false),
  ((12, 1, 2, 4),false),
  ((12, 1, 4, 3),true),
  ((12, 1, 4, 4),true),
  ((12, 1, 6, 3),true),
  ((12, 1, 6, 4),true),
  ((12, 2, 3, 3),true),
  ((12, 2, 3, 4),false)]

theorem valid_part16 : RightAnswers part16 := by
  unfold part16
  apply yes 8 1 6 3 s8_1_6_3
  apply no 8 1 6 4 s8_1_6_4
  apply yes 8 2 3 3 s8_2_3_3
  apply yes 8 2 3 4 s8_2_3_4
  apply no 8 3 4 3 s8_3_4_3
  apply no 8 3 4 4 s8_3_4_4
  apply yes 8 6 6 3 s8_6_6_3
  apply yes 8 6 6 4 s8_6_6_4
  apply no 12 1 2 3 s12_1_2_3
  apply no 12 1 2 4 s12_1_2_4
  apply yes 12 1 4 3 s12_1_4_3
  apply yes 12 1 4 4 s12_1_4_4
  apply yes 12 1 6 3 s12_1_6_3
  apply yes 12 1 6 4 s12_1_6_4
  apply yes 12 2 3 3 s12_2_3_3
  apply no 12 2 3 4 s12_2_3_4
  exact emptyRight

def part17 : List (Entry × Bool) := [
  ((12, 3, 4, 3),true),
  ((12, 3, 4, 4),true),
  ((12, 6, 6, 3),true),
  ((12, 6, 6, 4),true),
  ((18, 1, 2, 3),false),
  ((18, 1, 2, 4),false),
  ((18, 1, 4, 3),true),
  ((18, 1, 4, 4),true),
  ((18, 1, 6, 3),true),
  ((18, 1, 6, 4),true),
  ((18, 2, 3, 3),false),
  ((18, 2, 3, 4),false),
  ((18, 3, 4, 3),true),
  ((18, 3, 4, 4),true),
  ((18, 6, 6, 3),true),
  ((18, 6, 6, 4),true)]

theorem valid_part17 : RightAnswers part17 := by
  unfold part17
  apply yes 12 3 4 3 s12_3_4_3
  apply yes 12 3 4 4 s12_3_4_4
  apply yes 12 6 6 3 s12_6_6_3
  apply yes 12 6 6 4 s12_6_6_4
  apply no 18 1 2 3 s18_1_2_3
  apply no 18 1 2 4 s18_1_2_4
  apply yes 18 1 4 3 s18_1_4_3
  apply yes 18 1 4 4 s18_1_4_4
  apply yes 18 1 6 3 s18_1_6_3
  apply yes 18 1 6 4 s18_1_6_4
  apply no 18 2 3 3 s18_2_3_3
  apply no 18 2 3 4 s18_2_3_4
  apply yes 18 3 4 3 s18_3_4_3
  apply yes 18 3 4 4 s18_3_4_4
  apply yes 18 6 6 3 s18_6_6_3
  apply yes 18 6 6 4 s18_6_6_4
  exact emptyRight

def part18 : List (Entry × Bool) := [
  ((24, 1, 2, 3),false),
  ((24, 1, 2, 4),false),
  ((24, 1, 4, 3),true),
  ((24, 1, 4, 4),true),
  ((24, 1, 6, 3),true),
  ((24, 1, 6, 4),true),
  ((24, 2, 3, 3),true),
  ((24, 2, 3, 4),true),
  ((24, 3, 4, 3),true),
  ((24, 3, 4, 4),true),
  ((24, 6, 6, 3),true),
  ((24, 6, 6, 4),true),
  ((30, 1, 2, 3),true),
  ((30, 1, 2, 4),true),
  ((30, 1, 4, 3),true),
  ((30, 1, 4, 4),true)]

theorem valid_part18 : RightAnswers part18 := by
  unfold part18
  apply no 24 1 2 3 s24_1_2_3
  apply no 24 1 2 4 s24_1_2_4
  apply yes 24 1 4 3 s24_1_4_3
  apply yes 24 1 4 4 s24_1_4_4
  apply yes 24 1 6 3 s24_1_6_3
  apply yes 24 1 6 4 s24_1_6_4
  apply yes 24 2 3 3 s24_2_3_3
  apply yes 24 2 3 4 s24_2_3_4
  apply yes 24 3 4 3 s24_3_4_3
  apply yes 24 3 4 4 s24_3_4_4
  apply yes 24 6 6 3 s24_6_6_3
  apply yes 24 6 6 4 s24_6_6_4
  apply yes 30 1 2 3 s30_1_2_3
  apply yes 30 1 2 4 s30_1_2_4
  apply yes 30 1 4 3 s30_1_4_3
  apply yes 30 1 4 4 s30_1_4_4
  exact emptyRight

def part19 : List (Entry × Bool) := [
  ((30, 1, 6, 3),true),
  ((30, 1, 6, 4),true),
  ((30, 2, 3, 3),true),
  ((30, 2, 3, 4),true),
  ((30, 3, 4, 3),true),
  ((30, 3, 4, 4),true),
  ((30, 6, 6, 3),true),
  ((30, 6, 6, 4),true),
  ((36, 1, 2, 3),true),
  ((36, 1, 2, 4),false),
  ((36, 1, 4, 3),true),
  ((36, 1, 4, 4),true),
  ((36, 1, 6, 3),true),
  ((36, 1, 6, 4),true),
  ((36, 2, 3, 3),true),
  ((36, 2, 3, 4),false)]

theorem valid_part19 : RightAnswers part19 := by
  unfold part19
  apply yes 30 1 6 3 s30_1_6_3
  apply yes 30 1 6 4 s30_1_6_4
  apply yes 30 2 3 3 s30_2_3_3
  apply yes 30 2 3 4 s30_2_3_4
  apply yes 30 3 4 3 s30_3_4_3
  apply yes 30 3 4 4 s30_3_4_4
  apply yes 30 6 6 3 s30_6_6_3
  apply yes 30 6 6 4 s30_6_6_4
  apply yes 36 1 2 3 s36_1_2_3
  apply no 36 1 2 4 s36_1_2_4
  apply yes 36 1 4 3 s36_1_4_3
  apply yes 36 1 4 4 s36_1_4_4
  apply yes 36 1 6 3 s36_1_6_3
  apply yes 36 1 6 4 s36_1_6_4
  apply yes 36 2 3 3 s36_2_3_3
  apply no 36 2 3 4 s36_2_3_4
  exact emptyRight

def part20 : List (Entry × Bool) := [
  ((36, 3, 4, 3),true),
  ((36, 3, 4, 4),true),
  ((36, 6, 6, 3),true),
  ((36, 6, 6, 4),true),
  ((60, 1, 2, 3),true),
  ((60, 1, 2, 4),true),
  ((60, 1, 4, 3),true),
  ((60, 1, 4, 4),true),
  ((60, 1, 6, 3),true),
  ((60, 1, 6, 4),true),
  ((60, 2, 3, 3),true),
  ((60, 2, 3, 4),true),
  ((60, 3, 4, 3),true),
  ((60, 3, 4, 4),true),
  ((60, 6, 6, 3),true),
  ((60, 6, 6, 4),true)]

theorem valid_part20 : RightAnswers part20 := by
  unfold part20
  apply yes 36 3 4 3 s36_3_4_3
  apply yes 36 3 4 4 s36_3_4_4
  apply yes 36 6 6 3 s36_6_6_3
  apply yes 36 6 6 4 s36_6_6_4
  apply yes 60 1 2 3 s60_1_2_3
  apply yes 60 1 2 4 s60_1_2_4
  apply yes 60 1 4 3 s60_1_4_3
  apply yes 60 1 4 4 s60_1_4_4
  apply yes 60 1 6 3 s60_1_6_3
  apply yes 60 1 6 4 s60_1_6_4
  apply yes 60 2 3 3 s60_2_3_3
  apply yes 60 2 3 4 s60_2_3_4
  apply yes 60 3 4 3 s60_3_4_3
  apply yes 60 3 4 4 s60_3_4_4
  apply yes 60 6 6 3 s60_6_6_3
  apply yes 60 6 6 4 s60_6_6_4
  exact emptyRight

def table := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20

theorem correct : RightAnswers table :=
  (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight (appendRight valid_part0 valid_part1) valid_part2) valid_part3) valid_part4) valid_part5) valid_part6) valid_part7) valid_part8) valid_part9) valid_part10) valid_part11) valid_part12) valid_part13) valid_part14) valid_part15) valid_part16) valid_part17) valid_part18) valid_part19) valid_part20)

theorem coverage : table.map Prod.fst = expected := by decide +kernel
-- Adjacent comparisons suffice for distinctness. The key is only used on this list.
def ordKey (e : Entry) :=
  let (d,m,r,h) := e
  if d ≤ 6 then ((h*10+d)*10+m)*10+r else 10000+((d*10+m)*10+r)*10+h

def rising : List Entry → Bool
  | [] => true
  | [_] => true
  | a::b::l => decide (ordKey a < ordKey b) && rising (b::l)

theorem risingPair (l : List Entry) (good : rising l = true) :
    l.Pairwise (fun u v => ordKey u < ordKey v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b t =>
      rw [rising,Bool.and_eq_true,decide_eq_true_eq] at good
      have tail := ih good.2
      refine List.pairwise_cons.mpr ⟨?_,tail⟩
      intro v mem
      rcases List.mem_cons.mp mem with rfl|hv
      · exact good.1
      · exact Nat.lt_trans good.1 ((List.pairwise_cons.mp tail).1 v hv)

theorem uniqueEntries : (table.map Prod.fst).Nodup := by
  have p := risingPair (table.map Prod.fst) (by decide +kernel)
  exact p.imp (fun {_ _} lt eq => Nat.ne_of_lt lt (congrArg ordKey eq))

theorem counts : table.length = 336 ∧ (table.filter Prod.snd).length = 154 ∧
    (table.filter fun z => !z.2).length = 182 := by decide +kernel

theorem classification336 : RightAnswers table ∧ table.map Prod.fst = expected ∧
    (table.map Prod.fst).Nodup ∧ table.length = 336 ∧
    (table.filter Prod.snd).length = 154 ∧ (table.filter fun z => !z.2).length = 182 :=
  ⟨correct,coverage,uniqueEntries,counts⟩
end AutoSum
