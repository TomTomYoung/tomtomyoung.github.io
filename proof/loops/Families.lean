import Sound
namespace ProofNodes.Forest
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem family_f0 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([] ++ copies [.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [] [.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f0

theorem family_f1 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq] ++ copies [.inc,.sq] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq] [.inc,.sq] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f1

theorem family_f2 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc] ++ copies [.sq,.inc] k ++ [.twice])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc] [.sq,.inc] [.twice]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f2

theorem family_f3 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice] ++ copies [.twice,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice] [.twice,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f3

theorem family_f4 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq] ++ copies [.sq] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq] [.sq] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f4

theorem family_f5 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc] ++ copies [.sq,.inc,.inc] k ++ [.twice])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc,.inc] [.sq,.inc,.inc] [.twice]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f5

theorem family_f6 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.twice] ++ copies [.sq,.inc,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc,.twice] [.sq,.inc,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f6

theorem family_f7 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.inc] ++ copies [.sq,.twice,.inc] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.inc] [.sq,.twice,.inc] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f7

theorem family_f8 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq] ++ copies [.twice,.sq] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq] [.twice,.sq] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f8

theorem family_f9 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc] ++ copies [.sq,.sq,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc] [.sq,.sq,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f9

theorem family_f10 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.twice] ++ copies [.twice,.sq,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.twice] [.twice,.sq,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f10

theorem family_f11 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.inc] ++ copies [.sq,.inc,.inc,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc,.inc,.inc] [.sq,.inc,.inc,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f11

theorem family_f12 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.twice] ++ copies [.sq,.inc,.inc,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc,.inc,.twice] [.sq,.inc,.inc,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f12

theorem family_f13 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.twice,.inc] ++ copies [.sq,.inc,.twice,.inc] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc,.twice,.inc] [.sq,.inc,.twice,.inc] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f13

theorem family_f14 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.twice,.twice] ++ copies [.sq,.inc,.twice,.twice] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.inc,.twice,.twice] [.sq,.inc,.twice,.twice] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f14

theorem family_f15 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc] ++ copies [.sq,.twice,.sq,.inc] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc] [.sq,.twice,.sq,.inc] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f15

theorem family_f16 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.twice] ++ copies [.sq,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.twice] [.sq,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f16

theorem family_f17 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc] ++ copies [.sq,.sq,.inc,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc,.inc] [.sq,.sq,.inc,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f17

theorem family_f18 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.twice] ++ copies [.sq,.sq,.inc,.twice] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc,.twice] [.sq,.sq,.inc,.twice] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f18

theorem family_f19 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.twice,.inc] ++ copies [.sq,.sq,.twice,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.twice,.inc] [.sq,.sq,.twice,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f19

theorem family_f20 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc,.inc] ++ copies [.sq,.twice,.sq,.inc,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc,.inc] [.sq,.twice,.sq,.inc,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f20

theorem family_f21 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc,.twice] ++ copies [.sq,.twice,.sq,.inc,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc,.twice] [.sq,.twice,.sq,.inc,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f21

theorem family_f22 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.twice,.inc] ++ copies [.sq,.twice,.sq,.twice,.inc] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.twice,.inc] [.sq,.twice,.sq,.twice,.inc] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f22

theorem family_f23 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc,.inc] ++ copies [.sq,.sq,.inc,.inc,.inc] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc,.inc,.inc] [.sq,.sq,.inc,.inc,.inc] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f23

theorem family_f24 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc,.twice] ++ copies [.sq,.sq,.inc,.inc,.twice] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc,.inc,.twice] [.sq,.sq,.inc,.inc,.twice] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f24

theorem family_f25 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.twice,.inc] ++ copies [.sq,.sq,.inc,.twice,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc,.twice,.inc] [.sq,.sq,.inc,.twice,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f25

theorem family_f26 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.twice,.twice] ++ copies [.sq,.sq,.inc,.twice,.twice] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.sq,.inc,.twice,.twice] [.sq,.sq,.inc,.twice,.twice] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f26

theorem family_f27 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc,.inc,.inc] ++ copies [.sq,.twice,.sq,.inc,.inc,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc,.inc,.inc] [.sq,.twice,.sq,.inc,.inc,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f27

theorem family_f28 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc,.inc,.twice] ++ copies [.sq,.twice,.sq,.inc,.inc,.twice] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc,.inc,.twice] [.sq,.twice,.sq,.inc,.inc,.twice] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f28

theorem family_f29 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc,.twice,.inc] ++ copies [.sq,.twice,.sq,.inc,.twice,.inc] k ++ [.sq])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc,.twice,.inc] [.sq,.twice,.sq,.inc,.twice,.inc] [.sq]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f29

theorem family_f30 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.inc,.twice,.twice] ++ copies [.sq,.twice,.sq,.inc,.twice,.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .f0 [.sq,.twice,.sq,.inc,.twice,.twice] [.sq,.twice,.sq,.inc,.twice,.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_f30

theorem family_m2r0 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([] ++ copies [.inc] k ++ [.twice])) t) :=
  anyPrefix pre _ (pump .m2r0 [] [.inc] [.twice]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m2r0

theorem family_m2r1 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.twice] ++ copies [.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .m2r0 [.twice] [.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m2r1

theorem family_m2r2 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.twice,.inc] ++ copies [.sq] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .m2r0 [.twice,.inc] [.sq] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m2r2

theorem family_m3r0 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([] ++ copies [.inc] k ++ [.sq,.inc,.sq,.inc,.inc])) t) :=
  anyPrefix pre _ (pump .m3r0 [] [.inc] [.sq,.inc,.sq,.inc,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r0

theorem family_m3r1 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq] ++ copies [.sq] k ++ [.inc,.sq,.inc,.inc])) t) :=
  anyPrefix pre _ (pump .m3r0 [.sq] [.sq] [.inc,.sq,.inc,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r1

theorem family_m3r2 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc] ++ copies [.twice] k ++ [.sq,.inc,.inc])) t) :=
  anyPrefix pre _ (pump .m3r0 [.sq,.inc] [.twice] [.sq,.inc,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r2

theorem family_m3r3 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice] ++ copies [.inc,.twice] k ++ [.inc,.inc,.sq,.inc,.inc])) t) :=
  anyPrefix pre _ (pump .m3r0 [.sq,.twice] [.inc,.twice] [.inc,.inc,.sq,.inc,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r3

theorem family_m3r4 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq] ++ copies [.sq] k ++ [.inc,.inc])) t) :=
  anyPrefix pre _ (pump .m3r0 [.sq,.inc,.sq] [.sq] [.inc,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r4

theorem family_m3r5 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc] ++ copies [.twice,.inc] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .m3r0 [.sq,.inc,.sq,.inc] [.twice,.inc] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r5

theorem family_m3r6 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc] ++ copies [.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .m3r0 [.sq,.inc,.sq,.inc,.inc] [.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m3r6

theorem family_m5r0 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([] ++ copies [.inc] k ++ [.sq,.sq,.inc,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [] [.inc] [.sq,.sq,.inc,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r0

theorem family_m5r1 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq] ++ copies [.inc,.sq] k ++ [.sq,.inc,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq] [.inc,.sq] [.sq,.inc,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r1

theorem family_m5r2 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc] ++ copies [.sq,.inc] k ++ [.inc,.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc] [.sq,.inc] [.inc,.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r2

theorem family_m5r3 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice] ++ copies [.twice,.twice] k ++ [.inc,.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.twice] [.twice,.twice] [.inc,.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r3

theorem family_m5r4 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq] ++ copies [.sq] k ++ [.inc,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq] [.sq] [.inc,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r4

theorem family_m5r5 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc] ++ copies [.inc,.twice,.twice] k ++ [.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.inc] [.inc,.twice,.twice] [.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r5

theorem family_m5r6 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.twice] ++ copies [.inc,.twice,.twice] k ++ [.inc,.inc,.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.twice] [.inc,.twice,.twice] [.inc,.inc,.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r6

theorem family_m5r7 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.inc] ++ copies [.twice,.inc,.twice] k ++ [.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.twice,.inc] [.twice,.inc,.twice] [.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r7

theorem family_m5r8 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq] ++ copies [.twice,.sq] k ++ [.inc,.inc,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.twice,.sq] [.twice,.sq] [.inc,.inc,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r8

theorem family_m5r9 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc] ++ copies [.inc,.inc,.twice,.twice] k ++ [.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc] [.inc,.inc,.twice,.twice] [.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r9

theorem family_m5r10 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.twice] ++ copies [.inc,.sq,.inc] k ++ [.inc,.twice,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.twice] [.inc,.sq,.inc] [.inc,.twice,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r10

theorem family_m5r11 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.inc] ++ copies [.twice,.twice,.inc] k ++ [.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.inc,.inc] [.twice,.twice,.inc] [.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r11

theorem family_m5r12 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.twice] ++ copies [.inc,.inc,.twice,.twice] k ++ [.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.inc,.twice] [.inc,.inc,.twice,.twice] [.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r12

theorem family_m5r13 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.sq] ++ copies [.twice,.twice] k ++ [.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.inc,.sq] [.twice,.twice] [.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r13

theorem family_m5r14 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.twice,.inc] ++ copies [.twice,.twice,.inc] k ++ [.inc,.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.twice,.inc] [.twice,.twice,.inc] [.inc,.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r14

theorem family_m5r15 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.twice,.twice] ++ copies [.inc,.inc,.twice,.twice] k ++ [.inc,.sq,.inc,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.twice,.twice] [.inc,.inc,.twice,.twice] [.inc,.sq,.inc,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r15

theorem family_m5r16 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.twice,.sq,.twice] ++ copies [.sq,.twice] k ++ [.inc,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.twice,.sq,.twice] [.sq,.twice] [.inc,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r16

theorem family_m5r17 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc] ++ copies [.twice,.twice] k ++ [.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc,.inc] [.twice,.twice] [.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r17

theorem family_m5r18 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.twice] ++ copies [.twice,.twice,.inc] k ++ [.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc,.twice] [.twice,.twice,.inc] [.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r18

theorem family_m5r19 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.twice,.inc] ++ copies [.inc,.twice,.twice] k ++ [.twice,.inc,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.twice,.inc] [.inc,.twice,.twice] [.twice,.inc,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r19

theorem family_m5r20 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.sq,.sq] ++ copies [.sq] k ++ [.inc,.twice,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.inc,.sq,.sq] [.sq] [.inc,.twice,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r20

theorem family_m5r21 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc,.inc] ++ copies [.twice,.inc,.twice] k ++ [.sq,.twice,.sq,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc,.inc,.inc] [.twice,.inc,.twice] [.sq,.twice,.sq,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r21

theorem family_m5r22 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc,.sq] ++ copies [.twice,.inc] k ++ [.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc,.inc,.sq] [.twice,.inc] [.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r22

theorem family_m5r23 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.inc,.inc,.sq,.sq,.inc] ++ copies [.inc,.twice,.inc] k ++ [.twice,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.inc,.inc,.sq,.sq,.inc] [.inc,.twice,.inc] [.twice,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r23

theorem family_m5r24 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc,.sq,.inc] ++ copies [.twice] k ++ [])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc,.inc,.sq,.inc] [.twice] []
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r24

theorem family_m5r25 (pre : List Action) (k : Nat) (t : B) :
    C (run (pre ++ ([.sq,.sq,.inc,.inc,.sq,.twice] ++ copies [.inc,.twice] k ++ [.inc,.inc])) t) :=
  anyPrefix pre _ (pump .m5r0 [.sq,.sq,.inc,.inc,.sq,.twice] [.inc,.twice] [.inc,.inc]
    (by decide) (by decide +kernel) (by decide +kernel) k) t
#print axioms family_m5r25
end ProofNodes.Forest
