import Mix
namespace ProofNodes.Forest
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def allowed_mixed_7_1_1 : List (List Action) := [[.twice],[.sq],[.twice,.twice],[.sq,.sq],[.twice,.twice,.twice],[.twice,.twice,.sq],[.twice,.sq,.sq],[.sq,.sq,.twice],[.sq,.sq,.sq],[.twice,.twice,.twice,.twice],[.twice,.twice,.sq,.sq],[.twice,.sq,.twice,.twice],[.twice,.sq,.sq,.twice],[.twice,.sq,.sq,.sq],[.sq,.twice,.twice,.sq],[.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.twice],[.sq,.sq,.sq,.sq],[.inc,.inc,.inc,.twice,.inc],[.inc,.twice,.inc,.twice,.inc],[.twice,.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.twice,.sq],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.sq,.twice],[.twice,.twice,.sq,.sq,.sq],[.twice,.sq,.twice,.twice,.sq],[.twice,.sq,.twice,.sq,.sq],[.twice,.sq,.sq,.sq,.twice],[.twice,.sq,.sq,.sq,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.twice,.twice,.sq,.twice],[.sq,.twice,.twice,.sq,.sq],[.sq,.twice,.sq,.twice,.twice],[.sq,.twice,.sq,.sq,.twice],[.sq,.twice,.sq,.sq,.sq],[.sq,.sq,.twice,.twice,.sq],[.sq,.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.sq,.twice],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_7_1_1 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_1) (t : B) :
    C (run (pre ++ ([.sq] ++ chunks.flatten ++ [.inc,.sq,.inc,.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc])) t) :=
  menu 7 [0,1,2,4] [.sq] [.inc,.sq,.inc,.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc] allowed_mixed_7_1_1
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_1

def allowed_mixed_7_1_3 : List (List Action) := [[.twice,.twice],[.twice,.sq],[.sq,.twice,.twice],[.sq,.twice,.sq],[.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.sq],[.twice,.sq,.twice,.sq],[.sq,.sq,.twice,.twice],[.sq,.sq,.twice,.sq],[.twice,.twice,.sq,.twice,.twice],[.twice,.twice,.sq,.twice,.sq],[.twice,.sq,.sq,.twice,.twice],[.twice,.sq,.sq,.twice,.sq],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.sq,.twice,.sq],[.sq,.sq,.sq,.twice,.twice],[.sq,.sq,.sq,.twice,.sq]]
theorem mixed_7_1_3 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_3) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq] ++ chunks.flatten ++ [.inc,.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc])) t) :=
  menu 7 [1,2,4] [.sq,.inc,.sq] [.inc,.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc] allowed_mixed_7_1_3
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_3

def allowed_mixed_7_1_6 : List (List Action) := [[.sq,.sq],[.twice,.twice,.twice],[.twice,.twice,.sq],[.twice,.sq,.twice,.twice],[.sq,.twice,.sq,.twice],[.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.sq],[.inc,.inc,.inc,.twice,.sq],[.inc,.sq,.inc,.inc,.sq],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.sq,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.sq,.twice,.twice,.twice],[.sq,.sq,.twice,.twice,.sq]]
theorem mixed_7_1_6 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_6) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc,.sq] ++ chunks.flatten ++ [.inc,.inc,.sq,.inc,.twice,.inc])) t) :=
  menu 7 [1,2] [.sq,.inc,.sq,.inc,.inc,.sq] [.inc,.inc,.sq,.inc,.twice,.inc] allowed_mixed_7_1_6
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_6

def allowed_mixed_7_1_2 : List (List Action) := [[.inc,.twice,.twice],[.twice,.twice,.twice],[.inc,.inc,.inc,.twice],[.twice,.inc,.inc,.twice],[.inc,.inc,.twice,.inc,.inc],[.twice,.inc,.twice,.inc,.inc]]
theorem mixed_7_1_2 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_2) (t : B) :
    C (run (pre ++ ([.sq,.inc] ++ chunks.flatten ++ [.sq,.inc,.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc])) t) :=
  menu 7 [1,2,3,5] [.sq,.inc] [.sq,.inc,.inc,.sq,.inc,.inc,.sq,.inc,.twice,.inc] allowed_mixed_7_1_2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_2

def allowed_mixed_7_1_5 : List (List Action) := [[.twice,.twice,.twice]]
theorem mixed_7_1_5 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_5) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc] ++ chunks.flatten ++ [.sq,.inc,.inc,.sq,.inc,.twice,.inc])) t) :=
  menu 7 [3,4,6] [.sq,.inc,.sq,.inc,.inc] [.sq,.inc,.inc,.sq,.inc,.twice,.inc] allowed_mixed_7_1_5
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_5

def allowed_mixed_7_1_8 : List (List Action) := [[.twice,.twice,.twice],[.inc,.inc,.sq,.inc,.twice],[.inc,.twice,.sq,.inc,.inc],[.inc,.sq,.twice,.inc,.twice]]
theorem mixed_7_1_8 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_8) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc,.sq,.inc,.inc] ++ chunks.flatten ++ [.sq,.inc,.twice,.inc])) t) :=
  menu 7 [3,4] [.sq,.inc,.sq,.inc,.inc,.sq,.inc,.inc] [.sq,.inc,.twice,.inc] allowed_mixed_7_1_8
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_8

def allowed_mixed_7_1_7 : List (List Action) := [[.inc,.inc,.twice,.sq,.inc],[.sq,.inc,.inc,.sq,.inc]]
theorem mixed_7_1_7 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_1_7) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc,.sq,.inc] ++ chunks.flatten ++ [.inc,.sq,.inc,.twice,.inc])) t) :=
  menu 7 [2,3] [.sq,.inc,.sq,.inc,.inc,.sq,.inc] [.inc,.sq,.inc,.twice,.inc] allowed_mixed_7_1_7
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_1_7

def allowed_mixed_7_2_1 : List (List Action) := [[.twice],[.sq],[.twice,.twice],[.twice,.sq],[.sq,.twice],[.sq,.sq],[.twice,.twice,.twice],[.twice,.twice,.sq],[.twice,.sq,.twice],[.twice,.sq,.sq],[.sq,.twice,.twice],[.sq,.twice,.sq],[.sq,.sq,.twice],[.sq,.sq,.sq],[.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.sq],[.twice,.twice,.sq,.twice],[.twice,.twice,.sq,.sq],[.twice,.sq,.twice,.twice],[.twice,.sq,.twice,.sq],[.twice,.sq,.sq,.twice],[.twice,.sq,.sq,.sq],[.sq,.twice,.twice,.twice],[.sq,.twice,.twice,.sq],[.sq,.twice,.sq,.twice],[.sq,.twice,.sq,.sq],[.sq,.sq,.twice,.twice],[.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.twice],[.sq,.sq,.sq,.sq],[.twice,.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.twice,.sq],[.twice,.twice,.twice,.sq,.twice],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.twice,.twice],[.twice,.twice,.sq,.twice,.sq],[.twice,.twice,.sq,.sq,.twice],[.twice,.twice,.sq,.sq,.sq],[.twice,.sq,.twice,.twice,.twice],[.twice,.sq,.twice,.twice,.sq],[.twice,.sq,.twice,.sq,.twice],[.twice,.sq,.twice,.sq,.sq],[.twice,.sq,.sq,.twice,.twice],[.twice,.sq,.sq,.twice,.sq],[.twice,.sq,.sq,.sq,.twice],[.twice,.sq,.sq,.sq,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.twice,.sq,.twice],[.sq,.twice,.twice,.sq,.sq],[.sq,.twice,.sq,.twice,.twice],[.sq,.twice,.sq,.twice,.sq],[.sq,.twice,.sq,.sq,.twice],[.sq,.twice,.sq,.sq,.sq],[.sq,.sq,.twice,.twice,.twice],[.sq,.sq,.twice,.twice,.sq],[.sq,.sq,.twice,.sq,.twice],[.sq,.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.twice,.twice],[.sq,.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.sq,.twice],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_7_2_1 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_1) (t : B) :
    C (run (pre ++ ([.sq] ++ chunks.flatten ++ [.inc,.sq,.inc,.inc,.sq,.sq,.inc,.sq,.inc,.inc,.inc])) t) :=
  menu 7 [0,1,2,4] [.sq] [.inc,.sq,.inc,.inc,.sq,.sq,.inc,.sq,.inc,.inc,.inc] allowed_mixed_7_2_1
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_1

def allowed_mixed_7_2_3 : List (List Action) := [[.sq],[.sq,.sq],[.sq,.sq,.sq],[.sq,.sq,.sq,.sq],[.inc,.inc,.inc,.twice,.inc],[.inc,.twice,.inc,.twice,.inc],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_7_2_3 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_3) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq] ++ chunks.flatten ++ [.inc,.inc,.sq,.sq,.inc,.sq,.inc,.inc,.inc])) t) :=
  menu 7 [1,2,4] [.sq,.inc,.sq] [.inc,.inc,.sq,.sq,.inc,.sq,.inc,.inc,.inc] allowed_mixed_7_2_3
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_3

def allowed_mixed_7_2_6 : List (List Action) := [[.sq,.sq],[.sq,.inc,.inc,.sq],[.sq,.sq,.sq,.sq],[.inc,.sq,.inc,.inc,.sq]]
theorem mixed_7_2_6 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_6) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc,.sq] ++ chunks.flatten ++ [.sq,.inc,.sq,.inc,.inc,.inc])) t) :=
  menu 7 [1,2] [.sq,.inc,.sq,.inc,.inc,.sq] [.sq,.inc,.sq,.inc,.inc,.inc] allowed_mixed_7_2_6
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_6

def allowed_mixed_7_2_7 : List (List Action) := [[.sq,.sq],[.inc,.inc,.sq,.sq],[.sq,.sq,.sq,.sq],[.inc,.inc,.inc,.inc,.sq]]
theorem mixed_7_2_7 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_7) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc,.sq,.sq] ++ chunks.flatten ++ [.inc,.sq,.inc,.inc,.inc])) t) :=
  menu 7 [1,4] [.sq,.inc,.sq,.inc,.inc,.sq,.sq] [.inc,.sq,.inc,.inc,.inc] allowed_mixed_7_2_7
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_7

def allowed_mixed_7_2_4 : List (List Action) := [[.inc,.twice,.twice],[.twice,.twice,.twice],[.inc,.inc,.inc,.twice],[.twice,.inc,.inc,.twice],[.inc,.inc,.twice,.inc,.inc],[.twice,.inc,.twice,.inc,.inc]]
theorem mixed_7_2_4 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_4) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc] ++ chunks.flatten ++ [.inc,.sq,.sq,.inc,.sq,.inc,.inc,.inc])) t) :=
  menu 7 [2,3,5] [.sq,.inc,.sq,.inc] [.inc,.sq,.sq,.inc,.sq,.inc,.inc,.inc] allowed_mixed_7_2_4
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_4

def allowed_mixed_7_2_5 : List (List Action) := [[.twice,.twice,.inc],[.inc,.inc,.twice,.inc],[.inc,.twice,.inc,.inc,.inc]]
theorem mixed_7_2_5 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_5) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc] ++ chunks.flatten ++ [.sq,.sq,.inc,.sq,.inc,.inc,.inc])) t) :=
  menu 7 [3,4,6] [.sq,.inc,.sq,.inc,.inc] [.sq,.sq,.inc,.sq,.inc,.inc,.inc] allowed_mixed_7_2_5
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_5

def allowed_mixed_7_2_8 : List (List Action) := [[.twice,.twice,.twice],[.inc,.sq,.sq,.inc],[.inc,.inc,.inc,.sq,.inc]]
theorem mixed_7_2_8 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_2_8) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.inc,.sq,.sq,.inc] ++ chunks.flatten ++ [.sq,.inc,.inc,.inc])) t) :=
  menu 7 [2,5] [.sq,.inc,.sq,.inc,.inc,.sq,.sq,.inc] [.sq,.inc,.inc,.inc] allowed_mixed_7_2_8
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_2_8

def allowed_mixed_7_3_1 : List (List Action) := [[.twice],[.sq],[.twice,.twice],[.twice,.sq],[.sq,.twice],[.sq,.sq],[.twice,.twice,.twice],[.twice,.twice,.sq],[.twice,.sq,.twice],[.twice,.sq,.sq],[.sq,.twice,.twice],[.sq,.twice,.sq],[.sq,.sq,.twice],[.sq,.sq,.sq],[.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.sq],[.twice,.twice,.sq,.twice],[.twice,.twice,.sq,.sq],[.twice,.sq,.twice,.twice],[.twice,.sq,.twice,.sq],[.twice,.sq,.sq,.twice],[.twice,.sq,.sq,.sq],[.sq,.twice,.twice,.twice],[.sq,.twice,.twice,.sq],[.sq,.twice,.sq,.twice],[.sq,.twice,.sq,.sq],[.sq,.sq,.twice,.twice],[.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.twice],[.sq,.sq,.sq,.sq],[.inc,.inc,.inc,.twice,.inc],[.inc,.twice,.inc,.twice,.inc],[.twice,.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.twice,.sq],[.twice,.twice,.twice,.sq,.twice],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.twice,.twice],[.twice,.twice,.sq,.twice,.sq],[.twice,.twice,.sq,.sq,.twice],[.twice,.twice,.sq,.sq,.sq],[.twice,.sq,.twice,.twice,.twice],[.twice,.sq,.twice,.twice,.sq],[.twice,.sq,.twice,.sq,.twice],[.twice,.sq,.twice,.sq,.sq],[.twice,.sq,.sq,.twice,.twice],[.twice,.sq,.sq,.twice,.sq],[.twice,.sq,.sq,.sq,.twice],[.twice,.sq,.sq,.sq,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.twice,.sq,.twice],[.sq,.twice,.twice,.sq,.sq],[.sq,.twice,.sq,.twice,.twice],[.sq,.twice,.sq,.twice,.sq],[.sq,.twice,.sq,.sq,.twice],[.sq,.twice,.sq,.sq,.sq],[.sq,.sq,.twice,.twice,.twice],[.sq,.sq,.twice,.twice,.sq],[.sq,.sq,.twice,.sq,.twice],[.sq,.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.twice,.twice],[.sq,.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.sq,.twice],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_7_3_1 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_1) (t : B) :
    C (run (pre ++ ([.sq] ++ chunks.flatten ++ [.inc,.sq,.inc,.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [0,1,2,4] [.sq] [.inc,.sq,.inc,.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_1
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_1

def allowed_mixed_7_3_3 : List (List Action) := [[.sq],[.twice,.twice],[.twice,.sq],[.sq,.sq],[.twice,.twice,.sq],[.twice,.sq,.sq],[.sq,.twice,.twice],[.sq,.twice,.sq],[.sq,.sq,.sq],[.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.sq],[.twice,.twice,.sq,.sq],[.twice,.sq,.twice,.twice],[.twice,.sq,.twice,.sq],[.twice,.sq,.sq,.sq],[.sq,.twice,.twice,.sq],[.sq,.twice,.sq,.sq],[.sq,.sq,.twice,.twice],[.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.sq],[.inc,.inc,.inc,.twice,.inc],[.twice,.twice,.twice,.twice,.sq],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.twice,.twice],[.twice,.twice,.sq,.twice,.sq],[.twice,.twice,.sq,.sq,.sq],[.twice,.sq,.twice,.twice,.sq],[.twice,.sq,.twice,.sq,.sq],[.twice,.sq,.sq,.twice,.twice],[.twice,.sq,.sq,.twice,.sq],[.twice,.sq,.sq,.sq,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.twice,.sq,.sq],[.sq,.twice,.sq,.twice,.twice],[.sq,.twice,.sq,.twice,.sq],[.sq,.twice,.sq,.sq,.sq],[.sq,.sq,.twice,.twice,.sq],[.sq,.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.twice,.twice],[.sq,.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_7_3_3 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_3) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq] ++ chunks.flatten ++ [.inc,.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [1,2,4] [.sq,.inc,.sq] [.inc,.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_3
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_3

def allowed_mixed_7_3_5 : List (List Action) := [[.sq],[.inc,.sq],[.sq,.sq],[.inc,.sq,.sq],[.sq,.inc,.sq],[.sq,.sq,.sq],[.inc,.sq,.inc,.sq],[.inc,.sq,.sq,.sq],[.twice,.twice,.inc,.sq],[.twice,.twice,.twice,.sq],[.twice,.sq,.inc,.sq],[.twice,.sq,.twice,.sq],[.sq,.inc,.sq,.sq],[.sq,.sq,.inc,.sq],[.sq,.sq,.sq,.sq],[.inc,.inc,.sq,.inc,.sq],[.inc,.twice,.twice,.twice,.sq],[.inc,.twice,.sq,.inc,.sq],[.inc,.twice,.sq,.twice,.sq],[.inc,.sq,.inc,.sq,.sq],[.inc,.sq,.sq,.inc,.sq],[.inc,.sq,.sq,.sq,.sq],[.twice,.inc,.twice,.inc,.sq],[.twice,.twice,.inc,.sq,.sq],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.twice,.twice],[.twice,.sq,.inc,.sq,.sq],[.twice,.sq,.twice,.sq,.sq],[.twice,.sq,.sq,.twice,.twice],[.sq,.inc,.sq,.inc,.sq],[.sq,.inc,.sq,.sq,.sq],[.sq,.twice,.twice,.inc,.sq],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.sq,.inc,.sq],[.sq,.twice,.sq,.twice,.sq],[.sq,.sq,.inc,.sq,.sq],[.sq,.sq,.sq,.inc,.sq],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_7_3_5 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_5) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.sq] ++ chunks.flatten ++ [.twice,.inc,.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [2,4] [.sq,.inc,.sq,.inc,.sq] [.twice,.inc,.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_5
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_5

def allowed_mixed_7_3_2 : List (List Action) := [[.inc,.twice,.twice],[.twice,.twice,.twice],[.inc,.inc,.inc,.twice],[.twice,.inc,.inc,.twice],[.inc,.inc,.twice,.inc,.inc],[.twice,.inc,.twice,.inc,.inc]]
theorem mixed_7_3_2 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_2) (t : B) :
    C (run (pre ++ ([.sq,.inc] ++ chunks.flatten ++ [.sq,.inc,.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [1,2,3,5] [.sq,.inc] [.sq,.inc,.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_2

def allowed_mixed_7_3_4 : List (List Action) := [[.twice,.twice,.twice],[.inc,.inc,.inc,.twice],[.inc,.inc,.twice,.inc,.inc]]
theorem mixed_7_3_4 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_4) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc] ++ chunks.flatten ++ [.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [2,3,5] [.sq,.inc,.sq,.inc] [.sq,.twice,.inc,.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_4
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_4

def allowed_mixed_7_3_7 : List (List Action) := [[.twice,.twice,.twice],[.twice,.inc,.sq,.twice,.inc]]
theorem mixed_7_3_7 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_7) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.sq,.twice,.inc] ++ chunks.flatten ++ [.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [2,5] [.sq,.inc,.sq,.inc,.sq,.twice,.inc] [.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_7
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_7

def allowed_mixed_7_3_6 : List (List Action) := [[.twice,.inc,.sq,.twice],[.twice,.twice,.sq,.twice],[.sq,.inc,.sq,.twice],[.sq,.twice,.sq,.twice],[.inc,.twice,.inc,.sq,.twice],[.twice,.inc,.sq,.sq,.twice],[.twice,.twice,.sq,.sq,.twice],[.twice,.sq,.twice,.twice,.twice],[.sq,.inc,.sq,.sq,.twice],[.sq,.twice,.sq,.sq,.twice],[.sq,.sq,.twice,.twice,.twice]]
theorem mixed_7_3_6 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_7_3_6) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.sq,.twice] ++ chunks.flatten ++ [.inc,.sq,.inc,.twice,.twice,.inc])) t) :=
  menu 7 [1,4] [.sq,.inc,.sq,.inc,.sq,.twice] [.inc,.sq,.inc,.twice,.twice,.inc] allowed_mixed_7_3_6
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_7_3_6

def allowed_mixed_11_1_1 : List (List Action) := [[.sq],[.twice,.twice],[.twice,.sq],[.sq,.sq],[.twice,.twice,.sq],[.twice,.sq,.sq],[.sq,.twice,.twice],[.sq,.twice,.sq],[.sq,.sq,.sq],[.twice,.twice,.twice,.twice],[.twice,.twice,.twice,.sq],[.twice,.twice,.sq,.sq],[.twice,.sq,.twice,.twice],[.twice,.sq,.twice,.sq],[.twice,.sq,.sq,.sq],[.sq,.twice,.twice,.sq],[.sq,.twice,.sq,.sq],[.sq,.sq,.twice,.twice],[.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.sq],[.twice,.twice,.twice,.twice,.sq],[.twice,.twice,.twice,.sq,.sq],[.twice,.twice,.sq,.twice,.twice],[.twice,.twice,.sq,.twice,.sq],[.twice,.twice,.sq,.sq,.sq],[.twice,.sq,.twice,.twice,.sq],[.twice,.sq,.twice,.sq,.sq],[.twice,.sq,.sq,.twice,.twice],[.twice,.sq,.sq,.twice,.sq],[.twice,.sq,.sq,.sq,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.twice,.sq,.sq],[.sq,.twice,.sq,.twice,.twice],[.sq,.twice,.sq,.twice,.sq],[.sq,.twice,.sq,.sq,.sq],[.sq,.sq,.twice,.twice,.sq],[.sq,.sq,.twice,.sq,.sq],[.sq,.sq,.sq,.twice,.twice],[.sq,.sq,.sq,.twice,.sq],[.sq,.sq,.sq,.sq,.sq]]
theorem mixed_11_1_1 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_11_1_1) (t : B) :
    C (run (pre ++ ([.sq] ++ chunks.flatten ++ [.inc,.sq,.inc,.sq,.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc])) t) :=
  menu 11 [0,1,3,4,5,9] [.sq] [.inc,.sq,.inc,.sq,.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc] allowed_mixed_11_1_1
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_11_1_1

def allowed_mixed_11_1_3 : List (List Action) := [[.twice,.twice,.sq],[.sq,.inc,.sq],[.sq,.twice,.sq],[.twice,.sq,.inc,.sq],[.twice,.sq,.twice,.twice],[.twice,.sq,.sq,.sq],[.sq,.sq,.inc,.sq],[.sq,.sq,.twice,.twice],[.sq,.sq,.sq,.sq],[.twice,.twice,.twice,.sq,.sq],[.sq,.inc,.twice,.sq,.sq],[.sq,.twice,.twice,.inc,.sq],[.sq,.twice,.twice,.twice,.twice],[.sq,.twice,.twice,.sq,.sq]]
theorem mixed_11_1_3 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_11_1_3) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq] ++ chunks.flatten ++ [.inc,.sq,.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc])) t) :=
  menu 11 [1,3,4,5] [.sq,.inc,.sq] [.inc,.sq,.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc] allowed_mixed_11_1_3
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_11_1_3

def allowed_mixed_11_1_2 : List (List Action) := [[.inc,.inc,.twice,.twice],[.inc,.twice,.inc,.inc,.twice]]
theorem mixed_11_1_2 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_11_1_2) (t : B) :
    C (run (pre ++ ([.sq,.inc] ++ chunks.flatten ++ [.sq,.inc,.sq,.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc])) t) :=
  menu 11 [1,2,4,5,6,10] [.sq,.inc] [.sq,.inc,.sq,.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc] allowed_mixed_11_1_2
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_11_1_2

def allowed_mixed_11_1_5 : List (List Action) := [[.twice,.sq,.twice,.sq],[.sq,.sq,.sq,.sq],[.twice,.twice,.sq,.inc,.sq],[.twice,.sq,.sq,.twice,.twice],[.sq,.inc,.twice,.twice,.sq],[.sq,.inc,.sq,.inc,.sq],[.sq,.twice,.twice,.twice,.sq],[.sq,.twice,.sq,.inc,.sq]]
theorem mixed_11_1_5 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_11_1_5) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.sq] ++ chunks.flatten ++ [.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc])) t) :=
  menu 11 [3,4,5] [.sq,.inc,.sq,.inc,.sq] [.inc,.twice,.sq,.twice,.inc,.sq,.inc,.inc] allowed_mixed_11_1_5
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_11_1_5

def allowed_mixed_11_1_8 : List (List Action) := [[.twice,.sq,.twice,.sq],[.sq,.sq,.sq,.sq],[.inc,.twice,.inc,.sq,.sq],[.inc,.twice,.sq,.twice,.sq],[.inc,.sq,.sq,.sq,.sq],[.twice,.twice,.inc,.twice,.sq],[.twice,.twice,.sq,.inc,.twice],[.twice,.sq,.sq,.twice,.twice],[.sq,.twice,.twice,.twice,.sq]]
theorem mixed_11_1_8 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_11_1_8) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.sq,.inc,.twice,.sq] ++ chunks.flatten ++ [.twice,.inc,.sq,.inc,.inc])) t) :=
  menu 11 [1,9] [.sq,.inc,.sq,.inc,.sq,.inc,.twice,.sq] [.twice,.inc,.sq,.inc,.inc] allowed_mixed_11_1_8
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_11_1_8

def allowed_mixed_11_1_9 : List (List Action) := [[.sq,.twice,.sq,.twice],[.twice,.inc,.twice,.sq,.twice],[.twice,.sq,.inc,.twice,.twice],[.sq,.sq,.twice,.twice,.twice]]
theorem mixed_11_1_9 (pre : List Action) (chunks : List (List Action))
    (h : ∀ v ∈ chunks, v ∈ allowed_mixed_11_1_9) (t : B) :
    C (run (pre ++ ([.sq,.inc,.sq,.inc,.sq,.inc,.twice,.sq,.twice] ++ chunks.flatten ++ [.inc,.sq,.inc,.inc])) t) :=
  menu 11 [2,7] [.sq,.inc,.sq,.inc,.sq,.inc,.twice,.sq,.twice] [.inc,.sq,.inc,.inc] allowed_mixed_11_1_9
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) pre chunks h t
#print axioms mixed_11_1_9
end ProofNodes.Forest
