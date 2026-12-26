import Std
namespace Series

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem fitGroup0 (v : Nat → Nat)
    (hH002 : (1 ≤ v 4) ∨ (1 ≤ v 1 ∧ 1 ≤ v 124)) :
    1 ≤ v 1 + v 4 + v 124 := by
  omega

theorem fitGroup1 (v : Nat → Nat)
    (hH016 : (1 ≤ v 75) ∨ (1 ≤ v 105)) :
    1 ≤ v 75 + v 105 := by
  omega

theorem fitGroup2 (v : Nat → Nat)
    (hH039 : (1 ≤ v 21) ∨ (1 ≤ v 77)) :
    1 ≤ v 21 + v 77 := by
  omega

theorem fitGroup3 (v : Nat → Nat)
    (hH049 : (1 ≤ v 43) ∨ (1 ≤ v 91)) :
    1 ≤ v 43 + v 91 := by
  omega

theorem fitGroup4 (v : Nat → Nat)
    (hH060 : (1 ≤ v 92) ∨ (1 ≤ v 123)) :
    1 ≤ v 92 + v 123 := by
  omega

theorem fitGroup5 (v : Nat → Nat)
    (hH061 : (1 ≤ v 46) ∨ (1 ≤ v 51 ∧ 1 ≤ v 103))
    (hH065 : (1 ≤ v 103) ∨ (1 ≤ v 90 ∧ 1 ≤ v 94))
    (hH073 : (1 ≤ v 90) ∨ (1 ≤ v 94 ∧ 1 ≤ v 103)) :
    3 ≤ v 46 + v 51 + v 90 + v 94 + v 103 := by
  omega

theorem fitGroup6 (v : Nat → Nat)
    (hH062 : (1 ≤ v 48) ∨ (1 ≤ v 104)) :
    1 ≤ v 48 + v 104 := by
  omega

theorem fitBound (v : Nat → Nat)
    (hL002 : 1 ≤ v 2)
    (hL009 : 1 ≤ v 9)
    (hL010 : 1 ≤ v 10)
    (hL016 : 1 ≤ v 16)
    (hL017 : 1 ≤ v 17)
    (hL019 : 1 ≤ v 19)
    (hL020 : 1 ≤ v 20)
    (hL022 : 1 ≤ v 22)
    (hL023 : 1 ≤ v 23)
    (hL024 : 1 ≤ v 24)
    (hL026 : 1 ≤ v 26)
    (hL034 : 1 ≤ v 34)
    (hL041 : 1 ≤ v 41)
    (hL042 : 1 ≤ v 42)
    (hL044 : 1 ≤ v 44)
    (hL045 : 1 ≤ v 45)
    (hL047 : 1 ≤ v 47)
    (hL053 : 1 ≤ v 53)
    (hL055 : 1 ≤ v 55)
    (hL056 : 1 ≤ v 56)
    (hL059 : 1 ≤ v 59)
    (hL060 : 1 ≤ v 60)
    (hL062 : 1 ≤ v 62)
    (hL069 : 1 ≤ v 69)
    (hL080 : 1 ≤ v 80)
    (hL081 : 1 ≤ v 81)
    (hL089 : 1 ≤ v 89)
    (hL093 : 1 ≤ v 93)
    (hL095 : 1 ≤ v 95)
    (hL102 : 1 ≤ v 102)
    (hL109 : 1 ≤ v 109)
    (hL113 : 1 ≤ v 113)
    (hL116 : 1 ≤ v 116)
    (hL117 : 1 ≤ v 117)
    (hL118 : 1 ≤ v 118)
    (hL125 : 1 ≤ v 125)
    (hL126 : 1 ≤ v 126)
    (hH002 : (1 ≤ v 4) ∨ (1 ≤ v 1 ∧ 1 ≤ v 124))
    (hH016 : (1 ≤ v 75) ∨ (1 ≤ v 105))
    (hH039 : (1 ≤ v 21) ∨ (1 ≤ v 77))
    (hH049 : (1 ≤ v 43) ∨ (1 ≤ v 91))
    (hH060 : (1 ≤ v 92) ∨ (1 ≤ v 123))
    (hH061 : (1 ≤ v 46) ∨ (1 ≤ v 51 ∧ 1 ≤ v 103))
    (hH065 : (1 ≤ v 103) ∨ (1 ≤ v 90 ∧ 1 ≤ v 94))
    (hH073 : (1 ≤ v 90) ∨ (1 ≤ v 94 ∧ 1 ≤ v 103))
    (hH062 : (1 ≤ v 48) ∨ (1 ≤ v 104)) :
    46 ≤ v 1 + v 2 + v 4 + v 9 + v 10 + v 12 + v 13 + v 16 + v 17 + v 18 + v 19 + v 20 + v 21 + v 22 + v 23 + v 24 + v 25 + v 26 + v 27 + v 34 + v 35 + v 38 + v 41 + v 42 + v 43 + v 44 + v 45 + v 46 + v 47 + v 48 + v 51 + v 52 + v 53 + v 55 + v 56 + v 59 + v 60 + v 62 + v 63 + v 69 + v 75 + v 77 + v 80 + v 81 + v 89 + v 90 + v 91 + v 92 + v 93 + v 94 + v 95 + v 97 + v 101 + v 102 + v 103 + v 104 + v 105 + v 106 + v 109 + v 110 + v 111 + v 112 + v 113 + v 116 + v 117 + v 118 + v 122 + v 123 + v 124 + v 125 + v 126 := by
  have g0 := fitGroup0 v hH002
  have g1 := fitGroup1 v hH016
  have g2 := fitGroup2 v hH039
  have g3 := fitGroup3 v hH049
  have g4 := fitGroup4 v hH060
  have g5 := fitGroup5 v hH061 hH065 hH073
  have g6 := fitGroup6 v hH062
  clear hH002 hH016 hH039 hH049 hH060 hH061 hH065 hH073 hH062
  omega

theorem jointGroup7 (v : Nat → Nat)
    (hT052 : (1 ≤ v 101) ∨ (1 ≤ v 111)) :
    1 ≤ v 101 + v 111 := by
  omega

theorem jointBound (v : Nat → Nat)
    (hL002 : 1 ≤ v 2)
    (hL009 : 1 ≤ v 9)
    (hL010 : 1 ≤ v 10)
    (hL016 : 1 ≤ v 16)
    (hL017 : 1 ≤ v 17)
    (hL019 : 1 ≤ v 19)
    (hL020 : 1 ≤ v 20)
    (hL022 : 1 ≤ v 22)
    (hL023 : 1 ≤ v 23)
    (hL024 : 1 ≤ v 24)
    (hL026 : 1 ≤ v 26)
    (hL034 : 1 ≤ v 34)
    (hL041 : 1 ≤ v 41)
    (hL042 : 1 ≤ v 42)
    (hL044 : 1 ≤ v 44)
    (hL045 : 1 ≤ v 45)
    (hL047 : 1 ≤ v 47)
    (hL053 : 1 ≤ v 53)
    (hL055 : 1 ≤ v 55)
    (hL056 : 1 ≤ v 56)
    (hL059 : 1 ≤ v 59)
    (hL060 : 1 ≤ v 60)
    (hL062 : 1 ≤ v 62)
    (hL069 : 1 ≤ v 69)
    (hL080 : 1 ≤ v 80)
    (hL081 : 1 ≤ v 81)
    (hL089 : 1 ≤ v 89)
    (hL093 : 1 ≤ v 93)
    (hL095 : 1 ≤ v 95)
    (hL102 : 1 ≤ v 102)
    (hL109 : 1 ≤ v 109)
    (hL113 : 1 ≤ v 113)
    (hL116 : 1 ≤ v 116)
    (hL117 : 1 ≤ v 117)
    (hL118 : 1 ≤ v 118)
    (hL125 : 1 ≤ v 125)
    (hL126 : 1 ≤ v 126)
    (hH002 : (1 ≤ v 4) ∨ (1 ≤ v 1 ∧ 1 ≤ v 124))
    (hH016 : (1 ≤ v 75) ∨ (1 ≤ v 105))
    (hH039 : (1 ≤ v 21) ∨ (1 ≤ v 77))
    (hH049 : (1 ≤ v 43) ∨ (1 ≤ v 91))
    (hH060 : (1 ≤ v 92) ∨ (1 ≤ v 123))
    (hH061 : (1 ≤ v 46) ∨ (1 ≤ v 51 ∧ 1 ≤ v 103))
    (hH065 : (1 ≤ v 103) ∨ (1 ≤ v 90 ∧ 1 ≤ v 94))
    (hH073 : (1 ≤ v 90) ∨ (1 ≤ v 94 ∧ 1 ≤ v 103))
    (hH062 : (1 ≤ v 48) ∨ (1 ≤ v 104))
    (hT052 : (1 ≤ v 101) ∨ (1 ≤ v 111)) :
    47 ≤ v 1 + v 2 + v 4 + v 9 + v 10 + v 12 + v 13 + v 16 + v 17 + v 18 + v 19 + v 20 + v 21 + v 22 + v 23 + v 24 + v 25 + v 26 + v 27 + v 34 + v 35 + v 38 + v 41 + v 42 + v 43 + v 44 + v 45 + v 46 + v 47 + v 48 + v 51 + v 52 + v 53 + v 55 + v 56 + v 59 + v 60 + v 62 + v 63 + v 69 + v 75 + v 77 + v 80 + v 81 + v 89 + v 90 + v 91 + v 92 + v 93 + v 94 + v 95 + v 97 + v 101 + v 102 + v 103 + v 104 + v 105 + v 106 + v 109 + v 110 + v 111 + v 112 + v 113 + v 116 + v 117 + v 118 + v 122 + v 123 + v 124 + v 125 + v 126 := by
  have g0 := fitGroup0 v hH002
  have g1 := fitGroup1 v hH016
  have g2 := fitGroup2 v hH039
  have g3 := fitGroup3 v hH049
  have g4 := fitGroup4 v hH060
  have g5 := fitGroup5 v hH061 hH065 hH073
  have g6 := fitGroup6 v hH062
  have g7 := jointGroup7 v hT052
  clear hH002 hH016 hH039 hH049 hH060 hH061 hH065 hH073 hH062 hT052
  omega
end Series
