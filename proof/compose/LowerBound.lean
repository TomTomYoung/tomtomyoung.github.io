import Std
-- A node is represented by nine bits. A code has the form
-- (index, operation, required input bits, output bit). Zero is identity.
namespace Limits
structure Code where
  idx : Nat
  op : Nat
  pre : Nat
  post : Nat

def fits (u v r s : Nat) : Bool :=
  ((r &&& u) != r) || ((s &&& v) == s)
def ok (op u v : Nat) (rule : Code) : Bool :=
  if rule.op == 0 then fits u u rule.pre rule.post && fits v v rule.pre rule.post
  else rule.op != op || fits u v rule.pre rule.post

-- Both masks are closed under all available edges for this one-step query.
-- A rule whose own premise holds but whose conclusion is absent is unreachable.
def separates (table : List Code) (row : Code) (cut : List Nat) (u v : Nat) : Bool :=
  table.any (fun r => r.idx == row.idx && r.op == row.op && r.pre == row.pre && r.post == row.post) &&
  cut.contains row.idx && (row.op != 0 || u == v) &&
  (u &&& row.pre) == row.pre && (v &&& row.post) == 0 &&
  table.all (fun r => cut.contains r.idx || ok row.op u v r)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000


def rules : List Code := [
  ⟨1, 0, 2, 1⟩,
  ⟨2, 0, 4, 1⟩,
  ⟨3, 0, 8, 1⟩,
  ⟨4, 0, 8, 2⟩,
  ⟨5, 0, 132, 2⟩,
  ⟨6, 0, 260, 2⟩,
  ⟨7, 0, 49, 4⟩,
  ⟨8, 0, 18, 8⟩,
  ⟨9, 0, 4, 32⟩,
  ⟨10, 0, 8, 64⟩,
  ⟨11, 0, 18, 64⟩,
  ⟨12, 0, 6, 256⟩,
  ⟨13, 0, 34, 256⟩,
  ⟨14, 0, 128, 256⟩,
  ⟨15, 1, 1, 1⟩,
  ⟨16, 1, 2, 1⟩,
  ⟨17, 1, 4, 1⟩,
  ⟨18, 1, 8, 1⟩,
  ⟨19, 1, 1, 2⟩,
  ⟨20, 1, 2, 2⟩,
  ⟨21, 1, 4, 2⟩,
  ⟨22, 1, 8, 2⟩,
  ⟨23, 1, 4, 8⟩,
  ⟨24, 1, 49, 8⟩,
  ⟨25, 1, 20, 16⟩,
  ⟨26, 1, 48, 16⟩,
  ⟨27, 1, 8, 32⟩,
  ⟨28, 1, 18, 32⟩,
  ⟨29, 1, 64, 32⟩,
  ⟨30, 1, 4, 64⟩,
  ⟨31, 1, 32, 64⟩,
  ⟨32, 1, 8, 256⟩,
  ⟨33, 1, 18, 256⟩,
  ⟨34, 1, 64, 256⟩,
  ⟨35, 2, 1, 1⟩,
  ⟨36, 2, 2, 1⟩,
  ⟨37, 2, 4, 1⟩,
  ⟨38, 2, 8, 1⟩,
  ⟨39, 2, 1, 2⟩,
  ⟨40, 2, 2, 2⟩,
  ⟨41, 2, 4, 2⟩,
  ⟨42, 2, 8, 2⟩,
  ⟨43, 2, 4, 4⟩,
  ⟨44, 2, 49, 4⟩,
  ⟨45, 2, 0, 32⟩,
  ⟨46, 2, 20, 128⟩,
  ⟨47, 2, 48, 128⟩,
  ⟨48, 2, 0, 256⟩,
  ⟨49, 3, 1, 1⟩,
  ⟨50, 3, 2, 1⟩,
  ⟨51, 3, 4, 1⟩,
  ⟨52, 3, 8, 1⟩,
  ⟨53, 3, 1, 2⟩,
  ⟨54, 3, 2, 2⟩,
  ⟨55, 3, 4, 2⟩,
  ⟨56, 3, 8, 2⟩,
  ⟨57, 3, 4, 4⟩,
  ⟨58, 3, 49, 4⟩,
  ⟨59, 3, 8, 8⟩,
  ⟨60, 3, 18, 8⟩,
  ⟨61, 3, 4, 32⟩,
  ⟨62, 3, 32, 32⟩,
  ⟨63, 3, 8, 64⟩,
  ⟨64, 3, 18, 64⟩,
  ⟨65, 3, 64, 64⟩,
  ⟨66, 3, 0, 128⟩,
  ⟨67, 3, 0, 256⟩,
  ⟨68, 4, 1, 1⟩,
  ⟨69, 4, 2, 1⟩,
  ⟨70, 4, 4, 1⟩,
  ⟨71, 4, 8, 1⟩,
  ⟨72, 4, 2, 2⟩,
  ⟨73, 4, 8, 2⟩,
  ⟨74, 4, 65, 2⟩,
  ⟨75, 4, 129, 2⟩,
  ⟨76, 4, 132, 2⟩,
  ⟨77, 4, 257, 2⟩,
  ⟨78, 4, 260, 2⟩,
  ⟨79, 4, 1, 4⟩,
  ⟨80, 4, 2, 4⟩,
  ⟨81, 4, 4, 4⟩,
  ⟨82, 4, 8, 4⟩,
  ⟨83, 4, 20, 16⟩,
  ⟨84, 4, 48, 16⟩,
  ⟨85, 4, 0, 32⟩,
  ⟨86, 4, 2, 256⟩,
  ⟨87, 4, 8, 256⟩,
  ⟨88, 4, 64, 256⟩,
  ⟨89, 4, 128, 256⟩,
  ⟨90, 4, 256, 256⟩,
  ⟨91, 5, 1, 1⟩,
  ⟨92, 5, 2, 1⟩,
  ⟨93, 5, 4, 1⟩,
  ⟨94, 5, 8, 1⟩,
  ⟨95, 5, 2, 2⟩,
  ⟨96, 5, 8, 2⟩,
  ⟨97, 5, 65, 2⟩,
  ⟨98, 5, 129, 2⟩,
  ⟨99, 5, 132, 2⟩,
  ⟨100, 5, 257, 2⟩,
  ⟨101, 5, 260, 2⟩,
  ⟨102, 5, 1, 4⟩,
  ⟨103, 5, 2, 4⟩,
  ⟨104, 5, 4, 4⟩,
  ⟨105, 5, 8, 4⟩,
  ⟨106, 5, 20, 16⟩,
  ⟨107, 5, 48, 16⟩,
  ⟨108, 5, 0, 32⟩,
  ⟨109, 5, 2, 256⟩,
  ⟨110, 5, 8, 256⟩,
  ⟨111, 5, 64, 256⟩,
  ⟨112, 5, 128, 256⟩,
  ⟨113, 5, 256, 256⟩,
  ⟨114, 6, 8, 1⟩,
  ⟨115, 6, 17, 1⟩,
  ⟨116, 6, 18, 1⟩,
  ⟨117, 6, 20, 1⟩,
  ⟨118, 6, 8, 2⟩,
  ⟨119, 6, 18, 2⟩,
  ⟨120, 6, 20, 4⟩,
  ⟨121, 6, 49, 4⟩,
  ⟨122, 6, 8, 8⟩,
  ⟨123, 6, 18, 8⟩,
  ⟨124, 6, 0, 16⟩,
  ⟨125, 6, 4, 32⟩,
  ⟨126, 6, 32, 32⟩,
  ⟨127, 6, 8, 64⟩,
  ⟨128, 6, 18, 64⟩,
  ⟨129, 6, 64, 64⟩
]

def groups : List (List Nat) := [[1], [2], [4], [6], [7], [8], [9], [10], [13], [14], [19], [23], [26], [29], [31], [34], [39], [43], [45], [47], [48], [53], [57], [59], [62], [65], [66], [79], [84], [85], [88], [90], [102], [107], [108], [111], [113], [115], [124], [126], [129], [72, 86], [95, 109], [118, 122]]

theorem disjoint : groups.flatten.Nodup ∧ groups.length = 44 := by decide
#print axioms disjoint

theorem necessary_1 : separates rules ⟨1, 0, 2, 1⟩ [1] 2 2 = true := by decide
#print axioms necessary_1

theorem necessary_2 : separates rules ⟨2, 0, 4, 1⟩ [2] 36 36 = true := by decide
#print axioms necessary_2

theorem necessary_4 : separates rules ⟨4, 0, 8, 2⟩ [4] 73 73 = true := by decide
#print axioms necessary_4

theorem necessary_6 : separates rules ⟨6, 0, 260, 2⟩ [6] 293 293 = true := by decide
#print axioms necessary_6

theorem necessary_7 : separates rules ⟨7, 0, 49, 4⟩ [7] 49 49 = true := by decide
#print axioms necessary_7

theorem necessary_8 : separates rules ⟨8, 0, 18, 8⟩ [8] 83 83 = true := by decide
#print axioms necessary_8

theorem necessary_9 : separates rules ⟨9, 0, 4, 32⟩ [9] 5 5 = true := by decide
#print axioms necessary_9

theorem necessary_10 : separates rules ⟨10, 0, 8, 64⟩ [10] 11 11 = true := by decide
#print axioms necessary_10

theorem necessary_13 : separates rules ⟨13, 0, 34, 256⟩ [13] 35 35 = true := by decide
#print axioms necessary_13

theorem necessary_14 : separates rules ⟨14, 0, 128, 256⟩ [14] 128 128 = true := by decide
#print axioms necessary_14

theorem necessary_19 : separates rules ⟨19, 1, 1, 2⟩ [19] 1 1 = true := by decide
#print axioms necessary_19

theorem necessary_23 : separates rules ⟨23, 1, 4, 8⟩ [23] 37 67 = true := by decide
#print axioms necessary_23

theorem necessary_26 : separates rules ⟨26, 1, 48, 16⟩ [26] 48 64 = true := by decide
#print axioms necessary_26

theorem necessary_29 : separates rules ⟨29, 1, 64, 32⟩ [29] 64 256 = true := by decide
#print axioms necessary_29

theorem necessary_31 : separates rules ⟨31, 1, 32, 64⟩ [31] 32 0 = true := by decide
#print axioms necessary_31

theorem necessary_34 : separates rules ⟨34, 1, 64, 256⟩ [34] 64 32 = true := by decide
#print axioms necessary_34

theorem necessary_39 : separates rules ⟨39, 2, 1, 2⟩ [39] 1 289 = true := by decide
#print axioms necessary_39

theorem necessary_43 : separates rules ⟨43, 2, 4, 4⟩ [43] 37 291 = true := by decide
#print axioms necessary_43

theorem necessary_45 : separates rules ⟨45, 2, 0, 32⟩ [45] 0 256 = true := by decide
#print axioms necessary_45

theorem necessary_47 : separates rules ⟨47, 2, 48, 128⟩ [47] 48 288 = true := by decide
#print axioms necessary_47

theorem necessary_48 : separates rules ⟨48, 2, 0, 256⟩ [48] 0 32 = true := by decide
#print axioms necessary_48

theorem necessary_53 : separates rules ⟨53, 3, 1, 2⟩ [53] 1 385 = true := by decide
#print axioms necessary_53

theorem necessary_57 : separates rules ⟨57, 3, 4, 4⟩ [57] 37 419 = true := by decide
#print axioms necessary_57

theorem necessary_59 : separates rules ⟨59, 3, 8, 8⟩ [59] 75 451 = true := by decide
#print axioms necessary_59

theorem necessary_62 : separates rules ⟨62, 3, 32, 32⟩ [62] 32 384 = true := by decide
#print axioms necessary_62

theorem necessary_65 : separates rules ⟨65, 3, 64, 64⟩ [65] 64 384 = true := by decide
#print axioms necessary_65

theorem necessary_66 : separates rules ⟨66, 3, 0, 128⟩ [66] 0 256 = true := by decide
#print axioms necessary_66

theorem necessary_79 : separates rules ⟨79, 4, 1, 4⟩ [79] 1 33 = true := by decide
#print axioms necessary_79

theorem necessary_84 : separates rules ⟨84, 4, 48, 16⟩ [84] 48 32 = true := by decide
#print axioms necessary_84

theorem necessary_85 : separates rules ⟨85, 4, 0, 32⟩ [85] 0 0 = true := by decide
#print axioms necessary_85

theorem necessary_88 : separates rules ⟨88, 4, 64, 256⟩ [88] 64 32 = true := by decide
#print axioms necessary_88

theorem necessary_90 : separates rules ⟨90, 4, 256, 256⟩ [90] 256 32 = true := by decide
#print axioms necessary_90

theorem necessary_102 : separates rules ⟨102, 5, 1, 4⟩ [102] 1 33 = true := by decide
#print axioms necessary_102

theorem necessary_107 : separates rules ⟨107, 5, 48, 16⟩ [107] 48 32 = true := by decide
#print axioms necessary_107

theorem necessary_108 : separates rules ⟨108, 5, 0, 32⟩ [108] 0 0 = true := by decide
#print axioms necessary_108

theorem necessary_111 : separates rules ⟨111, 5, 64, 256⟩ [111] 64 32 = true := by decide
#print axioms necessary_111

theorem necessary_113 : separates rules ⟨113, 5, 256, 256⟩ [113] 256 32 = true := by decide
#print axioms necessary_113

theorem necessary_115 : separates rules ⟨115, 6, 17, 1⟩ [115] 17 16 = true := by decide
#print axioms necessary_115

theorem necessary_124 : separates rules ⟨124, 6, 0, 16⟩ [124] 0 0 = true := by decide
#print axioms necessary_124

theorem necessary_126 : separates rules ⟨126, 6, 32, 32⟩ [126] 32 16 = true := by decide
#print axioms necessary_126

theorem necessary_129 : separates rules ⟨129, 6, 64, 64⟩ [129] 64 16 = true := by decide
#print axioms necessary_129

theorem necessary_72 : separates rules ⟨72, 4, 2, 2⟩ [72, 86] 3 37 = true := by decide
#print axioms necessary_72

theorem necessary_95 : separates rules ⟨95, 5, 2, 2⟩ [95, 109] 3 37 = true := by decide
#print axioms necessary_95

theorem necessary_118 : separates rules ⟨118, 6, 8, 2⟩ [118, 122] 75 81 = true := by decide
#print axioms necessary_118

end Limits
