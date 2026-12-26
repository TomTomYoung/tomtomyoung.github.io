import Mix
namespace ProofNodes.Forest.Extension
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

inductive Cell where
  | dead | z0 | z1 | z2 | z3 | z4 | z5 | z6 | z7 | z8 | z9 | z10 | z11 | z12 | z13 | z14 | z15 | z16 | z17 | z18 | z19 | z20 | z21 | z22 | z23 | z24 | z25 | z26 | z27 | z28 | z29 | z30 | z31 | z32 | z33 | z34 | z35 | z36 | z37 | z38 | z39 | z40 | z41 | z42 | z43 | z44 | z45 | z46 | z47 | z48 | z49 | z50 | z51

def transit : Cell → Action → Cell
  | .dead,_ => .dead
  | .z0,o => match o with | .inc => .z1 | .twice => .z2 | .sq => .z3
  | .z1,o => match o with | .inc => .z4 | .twice => .z5 | .sq => .dead
  | .z2,o => match o with | .inc => .z6 | .twice => .z0 | .sq => .z7
  | .z3,o => match o with | .inc => .z8 | .twice => .z9 | .sq => .dead
  | .z4,o => match o with | .inc => .z10 | .twice => .z11 | .sq => .z30
  | .z5,o => match o with | .inc => .z12 | .twice => .z13 | .sq => .dead
  | .z6,o => match o with | .inc => .z5 | .twice => .z4 | .sq => .z38
  | .z7,o => match o with | .inc => .z14 | .twice => .z15 | .sq => .dead
  | .z8,o => match o with | .inc => .z16 | .twice => .z17 | .sq => .dead
  | .z9,o => match o with | .inc => .z18 | .twice => .z7 | .sq => .dead
  | .z10,o => match o with | .inc => .z13 | .twice => .dead | .sq => .z41
  | .z11,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z12,o => match o with | .inc => .z11 | .twice => .dead | .sq => .dead
  | .z13,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z14,o => match o with | .inc => .z19 | .twice => .z20 | .sq => .dead
  | .z15,o => match o with | .inc => .z21 | .twice => .z3 | .sq => .dead
  | .z16,o => match o with | .inc => .z22 | .twice => .z23 | .sq => .dead
  | .z17,o => match o with | .inc => .z24 | .twice => .z25 | .sq => .dead
  | .z18,o => match o with | .inc => .z17 | .twice => .z19 | .sq => .dead
  | .z19,o => match o with | .inc => .z26 | .twice => .z27 | .sq => .dead
  | .z20,o => match o with | .inc => .z28 | .twice => .z29 | .sq => .dead
  | .z21,o => match o with | .inc => .z20 | .twice => .z16 | .sq => .dead
  | .z22,o => match o with | .inc => .z29 | .twice => .dead | .sq => .dead
  | .z23,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z24,o => match o with | .inc => .z23 | .twice => .dead | .sq => .dead
  | .z25,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z26,o => match o with | .inc => .z25 | .twice => .dead | .sq => .dead
  | .z27,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z28,o => match o with | .inc => .z27 | .twice => .dead | .sq => .dead
  | .z29,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z30,o => match o with | .inc => .z31 | .twice => .z50 | .sq => .dead
  | .z31,o => match o with | .inc => .z32 | .twice => .z36 | .sq => .dead
  | .z32,o => match o with | .inc => .dead | .twice => .z33 | .sq => .dead
  | .z33,o => match o with | .inc => .dead | .twice => .z34 | .sq => .dead
  | .z34,o => match o with | .inc => .z35 | .twice => .dead | .sq => .dead
  | .z35,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z36,o => match o with | .inc => .z37 | .twice => .dead | .sq => .dead
  | .z37,o => match o with | .inc => .z33 | .twice => .z48 | .sq => .dead
  | .z38,o => match o with | .inc => .dead | .twice => .z39 | .sq => .dead
  | .z39,o => match o with | .inc => .z40 | .twice => .z30 | .sq => .dead
  | .z40,o => match o with | .inc => .dead | .twice => .z32 | .sq => .dead
  | .z41,o => match o with | .inc => .z42 | .twice => .dead | .sq => .dead
  | .z42,o => match o with | .inc => .z43 | .twice => .dead | .sq => .dead
  | .z43,o => match o with | .inc => .z44 | .twice => .dead | .sq => .dead
  | .z44,o => match o with | .inc => .dead | .twice => .z45 | .sq => .dead
  | .z45,o => match o with | .inc => .dead | .twice => .z46 | .sq => .dead
  | .z46,o => match o with | .inc => .z47 | .twice => .dead | .sq => .dead
  | .z47,o => match o with | .inc => .dead | .twice => .dead | .sq => .dead
  | .z48,o => match o with | .inc => .z49 | .twice => .dead | .sq => .dead
  | .z49,o => match o with | .inc => .z34 | .twice => .dead | .sq => .dead
  | .z50,o => match o with | .inc => .z51 | .twice => .dead | .sq => .dead
  | .z51,o => match o with | .inc => .z36 | .twice => .dead | .sq => .dead

def Valid : Cell → B → Prop
  | .dead,_ => True
  | .z0,t => ∃ a : B, t.val = 1*(a.val*a.val)
  | .z1,t => ∃ a : B, t.val = 1*(a.val*a.val)+1
  | .z2,t => ∃ a : B, t.val = 2*(a.val*a.val)
  | .z3,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)
  | .z4,t => ∃ a : B, t.val = 1*(a.val*a.val)+2
  | .z5,t => ∃ a : B, t.val = 2*(a.val*a.val)+2
  | .z6,t => ∃ a : B, t.val = 2*(a.val*a.val)+1
  | .z7,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)
  | .z8,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+1
  | .z9,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)
  | .z10,t => ∃ a : B, t.val = 1*(a.val*a.val)+3
  | .z11,t => ∃ a : B, t.val = 2*(a.val*a.val)+4
  | .z12,t => ∃ a : B, t.val = 2*(a.val*a.val)+3
  | .z13,t => ∃ a : B, t.val = 1*(a.val*a.val)+4
  | .z14,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+1
  | .z15,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)
  | .z16,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+2
  | .z17,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+2
  | .z18,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+1
  | .z19,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+2
  | .z20,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)+2
  | .z21,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)+1
  | .z22,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+3
  | .z23,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+4
  | .z24,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+3
  | .z25,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+4
  | .z26,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+3
  | .z27,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)+4
  | .z28,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)+3
  | .z29,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+4
  | .z30,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+4
  | .z31,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+5
  | .z32,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+6
  | .z33,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+12
  | .z34,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+24
  | .z35,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+25
  | .z36,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+10
  | .z37,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+11
  | .z38,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+1
  | .z39,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+2
  | .z40,t => ∃ a : B, t.val = 8*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+3
  | .z41,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+9
  | .z42,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+10
  | .z43,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+11
  | .z44,t => ∃ a : B, t.val = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+12
  | .z45,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+12*(a.val*a.val)+24
  | .z46,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+24*(a.val*a.val)+48
  | .z47,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+24*(a.val*a.val)+49
  | .z48,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+22
  | .z49,t => ∃ a : B, t.val = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+23
  | .z50,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+8
  | .z51,t => ∃ a : B, t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+9

def finalCell : Cell → Bool
  | .dead => false
  | .z0 => false
  | .z1 => false
  | .z2 => false
  | .z3 => false
  | .z4 => false
  | .z5 => false
  | .z6 => false
  | .z7 => false
  | .z8 => false
  | .z9 => false
  | .z10 => false
  | .z11 => false
  | .z12 => false
  | .z13 => false
  | .z14 => false
  | .z15 => false
  | .z16 => false
  | .z17 => false
  | .z18 => false
  | .z19 => false
  | .z20 => false
  | .z21 => false
  | .z22 => false
  | .z23 => false
  | .z24 => false
  | .z25 => false
  | .z26 => false
  | .z27 => false
  | .z28 => false
  | .z29 => false
  | .z30 => false
  | .z31 => false
  | .z32 => false
  | .z33 => false
  | .z34 => false
  | .z35 => true
  | .z36 => false
  | .z37 => false
  | .z38 => false
  | .z39 => false
  | .z40 => false
  | .z41 => false
  | .z42 => false
  | .z43 => false
  | .z44 => false
  | .z45 => false
  | .z46 => false
  | .z47 => true
  | .z48 => false
  | .z49 => false
  | .z50 => false
  | .z51 => false

theorem link_z0 (op : Action) (t : B) (h : Valid .z0 t) :
    Valid (transit .z0 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)+1
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change t.val*t.val = 1*(a.val*a.val)*(a.val*a.val)
    simp only [ha] <;> grind only

theorem link_z1 (op : Action) (t : B) (h : Valid .z1 t) :
    Valid (transit .z1 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z2 (op : Action) (t : B) (h : Valid .z2 t) :
    Valid (transit .z2 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)+1
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change t.val*t.val = 4*(a.val*a.val)*(a.val*a.val)
    simp only [ha] <;> grind only

theorem link_z3 (op : Action) (t : B) (h : Valid .z3 t) :
    Valid (transit .z3 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+1
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z4 (op : Action) (t : B) (h : Valid .z4 t) :
    Valid (transit .z4 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change t.val*t.val = 1*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+4
    simp only [ha] <;> grind only

theorem link_z5 (op : Action) (t : B) (h : Valid .z5 t) :
    Valid (transit .z5 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))+4
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z6 (op : Action) (t : B) (h : Valid .z6 t) :
    Valid (transit .z6 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))+2
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change t.val*t.val = 4*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+1
    simp only [ha] <;> grind only

theorem link_z7 (op : Action) (t : B) (h : Valid .z7 t) :
    Valid (transit .z7 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+1
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 8*(a.val*a.val)*(a.val*a.val)
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z8 (op : Action) (t : B) (h : Valid .z8 t) :
    Valid (transit .z8 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z9 (op : Action) (t : B) (h : Valid .z9 t) :
    Valid (transit .z9 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+1
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 4*(a.val*a.val)*(a.val*a.val)
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z10 (op : Action) (t : B) (h : Valid .z10 t) :
    Valid (transit .z10 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro
  · refine ⟨a,?_⟩
    change t.val*t.val = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+9
    simp only [ha] <;> grind only

theorem link_z11 (op : Action) (t : B) (_h : Valid .z11 t) :
    Valid (transit .z11 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z12 (op : Action) (t : B) (h : Valid .z12 t) :
    Valid (transit .z12 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z13 (op : Action) (t : B) (_h : Valid .z13 t) :
    Valid (transit .z13 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z14 (op : Action) (t : B) (h : Valid .z14 t) :
    Valid (transit .z14 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 8*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z15 (op : Action) (t : B) (h : Valid .z15 t) :
    Valid (transit .z15 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 8*(a.val*a.val)*(a.val*a.val)+1
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))*((2*a.val)*(2*a.val))
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z16 (op : Action) (t : B) (h : Valid .z16 t) :
    Valid (transit .z16 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z17 (op : Action) (t : B) (h : Valid .z17 t) :
    Valid (transit .z17 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 4*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z18 (op : Action) (t : B) (h : Valid .z18 t) :
    Valid (transit .z18 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 4*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z19 (op : Action) (t : B) (h : Valid .z19 t) :
    Valid (transit .z19 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 8*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z20 (op : Action) (t : B) (h : Valid .z20 t) :
    Valid (transit .z20 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 8*(a.val*a.val)*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))*((2*a.val)*(2*a.val))+4
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z21 (op : Action) (t : B) (h : Valid .z21 t) :
    Valid (transit .z21 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 8*(a.val*a.val)*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))*((2*a.val)*(2*a.val))+2
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z22 (op : Action) (t : B) (h : Valid .z22 t) :
    Valid (transit .z22 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z23 (op : Action) (t : B) (_h : Valid .z23 t) :
    Valid (transit .z23 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z24 (op : Action) (t : B) (h : Valid .z24 t) :
    Valid (transit .z24 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z25 (op : Action) (t : B) (_h : Valid .z25 t) :
    Valid (transit .z25 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z26 (op : Action) (t : B) (h : Valid .z26 t) :
    Valid (transit .z26 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z27 (op : Action) (t : B) (_h : Valid .z27 t) :
    Valid (transit .z27 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z28 (op : Action) (t : B) (h : Valid .z28 t) :
    Valid (transit .z28 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 8*(a.val*a.val)*(a.val*a.val)+4
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z29 (op : Action) (t : B) (_h : Valid .z29 t) :
    Valid (transit .z29 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z30 (op : Action) (t : B) (h : Valid .z30 t) :
    Valid (transit .z30 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+5
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+8
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z31 (op : Action) (t : B) (h : Valid .z31 t) :
    Valid (transit .z31 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+4*(a.val*a.val)+6
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+10
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z32 (op : Action) (t : B) (h : Valid .z32 t) :
    Valid (transit .z32 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact True.intro
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+12
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z33 (op : Action) (t : B) (h : Valid .z33 t) :
    Valid (transit .z33 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact True.intro
  · refine ⟨a,?_⟩
    change 2*t.val = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+24
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z34 (op : Action) (t : B) (h : Valid .z34 t) :
    Valid (transit .z34 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+25
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z35 (op : Action) (t : B) (_h : Valid .z35 t) :
    Valid (transit .z35 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z36 (op : Action) (t : B) (h : Valid .z36 t) :
    Valid (transit .z36 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+11
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z37 (op : Action) (t : B) (h : Valid .z37 t) :
    Valid (transit .z37 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+12
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+22
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z38 (op : Action) (t : B) (h : Valid .z38 t) :
    Valid (transit .z38 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact True.intro
  · refine ⟨a,?_⟩
    change 2*t.val = 8*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+2
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z39 (op : Action) (t : B) (h : Valid .z39 t) :
    Valid (transit .z39 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 8*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+3
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))*((2*a.val)*(2*a.val))+4*((2*a.val)*(2*a.val))+4
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z40 (op : Action) (t : B) (h : Valid .z40 t) :
    Valid (transit .z40 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact True.intro
  · refine ⟨(D a),?_⟩
    change 2*t.val = 1*((2*a.val)*(2*a.val))*((2*a.val)*(2*a.val))+4*((2*a.val)*(2*a.val))+6
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z41 (op : Action) (t : B) (h : Valid .z41 t) :
    Valid (transit .z41 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+10
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z42 (op : Action) (t : B) (h : Valid .z42 t) :
    Valid (transit .z42 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+11
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z43 (op : Action) (t : B) (h : Valid .z43 t) :
    Valid (transit .z43 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 1*(a.val*a.val)*(a.val*a.val)+6*(a.val*a.val)+12
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z44 (op : Action) (t : B) (h : Valid .z44 t) :
    Valid (transit .z44 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact True.intro
  · refine ⟨a,?_⟩
    change 2*t.val = 2*(a.val*a.val)*(a.val*a.val)+12*(a.val*a.val)+24
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z45 (op : Action) (t : B) (h : Valid .z45 t) :
    Valid (transit .z45 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact True.intro
  · refine ⟨a,?_⟩
    change 2*t.val = 4*(a.val*a.val)*(a.val*a.val)+24*(a.val*a.val)+48
    simp only [ha] <;> grind only
  · exact True.intro

theorem link_z46 (op : Action) (t : B) (h : Valid .z46 t) :
    Valid (transit .z46 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+24*(a.val*a.val)+49
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z47 (op : Action) (t : B) (_h : Valid .z47 t) :
    Valid (transit .z47 op) (act op t) := by
  cases op <;> exact True.intro

theorem link_z48 (op : Action) (t : B) (h : Valid .z48 t) :
    Valid (transit .z48 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+23
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z49 (op : Action) (t : B) (h : Valid .z49 t) :
    Valid (transit .z49 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 4*(a.val*a.val)*(a.val*a.val)+16*(a.val*a.val)+24
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z50 (op : Action) (t : B) (h : Valid .z50 t) :
    Valid (transit .z50 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+9
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem link_z51 (op : Action) (t : B) (h : Valid .z51 t) :
    Valid (transit .z51 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = 2*(a.val*a.val)*(a.val*a.val)+8*(a.val*a.val)+10
    simp only [ha] <;> grind only
  · exact True.intro
  · exact True.intro

theorem advanceCell (s : Cell) (o : Action) (t : B) (h : Valid s t) :
    Valid (transit s o) (act o t) := by
  cases s
  · exact True.intro
  · exact link_z0 o t h
  · exact link_z1 o t h
  · exact link_z2 o t h
  · exact link_z3 o t h
  · exact link_z4 o t h
  · exact link_z5 o t h
  · exact link_z6 o t h
  · exact link_z7 o t h
  · exact link_z8 o t h
  · exact link_z9 o t h
  · exact link_z10 o t h
  · exact link_z11 o t h
  · exact link_z12 o t h
  · exact link_z13 o t h
  · exact link_z14 o t h
  · exact link_z15 o t h
  · exact link_z16 o t h
  · exact link_z17 o t h
  · exact link_z18 o t h
  · exact link_z19 o t h
  · exact link_z20 o t h
  · exact link_z21 o t h
  · exact link_z22 o t h
  · exact link_z23 o t h
  · exact link_z24 o t h
  · exact link_z25 o t h
  · exact link_z26 o t h
  · exact link_z27 o t h
  · exact link_z28 o t h
  · exact link_z29 o t h
  · exact link_z30 o t h
  · exact link_z31 o t h
  · exact link_z32 o t h
  · exact link_z33 o t h
  · exact link_z34 o t h
  · exact link_z35 o t h
  · exact link_z36 o t h
  · exact link_z37 o t h
  · exact link_z38 o t h
  · exact link_z39 o t h
  · exact link_z40 o t h
  · exact link_z41 o t h
  · exact link_z42 o t h
  · exact link_z43 o t h
  · exact link_z44 o t h
  · exact link_z45 o t h
  · exact link_z46 o t h
  · exact link_z47 o t h
  · exact link_z48 o t h
  · exact link_z49 o t h
  · exact link_z50 o t h
  · exact link_z51 o t h

theorem product_z35 (t : B) (h : Valid .z35 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨z,hz⟩ := coordinates a
  let d := 9 + 6*z + 2*z*z
  let k := 17 + 10*z + 2*z*z
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hz]
  dsimp [d,k]
  grind only
#print axioms product_z35

theorem product_z47 (t : B) (h : Valid .z47 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨z,hz⟩ := coordinates a
  let d := 11 + 6*z + 2*z*z
  let k := 19 + 10*z + 2*z*z
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hz]
  dsimp [d,k]
  grind only
#print axioms product_z47

theorem conclude (s : Cell) (t : B) (h : Valid s t) (yes : finalCell s = true) : C t := by
  cases s
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact product_z35 t h
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact product_z47 t h
  · contradiction
  · contradiction
  · contradiction
  · contradiction

def path : Cell → List Action → Cell
  | s, [] => s
  | s, o :: w => path (transit s o) w

theorem follow (s : Cell) (w : List Action) (t : B) (h : Valid s t) :
    Valid (path s w) (run w t) := by
  induction w generalizing s t with
  | nil => exact h
  | cons o w ih => exact ih _ _ (advanceCell s o t h)

theorem provePath (pre tail : List Action)
    (yes : finalCell (path .z0 tail) = true)
    (t : B) : C (run (pre ++ (.sq :: tail)) t) := by
  apply anyPrefix pre
  intro a
  have h : Valid .z0 (Q a) := ⟨a, (Nat.one_mul _).symm⟩
  exact conclude _ _ (follow _ tail _ h) yes
#print axioms advanceCell
#print axioms provePath
end ProofNodes.Forest.Extension
