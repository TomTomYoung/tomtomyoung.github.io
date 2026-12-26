import Remainder
namespace ProofNodes.Forest
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
inductive Tag where
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | f8 | f9 | f10 | f11 | f12 | f13 | f14 | f15 | f16 | f17 | f18 | f19 | f20 | f21 | f22 | f23 | f24 | f25 | f26 | f27 | f28 | f29 | f30 | m2r0 | m2r1 | m2r2 | m3r0 | m3r1 | m3r2 | m3r3 | m3r4 | m3r5 | m3r6 | m5r0 | m5r1 | m5r2 | m5r3 | m5r4 | m5r5 | m5r6 | m5r7 | m5r8 | m5r9 | m5r10 | m5r11 | m5r12 | m5r13 | m5r14 | m5r15 | m5r16 | m5r17 | m5r18 | m5r19 | m5r20 | m5r21 | m5r22 | m5r23 | m5r24 | m5r25
  deriving DecidableEq

def start : List Tag := [.f0,.m2r0,.m3r0,.m5r0]

def next : Tag → Action → Tag
  | .f0, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .f1, op => match op with | .inc => .f2 | .twice => .f3 | .sq => .f4
  | .f2, op => match op with | .inc => .f5 | .twice => .f6 | .sq => .f1
  | .f3, op => match op with | .inc => .f7 | .twice => .f1 | .sq => .f8
  | .f4, op => match op with | .inc => .f9 | .twice => .f10 | .sq => .f4
  | .f5, op => match op with | .inc => .f11 | .twice => .f12 | .sq => .f1
  | .f6, op => match op with | .inc => .f13 | .twice => .f14 | .sq => .f1
  | .f7, op => match op with | .inc => .f6 | .twice => .f5 | .sq => .f1
  | .f8, op => match op with | .inc => .f15 | .twice => .f16 | .sq => .f4
  | .f9, op => match op with | .inc => .f17 | .twice => .f18 | .sq => .f1
  | .f10, op => match op with | .inc => .f19 | .twice => .f8 | .sq => .f8
  | .f11, op => match op with | .inc => .f14 | .twice => .f0 | .sq => .f1
  | .f12, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .f13, op => match op with | .inc => .f12 | .twice => .f0 | .sq => .f1
  | .f14, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .f15, op => match op with | .inc => .f20 | .twice => .f21 | .sq => .f1
  | .f16, op => match op with | .inc => .f22 | .twice => .f4 | .sq => .f8
  | .f17, op => match op with | .inc => .f23 | .twice => .f24 | .sq => .f1
  | .f18, op => match op with | .inc => .f25 | .twice => .f26 | .sq => .f1
  | .f19, op => match op with | .inc => .f18 | .twice => .f20 | .sq => .f1
  | .f20, op => match op with | .inc => .f27 | .twice => .f28 | .sq => .f1
  | .f21, op => match op with | .inc => .f29 | .twice => .f30 | .sq => .f1
  | .f22, op => match op with | .inc => .f21 | .twice => .f17 | .sq => .f1
  | .f23, op => match op with | .inc => .f30 | .twice => .f0 | .sq => .f1
  | .f24, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .f25, op => match op with | .inc => .f24 | .twice => .f0 | .sq => .f1
  | .f26, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .f27, op => match op with | .inc => .f26 | .twice => .f0 | .sq => .f1
  | .f28, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .f29, op => match op with | .inc => .f28 | .twice => .f0 | .sq => .f1
  | .f30, op => match op with | .inc => .f0 | .twice => .f0 | .sq => .f1
  | .m2r0, op => match op with | .inc => .m2r0 | .twice => .m2r1 | .sq => .m2r0
  | .m2r1, op => match op with | .inc => .m2r2 | .twice => .m2r1 | .sq => .m2r1
  | .m2r2, op => match op with | .inc => .m2r1 | .twice => .m2r1 | .sq => .m2r2
  | .m3r0, op => match op with | .inc => .m3r0 | .twice => .m3r0 | .sq => .m3r1
  | .m3r1, op => match op with | .inc => .m3r2 | .twice => .m3r3 | .sq => .m3r1
  | .m3r2, op => match op with | .inc => .m3r3 | .twice => .m3r2 | .sq => .m3r4
  | .m3r3, op => match op with | .inc => .m3r1 | .twice => .m3r1 | .sq => .m3r1
  | .m3r4, op => match op with | .inc => .m3r5 | .twice => .m3r5 | .sq => .m3r4
  | .m3r5, op => match op with | .inc => .m3r6 | .twice => .m3r4 | .sq => .m3r4
  | .m3r6, op => match op with | .inc => .m3r4 | .twice => .m3r6 | .sq => .m3r6
  | .m5r0, op => match op with | .inc => .m5r0 | .twice => .m5r0 | .sq => .m5r1
  | .m5r1, op => match op with | .inc => .m5r2 | .twice => .m5r3 | .sq => .m5r4
  | .m5r2, op => match op with | .inc => .m5r5 | .twice => .m5r6 | .sq => .m5r1
  | .m5r3, op => match op with | .inc => .m5r7 | .twice => .m5r1 | .sq => .m5r8
  | .m5r4, op => match op with | .inc => .m5r9 | .twice => .m5r10 | .sq => .m5r4
  | .m5r5, op => match op with | .inc => .m5r11 | .twice => .m5r12 | .sq => .m5r13
  | .m5r6, op => match op with | .inc => .m5r14 | .twice => .m5r15 | .sq => .m5r1
  | .m5r7, op => match op with | .inc => .m5r6 | .twice => .m5r5 | .sq => .m5r13
  | .m5r8, op => match op with | .inc => .m5r4 | .twice => .m5r16 | .sq => .m5r4
  | .m5r9, op => match op with | .inc => .m5r17 | .twice => .m5r18 | .sq => .m5r13
  | .m5r10, op => match op with | .inc => .m5r19 | .twice => .m5r8 | .sq => .m5r8
  | .m5r11, op => match op with | .inc => .m5r15 | .twice => .m5r7 | .sq => .m5r13
  | .m5r12, op => match op with | .inc => .m5r3 | .twice => .m5r11 | .sq => .m5r13
  | .m5r13, op => match op with | .inc => .m5r10 | .twice => .m5r17 | .sq => .m5r20
  | .m5r14, op => match op with | .inc => .m5r12 | .twice => .m5r2 | .sq => .m5r1
  | .m5r15, op => match op with | .inc => .m5r1 | .twice => .m5r14 | .sq => .m5r1
  | .m5r16, op => match op with | .inc => .m5r13 | .twice => .m5r4 | .sq => .m5r8
  | .m5r17, op => match op with | .inc => .m5r21 | .twice => .m5r13 | .sq => .m5r22
  | .m5r18, op => match op with | .inc => .m5r16 | .twice => .m5r21 | .sq => .m5r13
  | .m5r19, op => match op with | .inc => .m5r18 | .twice => .m5r9 | .sq => .m5r13
  | .m5r20, op => match op with | .inc => .m5r23 | .twice => .m5r23 | .sq => .m5r20
  | .m5r21, op => match op with | .inc => .m5r8 | .twice => .m5r19 | .sq => .m5r13
  | .m5r22, op => match op with | .inc => .m5r24 | .twice => .m5r25 | .sq => .m5r20
  | .m5r23, op => match op with | .inc => .m5r25 | .twice => .m5r22 | .sq => .m5r22
  | .m5r24, op => match op with | .inc => .m5r20 | .twice => .m5r24 | .sq => .m5r24
  | .m5r25, op => match op with | .inc => .m5r22 | .twice => .m5r20 | .sq => .m5r22

def Holds : Tag → B → Prop
  | .f0, t => ∃ a : B, t.val = ((a.val))
  | .f1, t => ∃ a : B, t.val = ((a.val*a.val))
  | .f2, t => ∃ a : B, t.val = ((a.val*a.val)+1)
  | .f3, t => ∃ a : B, t.val = (2*(a.val*a.val))
  | .f4, t => ∃ a : B, t.val = ((a.val*a.val*a.val*a.val))
  | .f5, t => ∃ a : B, t.val = ((a.val*a.val)+2)
  | .f6, t => ∃ a : B, t.val = (2*(a.val*a.val)+2)
  | .f7, t => ∃ a : B, t.val = (2*(a.val*a.val)+1)
  | .f8, t => ∃ a : B, t.val = (4*(a.val*a.val*a.val*a.val))
  | .f9, t => ∃ a : B, t.val = ((a.val*a.val*a.val*a.val)+1)
  | .f10, t => ∃ a : B, t.val = (2*(a.val*a.val*a.val*a.val))
  | .f11, t => ∃ a : B, t.val = ((a.val*a.val)+3)
  | .f12, t => ∃ a : B, t.val = (2*(a.val*a.val)+4)
  | .f13, t => ∃ a : B, t.val = (2*(a.val*a.val)+3)
  | .f14, t => ∃ a : B, t.val = ((a.val*a.val)+4)
  | .f15, t => ∃ a : B, t.val = (4*(a.val*a.val*a.val*a.val)+1)
  | .f16, t => ∃ a : B, t.val = (8*(a.val*a.val*a.val*a.val))
  | .f17, t => ∃ a : B, t.val = ((a.val*a.val*a.val*a.val)+2)
  | .f18, t => ∃ a : B, t.val = (2*(a.val*a.val*a.val*a.val)+2)
  | .f19, t => ∃ a : B, t.val = (2*(a.val*a.val*a.val*a.val)+1)
  | .f20, t => ∃ a : B, t.val = (4*(a.val*a.val*a.val*a.val)+2)
  | .f21, t => ∃ a : B, t.val = (8*(a.val*a.val*a.val*a.val)+2)
  | .f22, t => ∃ a : B, t.val = (8*(a.val*a.val*a.val*a.val)+1)
  | .f23, t => ∃ a : B, t.val = ((a.val*a.val*a.val*a.val)+3)
  | .f24, t => ∃ a : B, t.val = (2*(a.val*a.val*a.val*a.val)+4)
  | .f25, t => ∃ a : B, t.val = (2*(a.val*a.val*a.val*a.val)+3)
  | .f26, t => ∃ a : B, t.val = (4*(a.val*a.val*a.val*a.val)+4)
  | .f27, t => ∃ a : B, t.val = (4*(a.val*a.val*a.val*a.val)+3)
  | .f28, t => ∃ a : B, t.val = (8*(a.val*a.val*a.val*a.val)+4)
  | .f29, t => ∃ a : B, t.val = (8*(a.val*a.val*a.val*a.val)+3)
  | .f30, t => ∃ a : B, t.val = ((a.val*a.val*a.val*a.val)+4)
  | .m2r0, t => OK 2 [0,1] t
  | .m2r1, t => OK 2 [0] t
  | .m2r2, t => OK 2 [1] t
  | .m3r0, t => OK 3 [0,1,2] t
  | .m3r1, t => OK 3 [0,1] t
  | .m3r2, t => OK 3 [1,2] t
  | .m3r3, t => OK 3 [0,2] t
  | .m3r4, t => OK 3 [1] t
  | .m3r5, t => OK 3 [2] t
  | .m3r6, t => OK 3 [0] t
  | .m5r0, t => OK 5 [0,1,2,3,4] t
  | .m5r1, t => OK 5 [0,1,4] t
  | .m5r2, t => OK 5 [0,1,2] t
  | .m5r3, t => OK 5 [0,2,3] t
  | .m5r4, t => OK 5 [0,1] t
  | .m5r5, t => OK 5 [1,2,3] t
  | .m5r6, t => OK 5 [0,2,4] t
  | .m5r7, t => OK 5 [1,3,4] t
  | .m5r8, t => OK 5 [0,4] t
  | .m5r9, t => OK 5 [1,2] t
  | .m5r10, t => OK 5 [0,2] t
  | .m5r11, t => OK 5 [2,3,4] t
  | .m5r12, t => OK 5 [1,2,4] t
  | .m5r13, t => OK 5 [1,4] t
  | .m5r14, t => OK 5 [0,1,3] t
  | .m5r15, t => OK 5 [0,3,4] t
  | .m5r16, t => OK 5 [0,3] t
  | .m5r17, t => OK 5 [2,3] t
  | .m5r18, t => OK 5 [2,4] t
  | .m5r19, t => OK 5 [1,3] t
  | .m5r20, t => OK 5 [1] t
  | .m5r21, t => OK 5 [3,4] t
  | .m5r22, t => OK 5 [4] t
  | .m5r23, t => OK 5 [2] t
  | .m5r24, t => OK 5 [0] t
  | .m5r25, t => OK 5 [3] t

def rank : Tag → Nat
  | .f0 => 0
  | .f1 => 1
  | .f2 => 0
  | .f3 => 1
  | .f4 => 1
  | .f5 => 0
  | .f6 => 1
  | .f7 => 0
  | .f8 => 1
  | .f9 => 0
  | .f10 => 1
  | .f11 => 0
  | .f12 => 1
  | .f13 => 0
  | .f14 => 0
  | .f15 => 1
  | .f16 => 1
  | .f17 => 0
  | .f18 => 0
  | .f19 => 0
  | .f20 => 0
  | .f21 => 1
  | .f22 => 0
  | .f23 => 0
  | .f24 => 0
  | .f25 => 0
  | .f26 => 0
  | .f27 => 0
  | .f28 => 0
  | .f29 => 0
  | .f30 => 1
  | .m2r0 => 0
  | .m2r1 => 2
  | .m2r2 => 0
  | .m3r0 => 0
  | .m3r1 => 0
  | .m3r2 => 0
  | .m3r3 => 0
  | .m3r4 => 0
  | .m3r5 => 0
  | .m3r6 => 3
  | .m5r0 => 0
  | .m5r1 => 0
  | .m5r2 => 0
  | .m5r3 => 0
  | .m5r4 => 0
  | .m5r5 => 0
  | .m5r6 => 0
  | .m5r7 => 0
  | .m5r8 => 0
  | .m5r9 => 0
  | .m5r10 => 0
  | .m5r11 => 0
  | .m5r12 => 0
  | .m5r13 => 0
  | .m5r14 => 0
  | .m5r15 => 0
  | .m5r16 => 0
  | .m5r17 => 0
  | .m5r18 => 0
  | .m5r19 => 0
  | .m5r20 => 0
  | .m5r21 => 0
  | .m5r22 => 0
  | .m5r23 => 0
  | .m5r24 => 5
  | .m5r25 => 0

theorem initial (t : B) (s : Tag) (hs : s ∈ start) : Holds s t := by
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨t,rfl⟩
  · exact firstOK 2 (by decide) t
  · exact firstOK 3 (by decide) t
  · exact firstOK 5 (by decide) t

theorem advance_f0 (op : Action) (t : B) (h : Holds .f0 t) :
    Holds (next .f0 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · refine ⟨a,?_⟩
    change t.val*t.val = ((a.val*a.val))
    simp only [ha] <;> grind only

theorem advance_f1 (op : Action) (t : B) (h : Holds .f1 t) :
    Holds (next .f1 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val)+1)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (2*(a.val*a.val))
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change t.val*t.val = ((a.val*a.val*a.val*a.val))
    simp only [ha] <;> grind only

theorem advance_f2 (op : Action) (t : B) (h : Holds .f2 t) :
    Holds (next .f2 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val)+2)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (2*(a.val*a.val)+2)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f3 (op : Action) (t : B) (h : Holds .f3 t) :
    Holds (next .f3 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val)+1)
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = (((2*a.val)*(2*a.val)))
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change t.val*t.val = (4*(a.val*a.val*a.val*a.val))
    simp only [ha] <;> grind only

theorem advance_f4 (op : Action) (t : B) (h : Holds .f4 t) :
    Holds (next .f4 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val*a.val*a.val)+1)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (2*(a.val*a.val*a.val*a.val))
    simp only [ha] <;> grind only
  · refine ⟨(Q a),?_⟩
    change t.val*t.val = (((a.val*a.val)*(a.val*a.val)*(a.val*a.val)*(a.val*a.val)))
    simp only [ha] <;> grind only

theorem advance_f5 (op : Action) (t : B) (h : Holds .f5 t) :
    Holds (next .f5 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val)+3)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (2*(a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f6 (op : Action) (t : B) (h : Holds .f6 t) :
    Holds (next .f6 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val)+3)
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = (((2*a.val)*(2*a.val))+4)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f7 (op : Action) (t : B) (h : Holds .f7 t) :
    Holds (next .f7 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val)+2)
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = (((2*a.val)*(2*a.val))+2)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f8 (op : Action) (t : B) (h : Holds .f8 t) :
    Holds (next .f8 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (4*(a.val*a.val*a.val*a.val)+1)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (8*(a.val*a.val*a.val*a.val))
    simp only [ha] <;> grind only
  · refine ⟨(D (Q a)),?_⟩
    change t.val*t.val = (((2*(a.val*a.val))*(2*(a.val*a.val))*(2*(a.val*a.val))*(2*(a.val*a.val))))
    simp only [ha] <;> grind only

theorem advance_f9 (op : Action) (t : B) (h : Holds .f9 t) :
    Holds (next .f9 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (2*(a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f10 (op : Action) (t : B) (h : Holds .f10 t) :
    Holds (next .f10 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val*a.val*a.val)+1)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (4*(a.val*a.val*a.val*a.val))
    simp only [ha] <;> grind only
  · refine ⟨(Q a),?_⟩
    change t.val*t.val = (4*((a.val*a.val)*(a.val*a.val)*(a.val*a.val)*(a.val*a.val)))
    simp only [ha] <;> grind only

theorem advance_f11 (op : Action) (t : B) (h : Holds .f11 t) :
    Holds (next .f11 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f12 (op : Action) (t : B) (h : Holds .f12 t) :
    Holds (next .f12 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f13 (op : Action) (t : B) (h : Holds .f13 t) :
    Holds (next .f13 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f14 (op : Action) (t : B) (h : Holds .f14 t) :
    Holds (next .f14 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f15 (op : Action) (t : B) (h : Holds .f15 t) :
    Holds (next .f15 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (4*(a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (8*(a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f16 (op : Action) (t : B) (h : Holds .f16 t) :
    Holds (next .f16 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (8*(a.val*a.val*a.val*a.val)+1)
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = (((2*a.val)*(2*a.val)*(2*a.val)*(2*a.val)))
    simp only [ha] <;> grind only
  · refine ⟨(D (Q a)),?_⟩
    change t.val*t.val = (4*((2*(a.val*a.val))*(2*(a.val*a.val))*(2*(a.val*a.val))*(2*(a.val*a.val))))
    simp only [ha] <;> grind only

theorem advance_f17 (op : Action) (t : B) (h : Holds .f17 t) :
    Holds (next .f17 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val*a.val*a.val)+3)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (2*(a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f18 (op : Action) (t : B) (h : Holds .f18 t) :
    Holds (next .f18 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val*a.val*a.val)+3)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (4*(a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f19 (op : Action) (t : B) (h : Holds .f19 t) :
    Holds (next .f19 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (4*(a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f20 (op : Action) (t : B) (h : Holds .f20 t) :
    Holds (next .f20 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (4*(a.val*a.val*a.val*a.val)+3)
    simp only [ha] <;> grind only
  · refine ⟨a,?_⟩
    change 2*t.val = (8*(a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f21 (op : Action) (t : B) (h : Holds .f21 t) :
    Holds (next .f21 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (8*(a.val*a.val*a.val*a.val)+3)
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = (((2*a.val)*(2*a.val)*(2*a.val)*(2*a.val))+4)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f22 (op : Action) (t : B) (h : Holds .f22 t) :
    Holds (next .f22 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (8*(a.val*a.val*a.val*a.val)+2)
    simp only [ha] <;> grind only
  · refine ⟨(D a),?_⟩
    change 2*t.val = (((2*a.val)*(2*a.val)*(2*a.val)*(2*a.val))+2)
    simp only [ha] <;> grind only
  · exact ⟨t,rfl⟩

theorem advance_f23 (op : Action) (t : B) (h : Holds .f23 t) :
    Holds (next .f23 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = ((a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f24 (op : Action) (t : B) (h : Holds .f24 t) :
    Holds (next .f24 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f25 (op : Action) (t : B) (h : Holds .f25 t) :
    Holds (next .f25 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (2*(a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f26 (op : Action) (t : B) (h : Holds .f26 t) :
    Holds (next .f26 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f27 (op : Action) (t : B) (h : Holds .f27 t) :
    Holds (next .f27 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (4*(a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f28 (op : Action) (t : B) (h : Holds .f28 t) :
    Holds (next .f28 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f29 (op : Action) (t : B) (h : Holds .f29 t) :
    Holds (next .f29 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · refine ⟨a,?_⟩
    change t.val+1 = (8*(a.val*a.val*a.val*a.val)+4)
    simp only [ha] <;> grind only
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_f30 (op : Action) (t : B) (h : Holds .f30 t) :
    Holds (next .f30 op) (act op t) := by
  obtain ⟨a,ha⟩ := h
  cases op
  · exact ⟨act .inc t,rfl⟩
  · exact ⟨act .twice t,rfl⟩
  · exact ⟨t,rfl⟩

theorem advance_m2r0 (op : Action) (t : B) (h : Holds .m2r0 t) :
    Holds (next .m2r0 op) (act op t) := by
  cases op
  · exact move .inc [0,1] (m := 2) (rs := [0,1]) (x := t) h (by decide)
  · exact move .twice [0] (m := 2) (rs := [0,1]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 2) (rs := [0,1]) (x := t) h (by decide)

theorem advance_m2r1 (op : Action) (t : B) (h : Holds .m2r1 t) :
    Holds (next .m2r1 op) (act op t) := by
  cases op
  · exact move .inc [1] (m := 2) (rs := [0]) (x := t) h (by decide)
  · exact move .twice [0] (m := 2) (rs := [0]) (x := t) h (by decide)
  · exact move .sq [0] (m := 2) (rs := [0]) (x := t) h (by decide)

theorem advance_m2r2 (op : Action) (t : B) (h : Holds .m2r2 t) :
    Holds (next .m2r2 op) (act op t) := by
  cases op
  · exact move .inc [0] (m := 2) (rs := [1]) (x := t) h (by decide)
  · exact move .twice [0] (m := 2) (rs := [1]) (x := t) h (by decide)
  · exact move .sq [1] (m := 2) (rs := [1]) (x := t) h (by decide)

theorem advance_m3r0 (op : Action) (t : B) (h : Holds .m3r0 t) :
    Holds (next .m3r0 op) (act op t) := by
  cases op
  · exact move .inc [0,1,2] (m := 3) (rs := [0,1,2]) (x := t) h (by decide)
  · exact move .twice [0,1,2] (m := 3) (rs := [0,1,2]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 3) (rs := [0,1,2]) (x := t) h (by decide)

theorem advance_m3r1 (op : Action) (t : B) (h : Holds .m3r1 t) :
    Holds (next .m3r1 op) (act op t) := by
  cases op
  · exact move .inc [1,2] (m := 3) (rs := [0,1]) (x := t) h (by decide)
  · exact move .twice [0,2] (m := 3) (rs := [0,1]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 3) (rs := [0,1]) (x := t) h (by decide)

theorem advance_m3r2 (op : Action) (t : B) (h : Holds .m3r2 t) :
    Holds (next .m3r2 op) (act op t) := by
  cases op
  · exact move .inc [0,2] (m := 3) (rs := [1,2]) (x := t) h (by decide)
  · exact move .twice [1,2] (m := 3) (rs := [1,2]) (x := t) h (by decide)
  · exact move .sq [1] (m := 3) (rs := [1,2]) (x := t) h (by decide)

theorem advance_m3r3 (op : Action) (t : B) (h : Holds .m3r3 t) :
    Holds (next .m3r3 op) (act op t) := by
  cases op
  · exact move .inc [0,1] (m := 3) (rs := [0,2]) (x := t) h (by decide)
  · exact move .twice [0,1] (m := 3) (rs := [0,2]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 3) (rs := [0,2]) (x := t) h (by decide)

theorem advance_m3r4 (op : Action) (t : B) (h : Holds .m3r4 t) :
    Holds (next .m3r4 op) (act op t) := by
  cases op
  · exact move .inc [2] (m := 3) (rs := [1]) (x := t) h (by decide)
  · exact move .twice [2] (m := 3) (rs := [1]) (x := t) h (by decide)
  · exact move .sq [1] (m := 3) (rs := [1]) (x := t) h (by decide)

theorem advance_m3r5 (op : Action) (t : B) (h : Holds .m3r5 t) :
    Holds (next .m3r5 op) (act op t) := by
  cases op
  · exact move .inc [0] (m := 3) (rs := [2]) (x := t) h (by decide)
  · exact move .twice [1] (m := 3) (rs := [2]) (x := t) h (by decide)
  · exact move .sq [1] (m := 3) (rs := [2]) (x := t) h (by decide)

theorem advance_m3r6 (op : Action) (t : B) (h : Holds .m3r6 t) :
    Holds (next .m3r6 op) (act op t) := by
  cases op
  · exact move .inc [1] (m := 3) (rs := [0]) (x := t) h (by decide)
  · exact move .twice [0] (m := 3) (rs := [0]) (x := t) h (by decide)
  · exact move .sq [0] (m := 3) (rs := [0]) (x := t) h (by decide)

theorem advance_m5r0 (op : Action) (t : B) (h : Holds .m5r0 t) :
    Holds (next .m5r0 op) (act op t) := by
  cases op
  · exact move .inc [0,1,2,3,4] (m := 5) (rs := [0,1,2,3,4]) (x := t) h (by decide)
  · exact move .twice [0,1,2,3,4] (m := 5) (rs := [0,1,2,3,4]) (x := t) h (by decide)
  · exact move .sq [0,1,4] (m := 5) (rs := [0,1,2,3,4]) (x := t) h (by decide)

theorem advance_m5r1 (op : Action) (t : B) (h : Holds .m5r1 t) :
    Holds (next .m5r1 op) (act op t) := by
  cases op
  · exact move .inc [0,1,2] (m := 5) (rs := [0,1,4]) (x := t) h (by decide)
  · exact move .twice [0,2,3] (m := 5) (rs := [0,1,4]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 5) (rs := [0,1,4]) (x := t) h (by decide)

theorem advance_m5r2 (op : Action) (t : B) (h : Holds .m5r2 t) :
    Holds (next .m5r2 op) (act op t) := by
  cases op
  · exact move .inc [1,2,3] (m := 5) (rs := [0,1,2]) (x := t) h (by decide)
  · exact move .twice [0,2,4] (m := 5) (rs := [0,1,2]) (x := t) h (by decide)
  · exact move .sq [0,1,4] (m := 5) (rs := [0,1,2]) (x := t) h (by decide)

theorem advance_m5r3 (op : Action) (t : B) (h : Holds .m5r3 t) :
    Holds (next .m5r3 op) (act op t) := by
  cases op
  · exact move .inc [1,3,4] (m := 5) (rs := [0,2,3]) (x := t) h (by decide)
  · exact move .twice [0,1,4] (m := 5) (rs := [0,2,3]) (x := t) h (by decide)
  · exact move .sq [0,4] (m := 5) (rs := [0,2,3]) (x := t) h (by decide)

theorem advance_m5r4 (op : Action) (t : B) (h : Holds .m5r4 t) :
    Holds (next .m5r4 op) (act op t) := by
  cases op
  · exact move .inc [1,2] (m := 5) (rs := [0,1]) (x := t) h (by decide)
  · exact move .twice [0,2] (m := 5) (rs := [0,1]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 5) (rs := [0,1]) (x := t) h (by decide)

theorem advance_m5r5 (op : Action) (t : B) (h : Holds .m5r5 t) :
    Holds (next .m5r5 op) (act op t) := by
  cases op
  · exact move .inc [2,3,4] (m := 5) (rs := [1,2,3]) (x := t) h (by decide)
  · exact move .twice [1,2,4] (m := 5) (rs := [1,2,3]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [1,2,3]) (x := t) h (by decide)

theorem advance_m5r6 (op : Action) (t : B) (h : Holds .m5r6 t) :
    Holds (next .m5r6 op) (act op t) := by
  cases op
  · exact move .inc [0,1,3] (m := 5) (rs := [0,2,4]) (x := t) h (by decide)
  · exact move .twice [0,3,4] (m := 5) (rs := [0,2,4]) (x := t) h (by decide)
  · exact move .sq [0,1,4] (m := 5) (rs := [0,2,4]) (x := t) h (by decide)

theorem advance_m5r7 (op : Action) (t : B) (h : Holds .m5r7 t) :
    Holds (next .m5r7 op) (act op t) := by
  cases op
  · exact move .inc [0,2,4] (m := 5) (rs := [1,3,4]) (x := t) h (by decide)
  · exact move .twice [1,2,3] (m := 5) (rs := [1,3,4]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [1,3,4]) (x := t) h (by decide)

theorem advance_m5r8 (op : Action) (t : B) (h : Holds .m5r8 t) :
    Holds (next .m5r8 op) (act op t) := by
  cases op
  · exact move .inc [0,1] (m := 5) (rs := [0,4]) (x := t) h (by decide)
  · exact move .twice [0,3] (m := 5) (rs := [0,4]) (x := t) h (by decide)
  · exact move .sq [0,1] (m := 5) (rs := [0,4]) (x := t) h (by decide)

theorem advance_m5r9 (op : Action) (t : B) (h : Holds .m5r9 t) :
    Holds (next .m5r9 op) (act op t) := by
  cases op
  · exact move .inc [2,3] (m := 5) (rs := [1,2]) (x := t) h (by decide)
  · exact move .twice [2,4] (m := 5) (rs := [1,2]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [1,2]) (x := t) h (by decide)

theorem advance_m5r10 (op : Action) (t : B) (h : Holds .m5r10 t) :
    Holds (next .m5r10 op) (act op t) := by
  cases op
  · exact move .inc [1,3] (m := 5) (rs := [0,2]) (x := t) h (by decide)
  · exact move .twice [0,4] (m := 5) (rs := [0,2]) (x := t) h (by decide)
  · exact move .sq [0,4] (m := 5) (rs := [0,2]) (x := t) h (by decide)

theorem advance_m5r11 (op : Action) (t : B) (h : Holds .m5r11 t) :
    Holds (next .m5r11 op) (act op t) := by
  cases op
  · exact move .inc [0,3,4] (m := 5) (rs := [2,3,4]) (x := t) h (by decide)
  · exact move .twice [1,3,4] (m := 5) (rs := [2,3,4]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [2,3,4]) (x := t) h (by decide)

theorem advance_m5r12 (op : Action) (t : B) (h : Holds .m5r12 t) :
    Holds (next .m5r12 op) (act op t) := by
  cases op
  · exact move .inc [0,2,3] (m := 5) (rs := [1,2,4]) (x := t) h (by decide)
  · exact move .twice [2,3,4] (m := 5) (rs := [1,2,4]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [1,2,4]) (x := t) h (by decide)

theorem advance_m5r13 (op : Action) (t : B) (h : Holds .m5r13 t) :
    Holds (next .m5r13 op) (act op t) := by
  cases op
  · exact move .inc [0,2] (m := 5) (rs := [1,4]) (x := t) h (by decide)
  · exact move .twice [2,3] (m := 5) (rs := [1,4]) (x := t) h (by decide)
  · exact move .sq [1] (m := 5) (rs := [1,4]) (x := t) h (by decide)

theorem advance_m5r14 (op : Action) (t : B) (h : Holds .m5r14 t) :
    Holds (next .m5r14 op) (act op t) := by
  cases op
  · exact move .inc [1,2,4] (m := 5) (rs := [0,1,3]) (x := t) h (by decide)
  · exact move .twice [0,1,2] (m := 5) (rs := [0,1,3]) (x := t) h (by decide)
  · exact move .sq [0,1,4] (m := 5) (rs := [0,1,3]) (x := t) h (by decide)

theorem advance_m5r15 (op : Action) (t : B) (h : Holds .m5r15 t) :
    Holds (next .m5r15 op) (act op t) := by
  cases op
  · exact move .inc [0,1,4] (m := 5) (rs := [0,3,4]) (x := t) h (by decide)
  · exact move .twice [0,1,3] (m := 5) (rs := [0,3,4]) (x := t) h (by decide)
  · exact move .sq [0,1,4] (m := 5) (rs := [0,3,4]) (x := t) h (by decide)

theorem advance_m5r16 (op : Action) (t : B) (h : Holds .m5r16 t) :
    Holds (next .m5r16 op) (act op t) := by
  cases op
  · exact move .inc [1,4] (m := 5) (rs := [0,3]) (x := t) h (by decide)
  · exact move .twice [0,1] (m := 5) (rs := [0,3]) (x := t) h (by decide)
  · exact move .sq [0,4] (m := 5) (rs := [0,3]) (x := t) h (by decide)

theorem advance_m5r17 (op : Action) (t : B) (h : Holds .m5r17 t) :
    Holds (next .m5r17 op) (act op t) := by
  cases op
  · exact move .inc [3,4] (m := 5) (rs := [2,3]) (x := t) h (by decide)
  · exact move .twice [1,4] (m := 5) (rs := [2,3]) (x := t) h (by decide)
  · exact move .sq [4] (m := 5) (rs := [2,3]) (x := t) h (by decide)

theorem advance_m5r18 (op : Action) (t : B) (h : Holds .m5r18 t) :
    Holds (next .m5r18 op) (act op t) := by
  cases op
  · exact move .inc [0,3] (m := 5) (rs := [2,4]) (x := t) h (by decide)
  · exact move .twice [3,4] (m := 5) (rs := [2,4]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [2,4]) (x := t) h (by decide)

theorem advance_m5r19 (op : Action) (t : B) (h : Holds .m5r19 t) :
    Holds (next .m5r19 op) (act op t) := by
  cases op
  · exact move .inc [2,4] (m := 5) (rs := [1,3]) (x := t) h (by decide)
  · exact move .twice [1,2] (m := 5) (rs := [1,3]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [1,3]) (x := t) h (by decide)

theorem advance_m5r20 (op : Action) (t : B) (h : Holds .m5r20 t) :
    Holds (next .m5r20 op) (act op t) := by
  cases op
  · exact move .inc [2] (m := 5) (rs := [1]) (x := t) h (by decide)
  · exact move .twice [2] (m := 5) (rs := [1]) (x := t) h (by decide)
  · exact move .sq [1] (m := 5) (rs := [1]) (x := t) h (by decide)

theorem advance_m5r21 (op : Action) (t : B) (h : Holds .m5r21 t) :
    Holds (next .m5r21 op) (act op t) := by
  cases op
  · exact move .inc [0,4] (m := 5) (rs := [3,4]) (x := t) h (by decide)
  · exact move .twice [1,3] (m := 5) (rs := [3,4]) (x := t) h (by decide)
  · exact move .sq [1,4] (m := 5) (rs := [3,4]) (x := t) h (by decide)

theorem advance_m5r22 (op : Action) (t : B) (h : Holds .m5r22 t) :
    Holds (next .m5r22 op) (act op t) := by
  cases op
  · exact move .inc [0] (m := 5) (rs := [4]) (x := t) h (by decide)
  · exact move .twice [3] (m := 5) (rs := [4]) (x := t) h (by decide)
  · exact move .sq [1] (m := 5) (rs := [4]) (x := t) h (by decide)

theorem advance_m5r23 (op : Action) (t : B) (h : Holds .m5r23 t) :
    Holds (next .m5r23 op) (act op t) := by
  cases op
  · exact move .inc [3] (m := 5) (rs := [2]) (x := t) h (by decide)
  · exact move .twice [4] (m := 5) (rs := [2]) (x := t) h (by decide)
  · exact move .sq [4] (m := 5) (rs := [2]) (x := t) h (by decide)

theorem advance_m5r24 (op : Action) (t : B) (h : Holds .m5r24 t) :
    Holds (next .m5r24 op) (act op t) := by
  cases op
  · exact move .inc [1] (m := 5) (rs := [0]) (x := t) h (by decide)
  · exact move .twice [0] (m := 5) (rs := [0]) (x := t) h (by decide)
  · exact move .sq [0] (m := 5) (rs := [0]) (x := t) h (by decide)

theorem advance_m5r25 (op : Action) (t : B) (h : Holds .m5r25 t) :
    Holds (next .m5r25 op) (act op t) := by
  cases op
  · exact move .inc [4] (m := 5) (rs := [3]) (x := t) h (by decide)
  · exact move .twice [1] (m := 5) (rs := [3]) (x := t) h (by decide)
  · exact move .sq [4] (m := 5) (rs := [3]) (x := t) h (by decide)

theorem advance (s : Tag) (op : Action) (t : B) (h : Holds s t) : Holds (next s op) (act op t) := by
  cases s
  · exact advance_f0 op t h
  · exact advance_f1 op t h
  · exact advance_f2 op t h
  · exact advance_f3 op t h
  · exact advance_f4 op t h
  · exact advance_f5 op t h
  · exact advance_f6 op t h
  · exact advance_f7 op t h
  · exact advance_f8 op t h
  · exact advance_f9 op t h
  · exact advance_f10 op t h
  · exact advance_f11 op t h
  · exact advance_f12 op t h
  · exact advance_f13 op t h
  · exact advance_f14 op t h
  · exact advance_f15 op t h
  · exact advance_f16 op t h
  · exact advance_f17 op t h
  · exact advance_f18 op t h
  · exact advance_f19 op t h
  · exact advance_f20 op t h
  · exact advance_f21 op t h
  · exact advance_f22 op t h
  · exact advance_f23 op t h
  · exact advance_f24 op t h
  · exact advance_f25 op t h
  · exact advance_f26 op t h
  · exact advance_f27 op t h
  · exact advance_f28 op t h
  · exact advance_f29 op t h
  · exact advance_f30 op t h
  · exact advance_m2r0 op t h
  · exact advance_m2r1 op t h
  · exact advance_m2r2 op t h
  · exact advance_m3r0 op t h
  · exact advance_m3r1 op t h
  · exact advance_m3r2 op t h
  · exact advance_m3r3 op t h
  · exact advance_m3r4 op t h
  · exact advance_m3r5 op t h
  · exact advance_m3r6 op t h
  · exact advance_m5r0 op t h
  · exact advance_m5r1 op t h
  · exact advance_m5r2 op t h
  · exact advance_m5r3 op t h
  · exact advance_m5r4 op t h
  · exact advance_m5r5 op t h
  · exact advance_m5r6 op t h
  · exact advance_m5r7 op t h
  · exact advance_m5r8 op t h
  · exact advance_m5r9 op t h
  · exact advance_m5r10 op t h
  · exact advance_m5r11 op t h
  · exact advance_m5r12 op t h
  · exact advance_m5r13 op t h
  · exact advance_m5r14 op t h
  · exact advance_m5r15 op t h
  · exact advance_m5r16 op t h
  · exact advance_m5r17 op t h
  · exact advance_m5r18 op t h
  · exact advance_m5r19 op t h
  · exact advance_m5r20 op t h
  · exact advance_m5r21 op t h
  · exact advance_m5r22 op t h
  · exact advance_m5r23 op t h
  · exact advance_m5r24 op t h
  · exact advance_m5r25 op t h

theorem factor_f1 (t : B) (h : Holds .f1 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 2 + 1*x
  let k := 2 + 1*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f3 (t : B) (h : Holds .f3 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 2
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f4 (t : B) (h : Holds .f4 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 4 + 4*x + 1*x*x
  let k := 4 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f6 (t : B) (h : Holds .f6 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 2
  let k := 5 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f8 (t : B) (h : Holds .f8 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 4 + 4*x + 1*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f10 (t : B) (h : Holds .f10 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 4 + 4*x + 1*x*x
  let k := 8 + 8*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f12 (t : B) (h : Holds .f12 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 2
  let k := 6 + 4*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f15 (t : B) (h : Holds .f15 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 5 + 6*x + 2*x*x
  let k := 13 + 10*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f16 (t : B) (h : Holds .f16 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 8 + 8*x + 2*x*x
  let k := 16 + 16*x + 4*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f21 (t : B) (h : Holds .f21 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 10 + 12*x + 4*x*x
  let k := 13 + 10*x + 2*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem factor_f30 (t : B) (h : Holds .f30 t) : C t := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨x,hx⟩ := coordinates a
  let d := 2 + 2*x + 1*x*x
  let k := 10 + 6*x + 1*x*x
  apply fromProduct _ d k (by unfold d; omega) (by unfold k; omega)
  rw [ha,hx]
  dsimp [d,k]
  grind only

theorem close (s : Tag) (t : B) (h : Holds s t)
    (hp : 0 < rank s) (lt : rank s < t.val) : C t := by
  cases s
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f1 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f3 t h
  · exact factor_f4 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f6 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f8 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f10 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f12 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f15 t h
  · exact factor_f16 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f21 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact factor_f30 t h
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact ⟨2,by decide,lt,Nat.dvd_of_mod_eq_zero (List.mem_singleton.mp (show t.val % 2 ∈ [0] from h))⟩
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact ⟨3,by decide,lt,Nat.dvd_of_mod_eq_zero (List.mem_singleton.mp (show t.val % 3 ∈ [0] from h))⟩
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact False.elim (Nat.lt_irrefl 0 hp)
  · exact ⟨5,by decide,lt,Nat.dvd_of_mod_eq_zero (List.mem_singleton.mp (show t.val % 5 ∈ [0] from h))⟩
  · exact False.elim (Nat.lt_irrefl 0 hp)

#print axioms initial
#print axioms advance
#print axioms close
end ProofNodes.Forest
