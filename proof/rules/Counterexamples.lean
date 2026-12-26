import Certificates
namespace ProofNodes
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536

theorem reject_W_SQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S t))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (⟨81, by decide⟩ : B))))).val := primeNode114
  exact notComposite _ hp (h (⟨81, by decide⟩ : B) ⟨9, by decide⟩)
#print axioms reject_W_SQQS

theorem reject_W_DQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D t))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (⟨121, by decide⟩ : B))))).val := primeNode129
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_DQQS

theorem reject_W_QSDS : ¬ (∀ t : B, W t → C (S (D (S (Q t))))) := by
  intro h
  have hp : Prime (S (D (S (Q (⟨1225, by decide⟩ : B))))).val := primeNode100
  exact notComposite _ hp (h (⟨1225, by decide⟩ : B) ⟨35, by decide⟩)
#print axioms reject_W_QSDS

theorem reject_W_QSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q t))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (⟨4225, by decide⟩ : B))))).val := primeNode140
  exact notComposite _ hp (h (⟨4225, by decide⟩ : B) ⟨65, by decide⟩)
#print axioms reject_W_QSQS

theorem reject_W_QQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q t))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (⟨81, by decide⟩ : B))))).val := primeNode117
  exact notComposite _ hp (h (⟨81, by decide⟩ : B) ⟨9, by decide⟩)
#print axioms reject_W_QQDS

theorem reject_W_QQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q t))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (⟨4, by decide⟩ : B))))).val := primeNode82
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms reject_W_QQQS

theorem reject_W_SDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (S t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (⟨9, by decide⟩ : B)))))).val := primeNode89
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_SDQQS

theorem reject_A_SQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (S t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (S (⟨3, by decide⟩ : B)))))).val := primeNode82
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms reject_A_SQQQS

theorem reject_W_SQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (S t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (S (⟨289, by decide⟩ : B)))))).val := primeNode152
  exact notComposite _ hp (h (⟨289, by decide⟩ : B) ⟨17, by decide⟩)
#print axioms reject_W_SQQQS

theorem reject_A_DDQQS : ¬ (∀ t : B, C (S (Q (Q (D (D t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (⟨4, by decide⟩ : B)))))).val := primeNode82
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms reject_A_DDQQS

theorem reject_W_DDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (D t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (⟨4, by decide⟩ : B)))))).val := primeNode82
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms reject_W_DDQQS

theorem reject_W_DQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (D t)))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (⟨9, by decide⟩ : B)))))).val := primeNode90
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_DQQDS

theorem reject_A_DQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (D t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (⟨2, by decide⟩ : B)))))).val := primeNode82
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms reject_A_DQQQS

theorem reject_W_DQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (D t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (⟨121, by decide⟩ : B)))))).val := primeNode150
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_DQQQS

theorem reject_W_QSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (⟨36, by decide⟩ : B)))))).val := primeNode105
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms reject_W_QSDQS

theorem reject_A_QSQQS : ¬ (∀ t : B, C (S (Q (Q (S (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (Q (⟨9, by decide⟩ : B)))))).val := primeNode114
  exact notComposite _ hp (h (⟨9, by decide⟩ : B))
#print axioms reject_A_QSQQS

theorem reject_W_QSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (Q (⟨9, by decide⟩ : B)))))).val := primeNode114
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_QSQQS

theorem reject_W_QDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (Q t)))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (⟨1225, by decide⟩ : B)))))).val := primeNode100
  exact notComposite _ hp (h (⟨1225, by decide⟩ : B) ⟨35, by decide⟩)
#print axioms reject_W_QDSSS

theorem reject_W_QDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (⟨121, by decide⟩ : B)))))).val := primeNode129
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_QDDQS

theorem reject_A_QDQQS : ¬ (∀ t : B, C (S (Q (Q (D (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (⟨11, by decide⟩ : B)))))).val := primeNode129
  exact notComposite _ hp (h (⟨11, by decide⟩ : B))
#print axioms reject_A_QDQQS

theorem reject_W_QDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (⟨28900, by decide⟩ : B)))))).val := primeNode166
  exact notComposite _ hp (h (⟨28900, by decide⟩ : B) ⟨170, by decide⟩)
#print axioms reject_W_QDQQS

theorem reject_W_QQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (⟨16, by decide⟩ : B)))))).val := primeNode83
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms reject_W_QQSSS

theorem reject_A_QQSDS : ¬ (∀ t : B, C (S (D (S (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (⟨35, by decide⟩ : B)))))).val := primeNode100
  exact notComposite _ hp (h (⟨35, by decide⟩ : B))
#print axioms reject_A_QQSDS

theorem reject_W_QQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (⟨400, by decide⟩ : B)))))).val := primeNode133
  exact notComposite _ hp (h (⟨400, by decide⟩ : B) ⟨20, by decide⟩)
#print axioms reject_W_QQSDS

theorem reject_A_QQSQS : ¬ (∀ t : B, C (S (Q (S (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (Q (⟨65, by decide⟩ : B)))))).val := primeNode140
  exact notComposite _ hp (h (⟨65, by decide⟩ : B))
#print axioms reject_A_QQSQS

theorem reject_W_QQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (Q (⟨1225, by decide⟩ : B)))))).val := primeNode156
  exact notComposite _ hp (h (⟨1225, by decide⟩ : B) ⟨35, by decide⟩)
#print axioms reject_W_QQSQS

theorem reject_W_QQQSS : ¬ (∀ t : B, W t → C (S (S (Q (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (Q (⟨225, by decide⟩ : B)))))).val := primeNode149
  exact notComposite _ hp (h (⟨225, by decide⟩ : B) ⟨15, by decide⟩)
#print axioms reject_W_QQQSS

theorem reject_A_QQQDS : ¬ (∀ t : B, C (S (D (Q (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (⟨9, by decide⟩ : B)))))).val := primeNode117
  exact notComposite _ hp (h (⟨9, by decide⟩ : B))
#print axioms reject_A_QQQDS

theorem reject_W_QQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (⟨9, by decide⟩ : B)))))).val := primeNode117
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_QQQDS

theorem reject_A_QQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (⟨2, by decide⟩ : B)))))).val := primeNode82
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms reject_A_QQQQS

theorem reject_W_QQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (⟨900, by decide⟩ : B)))))).val := primeNode168
  exact notComposite _ hp (h (⟨900, by decide⟩ : B) ⟨30, by decide⟩)
#print axioms reject_W_QQQQS

theorem reject_W_SSSQDS : ¬ (∀ t : B, W t → C (S (D (Q (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (S (⟨225, by decide⟩ : B))))))).val := primeNode88
  exact notComposite _ hp (h (⟨225, by decide⟩ : B) ⟨15, by decide⟩)
#print axioms reject_W_SSSQDS

theorem reject_W_SSSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (S (⟨25, by decide⟩ : B))))))).val := primeNode95
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms reject_W_SSSQQS

theorem reject_A_SSDQQS : ¬ (∀ t : B, C (S (Q (Q (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (S (⟨6, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms reject_A_SSDQQS

theorem reject_W_SSDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (S (⟨25, by decide⟩ : B))))))).val := primeNode108
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms reject_W_SSDQQS

theorem reject_W_SSQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (S (⟨121, by decide⟩ : B))))))).val := primeNode122
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_SSQSQS

theorem reject_W_SSQQSS : ¬ (∀ t : B, W t → C (S (S (Q (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (S (S (⟨625, by decide⟩ : B))))))).val := primeNode134
  exact notComposite _ hp (h (⟨625, by decide⟩ : B) ⟨25, by decide⟩)
#print axioms reject_W_SSQQSS

theorem reject_A_SSQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (S (S (⟨2, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms reject_A_SSQQQS

theorem reject_W_SSQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (S (S (⟨1444, by decide⟩ : B))))))).val := primeNode158
  exact notComposite _ hp (h (⟨1444, by decide⟩ : B) ⟨38, by decide⟩)
#print axioms reject_W_SSQQQS

theorem reject_A_SDDQQS : ¬ (∀ t : B, C (S (Q (Q (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (S (⟨3, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms reject_A_SDDQQS

theorem reject_W_SDDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (S (⟨4, by decide⟩ : B))))))).val := primeNode89
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms reject_W_SDDQQS

theorem reject_W_SDQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (S (⟨100, by decide⟩ : B))))))).val := primeNode86
  exact notComposite _ hp (h (⟨100, by decide⟩ : B) ⟨10, by decide⟩)
#print axioms reject_W_SDQSDS

theorem reject_A_SDQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (S (⟨58, by decide⟩ : B))))))).val := primeNode146
  exact notComposite _ hp (h (⟨58, by decide⟩ : B))
#print axioms reject_A_SDQQQS

theorem reject_W_SDQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (S (⟨144, by decide⟩ : B))))))).val := primeNode152
  exact notComposite _ hp (h (⟨144, by decide⟩ : B) ⟨12, by decide⟩)
#print axioms reject_W_SDQQQS

theorem reject_W_SQSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (Q (S (⟨121, by decide⟩ : B))))))).val := primeNode121
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_SQSSQS

theorem reject_W_SQSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (S (⟨25, by decide⟩ : B))))))).val := primeNode99
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms reject_W_SQSDQS

theorem reject_A_SQSQQS : ¬ (∀ t : B, C (S (Q (Q (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (Q (S (⟨8, by decide⟩ : B))))))).val := primeNode114
  exact notComposite _ hp (h (⟨8, by decide⟩ : B))
#print axioms reject_A_SQSQQS

theorem reject_W_SQSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (Q (S (⟨324, by decide⟩ : B))))))).val := primeNode153
  exact notComposite _ hp (h (⟨324, by decide⟩ : B) ⟨18, by decide⟩)
#print axioms reject_W_SQSQQS

theorem reject_W_SQDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (S (⟨9, by decide⟩ : B))))))).val := primeNode89
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_SQDDQS

theorem reject_A_SQDQQS : ¬ (∀ t : B, C (S (Q (Q (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (S (⟨10, by decide⟩ : B))))))).val := primeNode129
  exact notComposite _ hp (h (⟨10, by decide⟩ : B))
#print axioms reject_A_SQDQQS

theorem reject_W_SQDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (S (⟨81, by decide⟩ : B))))))).val := primeNode145
  exact notComposite _ hp (h (⟨81, by decide⟩ : B) ⟨9, by decide⟩)
#print axioms reject_W_SQDQQS

theorem reject_W_SQQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (S (⟨25, by decide⟩ : B))))))).val := primeNode94
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms reject_W_SQQSSS

theorem reject_A_SQQSDS : ¬ (∀ t : B, C (S (D (S (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (S (⟨34, by decide⟩ : B))))))).val := primeNode100
  exact notComposite _ hp (h (⟨34, by decide⟩ : B))
#print axioms reject_A_SQQSDS

theorem reject_W_SQQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (S (⟨49, by decide⟩ : B))))))).val := primeNode111
  exact notComposite _ hp (h (⟨49, by decide⟩ : B) ⟨7, by decide⟩)
#print axioms reject_W_SQQSDS

theorem reject_A_SQQSQS : ¬ (∀ t : B, C (S (Q (S (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (Q (S (⟨64, by decide⟩ : B))))))).val := primeNode140
  exact notComposite _ hp (h (⟨64, by decide⟩ : B))
#print axioms reject_A_SQQSQS

theorem reject_W_SQQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (Q (S (⟨64, by decide⟩ : B))))))).val := primeNode140
  exact notComposite _ hp (h (⟨64, by decide⟩ : B) ⟨8, by decide⟩)
#print axioms reject_W_SQQSQS

theorem reject_A_SQQQDS : ¬ (∀ t : B, C (S (D (Q (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (S (⟨8, by decide⟩ : B))))))).val := primeNode117
  exact notComposite _ hp (h (⟨8, by decide⟩ : B))
#print axioms reject_A_SQQQDS

theorem reject_A_SQQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (S (⟨43, by decide⟩ : B))))))).val := primeNode159
  exact notComposite _ hp (h (⟨43, by decide⟩ : B))
#print axioms reject_A_SQQQQS

theorem reject_W_SQQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (S (⟨1849, by decide⟩ : B))))))).val := primeNode169
  exact notComposite _ hp (h (⟨1849, by decide⟩ : B) ⟨43, by decide⟩)
#print axioms reject_W_SQQQQS

theorem reject_W_DSSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (D (⟨9, by decide⟩ : B))))))).val := primeNode89
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_DSSQQS

theorem reject_A_DSDQQS : ¬ (∀ t : B, C (S (Q (Q (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (D (⟨8, by decide⟩ : B))))))).val := primeNode98
  exact notComposite _ hp (h (⟨8, by decide⟩ : B))
#print axioms reject_A_DSDQQS

theorem reject_W_DSDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (D (⟨49, by decide⟩ : B))))))).val := primeNode126
  exact notComposite _ hp (h (⟨49, by decide⟩ : B) ⟨7, by decide⟩)
#print axioms reject_W_DSDQQS

theorem reject_W_DSQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (D (⟨4356, by decide⟩ : B))))))).val := primeNode119
  exact notComposite _ hp (h (⟨4356, by decide⟩ : B) ⟨66, by decide⟩)
#print axioms reject_W_DSQSDS

theorem reject_W_DSQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (D (⟨196, by decide⟩ : B))))))).val := primeNode132
  exact notComposite _ hp (h (⟨196, by decide⟩ : B) ⟨14, by decide⟩)
#print axioms reject_W_DSQSQS

theorem reject_A_DSQQDS : ¬ (∀ t : B, C (S (D (Q (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (S (D (⟨10, by decide⟩ : B))))))).val := primeNode92
  exact notComposite _ hp (h (⟨10, by decide⟩ : B))
#print axioms reject_A_DSQQDS

theorem reject_W_DSQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (S (D (⟨100, by decide⟩ : B))))))).val := primeNode128
  exact notComposite _ hp (h (⟨100, by decide⟩ : B) ⟨10, by decide⟩)
#print axioms reject_W_DSQQDS

theorem reject_W_DDDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (D (D (⟨16, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms reject_W_DDDDQS

theorem reject_A_DDDQQS : ¬ (∀ t : B, C (S (Q (Q (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (D (⟨2, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms reject_A_DDDQQS

theorem reject_W_DDDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (D (⟨36, by decide⟩ : B))))))).val := primeNode130
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms reject_W_DDDQQS

theorem reject_W_DDQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (D (⟨625, by decide⟩ : B))))))).val := primeNode111
  exact notComposite _ hp (h (⟨625, by decide⟩ : B) ⟨25, by decide⟩)
#print axioms reject_W_DDQSDS

theorem reject_A_DDQQDS : ¬ (∀ t : B, C (S (D (Q (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (D (⟨21, by decide⟩ : B))))))).val := primeNode118
  exact notComposite _ hp (h (⟨21, by decide⟩ : B))
#print axioms reject_A_DDQQDS

theorem reject_W_DDQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (D (⟨576, by decide⟩ : B))))))).val := primeNode138
  exact notComposite _ hp (h (⟨576, by decide⟩ : B) ⟨24, by decide⟩)
#print axioms reject_W_DDQQDS

theorem reject_A_DDQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (D (⟨33, by decide⟩ : B))))))).val := primeNode148
  exact notComposite _ hp (h (⟨33, by decide⟩ : B))
#print axioms reject_A_DDQQQS

theorem reject_W_DDQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (D (⟨484, by decide⟩ : B))))))).val := primeNode159
  exact notComposite _ hp (h (⟨484, by decide⟩ : B) ⟨22, by decide⟩)
#print axioms reject_W_DDQQQS

theorem reject_A_DQDDQS : ¬ (∀ t : B, C (S (Q (D (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (D (⟨4, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms reject_A_DQDDQS

theorem reject_W_DQDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (D (⟨4, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms reject_W_DQDDQS

theorem reject_W_DQDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (D (⟨9, by decide⟩ : B))))))).val := primeNode97
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_DQDQDS

theorem reject_A_DQDQQS : ¬ (∀ t : B, C (S (Q (Q (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (D (⟨6, by decide⟩ : B))))))).val := primeNode130
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms reject_A_DQDQQS

theorem reject_W_DQDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (D (⟨7225, by decide⟩ : B))))))).val := primeNode163
  exact notComposite _ hp (h (⟨7225, by decide⟩ : B) ⟨85, by decide⟩)
#print axioms reject_W_DQDQQS

theorem reject_A_DQQSDS : ¬ (∀ t : B, C (S (D (S (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (D (⟨25, by decide⟩ : B))))))).val := primeNode111
  exact notComposite _ hp (h (⟨25, by decide⟩ : B))
#print axioms reject_A_DQQSDS

theorem reject_W_DQQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (D (⟨25, by decide⟩ : B))))))).val := primeNode111
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms reject_W_DQQSDS

theorem reject_A_DQQQDS : ¬ (∀ t : B, C (S (D (Q (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (D (⟨24, by decide⟩ : B))))))).val := primeNode138
  exact notComposite _ hp (h (⟨24, by decide⟩ : B))
#print axioms reject_A_DQQQDS

theorem reject_W_DQQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (D (⟨6084, by decide⟩ : B))))))).val := primeNode162
  exact notComposite _ hp (h (⟨6084, by decide⟩ : B) ⟨78, by decide⟩)
#print axioms reject_W_DQQQDS

theorem reject_A_DQQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (D (⟨22, by decide⟩ : B))))))).val := primeNode159
  exact notComposite _ hp (h (⟨22, by decide⟩ : B))
#print axioms reject_A_DQQQQS

theorem reject_W_DQQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (D (⟨144, by decide⟩ : B))))))).val := primeNode167
  exact notComposite _ hp (h (⟨144, by decide⟩ : B) ⟨12, by decide⟩)
#print axioms reject_W_DQQQQS

theorem reject_W_QSSQSS : ¬ (∀ t : B, W t → C (S (S (Q (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (S (Q (⟨49, by decide⟩ : B))))))).val := primeNode104
  exact notComposite _ hp (h (⟨49, by decide⟩ : B) ⟨7, by decide⟩)
#print axioms reject_W_QSSQSS

theorem reject_W_QSSQDS : ¬ (∀ t : B, W t → C (S (D (Q (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (Q (⟨64, by decide⟩ : B))))))).val := primeNode113
  exact notComposite _ hp (h (⟨64, by decide⟩ : B) ⟨8, by decide⟩)
#print axioms reject_W_QSSQDS

theorem reject_W_QSSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (Q (⟨576, by decide⟩ : B))))))).val := primeNode155
  exact notComposite _ hp (h (⟨576, by decide⟩ : B) ⟨24, by decide⟩)
#print axioms reject_W_QSSQQS

theorem reject_W_QSDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (Q (⟨100, by decide⟩ : B))))))).val := primeNode127
  exact notComposite _ hp (h (⟨100, by decide⟩ : B) ⟨10, by decide⟩)
#print axioms reject_W_QSDDQS

theorem reject_A_QSDQQS : ¬ (∀ t : B, C (S (Q (Q (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (Q (⟨3, by decide⟩ : B))))))).val := primeNode89
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms reject_A_QSDQQS

theorem reject_W_QSDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (Q (⟨4, by decide⟩ : B))))))).val := primeNode98
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms reject_W_QSDQQS

theorem reject_W_QSQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (S (Q (⟨25, by decide⟩ : B))))))).val := primeNode93
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms reject_W_QSQSSS

theorem reject_W_QSQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (Q (⟨576, by decide⟩ : B))))))).val := primeNode154
  exact notComposite _ hp (h (⟨576, by decide⟩ : B) ⟨24, by decide⟩)
#print axioms reject_W_QSQSQS

theorem reject_W_QSQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (Q (⟨36, by decide⟩ : B))))))).val := primeNode105
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms reject_W_QSQDDS

theorem reject_A_QSQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (S (Q (⟨17, by decide⟩ : B))))))).val := primeNode152
  exact notComposite _ hp (h (⟨17, by decide⟩ : B))
#print axioms reject_A_QSQQQS

theorem reject_W_QSQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (S (Q (⟨169, by decide⟩ : B))))))).val := primeNode164
  exact notComposite _ hp (h (⟨169, by decide⟩ : B) ⟨13, by decide⟩)
#print axioms reject_W_QSQQQS

theorem reject_W_QDSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (Q (⟨36, by decide⟩ : B))))))).val := primeNode105
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms reject_W_QDSSQS

theorem reject_W_QDDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (Q (⟨9, by decide⟩ : B))))))).val := primeNode90
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_QDDQDS

theorem reject_A_QDDQQS : ¬ (∀ t : B, C (S (Q (Q (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (Q (⟨2, by decide⟩ : B))))))).val := primeNode82
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms reject_A_QDDQQS

theorem reject_W_QDDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (D (Q (⟨121, by decide⟩ : B))))))).val := primeNode150
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_QDDQQS

theorem reject_W_QDQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (Q (⟨16, by decide⟩ : B))))))).val := primeNode91
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms reject_W_QDQSSS

theorem reject_W_QDQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (Q (⟨49, by decide⟩ : B))))))).val := primeNode115
  exact notComposite _ hp (h (⟨49, by decide⟩ : B) ⟨7, by decide⟩)
#print axioms reject_W_QDQSDS

theorem reject_W_QDQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (Q (⟨121, by decide⟩ : B))))))).val := primeNode129
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms reject_W_QDQDDS

theorem reject_A_QDQQDS : ¬ (∀ t : B, C (S (D (Q (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (Q (⟨3, by decide⟩ : B))))))).val := primeNode90
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms reject_A_QDQQDS

theorem reject_W_QDQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (Q (⟨36, by decide⟩ : B))))))).val := primeNode139
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms reject_W_QDQQDS

theorem reject_A_QDQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (Q (⟨11, by decide⟩ : B))))))).val := primeNode150
  exact notComposite _ hp (h (⟨11, by decide⟩ : B))
#print axioms reject_A_QDQQQS

theorem reject_W_QDQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (D (Q (⟨1849, by decide⟩ : B))))))).val := primeNode170
  exact notComposite _ hp (h (⟨1849, by decide⟩ : B) ⟨43, by decide⟩)
#print axioms reject_W_QDQQQS

theorem reject_A_QQSDQS : ¬ (∀ t : B, C (S (Q (D (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (Q (⟨6, by decide⟩ : B))))))).val := primeNode105
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms reject_A_QQSDQS

theorem reject_W_QQSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (Q (⟨5329, by decide⟩ : B))))))).val := primeNode161
  exact notComposite _ hp (h (⟨5329, by decide⟩ : B) ⟨73, by decide⟩)
#print axioms reject_W_QQSDQS

theorem reject_A_QQSQQS : ¬ (∀ t : B, C (S (Q (Q (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (Q (Q (⟨3, by decide⟩ : B))))))).val := primeNode114
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms reject_A_QQSQQS

theorem reject_W_QQSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (Q (Q (⟨9, by decide⟩ : B))))))).val := primeNode141
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms reject_W_QQSQQS

theorem reject_A_QQDSSS : ¬ (∀ t : B, C (S (S (S (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (Q (⟨35, by decide⟩ : B))))))).val := primeNode100
  exact notComposite _ hp (h (⟨35, by decide⟩ : B))
#print axioms reject_A_QQDSSS

theorem reject_W_QQDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (Q (⟨400, by decide⟩ : B))))))).val := primeNode133
  exact notComposite _ hp (h (⟨400, by decide⟩ : B) ⟨20, by decide⟩)
#print axioms reject_W_QQDSSS

theorem reject_W_QQDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (Q (⟨16, by decide⟩ : B))))))).val := primeNode91
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms reject_W_QQDSDS

theorem reject_A_QQDDQS : ¬ (∀ t : B, C (S (Q (D (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (Q (⟨11, by decide⟩ : B))))))).val := primeNode129
  exact notComposite _ hp (h (⟨11, by decide⟩ : B))
#print axioms reject_A_QQDDQS

theorem reject_W_QQDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (Q (⟨28900, by decide⟩ : B))))))).val := primeNode166
  exact notComposite _ hp (h (⟨28900, by decide⟩ : B) ⟨170, by decide⟩)
#print axioms reject_W_QQDDQS

theorem reject_W_QQDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (Q (⟨36, by decide⟩ : B))))))).val := primeNode137
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms reject_W_QQDQDS

theorem reject_A_QQDQQS : ¬ (∀ t : B, C (S (Q (Q (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (Q (⟨170, by decide⟩ : B))))))).val := primeNode166
  exact notComposite _ hp (h (⟨170, by decide⟩ : B))
#print axioms reject_A_QQDQQS

theorem reject_W_QQDQQS : ¬ (∀ t : B, W t → C (S (Q (Q (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (Q (Q (⟨1258884, by decide⟩ : B))))))).val := primeNode174
  exact notComposite _ hp (h (⟨1258884, by decide⟩ : B) ⟨1122, by decide⟩)
#print axioms reject_W_QQDQQS

theorem reject_A_QQQSSS : ¬ (∀ t : B, C (S (S (S (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (Q (⟨4, by decide⟩ : B))))))).val := primeNode83
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms reject_A_QQQSSS

theorem reject_W_QQQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (Q (⟨4, by decide⟩ : B))))))).val := primeNode83
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms reject_W_QQQSSS

theorem reject_A_QQQSDS : ¬ (∀ t : B, C (S (D (S (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (Q (⟨20, by decide⟩ : B))))))).val := primeNode133
  exact notComposite _ hp (h (⟨20, by decide⟩ : B))
#print axioms reject_A_QQQSDS

theorem reject_W_QQQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (Q (Q (⟨100, by decide⟩ : B))))))).val := primeNode144
  exact notComposite _ hp (h (⟨100, by decide⟩ : B) ⟨10, by decide⟩)
#print axioms reject_W_QQQSDS

theorem reject_A_QQQSQS : ¬ (∀ t : B, C (S (Q (S (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (Q (Q (⟨35, by decide⟩ : B))))))).val := primeNode156
  exact notComposite _ hp (h (⟨35, by decide⟩ : B))
#print axioms reject_A_QQQSQS

theorem reject_W_QQQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (Q (Q (⟨46225, by decide⟩ : B))))))).val := primeNode173
  exact notComposite _ hp (h (⟨46225, by decide⟩ : B) ⟨215, by decide⟩)
#print axioms reject_W_QQQSQS

theorem reject_A_QQQQSS : ¬ (∀ t : B, C (S (S (Q (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (Q (Q (⟨15, by decide⟩ : B))))))).val := primeNode149
  exact notComposite _ hp (h (⟨15, by decide⟩ : B))
#print axioms reject_A_QQQQSS

theorem reject_W_QQQQSS : ¬ (∀ t : B, W t → C (S (S (Q (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (Q (Q (⟨19881, by decide⟩ : B))))))).val := primeNode171
  exact notComposite _ hp (h (⟨19881, by decide⟩ : B) ⟨141, by decide⟩)
#print axioms reject_W_QQQQSS

theorem reject_A_QQQQDS : ¬ (∀ t : B, C (S (D (Q (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (Q (⟨3, by decide⟩ : B))))))).val := primeNode117
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms reject_A_QQQQDS

theorem reject_W_QQQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (Q (Q (⟨42849, by decide⟩ : B))))))).val := primeNode172
  exact notComposite _ hp (h (⟨42849, by decide⟩ : B) ⟨207, by decide⟩)
#print axioms reject_W_QQQQDS

theorem reject_A_QQQQQS : ¬ (∀ t : B, C (S (Q (Q (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (Q (⟨30, by decide⟩ : B))))))).val := primeNode168
  exact notComposite _ hp (h (⟨30, by decide⟩ : B))
#print axioms reject_A_QQQQQS

theorem reject_W_QQQQQS : ¬ (∀ t : B, W t → C (S (Q (Q (Q (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (Q (Q (⟨10404, by decide⟩ : B))))))).val := primeNode175
  exact notComposite _ hp (h (⟨10404, by decide⟩ : B) ⟨102, by decide⟩)
#print axioms reject_W_QQQQQS

end ProofNodes
