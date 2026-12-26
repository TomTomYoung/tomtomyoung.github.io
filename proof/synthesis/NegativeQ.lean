import Kernel
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_A_QSSS : ¬ (∀ t : B, C (S (S (S (Q t))))) := by
  intro h
  have hp : Prime (S (S (S (Q (⟨2, by decide⟩ : B))))).val := primeCert 7 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSSS

theorem test_W_QSSS : ¬ (∀ t : B, W t → C (S (S (S (Q t))))) := by
  intro h
  have hp : Prime (S (S (S (Q (⟨4, by decide⟩ : B))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSSS

theorem test_A_QSDS : ¬ (∀ t : B, C (S (D (S (Q t))))) := by
  intro h
  have hp : Prime (S (D (S (Q (⟨2, by decide⟩ : B))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSDS

theorem test_A_QSQS : ¬ (∀ t : B, C (S (Q (S (Q t))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (⟨3, by decide⟩ : B))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QSQS

theorem test_A_QDDS : ¬ (∀ t : B, C (S (D (D (Q t))))) := by
  intro h
  have hp : Prime (S (D (D (Q (⟨2, by decide⟩ : B))))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDDS

theorem test_A_QQSS : ¬ (∀ t : B, C (S (S (Q (Q t))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (⟨3, by decide⟩ : B))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QQSS

theorem test_W_QQSS : ¬ (∀ t : B, W t → C (S (S (Q (Q t))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (⟨9, by decide⟩ : B))))).val := primeCert 6563 80 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QQSS

theorem test_A_QQDS : ¬ (∀ t : B, C (S (D (Q (Q t))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (⟨3, by decide⟩ : B))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QQDS

theorem test_A_QQQS : ¬ (∀ t : B, C (S (Q (Q (Q t))))) := by
  intro h
  have hp : Prime (S (Q (Q (Q (⟨2, by decide⟩ : B))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QQQS

theorem test_A_QSSSS : ¬ (∀ t : B, C (S (S (S (S (Q t)))))) := by
  intro h
  have hp : Prime (S (S (S (S (Q (⟨3, by decide⟩ : B)))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QSSSS

theorem test_A_QSSDS : ¬ (∀ t : B, C (S (D (S (S (Q t)))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (⟨2, by decide⟩ : B)))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSSDS

theorem test_W_QSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (Q t)))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (⟨4, by decide⟩ : B)))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSSDS

theorem test_A_QSSQS : ¬ (∀ t : B, C (S (Q (S (S (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (S (S (Q (⟨2, by decide⟩ : B)))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSSQS

theorem test_A_QSDDS : ¬ (∀ t : B, C (S (D (D (S (Q t)))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (⟨3, by decide⟩ : B)))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QSDDS

theorem test_W_QSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (Q t)))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (⟨36, by decide⟩ : B)))))).val := primeCert 5189 71 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_QSDDS

theorem test_A_QSDQS : ¬ (∀ t : B, C (S (Q (D (S (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (⟨2, by decide⟩ : B)))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSDQS

theorem test_A_QDSSS : ¬ (∀ t : B, C (S (S (S (D (Q t)))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (⟨2, by decide⟩ : B)))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDSSS

theorem test_A_QDSDS : ¬ (∀ t : B, C (S (D (S (D (Q t)))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (⟨2, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDSDS

theorem test_W_QDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (Q t)))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (⟨4, by decide⟩ : B)))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDSDS

theorem test_A_QDDDS : ¬ (∀ t : B, C (S (D (D (D (Q t)))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (⟨3, by decide⟩ : B)))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QDDDS

theorem test_W_QDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (Q t)))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (⟨36, by decide⟩ : B)))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_QDDDS

theorem test_A_QDDQS : ¬ (∀ t : B, C (S (Q (D (D (Q t)))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (⟨2, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDDQS

theorem test_A_QDQDS : ¬ (∀ t : B, C (S (D (Q (D (Q t)))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (⟨6, by decide⟩ : B)))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_QDQDS

theorem test_W_QDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (Q t)))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (⟨9, by decide⟩ : B)))))).val := primeCert 52489 228 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QDQDS

theorem test_A_QQSSS : ¬ (∀ t : B, C (S (S (S (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (⟨2, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QQSSS

theorem test_A_QQQSS : ¬ (∀ t : B, C (S (S (Q (Q (Q t)))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (Q (⟨3, by decide⟩ : B)))))).val := primeCert 6563 80 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QQQSS

theorem test_A_QSSSSS : ¬ (∀ t : B, C (S (S (S (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (Q (⟨6, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_QSSSSS

theorem test_W_QSSSSS : ¬ (∀ t : B, W t → C (S (S (S (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (Q (⟨36, by decide⟩ : B))))))).val := primeCert 1301 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_QSSSSS

theorem test_A_QSSSDS : ¬ (∀ t : B, C (S (D (S (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (Q (⟨6, by decide⟩ : B))))))).val := primeCert 79 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_QSSSDS

theorem test_W_QSSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (Q (⟨144, by decide⟩ : B))))))).val := primeCert 41479 202 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨144, by decide⟩ : B) ⟨12, by decide⟩)
#print axioms test_W_QSSSDS

theorem test_A_QSSSQS : ¬ (∀ t : B, C (S (Q (S (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (S (Q (⟨9, by decide⟩ : B))))))).val := primeCert 7057 83 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B))
#print axioms test_A_QSSSQS

theorem test_W_QSSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (S (Q (⟨9, by decide⟩ : B))))))).val := primeCert 7057 83 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QSSSQS

theorem test_A_QSSDDS : ¬ (∀ t : B, C (S (D (D (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_QSSDDS

theorem test_W_QSSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSSDDS

theorem test_A_QSSDQS : ¬ (∀ t : B, C (S (Q (D (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_QSSDQS

theorem test_W_QSSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSSDQS

theorem test_A_QSSQSS : ¬ (∀ t : B, C (S (S (Q (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (S (Q (⟨11, by decide⟩ : B))))))).val := primeCert 15131 122 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨11, by decide⟩ : B))
#print axioms test_A_QSSQSS

theorem test_A_QSSQDS : ¬ (∀ t : B, C (S (D (Q (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSSQDS

theorem test_A_QSSQQS : ¬ (∀ t : B, C (S (Q (Q (S (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSSQQS

theorem test_A_QSDSSS : ¬ (∀ t : B, C (S (S (S (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSDSSS

theorem test_W_QSDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSDSSS

theorem test_A_QSDSDS : ¬ (∀ t : B, C (S (D (S (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 23 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSDSDS

theorem test_W_QSDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 71 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSDSDS

theorem test_A_QSDDDS : ¬ (∀ t : B, C (S (D (D (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSDDDS

theorem test_W_QSDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (Q (⟨4, by decide⟩ : B))))))).val := primeCert 137 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QSDDDS

theorem test_A_QSDDQS : ¬ (∀ t : B, C (S (Q (D (D (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSDDQS

theorem test_A_QSQSSS : ¬ (∀ t : B, C (S (S (S (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (S (Q (⟨3, by decide⟩ : B))))))).val := primeCert 103 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QSQSSS

theorem test_A_QSQSDS : ¬ (∀ t : B, C (S (D (S (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSQSDS

theorem test_W_QSQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (Q (⟨9, by decide⟩ : B))))))).val := primeCert 13451 114 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QSQSDS

theorem test_A_QSQSQS : ¬ (∀ t : B, C (S (Q (S (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 677 25 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSQSQS

theorem test_A_QSQDDS : ¬ (∀ t : B, C (S (D (D (Q (S (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (Q (⟨2, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QSQDDS

theorem test_A_QDSSDS : ¬ (∀ t : B, C (S (D (S (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (Q (⟨3, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QDSSDS

theorem test_W_QDSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (Q (⟨36, by decide⟩ : B))))))).val := primeCert 5189 71 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_QDSSDS

theorem test_A_QDSSQS : ¬ (∀ t : B, C (S (Q (S (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDSSQS

theorem test_A_QDSDDS : ¬ (∀ t : B, C (S (D (D (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDSDDS

theorem test_W_QDSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (Q (⟨9, by decide⟩ : B))))))).val := primeCert 653 24 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QDSDDS

theorem test_A_QDSDQS : ¬ (∀ t : B, C (S (Q (D (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_QDSDQS

theorem test_W_QDSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDSDQS

theorem test_A_QDSQSS : ¬ (∀ t : B, C (S (S (Q (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDSQSS

theorem test_W_QDSQSS : ¬ (∀ t : B, W t → C (S (S (Q (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 1091 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDSQSS

theorem test_A_QDSQDS : ¬ (∀ t : B, C (S (D (Q (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDSQDS

theorem test_W_QDSQDS : ¬ (∀ t : B, W t → C (S (D (Q (S (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 2179 45 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDSQDS

theorem test_A_QDDSSS : ¬ (∀ t : B, C (S (S (S (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDDSSS

theorem test_W_QDDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDDSSS

theorem test_A_QDDSDS : ¬ (∀ t : B, C (S (D (S (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_QDDSDS

theorem test_W_QDDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDDSDS

theorem test_A_QDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_QDDDDS

theorem test_W_QDDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (Q (⟨4, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_QDDDDS

theorem test_A_QDDQDS : ¬ (∀ t : B, C (S (D (Q (D (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (Q (⟨3, by decide⟩ : B))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QDDQDS

theorem test_A_QDQSSS : ¬ (∀ t : B, C (S (S (S (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDQSSS

theorem test_A_QDQSDS : ¬ (∀ t : B, C (S (D (S (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDQSDS

theorem test_A_QDQDDS : ¬ (∀ t : B, C (S (D (D (Q (D (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (Q (⟨2, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDQDDS

theorem test_A_QQSSDS : ¬ (∀ t : B, C (S (D (S (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (Q (⟨2, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QQSSDS

theorem test_W_QQSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (Q (⟨9, by decide⟩ : B))))))).val := primeCert 13127 113 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QQSSDS

theorem test_A_QQSDDS : ¬ (∀ t : B, C (S (D (D (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (Q (⟨6, by decide⟩ : B))))))).val := primeCert 5189 71 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_QQSDDS

theorem test_W_QQSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (Q (⟨9, by decide⟩ : B))))))).val := primeCert 26249 161 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QQSDDS

theorem test_A_QQDSDS : ¬ (∀ t : B, C (S (D (S (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (Q (⟨2, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QQDSDS

theorem test_A_QQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (Q (⟨6, by decide⟩ : B))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_QQDDDS

theorem test_W_QQDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (Q (⟨9, by decide⟩ : B))))))).val := primeCert 52489 228 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_QQDDDS

theorem test_A_QQDQDS : ¬ (∀ t : B, C (S (D (Q (D (Q (Q t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (Q (⟨3, by decide⟩ : B))))))).val := primeCert 52489 228 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QQDQDS

theorem test_A_QDDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D (Q t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (Q (⟨6, by decide⟩ : B)))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_QDDDDDS

theorem test_A_QDDDQDS : ¬ (∀ t : B, C (S (D (Q (D (D (D (Q t)))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (D (Q (⟨3, by decide⟩ : B)))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QDDDQDS

theorem test_A_QDQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (D (Q t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (D (Q (⟨3, by decide⟩ : B)))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QDQDDDS

theorem test_A_QQDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (Q (Q t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (Q (Q (⟨2, by decide⟩ : B)))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QQDDDDS

theorem test_A_QQQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (Q (Q t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (Q (Q (⟨3, by decide⟩ : B)))))))).val := primeCert 52489 228 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QQQDDDS

theorem test_A_QDDDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D (D (Q t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (D (Q (⟨2, by decide⟩ : B))))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_QDDDDDDS

theorem test_A_QDDQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (D (D (Q t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (D (D (Q (⟨3, by decide⟩ : B))))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QDDQDDDS

theorem test_A_QQDDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D (Q (Q t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (Q (Q (⟨3, by decide⟩ : B))))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_QQDDDDDS

end ProofNodes
