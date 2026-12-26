import Kernel
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_A_DSSS : ¬ (∀ t : B, C (S (S (S (D t))))) := by
  intro h
  have hp : Prime (S (S (S (D (⟨2, by decide⟩ : B))))).val := primeCert 7 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSSS

theorem test_W_DSSS : ¬ (∀ t : B, W t → C (S (S (S (D t))))) := by
  intro h
  have hp : Prime (S (S (S (D (⟨4, by decide⟩ : B))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSSS

theorem test_A_DSDS : ¬ (∀ t : B, C (S (D (S (D t))))) := by
  intro h
  have hp : Prime (S (D (S (D (⟨2, by decide⟩ : B))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSDS

theorem test_W_DSDS : ¬ (∀ t : B, W t → C (S (D (S (D t))))) := by
  intro h
  have hp : Prime (S (D (S (D (⟨4, by decide⟩ : B))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSDS

theorem test_A_DDDS : ¬ (∀ t : B, C (S (D (D (D t))))) := by
  intro h
  have hp : Prime (S (D (D (D (⟨2, by decide⟩ : B))))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDDS

theorem test_W_DDDS : ¬ (∀ t : B, W t → C (S (D (D (D t))))) := by
  intro h
  have hp : Prime (S (D (D (D (⟨9, by decide⟩ : B))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DDDS

theorem test_A_DDQS : ¬ (∀ t : B, C (S (Q (D (D t))))) := by
  intro h
  have hp : Prime (S (Q (D (D (⟨4, by decide⟩ : B))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DDQS

theorem test_W_DDQS : ¬ (∀ t : B, W t → C (S (Q (D (D t))))) := by
  intro h
  have hp : Prime (S (Q (D (D (⟨4, by decide⟩ : B))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DDQS

theorem test_A_DQDS : ¬ (∀ t : B, C (S (D (Q (D t))))) := by
  intro h
  have hp : Prime (S (D (Q (D (⟨3, by decide⟩ : B))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQDS

theorem test_W_DQDS : ¬ (∀ t : B, W t → C (S (D (Q (D t))))) := by
  intro h
  have hp : Prime (S (D (Q (D (⟨36, by decide⟩ : B))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_DQDS

theorem test_A_DQQS : ¬ (∀ t : B, C (S (Q (Q (D t))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (⟨2, by decide⟩ : B))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DQQS

theorem test_A_DSSDS : ¬ (∀ t : B, C (S (D (S (S (D t)))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (⟨2, by decide⟩ : B)))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSSDS

theorem test_W_DSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (D t)))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (⟨9, by decide⟩ : B)))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DSSDS

theorem test_A_DSSQS : ¬ (∀ t : B, C (S (Q (S (S (D t)))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (⟨2, by decide⟩ : B)))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSSQS

theorem test_W_DSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (D t)))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (⟨4, by decide⟩ : B)))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSSQS

theorem test_A_DSDDS : ¬ (∀ t : B, C (S (D (D (S (D t)))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (⟨3, by decide⟩ : B)))))).val := primeCert 29 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DSDDS

theorem test_W_DSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (D t)))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (⟨4, by decide⟩ : B)))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSDDS

theorem test_A_DSDQS : ¬ (∀ t : B, C (S (Q (D (S (D t)))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (⟨2, by decide⟩ : B)))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSDQS

theorem test_W_DSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (D t)))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (⟨16, by decide⟩ : B)))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DSDQS

theorem test_A_DSQSS : ¬ (∀ t : B, C (S (S (Q (S (D t)))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (⟨4, by decide⟩ : B)))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DSQSS

theorem test_W_DSQSS : ¬ (∀ t : B, W t → C (S (S (Q (S (D t)))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (⟨4, by decide⟩ : B)))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSQSS

theorem test_A_DSQDS : ¬ (∀ t : B, C (S (D (Q (S (D t)))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (⟨4, by decide⟩ : B)))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DSQDS

theorem test_W_DSQDS : ¬ (∀ t : B, W t → C (S (D (Q (S (D t)))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (⟨4, by decide⟩ : B)))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSQDS

theorem test_A_DDSSS : ¬ (∀ t : B, C (S (S (S (D (D t)))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (⟨2, by decide⟩ : B)))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDSSS

theorem test_W_DDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (D t)))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (⟨4, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DDSSS

theorem test_A_DDSDS : ¬ (∀ t : B, C (S (D (S (D (D t)))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (⟨2, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDSDS

theorem test_W_DDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (D t)))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (⟨16, by decide⟩ : B)))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DDSDS

theorem test_A_DDDDS : ¬ (∀ t : B, C (S (D (D (D (D t)))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (⟨6, by decide⟩ : B)))))).val := primeCert 97 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_DDDDS

theorem test_W_DDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (D t)))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (⟨16, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DDDDS

theorem test_A_DDDQS : ¬ (∀ t : B, C (S (Q (D (D (D t)))))) := by
  intro h
  have hp : Prime (S (Q (D (D (D (⟨2, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDDQS

theorem test_A_DDQDS : ¬ (∀ t : B, C (S (D (Q (D (D t)))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (⟨6, by decide⟩ : B)))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_DDQDS

theorem test_W_DDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (D t)))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (⟨9, by decide⟩ : B)))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DDQDS

theorem test_A_DQSSS : ¬ (∀ t : B, C (S (S (S (Q (D t)))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (⟨2, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DQSSS

theorem test_W_DQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (D t)))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (⟨4, by decide⟩ : B)))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQSSS

theorem test_A_DQSDS : ¬ (∀ t : B, C (S (D (S (Q (D t)))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (⟨4, by decide⟩ : B)))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DQSDS

theorem test_W_DQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (D t)))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (⟨4, by decide⟩ : B)))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQSDS

theorem test_A_DQDDS : ¬ (∀ t : B, C (S (D (D (Q (D t)))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (⟨4, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DQDDS

theorem test_W_DQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (D t)))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (⟨4, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQDDS

theorem test_A_DQQDS : ¬ (∀ t : B, C (S (D (Q (Q (D t)))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (⟨3, by decide⟩ : B)))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQQDS

theorem test_A_DSSSSS : ¬ (∀ t : B, C (S (S (S (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (D (⟨3, by decide⟩ : B))))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DSSSSS

theorem test_W_DSSSSS : ¬ (∀ t : B, W t → C (S (S (S (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSSSSS

theorem test_A_DSSSDS : ¬ (∀ t : B, C (S (D (S (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (D (⟨3, by decide⟩ : B))))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DSSSDS

theorem test_W_DSSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 23 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSSSDS

theorem test_A_DSSDDS : ¬ (∀ t : B, C (S (D (D (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DSSDDS

theorem test_W_DSSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSSDDS

theorem test_A_DSSDQS : ¬ (∀ t : B, C (S (Q (D (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (D (⟨3, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DSSDQS

theorem test_W_DSSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSSDQS

theorem test_A_DSSQDS : ¬ (∀ t : B, C (S (D (Q (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSSQDS

theorem test_A_DSSQQS : ¬ (∀ t : B, C (S (Q (Q (S (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSSQQS

theorem test_A_DSDSSS : ¬ (∀ t : B, C (S (S (S (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSDSSS

theorem test_W_DSDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (D (⟨9, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DSDSSS

theorem test_A_DSDSDS : ¬ (∀ t : B, C (S (D (S (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 23 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSDSDS

theorem test_W_DSDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (D (⟨9, by decide⟩ : B))))))).val := primeCert 79 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DSDSDS

theorem test_A_DSDDDS : ¬ (∀ t : B, C (S (D (D (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSDDDS

theorem test_W_DSDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSDDDS

theorem test_A_DSDDQS : ¬ (∀ t : B, C (S (Q (D (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSDDQS

theorem test_W_DSDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSDDQS

theorem test_A_DSDQDS : ¬ (∀ t : B, C (S (D (Q (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (S (D (⟨7, by decide⟩ : B))))))).val := primeCert 1801 41 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨7, by decide⟩ : B))
#print axioms test_A_DSDQDS

theorem test_W_DSDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (S (D (⟨16, by decide⟩ : B))))))).val := primeCert 8713 92 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DSDQDS

theorem test_A_DSQSDS : ¬ (∀ t : B, C (S (D (S (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSQSDS

theorem test_A_DSQSQS : ¬ (∀ t : B, C (S (Q (S (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 677 25 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSQSQS

theorem test_A_DSQDDS : ¬ (∀ t : B, C (S (D (D (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (D (⟨2, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DSQDDS

theorem test_W_DSQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (D (⟨16, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DSQDDS

theorem test_A_DSQQSS : ¬ (∀ t : B, C (S (S (Q (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 6563 80 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DSQQSS

theorem test_W_DSQQSS : ¬ (∀ t : B, W t → C (S (S (Q (Q (S (D t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (S (D (⟨4, by decide⟩ : B))))))).val := primeCert 6563 80 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DSQQSS

theorem test_A_DDSSDS : ¬ (∀ t : B, C (S (D (S (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (D (⟨3, by decide⟩ : B))))))).val := primeCert 29 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDSSDS

theorem test_W_DDSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (D (⟨4, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DDSSDS

theorem test_A_DDSSQS : ¬ (∀ t : B, C (S (Q (S (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDSSQS

theorem test_W_DDSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (D (⟨16, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DDSSQS

theorem test_A_DDSDDS : ¬ (∀ t : B, C (S (D (D (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDSDDS

theorem test_W_DDSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (D (⟨9, by decide⟩ : B))))))).val := primeCert 149 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DDSDDS

theorem test_A_DDSDQS : ¬ (∀ t : B, C (S (Q (D (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (D (⟨3, by decide⟩ : B))))))).val := primeCert 677 25 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDSDQS

theorem test_W_DDSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (D (⟨9, by decide⟩ : B))))))).val := primeCert 5477 73 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DDSDQS

theorem test_A_DDSQSS : ¬ (∀ t : B, C (S (S (Q (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDSQSS

theorem test_A_DDSQDS : ¬ (∀ t : B, C (S (D (Q (S (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDSQDS

theorem test_A_DDDSSS : ¬ (∀ t : B, C (S (S (S (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDDSSS

theorem test_W_DDDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (D (⟨16, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DDDSSS

theorem test_A_DDDSDS : ¬ (∀ t : B, C (S (D (S (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (D (⟨4, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DDDSDS

theorem test_W_DDDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (D (⟨4, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DDDSDS

theorem test_A_DDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (⟨3, by decide⟩ : B))))))).val := primeCert 97 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDDDDS

theorem test_W_DDDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (⟨36, by decide⟩ : B))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_DDDDDS

theorem test_A_DDDDQS : ¬ (∀ t : B, C (S (Q (D (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (D (D (⟨10, by decide⟩ : B))))))).val := primeCert 25601 159 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨10, by decide⟩ : B))
#print axioms test_A_DDDDQS

theorem test_A_DDDQDS : ¬ (∀ t : B, C (S (D (Q (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (D (⟨3, by decide⟩ : B))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDDQDS

theorem test_W_DDDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (D (⟨9, by decide⟩ : B))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DDDQDS

theorem test_A_DDQSSS : ¬ (∀ t : B, C (S (S (S (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDQSSS

theorem test_W_DDQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (D (⟨16, by decide⟩ : B))))))).val := primeCert 4099 63 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DDQSSS

theorem test_A_DDQSDS : ¬ (∀ t : B, C (S (D (S (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDQSDS

theorem test_A_DDQDDS : ¬ (∀ t : B, C (S (D (D (Q (D (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (D (⟨2, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDQDDS

theorem test_A_DQSSDS : ¬ (∀ t : B, C (S (D (S (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (D (⟨2, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DQSSDS

theorem test_W_DQSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (D (⟨9, by decide⟩ : B))))))).val := primeCert 653 24 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DQSSDS

theorem test_A_DQSSQS : ¬ (∀ t : B, C (S (Q (S (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DQSSQS

theorem test_W_DQSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQSSQS

theorem test_A_DQSDDS : ¬ (∀ t : B, C (S (D (D (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (D (⟨3, by decide⟩ : B))))))).val := primeCert 149 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQSDDS

theorem test_W_DQSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (D (⟨9, by decide⟩ : B))))))).val := primeCert 1301 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DQSDDS

theorem test_A_DQSDQS : ¬ (∀ t : B, C (S (Q (D (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (D (⟨3, by decide⟩ : B))))))).val := primeCert 5477 73 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQSDQS

theorem test_W_DQSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (Q (D t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 16901 129 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQSDQS

theorem test_A_DQDSSS : ¬ (∀ t : B, C (S (S (S (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DQDSSS

theorem test_W_DQDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQDSSS

theorem test_A_DQDSDS : ¬ (∀ t : B, C (S (D (S (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (D (⟨2, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DQDSDS

theorem test_W_DQDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (D (⟨16, by decide⟩ : B))))))).val := primeCert 4099 63 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_DQDSDS

theorem test_A_DQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (D (⟨6, by decide⟩ : B))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_DQDDDS

theorem test_W_DQDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (D (⟨9, by decide⟩ : B))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_DQDDDS

theorem test_A_DQDQDS : ¬ (∀ t : B, C (S (D (Q (D (Q (D t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (D (⟨3, by decide⟩ : B))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQDQDS

theorem test_A_DQQSSS : ¬ (∀ t : B, C (S (S (S (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 4099 63 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_DQQSSS

theorem test_W_DQQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (Q (D t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (D (⟨4, by decide⟩ : B))))))).val := primeCert 4099 63 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_DQQSSS

theorem test_A_DDDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D (D t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (D (⟨3, by decide⟩ : B)))))))).val := primeCert 193 12 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDDDDDS

theorem test_A_DDDDQDS : ¬ (∀ t : B, C (S (D (Q (D (D (D (D t)))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (D (D (⟨6, by decide⟩ : B)))))))).val := primeCert 18433 134 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_DDDDQDS

theorem test_A_DDDQDDS : ¬ (∀ t : B, C (S (D (D (Q (D (D (D t)))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (D (D (⟨10, by decide⟩ : B)))))))).val := primeCert 25601 159 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨10, by decide⟩ : B))
#print axioms test_A_DDDQDDS

theorem test_A_DDQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (D (D t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (D (D (⟨3, by decide⟩ : B)))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDQDDDS

theorem test_A_DQDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (Q (D t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (Q (D (⟨2, by decide⟩ : B)))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DQDDDDS

theorem test_A_DQQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (Q (D t)))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (Q (D (⟨3, by decide⟩ : B)))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQQDDDS

theorem test_A_DDDDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D (D (D t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (D (D (⟨2, by decide⟩ : B))))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_DDDDDDDS

theorem test_A_DDDDDQDS : ¬ (∀ t : B, C (S (D (Q (D (D (D (D (D t))))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (D (D (D (⟨3, by decide⟩ : B))))))))).val := primeCert 18433 134 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DDDDDQDS

theorem test_A_DDDDQDDS : ¬ (∀ t : B, C (S (D (D (Q (D (D (D (D t))))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (D (D (D (⟨5, by decide⟩ : B))))))))).val := primeCert 25601 159 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨5, by decide⟩ : B))
#print axioms test_A_DDDDQDDS

theorem test_A_DDDQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (D (D (D t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (D (D (D (⟨6, by decide⟩ : B))))))))).val := primeCert 18433 134 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_DDDQDDDS

theorem test_A_DDQDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (Q (D (D t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (Q (D (D (⟨10, by decide⟩ : B))))))))).val := primeCert 25601 159 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨10, by decide⟩ : B))
#print axioms test_A_DDQDDDDS

theorem test_A_DQDDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (D (Q (D t))))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (D (Q (D (⟨3, by decide⟩ : B))))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_DQDDDDDS

end ProofNodes
