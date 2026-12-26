import Kernel
namespace ProofNodes
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem test_A_SSSS : ¬ (∀ t : B, C (S (S (S (S t))))) := by
  intro h
  have hp : Prime (S (S (S (S (⟨3, by decide⟩ : B))))).val := primeCert 7 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSSS

theorem test_W_SSSS : ¬ (∀ t : B, W t → C (S (S (S (S t))))) := by
  intro h
  have hp : Prime (S (S (S (S (⟨9, by decide⟩ : B))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SSSS

theorem test_A_SSDS : ¬ (∀ t : B, C (S (D (S (S t))))) := by
  intro h
  have hp : Prime (S (D (S (S (⟨3, by decide⟩ : B))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSDS

theorem test_W_SSDS : ¬ (∀ t : B, W t → C (S (D (S (S t))))) := by
  intro h
  have hp : Prime (S (D (S (S (⟨4, by decide⟩ : B))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSDS

theorem test_A_SSQS : ¬ (∀ t : B, C (S (Q (S (S t))))) := by
  intro h
  have hp : Prime (S (Q (S (S (⟨2, by decide⟩ : B))))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSQS

theorem test_W_SSQS : ¬ (∀ t : B, W t → C (S (Q (S (S t))))) := by
  intro h
  have hp : Prime (S (Q (S (S (⟨4, by decide⟩ : B))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSQS

theorem test_A_SDDS : ¬ (∀ t : B, C (S (D (D (S t))))) := by
  intro h
  have hp : Prime (S (D (D (S (⟨2, by decide⟩ : B))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDDS

theorem test_W_SDDS : ¬ (∀ t : B, W t → C (S (D (D (S t))))) := by
  intro h
  have hp : Prime (S (D (D (S (⟨9, by decide⟩ : B))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SDDS

theorem test_A_SDQS : ¬ (∀ t : B, C (S (Q (D (S t))))) := by
  intro h
  have hp : Prime (S (Q (D (S (⟨2, by decide⟩ : B))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDQS

theorem test_W_SDQS : ¬ (∀ t : B, W t → C (S (Q (D (S t))))) := by
  intro h
  have hp : Prime (S (Q (D (S (⟨4, by decide⟩ : B))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDQS

theorem test_A_SQSS : ¬ (∀ t : B, C (S (S (Q (S t))))) := by
  intro h
  have hp : Prime (S (S (Q (S (⟨2, by decide⟩ : B))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQSS

theorem test_A_SQDS : ¬ (∀ t : B, C (S (D (Q (S t))))) := by
  intro h
  have hp : Prime (S (D (Q (S (⟨2, by decide⟩ : B))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQDS

theorem test_A_SQQS : ¬ (∀ t : B, C (S (Q (Q (S t))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (⟨3, by decide⟩ : B))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SQQS

theorem test_A_SSSSS : ¬ (∀ t : B, C (S (S (S (S (S t)))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (⟨2, by decide⟩ : B)))))).val := primeCert 7 1 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSSSS

theorem test_W_SSSSS : ¬ (∀ t : B, W t → C (S (S (S (S (S t)))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (⟨36, by decide⟩ : B)))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SSSSS

theorem test_A_SSSDS : ¬ (∀ t : B, C (S (D (S (S (S t)))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (⟨2, by decide⟩ : B)))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSSDS

theorem test_W_SSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (S t)))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (⟨36, by decide⟩ : B)))))).val := primeCert 79 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SSSDS

theorem test_A_SSSQS : ¬ (∀ t : B, C (S (Q (S (S (S t)))))) := by
  intro h
  have hp : Prime (S (Q (S (S (S (⟨3, by decide⟩ : B)))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSSQS

theorem test_W_SSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (S t)))))) := by
  intro h
  have hp : Prime (S (Q (S (S (S (⟨81, by decide⟩ : B)))))).val := primeCert 7057 83 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨81, by decide⟩ : B) ⟨9, by decide⟩)
#print axioms test_W_SSSQS

theorem test_A_SSDDS : ¬ (∀ t : B, C (S (D (D (S (S t)))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (⟨2, by decide⟩ : B)))))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSDDS

theorem test_W_SSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (S t)))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (⟨16, by decide⟩ : B)))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SSDDS

theorem test_A_SSDQS : ¬ (∀ t : B, C (S (Q (D (S (S t)))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (⟨3, by decide⟩ : B)))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSDQS

theorem test_W_SSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (S t)))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (⟨16, by decide⟩ : B)))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SSDQS

theorem test_A_SSQSS : ¬ (∀ t : B, C (S (S (Q (S (S t)))))) := by
  intro h
  have hp : Prime (S (S (Q (S (S (⟨7, by decide⟩ : B)))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨7, by decide⟩ : B))
#print axioms test_A_SSQSS

theorem test_W_SSQSS : ¬ (∀ t : B, W t → C (S (S (Q (S (S t)))))) := by
  intro h
  have hp : Prime (S (S (Q (S (S (⟨121, by decide⟩ : B)))))).val := primeCert 15131 122 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨121, by decide⟩ : B) ⟨11, by decide⟩)
#print axioms test_W_SSQSS

theorem test_A_SSQDS : ¬ (∀ t : B, C (S (D (Q (S (S t)))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (⟨4, by decide⟩ : B)))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SSQDS

theorem test_W_SSQDS : ¬ (∀ t : B, W t → C (S (D (Q (S (S t)))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (⟨4, by decide⟩ : B)))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSQDS

theorem test_A_SSQQS : ¬ (∀ t : B, C (S (Q (Q (S (S t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (⟨2, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSQQS

theorem test_W_SSQQS : ¬ (∀ t : B, W t → C (S (Q (Q (S (S t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (⟨4, by decide⟩ : B)))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSQQS

theorem test_A_SDSSS : ¬ (∀ t : B, C (S (S (S (D (S t)))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (⟨3, by decide⟩ : B)))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDSSS

theorem test_W_SDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (S t)))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (⟨4, by decide⟩ : B)))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDSSS

theorem test_A_SDSDS : ¬ (∀ t : B, C (S (D (S (D (S t)))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (⟨3, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDSDS

theorem test_W_SDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (S t)))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (⟨4, by decide⟩ : B)))))).val := primeCert 23 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDSDS

theorem test_A_SDDDS : ¬ (∀ t : B, C (S (D (D (D (S t)))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (⟨4, by decide⟩ : B)))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SDDDS

theorem test_W_SDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (S t)))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (⟨4, by decide⟩ : B)))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDDDS

theorem test_A_SDDQS : ¬ (∀ t : B, C (S (Q (D (D (S t)))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (⟨3, by decide⟩ : B)))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDDQS

theorem test_W_SDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (S t)))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (⟨4, by decide⟩ : B)))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDDQS

theorem test_A_SDQDS : ¬ (∀ t : B, C (S (D (Q (D (S t)))))) := by
  intro h
  have hp : Prime (S (D (Q (D (S (⟨2, by decide⟩ : B)))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDQDS

theorem test_A_SDQQS : ¬ (∀ t : B, C (S (Q (Q (D (S t)))))) := by
  intro h
  have hp : Prime (S (Q (Q (D (S (⟨2, by decide⟩ : B)))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDQQS

theorem test_A_SQSSS : ¬ (∀ t : B, C (S (S (S (Q (S t)))))) := by
  intro h
  have hp : Prime (S (S (S (Q (S (⟨3, by decide⟩ : B)))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SQSSS

theorem test_W_SQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (S t)))))) := by
  intro h
  have hp : Prime (S (S (S (Q (S (⟨9, by decide⟩ : B)))))).val := primeCert 103 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SQSSS

theorem test_A_SQSDS : ¬ (∀ t : B, C (S (D (S (Q (S t)))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (⟨4, by decide⟩ : B)))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SQSDS

theorem test_W_SQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (S t)))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (⟨4, by decide⟩ : B)))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SQSDS

theorem test_A_SQSQS : ¬ (∀ t : B, C (S (Q (S (Q (S t)))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (⟨2, by decide⟩ : B)))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQSQS

theorem test_W_SQSQS : ¬ (∀ t : B, W t → C (S (Q (S (Q (S t)))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (⟨4, by decide⟩ : B)))))).val := primeCert 677 25 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SQSQS

theorem test_A_SQDDS : ¬ (∀ t : B, C (S (D (D (Q (S t)))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (⟨2, by decide⟩ : B)))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQDDS

theorem test_W_SQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (S t)))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (⟨4, by decide⟩ : B)))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SQDDS

theorem test_A_SQQSS : ¬ (∀ t : B, C (S (S (Q (Q (S t)))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (S (⟨2, by decide⟩ : B)))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQQSS

theorem test_A_SQQDS : ¬ (∀ t : B, C (S (D (Q (Q (S t)))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (S (⟨2, by decide⟩ : B)))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQQDS

theorem test_A_SSSSSS : ¬ (∀ t : B, C (S (S (S (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (S (⟨5, by decide⟩ : B))))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨5, by decide⟩ : B))
#print axioms test_A_SSSSSS

theorem test_W_SSSSSS : ¬ (∀ t : B, W t → C (S (S (S (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (S (S (⟨25, by decide⟩ : B))))))).val := primeCert 31 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨25, by decide⟩ : B) ⟨5, by decide⟩)
#print axioms test_W_SSSSSS

theorem test_A_SSSSDS : ¬ (∀ t : B, C (S (D (S (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSSSDS

theorem test_W_SSSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSSSDS

theorem test_A_SSSSQS : ¬ (∀ t : B, C (S (Q (S (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 37 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSSSQS

theorem test_W_SSSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (S (S (⟨16, by decide⟩ : B))))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SSSSQS

theorem test_A_SSSDDS : ¬ (∀ t : B, C (S (D (D (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 29 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SSSDDS

theorem test_W_SSSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 29 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSSDDS

theorem test_A_SSSDQS : ¬ (∀ t : B, C (S (Q (D (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSSDQS

theorem test_W_SSSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 197 13 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSSDQS

theorem test_A_SSSQSS : ¬ (∀ t : B, C (S (S (Q (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (S (S (⟨6, by decide⟩ : B))))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨6, by decide⟩ : B))
#print axioms test_A_SSSQSS

theorem test_W_SSSQSS : ¬ (∀ t : B, W t → C (S (S (Q (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (S (S (⟨36, by decide⟩ : B))))))).val := primeCert 1523 38 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SSSQSS

theorem test_A_SSSQDS : ¬ (∀ t : B, C (S (D (Q (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (S (S (⟨3, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSSQDS

theorem test_A_SSSQQS : ¬ (∀ t : B, C (S (Q (Q (S (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (Q (S (S (S (⟨3, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSSQQS

theorem test_A_SSDSSS : ¬ (∀ t : B, C (S (S (S (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 11 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSDSSS

theorem test_W_SSDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (S (S (⟨36, by decide⟩ : B))))))).val := primeCert 79 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SSDSSS

theorem test_A_SSDSDS : ¬ (∀ t : B, C (S (D (S (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSDSDS

theorem test_W_SSDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (S (S (⟨9, by decide⟩ : B))))))).val := primeCert 47 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SSDSDS

theorem test_A_SSDDDS : ¬ (∀ t : B, C (S (D (D (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (S (⟨3, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSDDDS

theorem test_W_SSDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (S (S (⟨9, by decide⟩ : B))))))).val := primeCert 89 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SSDDDS

theorem test_A_SSDDQS : ¬ (∀ t : B, C (S (Q (D (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSDDQS

theorem test_W_SSDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 577 23 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSDDQS

theorem test_A_SSDQDS : ¬ (∀ t : B, C (S (D (Q (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (S (S (⟨10, by decide⟩ : B))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨10, by decide⟩ : B))
#print axioms test_A_SSDQDS

theorem test_W_SSDQDS : ¬ (∀ t : B, W t → C (S (D (Q (D (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (S (S (⟨16, by decide⟩ : B))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SSDQDS

theorem test_A_SSQSSS : ¬ (∀ t : B, C (S (S (S (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (S (S (⟨2, by decide⟩ : B))))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SSQSSS

theorem test_W_SSQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (S (S (⟨36, by decide⟩ : B))))))).val := primeCert 1447 37 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SSQSSS

theorem test_A_SSQSDS : ¬ (∀ t : B, C (S (D (S (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (S (⟨3, by decide⟩ : B))))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSQSDS

theorem test_W_SSQSDS : ¬ (∀ t : B, W t → C (S (D (S (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (S (S (⟨81, by decide⟩ : B))))))).val := primeCert 13781 116 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨81, by decide⟩ : B) ⟨9, by decide⟩)
#print axioms test_W_SSQSDS

theorem test_A_SSQSQS : ¬ (∀ t : B, C (S (Q (S (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (Q (S (S (⟨3, by decide⟩ : B))))))).val := primeCert 677 25 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSQSQS

theorem test_A_SSQDDS : ¬ (∀ t : B, C (S (D (D (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (S (⟨3, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SSQDDS

theorem test_W_SSQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (S (S (⟨16, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SSQDDS

theorem test_A_SSQQSS : ¬ (∀ t : B, C (S (S (Q (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (S (S (⟨7, by decide⟩ : B))))))).val := primeCert 6563 80 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨7, by decide⟩ : B))
#print axioms test_A_SSQQSS

theorem test_A_SSQQDS : ¬ (∀ t : B, C (S (D (Q (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SSQQDS

theorem test_W_SSQQDS : ¬ (∀ t : B, W t → C (S (D (Q (Q (S (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (S (S (⟨4, by decide⟩ : B))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SSQQDS

theorem test_A_SDSSDS : ¬ (∀ t : B, C (S (D (S (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (S (⟨2, by decide⟩ : B))))))).val := primeCert 17 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDSSDS

theorem test_W_SDSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (D (S (⟨16, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SDSSDS

theorem test_A_SDSSQS : ¬ (∀ t : B, C (S (Q (S (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 101 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDSSQS

theorem test_W_SDSSQS : ¬ (∀ t : B, W t → C (S (Q (S (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (D (S (⟨16, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨16, by decide⟩ : B) ⟨4, by decide⟩)
#print axioms test_W_SDSSQS

theorem test_A_SDSDDS : ¬ (∀ t : B, C (S (D (D (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (S (⟨2, by decide⟩ : B))))))).val := primeCert 29 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDSDDS

theorem test_W_SDSDDS : ¬ (∀ t : B, W t → C (S (D (D (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (D (S (⟨81, by decide⟩ : B))))))).val := primeCert 661 24 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨81, by decide⟩ : B) ⟨9, by decide⟩)
#print axioms test_W_SDSDDS

theorem test_A_SDSDQS : ¬ (∀ t : B, C (S (Q (D (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (S (⟨2, by decide⟩ : B))))))).val := primeCert 197 13 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDSDQS

theorem test_W_SDSDQS : ¬ (∀ t : B, W t → C (S (Q (D (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (D (S (⟨36, by decide⟩ : B))))))).val := primeCert 22501 149 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SDSDQS

theorem test_A_SDSQSS : ¬ (∀ t : B, C (S (S (Q (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 83 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDSQSS

theorem test_W_SDSQSS : ¬ (∀ t : B, W t → C (S (S (Q (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (S (D (S (⟨9, by decide⟩ : B))))))).val := primeCert 443 20 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SDSQSS

theorem test_A_SDSQDS : ¬ (∀ t : B, C (S (D (Q (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 163 11 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDSQDS

theorem test_W_SDSQDS : ¬ (∀ t : B, W t → C (S (D (Q (S (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (S (D (S (⟨9, by decide⟩ : B))))))).val := primeCert 883 28 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨9, by decide⟩ : B) ⟨3, by decide⟩)
#print axioms test_W_SDSQDS

theorem test_A_SDDSSS : ¬ (∀ t : B, C (S (S (S (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 19 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDDSSS

theorem test_W_SDDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (D (S (⟨4, by decide⟩ : B))))))).val := primeCert 23 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDDSSS

theorem test_A_SDDSDS : ¬ (∀ t : B, C (S (D (S (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (S (⟨4, by decide⟩ : B))))))).val := primeCert 43 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SDDSDS

theorem test_W_SDDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (D (S (⟨4, by decide⟩ : B))))))).val := primeCert 43 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDDSDS

theorem test_A_SDDDDS : ¬ (∀ t : B, C (S (D (D (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (S (⟨5, by decide⟩ : B))))))).val := primeCert 97 8 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨5, by decide⟩ : B))
#print axioms test_A_SDDDDS

theorem test_W_SDDDDS : ¬ (∀ t : B, W t → C (S (D (D (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (D (S (⟨36, by decide⟩ : B))))))).val := primeCert 593 23 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨36, by decide⟩ : B) ⟨6, by decide⟩)
#print axioms test_W_SDDDDS

theorem test_A_SDDDQS : ¬ (∀ t : B, C (S (Q (D (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (D (S (⟨2, by decide⟩ : B))))))).val := primeCert 577 23 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDDDQS

theorem test_W_SDDDQS : ¬ (∀ t : B, W t → C (S (Q (D (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (D (S (⟨4, by decide⟩ : B))))))).val := primeCert 1601 39 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDDDQS

theorem test_A_SDDQDS : ¬ (∀ t : B, C (S (D (Q (D (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (D (S (⟨5, by decide⟩ : B))))))).val := primeCert 1153 32 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨5, by decide⟩ : B))
#print axioms test_A_SDDQDS

theorem test_A_SDQSSS : ¬ (∀ t : B, C (S (S (S (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDQSSS

theorem test_W_SDQSSS : ¬ (∀ t : B, W t → C (S (S (S (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (D (S (⟨4, by decide⟩ : B))))))).val := primeCert 103 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDQSSS

theorem test_A_SDQSDS : ¬ (∀ t : B, C (S (D (S (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (Q (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 131 10 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDQSDS

theorem test_A_SDQDDS : ¬ (∀ t : B, C (S (D (D (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (S (⟨3, by decide⟩ : B))))))).val := primeCert 257 15 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SDQDDS

theorem test_W_SDQDDS : ¬ (∀ t : B, W t → C (S (D (D (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (Q (D (S (⟨4, by decide⟩ : B))))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SDQDDS

theorem test_A_SDQQDS : ¬ (∀ t : B, C (S (D (Q (Q (D (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (Q (D (S (⟨2, by decide⟩ : B))))))).val := primeCert 2593 49 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SDQQDS

theorem test_A_SQSSSS : ¬ (∀ t : B, C (S (S (S (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 13 2 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQSSSS

theorem test_W_SQSSSS : ¬ (∀ t : B, W t → C (S (S (S (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (S (Q (S (⟨4, by decide⟩ : B))))))).val := primeCert 29 4 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SQSSSS

theorem test_A_SQSSDS : ¬ (∀ t : B, C (S (D (S (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 23 3 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQSSDS

theorem test_W_SQSSDS : ¬ (∀ t : B, W t → C (S (D (S (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (S (Q (S (⟨100, by decide⟩ : B))))))).val := primeCert 20407 141 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨100, by decide⟩ : B) ⟨10, by decide⟩)
#print axioms test_W_SQSSDS

theorem test_A_SQSSQS : ¬ (∀ t : B, C (S (Q (S (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (S (S (Q (S (⟨7, by decide⟩ : B))))))).val := primeCert 4357 65 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨7, by decide⟩ : B))
#print axioms test_A_SQSSQS

theorem test_A_SQSDDS : ¬ (∀ t : B, C (S (D (D (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (S (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 41 5 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQSDDS

theorem test_A_SQSDQS : ¬ (∀ t : B, C (S (Q (D (S (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (S (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 401 19 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQSDQS

theorem test_A_SQDSSS : ¬ (∀ t : B, C (S (S (S (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (S (⟨4, by decide⟩ : B))))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B))
#print axioms test_A_SQDSSS

theorem test_W_SQDSSS : ¬ (∀ t : B, W t → C (S (S (S (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (D (Q (S (⟨4, by decide⟩ : B))))))).val := primeCert 53 6 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SQDSSS

theorem test_A_SQDSDS : ¬ (∀ t : B, C (S (D (S (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (S (⟨3, by decide⟩ : B))))))).val := primeCert 67 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨3, by decide⟩ : B))
#print axioms test_A_SQDSDS

theorem test_W_SQDSDS : ¬ (∀ t : B, W t → C (S (D (S (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (S (D (Q (S (⟨4, by decide⟩ : B))))))).val := primeCert 103 9 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨4, by decide⟩ : B) ⟨2, by decide⟩)
#print axioms test_W_SQDSDS

theorem test_A_SQDDDS : ¬ (∀ t : B, C (S (D (D (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (D (D (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 73 7 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQDDDS

theorem test_A_SQDDQS : ¬ (∀ t : B, C (S (Q (D (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (Q (D (D (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 1297 35 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQDDQS

theorem test_A_SQDQDS : ¬ (∀ t : B, C (S (D (Q (D (Q (S t))))))) := by
  intro h
  have hp : Prime (S (D (Q (D (Q (S (⟨5, by decide⟩ : B))))))).val := primeCert 10369 100 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨5, by decide⟩ : B))
#print axioms test_A_SQDQDS

theorem test_A_SQQSSS : ¬ (∀ t : B, C (S (S (S (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (S (Q (Q (S (⟨7, by decide⟩ : B))))))).val := primeCert 4099 63 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨7, by decide⟩ : B))
#print axioms test_A_SQQSSS

theorem test_A_SQQQSS : ¬ (∀ t : B, C (S (S (Q (Q (Q (S t))))))) := by
  intro h
  have hp : Prime (S (S (Q (Q (Q (S (⟨2, by decide⟩ : B))))))).val := primeCert 6563 80 (by decide) (by decide) (by decide)
  exact notComposite _ hp (h (⟨2, by decide⟩ : B))
#print axioms test_A_SQQQSS

end ProofNodes
