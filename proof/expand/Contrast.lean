import Aligned
namespace ProofNodes.Forest.Extension
theorem mismatch : ¬ (∀ t : B, C (run [.sq,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] t)) := by
  intro h
  let x := run [.sq,.inc,.inc,.sq,.inc,.inc,.inc,.twice,.twice,.inc] ⟨2,by decide⟩
  have eq : x.val = 157 := by decide +kernel
  have hp : Prime 157 := primeCert 157 11 (by decide) (by decide) (by decide)
  exact notComposite x (by rw [eq]; exact hp) (h ⟨2,by decide⟩)
#print axioms mismatch
end ProofNodes.Forest.Extension
