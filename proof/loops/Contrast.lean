import Sound
namespace ProofNodes.Forest

theorem odd_example : ¬ (∀ t : B, C (run [.sq,.sq,.inc,.inc,.twice,.sq,.inc] t)) := by
  intro h
  have hp : Prime 1297 := primeCert 1297 35 (by decide) (by decide) (by decide)
  let x := run [.sq,.sq,.inc,.inc,.twice,.sq,.inc] ⟨2,by decide⟩
  have eq : x.val = 1297 := by decide +kernel
  exact notComposite x (by rw [eq]; exact hp) (h ⟨2,by decide⟩)
#print axioms odd_example
end ProofNodes.Forest
