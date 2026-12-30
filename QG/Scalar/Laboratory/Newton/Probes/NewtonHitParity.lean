import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSymmetries

/-! Scalar parity on the clipped finite-mode polynomials. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false

/-- Scalar parity acts within the same band for every momentum subset. -/
theorem newton_hit_parity_action (V : Set Space3) :
    NewtonHitAction V completedSectors.sign.conjStarAlgEquiv.toStarRingEquiv := by
  refine NewtonHitAction.of_coherent_unitary completedSectors.sign
    (fun n => (newtonHitQ_symmetries n).2.1) sign_valid
    (fun hf => completedSectors.onSign hf) (fun {f g} _ _ => sign_pair f g) ?_
  intro f _ hf
  filter_upwards [hf] with k hk hOut
  funext a
  simp [signAmp, hk hOut]

end QG.Scalar.Laboratory
