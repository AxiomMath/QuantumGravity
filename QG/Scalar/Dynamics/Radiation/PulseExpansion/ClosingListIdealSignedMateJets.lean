import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSignedModes
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate

/-! Symmetries of the tensor and white mode jets. -/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private signedMomentumJet from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private jetMate conjugateMatrix from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairJetMate
open private cubicJet_line_derivative from QG.Boson.Symbol.CubicJet
open private legJet phaseDirection from QG.Boson.Symbol.PlaneJet

set_option autoImplicit false

private def pulseNegateMomentum : CubicJet →ₗ[ℂ] CubicJet where
  toFun z := (z.1, z.2.1, z.2.2.1, -z.2.2.2)
  map_add' z w := by ext <;> simp [add_comm]
  map_smul' a z := by ext <;> simp

private theorem pulseNegateMomentum_diagonal (z : CubicJet) :
    cubicJetDifferential (fun _ => pulseNegateMomentum z) =
      cubicJetDifferential (fun _ => z) := by
  rw [← cubicJet_line_derivative, ← cubicJet_line_derivative]
  apply congrArg (fun g : ℝ → ℂ => iteratedDeriv 3 g 0)
  funext t
  rw [← map_smul]
  simp [pulseNegateMomentum, cubicJetFun, LinearMap.coe_mk, AddHom.coe_mk]

private theorem pulseNegateMomentum_tensor (z : Fin 3 → CubicJet) :
    symmetrizedTrilinear cubicJetDifferential (fun j => pulseNegateMomentum (z j)) =
      symmetrizedTrilinear cubicJetDifferential z := by
  erw [← cube_alternating cubicJetDifferential (fun j => pulseNegateMomentum (z j)),
    ← cube_alternating cubicJetDifferential z]
  simp only [← map_sum]
  exact Finset.sum_congr rfl fun A _ => congrArg ((-1 : ℂ) ^ (3 - A.card) * ·)
    (pulseNegateMomentum_diagonal (∑ j ∈ A, z j))

/-- Reversing momentum and the mode sign conjugates the pointwise fibre. -/
theorem pulseLegMode_mate (f : Amp) (k : Space3) (b : Bool) :
    pulseLegMode f (-k) (!b) = fun i => conj (pulseLegMode f k b i) := by
  funext i
  cases b <;> simp [pulseLegMode, realMate]

private theorem pulseNormalizedLeg_mate (r : ℝ) (k : Space3) (v : Fibre) :
    normalizedLeg r (-k) (fun i => conj (v i)) = jetMate (normalizedLeg r k v) := by
  ext <;> simp [normalizedLeg_apply, legJet, jetMate, conjugateMatrix, phaseDirection,
    tensorEntries, PiLp.neg_apply, Complex.ofReal_neg, Complex.conj_I]

private theorem pulseSignedLeg_mate (r : ℝ) (f : Amp) (k : Space3) (b : Bool) :
    pulseSignedLeg r (-k) (!b) (pulseLegMode f (-k) (!b)) =
      pulseNegateMomentum (jetMate (pulseSignedLeg r k b (pulseLegMode f k b))) := by
  rw [pulseLegMode_mate]
  unfold pulseSignedLeg
  rw [pulseNormalizedLeg_mate]
  cases b <;> ext <;>
    simp [signedMomentumJet, pulseLegSign, jetMate, conjugateMatrix, pulseNegateMomentum]

private theorem pulseMomentumRadius_neg (k : Shell 3) : momentumRadius (-k) = momentumRadius k := by
  simp [momentumRadius]

theorem pulseModeTensor_mate (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeTensor f (-k) (fun j => !(b j)) = conj (pulseModeTensor f k b) := by
  unfold pulseModeTensor
  simp only [pulseMomentumRadius_neg, Pi.neg_apply, pulseSignedLeg_mate]
  rw [pulseNegateMomentum_tensor, Fields.rareReturn_reachedPair_tensorSplitJet_mate]

theorem pulseModeWhite_mate (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeWhite f (-k) (fun j => !(b j)) = conj (pulseModeWhite f k b) := by
  unfold pulseModeWhite
  simp only [pulseMomentumRadius_neg, Pi.neg_apply, pulseLegMode_mate, pulseNormalizedLeg_mate]
  exact Fields.rareReturn_reachedPair_tensorSplitJet_mate _

private theorem pulseMode_permute (z : Fin 3 → CubicJet) (σ : Equiv.Perm (Fin 3)) :
    symmetrizedTrilinear cubicJetDifferential (z ∘ σ) =
      symmetrizedTrilinear cubicJetDifferential z := by
  unfold symmetrizedTrilinear
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin 3) => cubicJetDifferential (z ∘ τ))

private theorem pulseMomentumRadius_permute (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    momentumRadius (k ∘ σ) = momentumRadius k :=
  Equiv.sum_comp σ (fun j => ‖k j‖)

/-- A joint permutation of modes and momenta preserves the tensor symbol. -/
theorem pulseModeTensor_permute (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) :
    pulseModeTensor f (k ∘ σ) (b ∘ σ) = pulseModeTensor f k b := by
  unfold pulseModeTensor
  rw [pulseMomentumRadius_permute]
  exact pulseMode_permute (fun j =>
    pulseSignedLeg (momentumRadius k) (k j) (b j) (pulseLegMode f (k j) (b j))) σ

/-- A joint permutation of modes and momenta preserves the white symbol. -/
theorem pulseModeWhite_permute (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) :
    pulseModeWhite f (k ∘ σ) (b ∘ σ) = pulseModeWhite f k b := by
  unfold pulseModeWhite
  rw [pulseMomentumRadius_permute]
  exact pulseMode_permute (fun j => normalizedLeg (momentumRadius k) (k j)
    (pulseLegMode f (k j) (b j))) σ

theorem pulseModeTensor_constant (f : Amp) (k : Shell 3) (b : Bool) :
    pulseModeTensor f k (fun _ => b) = pulseModeWhite f k (fun _ => b) := by
  cases b
  · have h (j : Fin 3) : pulseSignedLeg (momentumRadius k) (k j) false (pulseLegMode f (k j) false) =
        pulseNegateMomentum (normalizedLeg (momentumRadius k) (k j) (pulseLegMode f (k j) false)) := by
      simp [pulseSignedLeg, pulseLegSign, signedMomentumJet, pulseNegateMomentum]
    unfold pulseModeTensor pulseModeWhite
    simp_rw [h]
    exact pulseNegateMomentum_tensor _
  · unfold pulseModeTensor pulseModeWhite
    simp [pulseSignedLeg, pulseLegSign, signedMomentumJet]

end QG.Scalar.Dynamics.Radiation
