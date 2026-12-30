import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyReadout
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickNormalizedGate

/-! Two-leg readout of the literal Cartesian Cauchy potential. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Boson.Labels
open QG.Boson.TensorTests (screenCoordinate)
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

/-- Apply the same local Cotton and white readout to both uncontracted legs. -/
def whiteWickBilateralReadout (h : ℝ) (q : Plane) (V : Component → Fibre)
    (i j : Component) : ℂ :=
  whiteWickCauchyReadout h q.1 (fun a => whiteWickCauchyReadout h q.2 (V a) j) i

/-- Undo both literal inverse columns without changing the incoming contraction. -/
theorem whiteWickBilateralReadout_sum_inverse {σ : Type*} [Fintype σ] {h : ℝ} (hh : 0 < h)
    {q : Plane} (hq₁ : q.1 ≠ 0) (hq₂ : q.2 ≠ 0) (a b : σ → Component)
    (m : σ → ℂ) (i j : Component) :
    whiteWickBilateralReadout h q
      (fun r s => ∑ p, whiteWickCauchyInverseEntry h r (a p) q.1 *
        whiteWickCauchyInverseEntry h s (b p) q.2 * m p) i j =
      ∑ p, screenCoordinate (a p) q.1 i * screenCoordinate (b p) q.2 j * m p := by
  classical
  let V₁ (p : σ) : Fibre := fun r => whiteWickCauchyInverseEntry h r (a p) q.1
  let V₂ (p : σ) : Fibre := fun s => whiteWickCauchyInverseEntry h s (b p) q.2
  have hFirst (r : Component) :
      (fun s => ∑ p, V₁ p r * V₂ p s * m p) = ∑ p, (V₁ p r * m p) • V₂ p := by
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => mul_right_comm _ _ _
  have hSecond :
      (fun r => ∑ p, (V₁ p r * m p) * screenCoordinate (b p) q.2 j) =
        ∑ p, (m p * screenCoordinate (b p) q.2 j) • V₁ p := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  change whiteWickCauchyReadout h q.1 (fun r => whiteWickCauchyReadout h q.2
    (fun s => ∑ p, V₁ p r * V₂ p s * m p) j) i = _
  simp_rw [hFirst, map_sum, map_smul, show ∀ p, whiteWickCauchyReadout h q.2 (V₂ p) =
      screenCoordinate (b p) q.2 from fun p => whiteWickCauchyReadout_inverseEntry hh hq₂ _,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hSecond, map_sum]
  simp only [map_smul, show ∀ p, whiteWickCauchyReadout h q.1 (V₁ p) =
    screenCoordinate (a p) q.1 from fun p => whiteWickCauchyReadout_inverseEntry hh hq₁ _,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Transform-side component of the actual two-output potential, after summing
both the shear spins and the Cartesian coordinates of the incoming lift. -/
def whiteWickCauchyPair_fullSymbol (c : Constants) (cut : ShearCut)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) (q : Plane) (r s : Component) : ℂ :=
  ∑ a : Spins 3, ∑ t : Component, whiteWickSumInput (-ℓ)
    (whiteWickCauchyPair_actualGateSymbol c cut a r s t u L K ℓ) (g t) q

/-- The uncut bilateral readout recovers the original moving-gate contraction
with both outgoing screens, with the same physical input and normalization. -/
theorem whiteWickCauchyPair_fullSymbol_readout (c : Constants) (cut : ShearCut)
    (u L K ℓ : ℝ) (g : ComponentSpace Component) {q : Plane}
    (hq₁ : q.1 ≠ 0) (hq₂ : q.2 ≠ 0) (i j : Component) :
    whiteWickBilateralReadout c.hbar q (whiteWickCauchyPair_fullSymbol c cut u L K ℓ g q) i j =
      ∑ a : Spins 3, screenCoordinate (a 1) q.1 i * screenCoordinate (a 2) q.2 j *
        firstLeg (a 0) (fun k => actualSymbol c cut k a)
          (gatedCollarMomentum (L/2) (2*u) (L^2/2) K ℓ g) q := by
  classical
  unfold whiteWickCauchyPair_fullSymbol
  simp_rw [← whiteWickCauchyPair_actualGate_sum]
  exact whiteWickBilateralReadout_sum_inverse c.quantum hq₁ hq₂ _ _ _ i j

end QG.Scalar.Laboratory
