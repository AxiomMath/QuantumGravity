import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrent
import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCutJet

/-! Residual bounds for the odd, curved monopole and vacuum scalar currents. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_radial_congr seedMasterReduced_radial_const seedMasterReduced_mixed_const
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMasterCurrentScalar_flux_congr {D D₀ T : QuotientPoint → ℝ}
    {p : QuotientPoint} (hD : D =ᶠ[𝓝 p] D₀) :
    radialSliceDeriv (fun q => D q * radialSliceDeriv T q) p =
      radialSliceDeriv (fun q => D₀ q * radialSliceDeriv T q) p :=
  seedMasterReduced_radial_congr <| hD.mono fun q hq => congrArg (fun d => d * radialSliceDeriv T q) hq

private theorem seedMasterCurrentScalar_residual_const (D k T : QuotientPoint → ℝ)
    (a s : ℝ) (p : QuotientPoint) :
    seedMasterResidual D k a (fun q => s * T q) p = s * seedMasterResidual D k a T p := by
  have hFlux : (fun q => D q * radialSliceDeriv (fun r => s * T r) q) =
      fun q => s * (D q * radialSliceDeriv T q) := by
    funext q
    rw [seedMasterReduced_radial_const s]
    ring
  simp only [seedMasterResidual]
  rw [hFlux, seedMasterReduced_radial_const s, seedMasterReduced_mixed_const s]
  ring

private theorem seedMasterCurrentScalar_residual_div (D k T : QuotientPoint → ℝ)
    (a s : ℝ) (p : QuotientPoint) :
    seedMasterResidual D k a (fun q => T q / s) p = seedMasterResidual D k a T p / s := by
  simpa only [div_eq_inv_mul] using seedMasterCurrentScalar_residual_const D k T a s⁻¹ p

private theorem seedMasterCurrentScalar_sq_bound {Z M : ℝ} (hZ : |Z| ≤ M) (Y R : ℝ) :
    (Z * Y)^2 ≤ 32*M^2*(Y^2+R^2) := by
  have hM := (abs_nonneg Z).trans hZ
  have hZ₂ := (sq_le_sq₀ (abs_nonneg Z) hM).2 hZ
  rw [sq_abs] at hZ₂
  calc
    _ ≤ M^2*Y^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hZ₂ (sq_nonneg Y)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg M) (sq_nonneg Y), mul_nonneg (sq_nonneg M) (sq_nonneg R)]

/-- The odd master is already in the units of its marked read. Its scalar
residual is the speed remainder times the field. -/
theorem seedMasterCurrentScalar_odd_residual
    (P : SeedDiamondRawInputs e z τ b) (a : ℝ) (D T : QuotientPoint → ℝ) {p : QuotientPoint}
    (hD : D =ᶠ[𝓝 p] monopoleD P)
    (hW : 2 * radialSliceDeriv (angularSliceDeriv T) p =
      radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv T q) p -
        (a*P.fields.k p-3*(P.fields.k p-monopoleD P p))*T p/p.2^2)
    (M : ℝ) (hZ : |3*(P.fields.k p-monopoleD P p)/p.2^2| ≤ M) :
    (seedMasterResidual D P.fields.k a T p)^2 ≤
      32*M^2*((T p)^2+(radialSliceDeriv T p)^2) := by
  have hRes : seedMasterResidual D P.fields.k a T p = 3*(P.fields.k p-monopoleD P p)/p.2^2*T p := by
    rw [seedMasterResidual, seedMasterCurrentScalar_flux_congr (T := T) hD, hW]
    ring
  rw [hRes]
  exact seedMasterCurrentScalar_sq_bound hZ _ _

/-- Dividing the curved monopole by `√ℏ` preserves the shifted potential
in the scalar current residual with centrifugal coefficient 2. -/
theorem seedMasterCurrentScalar_monopole_residual
    (P : SeedDiamondRawInputs e z τ b) (D T : QuotientPoint → ℝ) {p : QuotientPoint}
    (hD : D =ᶠ[𝓝 p] monopoleD P) (hT : ContDiffAt ℝ 2 T p)
    (hW : 2 * radialSliceDeriv (angularSliceDeriv T) p =
      radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv T q) p +
        seedMonopolePotential P p * T p)
    (M : ℝ) (hZ : |seedMonopolePotential P p+2*P.fields.k p/p.2^2| ≤ M) :
    let Y (q : QuotientPoint) := T q / Real.sqrt c.hbar
    ContDiffAt ℝ 2 Y p ∧ (seedMasterResidual D P.fields.k 2 Y p)^2 ≤
      32*M^2*((Y p)^2+(radialSliceDeriv Y p)^2) := by
  intro Y
  have hRes : seedMasterResidual D P.fields.k 2 T p =
      (seedMonopolePotential P p+2*P.fields.k p/p.2^2)*T p := by
    rw [seedMasterResidual, seedMasterCurrentScalar_flux_congr (T := T) hD, hW]
    ring
  have hScale : seedMasterResidual D P.fields.k 2 Y p =
      (seedMonopolePotential P p+2*P.fields.k p/p.2^2)*Y p := by
    dsimp only [Y]
    rw [seedMasterCurrentScalar_residual_div, hRes, mul_div_assoc]
  refine ⟨hT.div_const _,?_⟩
  rw [hScale]
  exact seedMasterCurrentScalar_sq_bound hZ (Y p) (radialSliceDeriv Y p)

/-- The vacuum scalar wave gives zero residual in the current, also after
rescaling by `√ℏ`. -/
theorem seedMasterCurrentScalar_vacuum_residual
    (P : SeedDiamondRawInputs e z τ b) (a : ℝ) (D T : QuotientPoint → ℝ) {p : QuotientPoint}
    (hD : D =ᶠ[𝓝 p] fun _ => 1) (hk : P.fields.k p = 1) (hT : ContDiffAt ℝ 2 T p)
    (hW : 2 * radialSliceDeriv (angularSliceDeriv T) p =
      radialSliceDeriv (radialSliceDeriv T) p - a*T p/p.2^2) (M : ℝ) :
    let Y (q : QuotientPoint) := T q / Real.sqrt c.hbar
    ContDiffAt ℝ 2 Y p ∧ (seedMasterResidual D P.fields.k a Y p)^2 ≤
      32*M^2*((Y p)^2+(radialSliceDeriv Y p)^2) := by
  intro Y
  have hFlux : radialSliceDeriv (fun q => D q * radialSliceDeriv T q) p =
      radialSliceDeriv (radialSliceDeriv T) p := by
    simpa only [one_mul] using seedMasterCurrentScalar_flux_congr (T := T) hD
  have hRes : seedMasterResidual D P.fields.k a T p = 0 := by
    rw [seedMasterResidual, hFlux, hW, hk]
    ring
  have hScale : seedMasterResidual D P.fields.k a Y p = 0 := by
    dsimp only [Y]
    rw [seedMasterCurrentScalar_residual_div, hRes, zero_div]
  refine ⟨hT.div_const _,?_⟩
  rw [hScale, zero_pow two_ne_zero]
  positivity

end QG.Scalar.Laboratory
