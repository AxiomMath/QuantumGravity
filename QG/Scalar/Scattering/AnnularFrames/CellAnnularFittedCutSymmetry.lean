import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection
import QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry

/-! Symmetry of the original fitted source cut, including all four restrictions. -/

noncomputable section

open Set MeasureTheory QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock
open private fittedEnergy_rotate shellSetProjection_rotations shellSetProjection_sign shellSetProjection_mate
  from QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
open private fittedSourceRegion_measurable fittedSourceRegion_perm fittedSourceCut_commutes_spatial
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedSourceProjection

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
    {d : Design c M} {V : CellReserve.Data x M ϑ} (F : Fit d V)

private theorem mass_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    invariantMass (freeTotal c.hbar (R ∘ k)) = invariantMass (freeTotal c.hbar k) := by
  have ht : (freeTotal c.hbar (R ∘ k)).1 = (freeTotal c.hbar k).1 := by
    simp only [Boson.freeTotal_time, Function.comp_apply, R.norm_map]
  have hs : (freeTotal c.hbar (R ∘ k)).2 = R (freeTotal c.hbar k).2 := by
    simp only [Boson.freeTotal_space, Function.comp_apply, map_sum, map_smul]
  simp only [invariantMass, minkowski, ht, hs, real_inner_self_eq_norm_sq, R.norm_map]

private theorem fittedSourceRegion_rotate (massFloor high : ℝ) (j : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    R ∘ k ∈ fittedSourceRegion F massFloor high j n ↔
      k ∈ fittedSourceRegion F massFloor high j n := by
  simp only [fittedSourceRegion, Set.mem_ofPred_eq, fittedRegion_rotate d V F.region,
    massEvent, mass_rotate, fittedEnergy_rotate]

/-- The exact physical fitted source mask commutes with spatial windows,
proper rotations, scalar sign and returning conjugation. -/
theorem fittedSourceCut_equivariant (massFloor high : ℝ) (j : ℕ) :
    spatiallyEquivariant x (fittedSourceCut F massFloor high j) := by
  let S := fittedSourceRegion F massFloor high j
  let hS := fittedSourceRegion_measurable F massFloor high j
  let hσ := fittedSourceRegion_perm F massFloor high j
  refine ⟨fittedSourceCut_commutes_spatial F massFloor high j, ?_, ?_, ?_⟩
  · intro A hA
    exact shellSetProjection_rotations S hS hσ A hA (fun _ k =>
      fittedSourceRegion_rotate F massFloor high j (vacancyLorentzRotation A hA).val.symm k)
  · exact shellSetProjection_sign S hS hσ
  · exact shellSetProjection_mate S hS hσ (fun _ k =>
      fittedSourceRegion_rotate F massFloor high j (LinearIsometryEquiv.neg ℝ) k)

end QG.Scalar.Scattering.AnnularFrame
