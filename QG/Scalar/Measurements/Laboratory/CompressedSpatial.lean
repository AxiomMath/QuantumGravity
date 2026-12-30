import QG.Scalar.Measurements.Laboratory.CompressedSpectrum
import QG.Canonical.CellFrame
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCalculus

/-! Spatial equivariance for the compressed laboratory spectral cuts. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel
open QG.Scalar.Binding.BoundedBlockSpectrum
open Scattering.FittedRoundedSymmetry (boundedSpectrum_commutes_real)

set_option autoImplicit false

private theorem compressed_commute {H : Hilbert} (j : ℕ) {P A Q : Op H}
    (hP : Commute P Q) (hA : Commute A Q) : Commute (Lab.compressed j P A) Q :=
  ((Commute.one_left Q).smul_left (baseMass j)).add_left
    (((hP.mul_left hA).mul_left hP).smul_left (physicalS j)⁻¹)

/-- Each measurable cut of the compressed clock, restricted by the laboratory
projection, preserves the spatial momentum events, rest rotations, sign and mate. -/
theorem compressed_spatial {c : Constants} {x : Realized c} {j : ℕ} {P A : Op x.H}
    (hp : IsStarProjection P) (hA : IsSelfAdjoint A ∧ ‖A‖ ≤ physicalS j)
    (hP : Canonical.CellFrame.spatiallyEquivariant x P)
    (hs : Canonical.CellFrame.spatiallyEquivariant x A)
    {E : Set ℝ} (hE : MeasurableSet E) :
    let S := boundedSpectrum (Lab.compressed j P A) (compressed_sa hp hA)
    Canonical.CellFrame.spatiallyEquivariant x (S.P E * P) := by
  let K := Lab.compressed j P A
  let hK : IsSelfAdjoint K := compressed_sa hp hA
  let S := boundedSpectrum K hK
  change Canonical.CellFrame.spatiallyEquivariant x (S.P E * P)
  have hUnitary (U : Unitary x.H x.H) (hPU : Commute P (unitaryOp U))
      (hAU : Commute A (unitaryOp U)) : Commute (S.P E * P) (unitaryOp U) := by
    let J : x.H.E ≃ₗᵢ[ℝ] x.H.E :=
      { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }
    have hKJ : Function.Commute K J := fun v =>
      DFunLike.congr_fun (compressed_commute j hPU hAU).eq v
    have hS := boundedSpectrum_commutes_real J K hK hKJ hE
    exact (show Commute (S.P E) (unitaryOp U) from ContinuousLinearMap.ext hS).mul_left hPU
  refine ⟨?_, fun R hR => hUnitary _ (hP.2.1 R hR) (hs.2.1 R hR),
    hUnitary _ hP.2.2.1 hs.2.2.1, ?_⟩
  · intro U hU
    let V : Set Four := Prod.snd ⁻¹' U
    have hV : MeasurableSet V := measurable_snd hU
    let Q := x.F.charge.P V
    have hQ : IsStarProjection Q := by
      refine ⟨?_, x.F.charge.symm _ hV⟩
      change x.F.charge.P V * x.F.charge.P V = x.F.charge.P V
      rw [← x.F.charge.inter _ _ hV hV, Set.inter_self]
    exact (boundedSpectrum_commutes K hK Q hQ
      (compressed_commute j (hP.1 U hU) (hs.1 U hU)) hE).mul_left (hP.1 U hU)
  · let sym := x.θ.boundary.symmetry
    let J := QG.Scalar.Binding.RowMate.mateOp sym
    have hPJ : Function.Commute P J := hP.2.2.2
    have hAJ : Function.Commute A J := hs.2.2.2
    have hKJ : Function.Commute K J := by
      intro v
      change (baseMass j : ℂ) • J v + (((physicalS j)⁻¹ : ℝ) : ℂ) • P (A (P (J v))) =
        J ((baseMass j : ℂ) • v + (((physicalS j)⁻¹ : ℝ) : ℂ) • P (A (P v)))
      rw [hPJ v, hAJ (P v), hPJ (A (P v)), map_add]
      simp only [map_smulₛₗ, Complex.conj_ofReal]
    have hMate := boundedSpectrum_mate K hK J sym.involutive sym.anti hKJ hE
    exact hMate.comp_left hPJ

end QG.Scalar.Measurements.Laboratory
