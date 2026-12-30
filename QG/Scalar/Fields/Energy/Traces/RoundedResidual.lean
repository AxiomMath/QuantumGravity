import QG.Scalar.Fields.Operators.SpectralRows
import QG.Recognition.JointDomains
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Bounded spectral rows of the positive defect of a supported contraction. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Recognition

variable {H : Hilbert}

/-- The positive square root of the contraction defect on the initial projection. -/
def roundedResidual (P T : Op H) : Op H := CFC.sqrt (P - T.adjoint * T)

theorem roundedResidual_nonnegative (P T : Op H) :
    0 ≤ roundedResidual P T :=
  CFC.sqrt_nonneg _

theorem roundedResidual_sq (P T : Op H) (hle : T.adjoint * T ≤ P) :
    roundedResidual P T * roundedResidual P T = P - T.adjoint * T :=
  CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hle)

theorem roundedResidual_norm_sq (P T : Op H) (hP : IsSelfAdjoint P)
    (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P) (v : H.E) :
    ‖roundedResidual P T v‖ ^ 2 = ‖P v‖ ^ 2 - ‖T v‖ ^ 2 := by
  let L := roundedResidual P T
  have hL : IsSelfAdjoint L := (roundedResidual_nonnegative P T).isSelfAdjoint
  have hLv : L (L v) = P v - T.adjoint (T v) :=
    DFunLike.congr_fun (roundedResidual_sq P T hle) v
  have hPform : ⟪v, P v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
    rw [← P.adjoint_inner_right, hP.adjoint_eq, show P (P v) = P v from DFunLike.congr_fun hPP v]
  have he : ⟪L v, L v⟫_ℂ = ⟪P v, P v⟫_ℂ - ⟪T v, T v⟫_ℂ := by
    rw [← L.adjoint_inner_right, hL.adjoint_eq, hLv, inner_sub_right, hPform, T.adjoint_inner_right]
  have hn (w : H.E) : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  simpa only [Complex.sub_re, hn] using congrArg Complex.re he

/-- The residual has both its input and output on the initial projection. -/
theorem roundedResidual_projection (P T : Op H) (hP : IsSelfAdjoint P)
    (hPP : IsIdempotentElem P) (hTP : T * P = T) (hle : T.adjoint * T ≤ P) :
    roundedResidual P T * P = roundedResidual P T ∧
      P * roundedResidual P T = roundedResidual P T := by
  let L := roundedResidual P T
  have hLP : L * P = L := by
    apply ContinuousLinearMap.ext
    intro v
    change L (P v) = L v
    have hp : P (P v - v) = 0 := by
      rw [map_sub, show P (P v) = P v from DFunLike.congr_fun hPP v, sub_self]
    have ht : T (P v - v) = 0 := by
      rw [map_sub, show T (P v) = T v from DFunLike.congr_fun hTP v, sub_self]
    have hn : ‖L (P v - v)‖ ^ 2 = 0 := by
      change ‖roundedResidual P T (P v - v)‖ ^ 2 = _
      rw [roundedResidual_norm_sq P T hP hPP hle, hp, ht, norm_zero, sub_self]
    have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
  have hL : IsSelfAdjoint L := (roundedResidual_nonnegative P T).isSelfAdjoint
  refine ⟨hLP, ?_⟩
  simpa only [star_mul, hP.star_eq, hL.star_eq] using congrArg star hLP

/-- A self-adjoint operator commuting with the inputs commutes with the residual. -/
theorem roundedResidual_commute (P T D : Op H) (hD : IsSelfAdjoint D)
    (hDP : Commute D P) (hDT : Commute D T) :
    Commute D (roundedResidual P T) := by
  have hDTa : Commute D T.adjoint := by
    simpa only [hD.star_eq, ContinuousLinearMap.star_eq_adjoint] using hDT.star_star
  rw [roundedResidual, CFC.sqrt_eq_cfc]
  exact ((hDP.sub_right (hDTa.mul_right hDT)).symm.cfc_nnreal NNReal.sqrt).symm

theorem roundedResidual_event_commute (A : Spectrum H) (P T : Op H)
    (hP : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hT : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s))
    (s : Set ℝ) (hs : MeasurableSet s) : Commute (roundedResidual P T) (A.P s) :=
  (roundedResidual_commute P T (A.P s) (A.symm s hs) (hP s hs).symm (hT s hs).symm).symm

theorem roundedResidual_row_commute (A : Spectrum H) (P T : Op H)
    (hP : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hT : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s))
    (j : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    Commute (spectralRootRow A j * roundedResidual P T) (A.P s) := by
  have hrow := spectralRootRow_commute A (A.P s)
    (fun t ht => projectionsCommute A hs ht) j
  exact (hrow.mul_right (roundedResidual_event_commute A P T hP hT s hs).symm).symm

theorem roundedResidual_row_projection (A : Spectrum H) (P T : Op H) (hP : IsSelfAdjoint P)
    (hPP : IsIdempotentElem P) (hTP : T * P = T) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s)) (j : ℕ) :
    let U := spectralRootRow A j * roundedResidual P T
    U * P = U ∧ P * U = U := by
  obtain ⟨hr, hl⟩ := roundedResidual_projection P T hP hPP hTP hle
  have hp := spectralRootRow_commute A P hPevent j
  dsimp only
  exact ⟨by rw [mul_assoc, hr], by rw [← mul_assoc, hp.eq, mul_assoc, hl]⟩

theorem roundedResidual_row_norm_sq (A : Spectrum H) (P T : Op H) (hP : IsSelfAdjoint P)
    (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) (j : ℕ) (v : H.E) :
    ‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2 =
      ‖spectralRootRow A j (P v)‖ ^ 2 - ‖spectralRootRow A j (T v)‖ ^ 2 := by
  let R := spectralRootRow A j
  let L := roundedResidual P T
  have hL : L (R v) = R (L v) := DFunLike.congr_fun
    (spectralRootRow_commute A L (roundedResidual_event_commute A P T hPevent hTevent) j).eq v
  have hProw : P (R v) = R (P v) := DFunLike.congr_fun
    (spectralRootRow_commute A P hPevent j).eq v
  have hTrow : T (R v) = R (T v) := DFunLike.congr_fun
    (spectralRootRow_commute A T hTevent j).eq v
  have he := roundedResidual_norm_sq P T hP hPP hle (R v)
  change ‖L (R v)‖ ^ 2 = _ at he
  rw [hL, hProw, hTrow] at he
  exact he

/-- On the common form domain the residual rows sum to the exact energy defect. -/
theorem roundedResidual_row_mean (A : Spectrum H) (hA : A.nonnegative)
    (P T : Op H) (hP : IsSelfAdjoint P) (hPP : IsIdempotentElem P) (hle : T.adjoint * T ≤ P)
    (hPevent : ∀ s : Set ℝ, MeasurableSet s → Commute P (A.P s))
    (hTevent : ∀ s : Set ℝ, MeasurableSet s → Commute T (A.P s)) {v : H.E}
    (hvP : P v ∈ A.root.domain) (hvT : T v ∈ A.root.domain) :
    HasSum (fun j => ‖(spectralRootRow A j * roundedResidual P T) v‖ ^ 2)
      (rawMean A (P v) - rawMean A (T v)) := by
  simpa only [roundedResidual_row_norm_sq A P T hP hPP hle hPevent hTevent] using
    (spectralRootRow_mean A hA hvP).sub (spectralRootRow_mean A hA hvT)

end QG.Scalar.Fields
