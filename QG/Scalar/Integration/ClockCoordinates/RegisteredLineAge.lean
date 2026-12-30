import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRowClosure

/-! Position cuts on the original release coefficient from its joined-pair read. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable (Z : RegisteredClockBlocks) (j : ℕ) (μ : Measure Front.Fine)

local notation "release" => (μ.prod (volume : Measure (ℝ × Space3)))

/-- The positive release coefficient sends a clock position cut to the
indicator at the corresponding scaled age on the original measure. -/
theorem lineCoefficient_position [IsFiniteMeasure μ]
    (D : (Z.H j).E →L[ℂ] Lp completedHilbert.E 2 release)
    (f : completedHilbert.E → ReleaseIndex → completedHilbert.E)
    (hPair : ∀ u a, ∀ᵐ p : ReleaseIndex ∂release,
      D ((Z.join j).pair u a) p = Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p)
    (U : Set ℝ) (hU : MeasurableSet U) (v : (Z.H j).E) :
    ∀ᵐ p : ReleaseIndex ∂release,
      D ((Z.join j).right.pull (Z.line.X.P U) v) p =
        if clockSpeed Z.s j * p.2.1 ∈ U then D v p else 0 := by
  have hSpeed : clockSpeed Z.s j ≠ 0 := by
    unfold clockSpeed gain r
    positivity
  have hAge : Measure.QuasiMeasurePreserving (fun p : ReleaseIndex => p.2.1) release volume :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Space3))).comp
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := (volume : Measure (ℝ × Space3))))
  have hScale : Measure.QuasiMeasurePreserving
      (fun p : ReleaseIndex => clockSpeed Z.s j * p.2.1) release volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hSpeed).comp hAge
  let S := (fun p : ReleaseIndex => clockSpeed Z.s j * p.2.1) ⁻¹' U
  have hS : MeasurableSet S := hScale.measurable hU
  have hCut : D.comp ((Z.join j).right.pull (Z.line.X.P U)) = (mask hS).comp D := by
    apply ContinuousLinearMap.ext_on (Z.join j).full
    rintro _ ⟨u, a, rfl⟩
    change D ((Z.join j).right.pull (Z.line.X.P U) ((Z.join j).pair u a)) =
      mask hS (D ((Z.join j).pair u a))
    rw [(Z.join j).second]
    apply Lp.ext
    filter_upwards [hPair u (Z.line.X.P U a), hPair u a,
      mask_ae hS (D ((Z.join j).pair u a)), hScale.ae (Z.line.position U hU a)]
      with p hProjected hOriginal hMask hPosition
    rw [hProjected, hPosition, hMask]
    by_cases hp : clockSpeed Z.s j * p.2.1 ∈ U
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ S from hp), hOriginal]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ S from hp), zero_smul]
  have hv : D ((Z.join j).right.pull (Z.line.X.P U) v) = mask hS (D v) :=
    DFunLike.congr_fun hCut v
  rw [hv]
  filter_upwards [mask_ae hS (D v)] with p hp
  rw [hp]
  by_cases hm : clockSpeed Z.s j * p.2.1 ∈ U
  · rw [indicator_of_mem (show p ∈ S from hm), ite_eq_left hm]
  · rw [indicator_of_notMem (show p ∉ S from hm), ite_eq_right hm]

end QG.Scalar.Integration.RegisteredClockBlocks
