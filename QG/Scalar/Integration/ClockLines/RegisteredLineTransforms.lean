import QG.Scalar.Integration.ClockLines.RegisteredLineTrim
import QG.Scalar.Integration.ClockLines.RegisteredLineModulation
import QG.Scalar.Integration.ClockLines.RegisteredLinePull
import QG.Scalar.Integration.ClockLines.RegisteredLineShift
import QG.Scalar.Integration.ClockLines.RegisteredLineFourier

/-! Apply the same installed-window formula to the actual guarded line
on the original block. The centre shift acts only on the travelling copy. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH ScalarModel.Null
open Canonical.ReleasedColumn (ReleaseIndex JointIndex TravelSplit travelChart)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {K : Hilbert} {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    (x : Realized c) (D : LineData x.H K μ) (s : Schedule) (j : ℕ)
    (R : Split x.H x.H x.H) (G : Iso x.H x.H) (put : Iso K x.H)
    (place : ∀ v, put (lineMate x put v) = x.θ.boundary.symmetry.mate (put v))
    (g : 𝓢(ℝ, ℝ)) (hg : (∫ z : ℝ, (g z)^2) = 1) (b : ℝ)
    (hF : D.fourier = signedLineFourier x μ g hg b)

local notation "tr" => D.transform x s j R G put place
local notation "op" => D.input x s j R G put place
local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "joint" => μ.prod (volume : Measure (ℝ × ℝ × Space3))
local notation "mate" => x.θ.boundary.symmetry.mate

include hF in
private theorem transform_eq (side : Bool) (v : K.E) :
    tr side v = signedLineFourier x μ g hg b side (op side v) := by
  rw [← hF]
  rfl

include hF in
theorem LineData.transform_mate (v : K.E) :
    ∀ᵐ p : JointIndex ∂joint, tr false v p =
      mate (tr true (lineMate x put v) (p.1,p.2.1,p.2.2.1,-p.2.2.2)) := by
  rw [transform_eq x D s j R G put place g hg b hF, transform_eq x D s j R G put place g hg b hF]
  exact signedLineFourier_mate x μ g hg b _ _
    (lineFlightInput_mate x μ K s j D.coefficient (lineMate x put) (lineFibre x R G D.raw)
      D.norm_le (lineMate_norm x put place) (lineFibre_norm_le x R G D.raw D.contract)
      (fun side => lineFlightCoefficients_measurable x R G D.raw μ D.contract D.measurable K s j side
        D.coefficient (lineMate x put)) v)

include hF in
theorem LineData.transform_action
    (U : Unitary x.H x.H) (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (hDyad : ∀ q, (T q).1.1 = q.1.1)
    (D₀ : Space3 ≃ₗᵢ[ℝ] Space3)
    (hPair : ∀ a z, U (R.pair a z) = R.pair (U a) (U z))
    (hRegroup : ∀ z, G (U z) = U (G z))
    (hRaw : ∀ᵐ p : ReleaseIndex ∂release, ∀ z,
      D.raw p (U z) = U (D.raw (T p.1, p.2.1, D₀ p.2.2) z))
    (v w : K.E)
    (hCoefficient : ∀ᵐ p : ReleaseIndex ∂release,
      D.coefficient w p = U (D.coefficient v (T p.1, p.2.1, D₀ p.2.2))) :
    ∀ᵐ p : JointIndex ∂joint,
      tr true w p = U (tr true v (T p.1,p.2.1,p.2.2.1,D₀ p.2.2.2)) := by
  rw [transform_eq x D s j R G put place g hg b hF, transform_eq x D s j R G put place g hg b hF]
  exact lineFourier_covariance x μ g b _ (signedLineFourier_compact x μ g hg b)
    T hT hDyad D₀ (unitaryOp U) _ _
    (D.input_action x s j R G put place U T hT D₀ hPair hRegroup hRaw v w hCoefficient)

include hF in
/-- On the travelling split the difference of the two physical free
phases gives the character times the full right-leg translation. -/
theorem LineData.transform_shift (T : TravelSplit x j R)
    (free : ReleaseIndex → Unitary x.H x.H) (before : ReleaseIndex → Op x.H)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k))
    (hfree : ∀ p, rowGuard s j p → ∀ z, freePhase x (r j) p.2.1 p.2.2 z (free p z))
    (hmod : ∀ p, rowGuard s j p → T.modulates (free p) (before p) (D.raw p))
    (hzero : ∀ p, ¬ rowGuard s j p → D.raw p = 0)
    (v w : K.E) (Y : Space3)
    (hbefore : ∀ᵐ p : ReleaseIndex ∂release,
      let q : ReleaseIndex := (p.1, p.2.1, p.2.2 - Y)
      rowGuard s j p → rowGuard s j q →
        R.right.pull (before p) (D.coefficient w p) =
          R.right.pull (before q) (D.coefficient v q)) :
    ∀ᵐ p : JointIndex ∂joint,
      D.transform x s j R T.regroup put place true w p = cis (-⟪Y,p.2.2.2⟫_ℝ) •
        R.right.pull (translate x Y) (D.transform x s j R T.regroup put place true v p) := by
  rw [transform_eq x D s j R T.regroup put place g hg b hF,
    transform_eq x D s j R T.regroup put place g hg b hF]
  exact lineFourier_shift x μ g b _ (signedLineFourier_compact x μ g hg b) Y
    (R.right.pull (translate x Y)) _ _
    (D.input_shift x s j R T put place free before hchart hfree hmod hzero v w Y hbefore)

end QG.Scalar.Integration.RegisteredClockBlocks
