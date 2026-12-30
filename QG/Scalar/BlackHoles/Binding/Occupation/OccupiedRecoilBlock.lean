import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStoppedShift
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRecoilCharacter
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSeparation

/-! On the original stopped input the phases agree. The centre translation gives the same
recoil character as the spectral momentum sum. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn (Placement travelChart)
open QG.Canonical.SpatialInput (translate)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedRecoilBlock

open OccupiedStopped (StoppedRows CoefficientsMeasurable)
open OccupiedStoppedShift (BeforeModulationShift StoppedModulation)
open OccupiedFourier (signedTransform Carrier JointMeasure)
open private plateau_outer from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSeparation

theorem eventually_chart (c : Constants) :
    ∀ᶠ j : ℕ in atTop, ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k) := by
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (QG.Scalar.Barriers.aperture_growth_pow_small 16
    (c := 1 / 4) (by norm_num) (ε := 1 / 8) (by norm_num))] with j hj
  have hr : 0 < r j := by unfold r; positivity
  have ha : active (r j) j := ⟨by linarith only [hr], by linarith only [hr]⟩
  exact fun _ hk => plateau_outer hr ha (by linarith only [hj]) hk

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)

local notation "P" => (I.released.placement (r j))

/-- The positive signed Fourier transform on the actual input from the
adjoint of the clock put after binding and placement. -/
def analysis : x.H.E →L[ℂ] Carrier I j :=
  (signedTransform I j rows hj hr hm true).comp
    ((B.clock.put j).toContinuousLinearMap.adjoint.comp
      ((unitaryOp f.placement).comp (unitaryOp f.binding)))

/-- Compute the character on the positive clock branch directly from
the stopped line, before imposing the momentum PVM law. -/
theorem covariance
    (hmod : StoppedModulation I rows j hr)
    (hchart : ∀ k ∈ travelChart c j, outerBand (r j) (frequency c k))
    (v : x.H.E) (Y : Space3) (hbefore : BeforeModulationShift I rows j hj hr v Y) :
    ∀ᵐ p ∂JointMeasure I j,
      analysis I rows j hj hr hm (translate x Y v) p =
        cis (-⟪Y, p.2.2.2⟫_ℝ) •
          (P).residual.right.pull (translate x Y) (analysis I rows j hj hr hm v p) :=
  OccupiedStoppedShift.signedTransform_shift I rows j hj hr hm hmod hchart v Y hbefore

end QG.Scalar.Binding.OccupiedRecoilBlock
