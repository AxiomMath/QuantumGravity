import QG.Scalar.Integration.ClockLines.RegisteredLineAction
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFreeShift
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLineActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

/-! The centre shift of the positive stopped input before installation. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (ReleaseIndex TravelSplit travelChart)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.OccupiedLineActions (rowGuard)
open private pullCentre pullCentre_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierShift

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {K : Hilbert} {μ : Measure Front.Fine}
    (x : Realized c) (D : LineData x.H K μ) (s : Schedule) (j : ℕ)
    (R : Split x.H x.H x.H) (T : TravelSplit x j R) (put : Iso K x.H)
    (place : ∀ v, put (lineMate x put v) = x.θ.boundary.symmetry.mate (put v))

local notation "release" => (μ.prod (volume : Measure (ℝ × Space3)))

/-- Matching premodulation reads on the active rows transport the positive
stopped input by the physical right-factor translation. -/
theorem LineData.input_shift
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
    ∀ᵐ p : ReleaseIndex ∂release,
      D.input x s j R T.regroup put place true w p =
        R.right.pull (translate x Y)
          (D.input x s j R T.regroup put place true v (p.1, p.2.1, p.2.2 - Y)) := by
  have hPres := (pullCentre_preserving μ Y).quasiMeasurePreserving
  filter_upwards [D.input_ae x s j R T.regroup put place true w,
    hPres.ae (D.input_ae x s j R T.regroup put place true v), hbefore] with p hpLine hqLine hpBefore
  let q := pullCentre Y p
  have hGuard : rowGuard s j q ↔ rowGuard s j p := Iff.rfl
  have hFibre :
      lineFibre x R T.regroup D.raw p (D.coefficient w p) =
        R.right.pull (translate x Y) (lineFibre x R T.regroup D.raw q (D.coefficient v q)) := by
    change T.regroup (R.right.pull (D.raw p) (D.coefficient w p)) =
      R.right.pull (translate x Y) (T.regroup (R.right.pull (D.raw q) (D.coefficient v q)))
    by_cases hp : rowGuard s j p
    · have hq := hGuard.mpr hp
      exact QG.Scalar.Binding.OccupiedFreeShift.regroup_shift T hchart (hfree p hp) (hfree q hq)
        (hmod p hp) (hmod q hq) (hpBefore hp hq)
    · have hq := mt hGuard.mp hp
      rw [hzero p hp, hzero q hq]
      simp
  change D.input x s j R T.regroup put place true w p =
    R.right.pull (translate x Y) (D.input x s j R T.regroup put place true v q)
  simp only [ite_true] at hpLine hqLine
  rw [hpLine, hqLine, hFibre]
  simp only [q, pullCentre, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

end QG.Scalar.Integration.RegisteredClockBlocks
