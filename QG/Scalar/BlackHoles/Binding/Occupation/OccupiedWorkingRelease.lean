import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartActual
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedSeparation
import QG.Scalar.BlackHoles.Binding.Occupation.NativePreplacement
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFormula
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedStopped
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedTrim

/-! Assemble the occupied working release from the physical chart and stopped line. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.MovingProduct (Old WorkingRelease)
open QG.Canonical.ReleasedColumn (atAge)
open scoped Classical

namespace QG.Scalar.Binding.OccupiedWorkingRelease

open GlobalTableSpectrum (floor)
open OccupiedAnalysis (Ordered)
open OccupiedStopped (StoppedRows CoefficientsMeasurable)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    (I : Canonical.BH.Inputs B)
    (common : ∀ R, (I.released.placement R).labelMeasure =
      (I.released.placement (r 0)).labelMeasure)
    (σ : ℕ → ℝ → ℝ → Measure NativeAmbient.Row)
    (hσ : ∀ j b z, NativeAmbient.Eligible B j b z → SFinite (σ j b z))
    (hplacement : (I.released.placement (r 0)).labelMeasure =
      NativePreplacement.measure I.read σ hσ)

include common hplacement in
private theorem finiteLabels (R : ℝ) : IsFiniteMeasure (I.released.placement R).labelMeasure := by
  rw [common R, hplacement]
  exact NativePreplacement.finite I.read σ hσ

include common hplacement in
private theorem sfiniteLabels : ∀ j, SFinite (I.released.placement (r j)).labelMeasure := by
  intro j
  let _ := finiteLabels I common σ hσ hplacement (r j)
  infer_instance

variable {n : ℕ} (G : Ordered x.H (I.released.placement (r 0)).labelMeasure n)
    {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    (D : OccupiedReserve x p n C τ) (K : FixedCompression.Completion D.fixed f)
    (hC : 0 < C) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 2048))
    {Q : ℕ → Op x.H} {O : Canonical.LateRanges.OldImage (FixedCompression.assignment D.fixed K) Q}
    (L : Old O (OccupiedReserve.product D K hC hτ) B.clock)

local notation "ready" => OccupiedSeparation.Ready B.prices.edge
local notation "P[" R "]" => (I.released.placement R)
local notation "A₀" => OccupiedReserve.product D K hC hτ

/-- The working release on the common physical placement. Compare the
two Fourier reads as label-frequency sections at almost every (d,P). -/
def workingRelease
    (rows : StoppedRows I)
    (hm : ∀ j hj hr side, CoefficientsMeasurable I rows j hj hr side)
    (hL :
      letI := sfiniteLabels I common σ hσ hplacement
      ∀ a u, L.analyse a u =
        D.fromState K hC hτ a
          (OccupiedAnalysis.analyse I common G b rows hm a u))
    (hfloor : 5 * ((floor n : ℝ) + 1 / 2) ^ 4 ≤ r B.clock.s.floor)
    (hmodulation : ∀ j (hr : 0 < r j) q X
      (hl : Canonical.BH.valid B.clock.s (atAge q 0 0 X)),
      (atAge q 0 0 X).1 = j → ∀ u,
      let E := P[r j]
      let G := rows j hr q X hl
      let ports := I.released.incident.toPorts X
      (E.travel j).modulates (G.free u) (G.stoppedBeforeModulation ports u) (G.stopped ports u))
    (hw : ∀ R > (0 : ℝ), P[R].working = OccupiedWorking.reserveWorking D R (ready R) true)
    (hradius : ∀ R > (0 : ℝ), P[R].shear = b.b)
    (hread : ∀ R > (0 : ℝ), ∀ (side : Bool) (v : x.H.E),
      letI := finiteLabels I common σ hσ hplacement R
      (if side then P[R].output else P[R].reflected).read
        (OccupiedWorking.reserveWorking D R (ready R) side v) =ᵐ[OccupiedOutput.joint P[R].labelMeasure]
        OccupiedChartSum.chart D P[R].labelMeasure P[R].residual
          (OccupiedChartActual.atRadius I common G R) R (ready R) side v) :
    WorkingRelease A₀ O L I := by
  letI := sfiniteLabels I common σ hσ hplacement
  refine
    { labelSFinite := fun R _ => by
        let _ := finiteLabels I common σ hσ hplacement R
        infer_instance
      coordinate := fun R hR => ?_
      validLabels := ?_
      stoppedRows := rows
      stoppedModulation := hmodulation
      trim := OccupiedTrim.w B.clock.s
      trimSupport := fun j => subset_closure.trans (OccupiedTrim.w_support B.clock.s j)
      trimPlateau := fun j _ hu => OccupiedTrim.w_plateau B.clock.s j hu
      trimBound := OccupiedTrim.w_range B.clock.s
      smoothTrim := OccupiedTrim.w_smooth B.clock.s
      trimDerivative := ?_
      travelCut := OccupiedTravel.cut x
      travelWave := OccupiedTravel.wave x
      lineInput := fun j hj hr side => OccupiedStopped.lineInput I rows j hj hr side (hm j hj hr side)
      lineCoefficients := fun j hj hr side =>
        OccupiedStopped.lineCoefficients I rows j hj hr side (hm j hj hr side)
      oldFourier := ?_ }
  · letI := finiteLabels I common σ hσ hplacement R
    exact OccupiedChartActual.releaseCoordinates I common G D K hC hτ R (ready R)
      (hw R hR) (hradius R hR) (hread R hR)
  · have hanchor := NativePreplacement.placement_anchor_dominated σ hσ I hplacement
    filter_upwards [eventually_ge_atTop (max B.clock.s.floor 10)] with j hj
    have hguard := NativeWindow.guard I (NativeAmbient.ambient B σ hσ) common hanchor j
      ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
    filter_upwards [hguard] with q hq hqj X
    exact (hq hqj X).1
  · obtain ⟨A, hA, hbound⟩ := OccupiedTrim.w_deriv_uniform
    refine ⟨A + 1, by positivity, ?_⟩
    filter_upwards [hbound B.clock.s] with j hj
    intro u
    have hd := mul_pos (OccupiedAnalysis.positive j) ((B.clock.s.slow B.clock.s.h (by simp)).2.2 j)
    exact (hj u).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le)
  · intro j hj hr side v
    let u := (B.clock.put j).toContinuousLinearMap.adjoint (f.placement (f.binding (Q j v)))
    exact OccupiedFormula.reserve_iterated I common G D K hC hτ L rows hm hL hfloor j hj hr side u

end QG.Scalar.Binding.OccupiedWorkingRelease
