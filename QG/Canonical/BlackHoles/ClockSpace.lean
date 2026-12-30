import QG.Canonical.BlackHoles.ClockReadings
import QG.Spectral.Sectors

/-! A nonzero terminal resolution with one scalar fibre. Test the full multiplication rule
for every measurable clock set. -/

noncomputable section
open MeasureTheory Filter
open scoped Classical InnerProductSpace ENNReal
namespace QG.Canonical.BH.IdleLaw.Terminal
open QG.ScalarModel

variable (μ : Measure Mat3) [IsProbabilityMeasure μ]

def carrier : Hilbert where
  E := Lp ℂ 2 (terminalMeasure μ)
  separable := by
    let : MeasurableSpace.CountablyGenerated Mat3 :=
      inferInstanceAs (MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ))
    let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    unfold terminalMeasure
    infer_instance

def view : (carrier μ).E →L[ℂ] Lp ℂ 2 (terminalMeasure μ) := ContinuousLinearMap.id ℂ _

/-- The clock PVM is the first marginal of multiplication on the product. The spectral
extension gives the maximal domains of the unbounded operators. -/
theorem resolution :
    ∃ S : Spectral (carrier μ) Four, ∀ U, MeasurableSet U → ∀ v,
      ∀ᵐ p ∂terminalMeasure μ, view μ (S.P U v) p = if p.1 ∈ U then view μ v p else 0 := by
  let T : (carrier μ).E →ₗᵢ[ℂ] Lp ℂ 2 (terminalMeasure μ) := LinearIsometry.id
  apply QG.Spectral.continuousSpectral (H := carrier μ) T Prod.fst measurable_fst
  intro U hU v
  have h := (Lp.memLp (T v)).indicator (measurable_fst hU).nullMeasurableSet
  refine ⟨h.toLp _, ?_⟩
  filter_upwards [h.coeFn_toLp] with p hp
  simp only [Set.indicator, Set.mem_preimage] at hp
  exact hp

theorem occupied : ∃ v : (carrier μ).E, 0 < ‖view μ v‖ := by
  let A := Metric.ball (0 : Four) 1
  let W := A ×ˢ ((Set.univ : Set Mat3) ×ˢ ({(false, false)} : Set PartnerFrame.Signs))
  have hW : MeasurableSet W :=
    measurableSet_ball.prod (MeasurableSet.univ.prod (measurableSet_singleton _))
  have eq : terminalMeasure μ W = volume A := by
    simp [terminalMeasure, W, Measure.prod_prod]
  have hf : terminalMeasure μ W ≠ ∞ := by rw [eq]; exact measure_ball_ne_top
  have hp : 0 < terminalMeasure μ W := by
    rw [eq]
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one))
  refine ⟨indicatorConstLp 2 hW hf (1 : ℂ), ?_⟩
  change 0 < ‖indicatorConstLp 2 hW hf (1 : ℂ)‖
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  exact mul_pos (by simp) (Real.rpow_pos_of_pos (ENNReal.toReal_pos hp.ne' hf) _)

end QG.Canonical.BH.IdleLaw.Terminal
