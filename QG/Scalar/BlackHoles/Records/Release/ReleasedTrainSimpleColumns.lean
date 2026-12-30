import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainNativeDensity
import QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Measurable finite-valued comparisons with Schwartz values on the
travelling factor. The measure may have infinite total mass. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal Topology
open QG.ScalarModel QG.Boson QG.Oscillator QG.Witness

namespace QG.Scalar.Records

open private ofReal_norm_sq_L2 from QG.Scalar.BlackHoles.Records.Release.ReleasedArrivalComparison

/-- Finite travelling Schwartz comparisons on the actual split. The
dimension and white basis belong to each value in this set. -/
def releaseSchwartzColumns {A H K : Hilbert} (P : Split A H K) (S : Sectors H) :
    Set K.E :=
  {v | ∃ (b : WhiteBasis) (n k : ℕ) (w : Fin k → A.E)
    (g : Fin k → SchwartzMap (Coord n) ℂ),
      v = ∑ j, P.pair (w j) (ordinaryReceiptSchwartzChart S b (g j))}

private theorem releaseSchwartzColumns_zero {A H K : Hilbert}
    (P : Split A H K) (S : Sectors H) : 0 ∈ releaseSchwartzColumns P S := by
  obtain ⟨b, n, _, k, w, g, _, _⟩ :=
    releasedTrain_exists_bare_schwartz_comparison P S 0 zero_amplitude 0 (by norm_num : 0 < (1 : ℝ))
  exact ⟨b, n, 0, Fin.elim0, Fin.elim0, by simp⟩

private theorem releaseSchwartzColumns_dense {A H K : Hilbert}
    (P : Split A H K) (S : Sectors H) : Dense (releaseSchwartzColumns P S) := by
  intro bare
  apply Metric.mem_closure_iff.mpr
  intro η hη
  obtain ⟨b, n, _, k, w, g, _, he⟩ :=
    releasedTrain_exists_bare_schwartz_comparison P S 0 zero_amplitude bare hη
  exact ⟨_, ⟨b, n, k, w, g, rfl⟩, by rwa [dist_eq_norm]⟩

private theorem release_norm_sq_sub_toLp {K : Hilbert} {Z : Type} [MeasurableSpace Z]
    {μ : Measure Z} {v w : Z → K.E} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    ENNReal.ofReal (‖hv.toLp v - hw.toLp w‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖v z - w z‖ ^ 2) ∂μ := by
  rw [ofReal_norm_sq_L2]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (hv.toLp v) (hw.toLp w), hv.coeFn_toLp, hw.coeFn_toLp]
    with z hSub hV hW
  rw [hSub, Pi.sub_apply, hV, hW]

/-- A square-integrable bare section admits measurable simple approximations
whose values are finite travelling Schwartz comparisons. The sequence
converges in the original Hilbert L² norm, and its integrated squared
pointwise errors tend to zero. -/
theorem releasedTrain_exists_measurable_bare_comparison {A H K : Hilbert} {Z : Type}
    [MeasurableSpace Z] (μ : Measure Z) (P : Split A H K) (S : Sectors H)
    (bare : Z → K.E) (hBare : MemLp bare 2 μ) :
    ∃ (g : ℕ → SimpleFunc Z K.E) (hg : ∀ n, MemLp (g n) 2 μ),
      (∀ n z, g n z ∈ releaseSchwartzColumns P S) ∧
      Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hBare.toLp bare)) ∧
      Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (‖g n z - bare z‖ ^ 2) ∂μ) atTop (𝓝 0) := by
  borelize K.E
  let v := hBare.aestronglyMeasurable.mk bare
  have hV : MemLp v 2 μ := hBare.ae_eq hBare.aestronglyMeasurable.ae_eq_mk
  have hMeas : Measurable v := hBare.aestronglyMeasurable.measurable_mk
  let C := releaseSchwartzColumns P S
  have hz : (0 : K.E) ∈ C := releaseSchwartzColumns_zero P S
  let g := fun n => SimpleFunc.approxOn v hMeas C 0 hz n
  let hg : ∀ n, MemLp (g n) 2 μ := fun n => SimpleFunc.memLp_approxOn hMeas hV hz MemLp.zero n
  have hLimit : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hBare.toLp bare)) := by
    rw [show hBare.toLp bare = hV.toLp v from
      MemLp.toLp_congr _ _ hBare.aestronglyMeasurable.ae_eq_mk]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n z => g n z) hg v hV).mpr
    exact SimpleFunc.tendsto_approxOn_Lp_eLpNorm hMeas hz (by simp)
      (ae_of_all _ fun z => releaseSchwartzColumns_dense P S (v z))
      (by simpa using hV.eLpNorm_lt_top)
  refine ⟨g, hg, fun n z => SimpleFunc.approxOn_mem hMeas hz n z, hLimit, ?_⟩
  have hDiff : Tendsto (fun n => (hg n).toLp (g n) - hBare.toLp bare) atTop (𝓝 0) := by
    simpa only [sub_self] using hLimit.sub (tendsto_const_nhds (x := hBare.toLp bare))
  have hSq := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hDiff.norm.pow 2)
  simpa only [Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero,
    release_norm_sq_sub_toLp] using hSq

end QG.Scalar.Records
