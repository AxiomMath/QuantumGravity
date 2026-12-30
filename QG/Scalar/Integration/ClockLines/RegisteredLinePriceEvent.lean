import QG.Scalar.Fields.Energy.Traces.RegularForm

/-! A rounded-price core bound controls each price event on the form domain. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped ENNReal Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Fields
open private selectorPrice_measurable from QG.Scalar.Fields.Energy.Traces.RoundedPrice

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

/-- A lower price on the projected vector's rounded law gives a lower
regular-form bound, using the uniform rounded-price estimate on the core. -/
theorem linePriceEvent (d : Canonical.BH.Compression x J s) {K : ℝ} (hK : 0 < K)
    (bound : ∀ v, core x v →
      roundedPriceMoment d.guard.a (d.P v) ≤ ENNReal.ofReal (K * rawMean d.C v))
    (a : ℝ) (ha : 0 ≤ a) (v : x.H.E) (hv : v ∈ d.C.root.domain)
    (high : ∀ᵐ t ∂d.guard.a.law (d.P v), a ≤ t / selectorWeight t) :
    a * ‖d.P v‖ ^ 2 ≤ K * rawMean d.C v := by
  let A := d.guard.a
  let E := {t : ℝ | a ≤ t / selectorWeight t}
  have hE : MeasurableSet E := measurableSet_le measurable_const selectorPrice_measurable
  have hCore (u : x.H.E) (hu : core x u) : a * ‖A.P E (d.P u)‖ ^ 2 ≤ K * rawMean d.C u := by
    let μ := A.law (d.P u)
    let : IsFiniteMeasure μ := A.finite (d.P u)
    have hMean : 0 ≤ rawMean d.C u := integral_nonneg_of_ae (positiveAE d.form.1 u)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le hMean)).mp
    calc
      ENNReal.ofReal (a * ‖A.P E (d.P u)‖ ^ 2) = ∫⁻ _ in E, ENNReal.ofReal a ∂μ := by
        rw [← A.mass _ _ hE, ENNReal.ofReal_mul ha, ofReal_measureReal (measure_ne_top μ E),
          lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ t in E, ENNReal.ofReal (t / selectorWeight t) ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem hE).mono fun _ ht => ENNReal.ofReal_le_ofReal ht)
      _ ≤ roundedPriceMoment A (d.P u) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ _ := bound u hu
  have hMoment (z : d.C.root.domain) : rawMean d.C (z : x.H.E) = ‖d.C.root z‖ ^ 2 :=
    (rootMoment d.form.1 (show Graph d.C.root (z : x.H.E) (d.C.root z) from ⟨z.property, rfl⟩)).symm
  obtain ⟨u, hOnCore, hIn, hRoot⟩ := d.form.2.2.2.2 ⟨v, hv⟩
  have hProjection := ((A.P E).continuous.tendsto (d.P v)).comp ((d.P.continuous.tendsto v).comp hIn)
  have hLimit : a * ‖A.P E (d.P v)‖ ^ 2 ≤ K * ‖d.C.root ⟨v, hv⟩‖ ^ 2 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hProjection.norm.pow 2))
      (tendsto_const_nhds.mul (hRoot.norm.pow 2))
    exact Eventually.of_forall fun j => by
      change a * ‖A.P E (d.P (u j))‖ ^ 2 ≤ K * ‖d.C.root (u j)‖ ^ 2
      rw [← hMoment (u j)]
      exact hCore (u j) (hOnCore j)
  simpa only [projectionFixed A hE high, ← hMoment ⟨v, hv⟩] using hLimit

end QG.Scalar.Integration.RegisteredClockBlocks
