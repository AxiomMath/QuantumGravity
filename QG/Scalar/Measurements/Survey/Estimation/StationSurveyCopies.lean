import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-! Joint convergence of the independent calibration sample averages. -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Each setting keeps its own coordinate law. All averages use the same
prefix length, with simultaneous convergence over the finite setting set. -/
theorem stationSurveyCopies {ι : Type} [Finite ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hint : ∀ i, Integrable id (μ i)) :
    ∀ᵐ ω : ι × ℕ → ℝ ∂Measure.infinitePi (fun j : ι × ℕ => μ j.1),
      Tendsto (fun n : ℕ => fun i : ι => (∑ k ∈ Finset.range n, ω (i,k)) / n)
        atTop (𝓝 (fun i => ∫ x, x ∂μ i)) := by
  let ν := Measure.infinitePi (fun j : ι × ℕ => μ j.1)
  have independent : iIndepFun (fun (j : ι × ℕ) (ω : ι × ℕ → ℝ) => ω j) ν :=
    iIndepFun_infinitePi (P := fun j : ι × ℕ => μ j.1)
      (X := fun _ => id) (fun _ => measurable_id)
  have marginal (i : ι) (k : ℕ) : HasLaw (fun ω : ι × ℕ → ℝ => ω (i,k)) (μ i) ν :=
    (measurePreserving_eval_infinitePi (fun j : ι × ℕ => μ j.1) (i,k)).hasLaw
  have pointwise (i : ι) : ∀ᵐ ω : ι × ℕ → ℝ ∂ν,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, ω (i,k)) / n)
        atTop (𝓝 (∫ x, x ∂μ i)) := by
    have h := strong_law_ae_real (fun k (ω : ι × ℕ → ℝ) => ω (i,k))
      ((marginal i 0).integrable (hint i))
      (fun k l hkl => independent.indepFun (fun h => hkl (congrArg Prod.snd h)))
      (fun k => (marginal i k).identDistrib (marginal i 0))
    rw [(marginal i 0).integral_eq] at h
    exact h
  exact (ae_all_iff.mpr pointwise).mono fun _ h => tendsto_pi_nhds.mpr h

end QG.Scalar.Measurements.Stations
