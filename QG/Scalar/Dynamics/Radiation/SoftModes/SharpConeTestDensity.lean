import QG.Scalar.Dynamics.Radiation.Counting.ConeSpinRates

/-! Extend the integral identity from Schwartz spinors in the strong norm. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At each sufficiently small input, its integrated density is determined
by the integrable Schwartz spinors with the same other fields. -/
theorem cone_test_density {c : Constants} (A : ConeFrame c) :
    ∀ᶠ b : ConeInput in 𝓝 0, ∀ d : ℝ,
      (∀ f : SpinIndex → Test, let p : ConeInput := (b.1, fun r => includeScalar 2 (f r))
        Integrable (A.density p) → (∫ x, A.density p x) = d) →
      (∫ x, A.density b x) = d := by
  filter_upwards [A.integral.1.eventually_analyticAt, A.integral.2.eventually_nhds] with b hb hi
  intro d hTest
  let T (w : ConeSpin) : ConeInput := (b.1, w)
  let J (w : ConeSpin) : ℝ := ∫ x, A.density (T w) x
  have hT : Continuous T := continuous_const.prodMk continuous_id
  have hTlim : Tendsto T (𝓝 b.2) (𝓝 b) := hT.continuousAt.tendsto
  have hJ : Tendsto J (𝓝 b.2) (𝓝 (∫ x, A.density b x)) :=
    hb.continuousAt.tendsto.comp hTlim
  have hI : ∀ᶠ w in 𝓝 b.2, Integrable (A.density (T w)) := hTlim.eventually hi
  let embed (f : SpinIndex → Test) : ConeSpin := fun r => includeScalar 2 (f r)
  have hDense : DenseRange embed := DenseRange.piMap fun _ => dense_scalar 2
  have hClose : ∃ᶠ w in 𝓝 b.2, w ∈ Set.range embed :=
    mem_closure_iff_frequently.mp (hDense b.2)
  have hEq : ∃ᶠ w in 𝓝 b.2, J w = d := by
    refine (hClose.and_eventually hI).mono fun w ⟨hw, hwI⟩ => ?_
    obtain ⟨f, rfl⟩ := hw
    exact hTest f hwI
  exact tendsto_nhds_unique_of_frequently_eq hJ tendsto_const_nhds hEq

end QG.Scalar.Dynamics.Radiation
