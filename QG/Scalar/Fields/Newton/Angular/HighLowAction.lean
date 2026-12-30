import QG.Scalar.Fields.Newton.Angular.HighLowMonomial
import QG.Scalar.Laboratory.Newton.Flow.NewtonActionTest

/-! The quadratic scaled estimates summed in the strong action. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open QG.Scalar.Laboratory Scattering
open private action_sum sum_hessian from QG.Scalar.Laboratory.Newton.Flow.NewtonActionTest

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The vacuum-subtracted free variation is quadratic in the mixed
field, uniformly in the positive rescaling of the free test. -/
theorem high_low_action {c : Constants} (B : StationaryEnergy c) :
    ∃ (a : FieldInput → ℝ) (K : ℝ), AnalyticAt ℝ a 0 ∧ 0 < K ∧
      (∃ ε > (0 : ℝ), ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
        a (coordinates 2 y, p) = B.A (coordinates 2 y, p)) ∧
      ∀ᶠ z in 𝓝 0, ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
        let V : FieldInput := (coordinates 2 v, 0)
        |fderiv ℝ a z V - fderiv ℝ (fderiv ℝ a) 0 z V| ≤
          K * ‖z‖ ^ 2 * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  choose a K ha hK hTerm using high_low_monomial c
  have h := eventually_all.mpr hTerm
  have hPos : 0 ≤ ∑ k, K k := Finset.sum_nonneg fun k _ => (hK k).le
  refine ⟨fun z => ∑ k, a k z, (∑ k, K k) + 1,
    Finset.analyticAt_fun_sum Finset.univ (fun k _ => ha k), by positivity,
    action_sum B a (h.mono fun z hz k => ⟨(hz k).1, (hz k).2.1⟩), ?_⟩
  obtain ⟨h₂, h₁⟩ := sum_hessian ha
  filter_upwards [h, h₁] with z hz hEq s hs v hv V
  rw [hEq, h₂]
  simp only [sum_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => (hz k).2.2 hs hv)).trans ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) (norm_nonneg _)

end QG.Scalar.Fields
