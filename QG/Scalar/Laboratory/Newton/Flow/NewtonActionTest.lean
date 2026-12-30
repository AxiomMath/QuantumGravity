import QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialTest

/-! Sum the scaled rate estimates in the actual strong action. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open Scattering
open private fieldMonomial from QG.Scalar.Geometry.Dirichlet.ActionSlope
open private monomial_test from QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialTest

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem action_sum {c : Constants} (B : StationaryEnergy c)
    (a : RateIndex × RateIndex → FieldInput → ℝ)
    (h : ∀ᶠ z in 𝓝 0, ∀ k, Integrable (fieldMonomial c k z) ∧
      a k z = (∫ x, fieldMonomial c k z x)) :
    ∃ ε > (0 : ℝ), ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
      (∑ k, a k (coordinates 2 y, p)) = B.A (coordinates 2 y, p) := by
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min r (2 * B.radius),lt_min hr (mul_pos (by norm_num) B.positive),?_⟩
  intro y p hy hp
  let z : FieldInput := (coordinates 2 y,p)
  have hz : dist z 0 < r := by
    rw [dist_zero_right,Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hy 2)).trans
      (le_add_of_nonneg_right (norm_nonneg p))) (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt
      (hp.trans_le (min_le_left _ _))
  rw [B.action_integral y p hy (hp.trans_le (min_le_right _ _))]
  have sumEq : (∑ k, a k z) = ∫ x, ∑ k, fieldMonomial c k z x := by
    rw [integral_finsetSum _ fun k _ => (near hz k).1]
    exact Finset.sum_congr rfl fun k _ => (near hz k).2
  refine sumEq.trans (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr (fieldRate_ae c hy p)] with x hx
  rw [densityRatePair_expand,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [fieldMonomial,z,hx,fieldValues_eq_baseDensityValues c hy p x]

private theorem sum_hessian {ι : Type*} [Fintype ι] {a : ι → FieldInput → ℝ}
    (ha : ∀ i, AnalyticAt ℝ (a i) 0) :
    let A := fun z => ∑ i, a i z
    fderiv ℝ (fderiv ℝ A) 0 = ∑ i, fderiv ℝ (fderiv ℝ (a i)) 0 ∧
      ∀ᶠ z in 𝓝 0, fderiv ℝ A z = ∑ i, fderiv ℝ (a i) z := by
  intro A
  have eq : fderiv ℝ A =ᶠ[𝓝 0] fun z => ∑ i, fderiv ℝ (a i) z := by
    filter_upwards [eventually_all.mpr (fun i => (ha i).eventually_analyticAt)] with z hz
    exact fderiv_fun_sum (u := Finset.univ) fun i _ => (hz i).differentiableAt
  refine ⟨eq.fderiv_eq.trans ?_,eq⟩
  exact fderiv_fun_sum (u := Finset.univ) fun i _ => (ha i).fderiv.differentiableAt

/-- The free variation of the action, after subtracting its vacuum
linearization, is controlled on the entire mixed field neighborhood. -/
theorem newton_action_test {c : Constants} (B : StationaryEnergy c) :
    ∃ (a : FieldInput → ℝ) (K : ℝ), AnalyticAt ℝ a 0 ∧ 0 < K ∧
      (∃ ε > (0 : ℝ), ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε →
        a (coordinates 2 y,p) = B.A (coordinates 2 y,p)) ∧
      ∀ᶠ z in 𝓝 0, ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v),
        let V : FieldInput := (coordinates 2 v,0)
        |fderiv ℝ a z V - fderiv ℝ (fderiv ℝ a) 0 z V| ≤
          K * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  choose a K ha hK hTerm using monomial_test c
  have h := eventually_all.mpr hTerm
  have hPos : 0 ≤ ∑ k, K k := Finset.sum_nonneg fun k _ => (hK k).le
  refine ⟨fun z => ∑ k, a k z, (∑ k, K k) + 1,
    Finset.analyticAt_fun_sum Finset.univ (fun k _ => ha k), by positivity,
    action_sum B a (h.mono fun z hz k => ⟨(hz k).1,(hz k).2.1⟩),?_⟩
  obtain ⟨h₂,h₁⟩ := sum_hessian ha
  filter_upwards [h,h₁] with z hz hEq s hs v hv V
  rw [hEq,h₂]
  simp only [sum_apply,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun k _ => (hz k).2.2 hs hv)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end QG.Scalar.Laboratory
