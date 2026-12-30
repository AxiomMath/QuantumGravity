import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatTaylor

/-! The cut weight on the Fourier transform of a lowered, moment-free mode. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private lowerAll_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The cutoff is in energy and includes its upper endpoint. -/
def stationFlatLow (h R p : ℝ) : ℝ :=
  if h*p ≤ R then 1 + (Real.sqrt (h*p))⁻¹ else 0

theorem stationFlatLow_measurable (h R : ℝ) : Measurable (stationFlatLow h R) := by
  unfold stationFlatLow
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const

private theorem flatLow_factor {p h R : ℝ} (hh : 0 < h) (hp : 0 < p) (hCut : h*p ≤ R) :
    stationFlatLow h R p ^ 2 * (8*p/h) ≤ 16*(1+R)/h^2 := by
  rw [stationFlatLow, ite_eq_left hCut]
  calc
    _ ≤ 2*(1+(Real.sqrt (h*p))⁻¹ ^ 2) * (8*p/h) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [sq_nonneg (1-(Real.sqrt (h*p))⁻¹)]
    _ = 16*(1+h*p)/h^2 := by
      rw [inv_pow, Real.sq_sqrt (mul_nonneg hh.le hp.le)]
      field_simp
      ring
    _ ≤ _ := by gcongr

private theorem flatLow_radial {h R A : ℝ} {f : ℝ → ℝ} (hh : 0 < h) (hR : 0 < R)
    (hf : GramData f) (hA : ∀ p > 0, h*p ≤ R → ‖transform1 f (2*p)‖ ≤ A) :
    let D (p : ℝ) := stationFlatLow h R p ^ 2 * (8*p/h) * ‖transform1 f (2*p)‖^2
    IntegrableOn D (Ioi 0) ∧ (∫ p in Ioi (0 : ℝ), D p) ≤ R/h * (16*(1+R)/h^2 * A^2) := by
  intro D
  let U := 16*(1+R)/h^2 * A^2
  let G := (Ioc 0 (R/h)).indicator (fun _ : ℝ => U)
  have hG : IntegrableOn G (Ioi 0) := by
    have hc : IntegrableOn (fun _ : ℝ => U) (Ioc 0 (R/h)) :=
      continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact (hc.integrable_indicator measurableSet_Ioc).integrableOn
  have hD : Measurable D :=
    ((stationFlatLow_measurable h R).pow_const 2 |>.mul (by fun_prop)).mul
      (((transform1_of_integrable_continuous hf.integrable).comp
        (continuous_const.mul continuous_id)).norm.pow 2).measurable
  have hLe : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ)), ‖D p‖ ≤ G p := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with p hp
    have hp' := mem_Ioi.mp hp
    by_cases he : h*p ≤ R
    · have hmem : p ∈ Ioc 0 (R/h) := ⟨hp', (le_div_iff₀ hh).mpr ((mul_comm p h).trans_le he)⟩
      rw [show G p = U from indicator_of_mem hmem _, Real.norm_of_nonneg (show 0 ≤ D p by
        unfold D
        positivity)]
      exact mul_le_mul (flatLow_factor hh hp' he) (pow_le_pow_left₀ (norm_nonneg _) (hA p hp' he) 2)
        (sq_nonneg _) (by positivity)
    · have hmem : p ∉ Ioc 0 (R/h) := fun hp => he ((mul_comm h p).trans_le ((le_div_iff₀ hh).mp hp.2))
      simp [G, hmem, D, stationFlatLow, he]
  have hInt : IntegrableOn D (Ioi 0) := hG.mono' hD.aestronglyMeasurable hLe
  refine ⟨hInt, (integral_mono_ae hInt hG (hLe.mono fun p hp => (le_abs_self (D p)).trans hp)).trans_eq ?_⟩
  unfold G
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioc_of_le (div_pos hR hh).le, sub_zero, smul_eq_mul]

private theorem flatLow_cost {h B R A r G : ℝ} (hh : 0 < h) (hR : 0 < R)
    (hr : r^2 ≤ B * (8*B*G)) :
    h * (R/h * (16*(1+R)/h^2 * (A*r)^2)) ≤ (8*B/h*A*(1+R))^2 * (2*G) := by
  rw [mul_pow A]
  calc
    _ ≤ h * ((1+R)/h * (16*(1+R)/h^2 * (A^2 * r^2))) := by gcongr; linarith
    _ ≤ h * ((1+R)/h * (16*(1+R)/h^2 * (A^2 * (B * (8*B*G))))) := by gcongr
    _ = _ := by field_simp; ring

/-- One constant works for all angular degrees. The radial L¹ cost is
paid by the unlowered Gram norm, independently of the number of moments. -/
theorem stationFlatLow_radial (h B : ℝ) (hh : 0 < h) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {R : ℝ} {N : ℕ} {f : ℝ → ℝ} (l : ℕ), 0 < R → 0 < N →
      GramData f → (∀ r ≤ 0, f r = 0) → (∀ r > B, f r = 0) →
      (∀ n < N, (∫ r : ℝ, lowerAll l f r * r^n) = 0) →
      let U (p : ℝ) := stationFlatLow h R p ^ 2 * (8*p/h) * ‖transform1 (lowerAll l f) (2*p)‖^2
      IntegrableOn U (Ioi 0) ∧
        h * (∫ p in Ioi (0 : ℝ), U p) ≤ (D * (1+R)^6 / (N : ℝ)^5)^2 * (2 * (radialGram f f).re) := by
  obtain ⟨C,hC,hTaylor⟩ := stationFlatTaylor_bound
  let D := 8*B/h * (C * (1+2*B/h)^5)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro R N f l hR hN hf h₀ hTop hMom U
  let g := lowerAll l f
  let A := C * ((1+2*B/h)*(1+R))^5 / (N : ℝ)^5
  have hg := hf.lowerAll l
  obtain ⟨hg₀,hgTop⟩ := lowerAll_preserves_support l hB.le h₀ hTop
  have hA (p : ℝ) (hp : 0 < p) (he : h*p ≤ R) :
      ‖transform1 g (2*p)‖ ≤ A * ∫ r : ℝ, ‖g r‖ := by
    have hScale : 1 + B*|2*p| ≤ (1+2*B/h)*(1+R) := by
      rw [abs_of_pos (by positivity : 0 < 2*p)]
      calc
        _ ≤ 1 + B*(2*(R/h)) := by
          have hpR := (le_div_iff₀ hh).mpr ((mul_comm p h).trans_le he)
          gcongr
        _ ≤ _ := by
          field_simp
          nlinarith only [hB, mul_pos hh hR]
    apply (hTaylor hB hN hg hg₀ hgTop hMom (2*p)).trans
    unfold A
    have hi : 0 ≤ ∫ r : ℝ, ‖g r‖ := integral_nonneg fun _ => norm_nonneg _
    gcongr
  obtain ⟨hInt,hLe⟩ := flatLow_radial hh hR hg hA
  obtain ⟨hL₂,hL₁⟩ := stationFlat_lowerAll_poincare l hf hB h₀ hTop
  have hCost := flatLow_cost (A := A) hh hR (hL₁.trans (mul_le_mul_of_nonneg_left hL₂ hB.le))
  have hEq : 8*B/h*A*(1+R) = D * (1+R)^6 / (N : ℝ)^5 := by
    unfold A D
    rw [mul_pow, pow_succ (1+R) 5]
    ring
  rw [hEq] at hCost
  exact ⟨hInt,(mul_le_mul_of_nonneg_left hLe hh.le).trans hCost⟩

end QG.Scalar.Measurements.Stations
