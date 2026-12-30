import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHalfEnergy
import QG.Scalar.Measurements.NullFaces.Flux.FaceProfileDomain

/-! Radial Hardy estimate on the closed affine segment, including both endpoints. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open QG.ScalarModel.Null QG.Scalar.Laboratory
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Interval


set_option autoImplicit false

variable {B : ℝ} {f : ℝ → ℝ}

private theorem regularized_quotient_le (hb : 0 < B)
    (hf : AbsolutelyContinuousOnInterval f 0 B) (h₀ : f 0 = 0)
    (hd : IntegrableOn (fun t => (deriv f t)^2) (Ioo 0 B)) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((f t / (t+a))^2)) ≤
      4 * ∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv f t)^2) := by
  let H := fun t => f t ^ 2 / (t+a)
  have hne (t : ℝ) (ht : t ∈ uIcc 0 B) : t+a ≠ 0 := by
    rw [uIcc_of_le hb.le] at ht
    exact (add_pos_of_nonneg_of_pos ht.1 ha).ne'
  have hAC : AbsolutelyContinuousOnInterval H 0 B := by
    have hI : ContDiffOn ℝ 1 (fun t => (t+a)⁻¹) (uIcc 0 B) :=
      (contDiffOn_id.add contDiffOn_const).inv hne
    simpa only [H, pow_two, div_eq_mul_inv] using
      (hf.fun_mul hf).fun_mul hI.absolutelyContinuousOnInterval
  have hq : IntegrableOn (fun t => (f t / (t+a))^2) (Ioo 0 B) :=
    ((hf.continuousOn.div (continuousOn_id.add continuousOn_const) hne).pow 2).integrableOn_Icc.mono_set
      (by rw [min_eq_left hb.le, max_eq_right hb.le]; exact Ioo_subset_Icc_self)
  have hi : IntegrableOn (deriv H) (Ioo 0 B) :=
    hAC.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self
  have he : (∫ t in Ioo 0 B, deriv H t) = H B := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hb.le,
      hAC.integral_deriv_eq_sub, show H 0 = 0 by simp [H,h₀], sub_zero]
  have hB : 0 ≤ H B := by unfold H; positivity
  have hpt : ∀ᵐ t ∂volume.restrict (Ioo 0 B),
      (f t / (t+a))^2 ≤ 4 * (deriv f t)^2 - 2 * deriv H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hf.ae_differentiableAt]
      with t ht hdif
    have hm : t ∈ uIcc 0 B := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self ht
    have hder := (((hdif hm).hasDerivAt.pow 2).div
      ((hasDerivAt_id' t).add_const a) (hne t hm)).deriv
    have hident : deriv H t = 2 * deriv f t * (f t / (t+a)) - (f t / (t+a))^2 := by
      rw [show deriv H t = _ from hder]
      rw [Pi.pow_apply]
      push_cast
      field_simp [hne t hm]
    rw [hident]
    nlinarith [sq_nonneg (2 * deriv f t - f t / (t+a))]
  have hiq := integral_mono_ae hq ((hd.const_mul 4).sub (hi.const_mul 2)) hpt
  simp only [Pi.sub_apply] at hiq
  rw [integral_sub (hd.const_mul 4) (hi.const_mul 2), integral_const_mul, integral_const_mul, he] at hiq
  rw [← ofReal_integral_eq_lintegral_ofReal hq (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => sq_nonneg _),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (hiq.trans (sub_le_self _ (by positivity)))

/-- The zero value at the vertex controls the singular angular term by
the ordinary derivative. The constant is independent of the affine length. -/
theorem faceRadial_hardy (hb : 0 < B)
    (hf : AbsolutelyContinuousOnInterval f 0 B) (h₀ : f 0 = 0) (hm : Measurable f) :
    (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((f t / t)^2)) ≤
      4 * ∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv f t)^2) := by
  by_cases ht : (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv f t)^2)) = ⊤
  · rw [ht, ENNReal.mul_top (by norm_num)]
    exact le_top
  have hd : IntegrableOn (fun t => (deriv f t)^2) (Ioo 0 B) := by
    refine ⟨((measurable_deriv _).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr ht
  let g := fun (a t : ℝ) => ENNReal.ofReal ((f t / (t+a))^2)
  have hg (a : ℝ) : Measurable (g a) :=
    ((hm.div (measurable_id.add measurable_const)).pow_const 2).ennreal_ofReal
  refine le_trans ?_ ((lintegral_liminf_le (μ := volume.restrict (Ioo 0 B))
    (u := 𝓝[>] (0 : ℝ)) hg).trans (liminf_le_of_frequently_le' ?_))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hcont : ContinuousAt (fun a => g a t) 0 := by
      have hne : t + 0 ≠ 0 := by simpa using ht.1.ne'
      exact ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).pow 2)
    simpa only [g, add_zero] using (hcont.continuousWithinAt (s := Ioi 0)).tendsto.liminf_eq.symm.le
  · exact (eventually_mem_nhdsWithin.frequently.mono fun _ ha =>
      regularized_quotient_le hb hf h₀ hd ha)

/-- A single smooth-core approximation in the derivative norm works for
both conventions of the low angular orders. -/
theorem faceRadial_energy_le (hb : 0 < B)
    (hf : AbsolutelyContinuousOnInterval f 0 B) (h₀ : f 0 = 0) (hm : Measurable f) (n : ℕ) :
    (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv f t)^2 + (n:ℝ)*(n+1)*(f t/t)^2)) ≤
      ENNReal.ofReal (1 + 4 * (n:ℝ) * (n+1)) *
        ∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv f t)^2) := by
  let d := fun t => ENNReal.ofReal ((deriv f t)^2)
  let q := fun t => ENNReal.ofReal ((f t/t)^2)
  have hd : Measurable d := ((measurable_deriv f).pow_const 2).ennreal_ofReal
  have hq : Measurable q := ((hm.div measurable_id).pow_const 2).ennreal_ofReal
  have hsplit (t : ℝ) : ENNReal.ofReal ((deriv f t)^2 + (n:ℝ)*(n+1)*(f t/t)^2) =
      d t + ENNReal.ofReal ((n:ℝ)*(n+1)*(f t/t)^2) :=
    ENNReal.ofReal_add (sq_nonneg _) (by positivity)
  simp_rw [hsplit]
  rw [lintegral_add_left hd]
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)*(n+1))]
  rw [lintegral_const_mul _ hq]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (faceRadial_hardy hb hf h₀ hm) bot_le)) ?_
  rw [show (1 + 4 * (n:ℝ) * (n+1)) = 1 + (n:ℝ)*(n+1)*4 by ring,
    ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)*(n+1))]
  rw [ENNReal.ofReal_one, show ENNReal.ofReal 4 = 4 by norm_num, add_mul, one_mul, mul_assoc]

end QG.Scalar.Measurements.Stations
