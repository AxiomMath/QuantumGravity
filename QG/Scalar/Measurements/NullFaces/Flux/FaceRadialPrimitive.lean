import QG.Scalar.Measurements.NullFaces.Flux.FaceRadialCore
import QG.Scalar.Measurements.Area.Focusing.AreaProbe

/-! Approximation in the affine energy of a single angular component. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open QG.ScalarModel.Null QG.Scalar.Laboratory
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Interval
open private leftIntegral leftIntegral_smooth leftIntegral_hasDerivAt from QG.Scalar.Measurements.Area.Focusing.AreaProbe

set_option autoImplicit false

variable {B ε : ℝ} {f : ℝ → ℝ}

private theorem primitive_interior (hb : 0 < B)
    (hs : tsupport f ⊆ Ioo 0 B) (hz : (∫ t in Ioo 0 B, f t) = 0) :
    tsupport (leftIntegral f) ⊆ Ioo 0 B := by
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hs.trans Ioo_subset_Icc_self)
  have hz' : (∫ t, f t) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ ht => image_eq_zero_of_notMem_tsupport (fun hm => ht (hs hm)))] at hz
    exact hz
  let K := insert (B/2) (tsupport f)
  have hK : IsCompact K := hc.insert _
  have hsub : K ⊆ Ioo 0 B := insert_subset (by constructor <;> linarith) hs
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn (insert_nonempty _ _) continuous_id.continuousOn
  obtain ⟨b,hb',hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have hp : Function.support (leftIntegral f) ⊆ Icc a b := by
    intro t ht
    constructor
    · by_contra! h
      apply ht
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport fun hm =>
        h.not_ge ((hmin (mem_insert_of_mem _ hm)).trans hx)
    · by_contra! h
      apply ht
      unfold leftIntegral
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).trans hz'
      exact image_eq_zero_of_notMem_tsupport fun hm =>
        hx ((hmax (mem_insert_of_mem _ hm)).trans h.le)
  exact (closure_minimal hp isClosed_Icc).trans fun _ ht =>
    ⟨(hsub ha).1.trans_le ht.1, ht.2.trans_lt (hsub hb').2⟩

/-- At any angular order, the Dirichlet error can be made small by
a smooth profile supported strictly inside the affine interval. -/
theorem faceRadial_core (hb : 0 < B) (hm : Measurable f)
    (hf : AbsolutelyContinuousOnInterval f 0 B) (h₀ : f 0 = 0) (hB : f B = 0)
    (hfin : (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv f t)^2)) < ⊤)
    (n : ℕ) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 B ∧
      (∫⁻ t in Ioo 0 B, ENNReal.ofReal
        ((deriv (f-g) t)^2 + (n:ℝ)*(n+1)*((f-g) t/t)^2)) < ENNReal.ofReal ε := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 B)
  have hd : MemLp (deriv f) 2 μ := by
    apply (memLp_two_iff_integrable_sq (measurable_deriv f).aestronglyMeasurable).mpr
    refine ⟨((measurable_deriv _).pow_const 2).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  have hz : (∫ t in Ioo 0 B, deriv f t) = 0 := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hb.le,
      hf.integral_deriv_eq_sub, h₀, hB, sub_zero]
  let C := 1 + 4 * (n:ℝ)*(n+1)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨p, hp, hs, hzero, he⟩ := faceRadial_zeroMean_approx hb (measurable_deriv f)
    ((memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd) hz (div_pos hε hC)
  have hc : HasCompactSupport p :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hs.trans Ioo_subset_Icc_self)
  have hi : Integrable p := hp.continuous.integrable_of_hasCompactSupport hc
  let g := leftIntegral p
  have hg : ContDiff ℝ ∞ g := leftIntegral_smooth hi hp
  have hsg : tsupport g ⊆ Ioo 0 B := primitive_interior hb hs hzero
  have hg₀ : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsg h).1.false
  have hD : deriv (f-g) =ᵐ[μ] (deriv f - p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hf.ae_differentiableAt]
      with t ht hdt
    have ht' : t ∈ uIcc 0 B := by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self ht
    exact ((hdt ht').hasDerivAt.sub (leftIntegral_hasDerivAt hi hp.continuous t)).deriv
  refine ⟨g, hg, hsg, (faceRadial_energy_le hb (hf.sub
    ((hg.of_le (by simp) : ContDiff ℝ 1 g).contDiffOn.absolutelyContinuousOnInterval))
    (by simp [h₀, hg₀]) (hm.sub hg.continuous.measurable) n).trans_lt ?_⟩
  have hpL : MemLp p 2 μ := hp.continuous.memLp_of_hasCompactSupport hc
  have hiD := (memLp_two_iff_integrable_sq (hd.sub hpL).aestronglyMeasurable).mp (hd.sub hpL)
  have heq : (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv (f-g) t)^2)) =
      ENNReal.ofReal (∫ t, (deriv f t - p t)^2 ∂μ) := by
    rw [show ENNReal.ofReal (∫ t, (deriv f t - p t)^2 ∂μ) = _ from
      ofReal_integral_eq_lintegral_ofReal hiD (Eventually.of_forall fun _ => sq_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hD] with t ht
    rw [ht, Pi.sub_apply]
  rw [heq, ← ENNReal.ofReal_mul hC.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr ((lt_div_iff₀' hC).mp he)

end QG.Scalar.Measurements.Stations
