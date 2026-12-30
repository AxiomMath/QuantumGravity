import QG.Scalar.Geometry.MassVariation.ContinuationAuxBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-! Spatial L² envelopes on compact signed ray intervals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet

private theorem eLpNorm_two_sq_eq_lintegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
    using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf)

/-- The spatial slice bound gives a product-measure bound on a finite
parameter interval once the actual representative is jointly measurable. -/
theorem memLp_two_prod_of_uniform_slice {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {a b : ℝ} {F : ℝ → X → ℝ} {C : ℝ≥0∞}
    (hC : C < ∞)
    (hm : AEStronglyMeasurable (fun p : ℝ × X => F p.1 p.2)
      ((volume.restrict (Icc a b)).prod μ))
    (h : ∀ t ∈ Icc a b, MemLp (F t) 2 μ ∧ eLpNorm (F t) 2 μ ≤ C) :
    MemLp (fun p : ℝ × X => F p.1 p.2) 2 ((volume.restrict (Icc a b)).prod μ) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let f (p : ℝ × X) := F p.1 p.2
  have hbound : ∫⁻ p, ‖f p‖ₑ ^ (2 : ℕ) ∂ν.prod μ ≤ C^2 * ν univ := by
    rw [lintegral_prod _ (hm.enorm.pow_const (2 : ℕ)), ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← eLpNorm_two_sq_eq_lintegral (h t ht).1.aestronglyMeasurable]
    exact pow_le_pow_left' (h t ht).2 _
  have hfin : C^2 * ν univ < ∞ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) (measure_lt_top _ _)
  change eLpNorm f 2 (ν.prod μ) < ∞
  have hp : eLpNorm f 2 (ν.prod μ) ^ (2 : ℕ) < ∞ := by
    rw [eLpNorm_two_sq_eq_lintegral hm]
    exact hbound.trans_lt hfin
  by_contra! ht
  rw [top_le_iff.mp ht] at hp
  simp at hp

/-- A spatial L² envelope on one compact interval follows from the
product-space L² bounds on a field and its next parameter derivative.
The envelope is for all parameters simultaneously at almost every point. -/
theorem exists_l2_envelope_of_interval_jet {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {a b t₀ : ℝ} {F D : ℝ → X → ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h₀ : MemLp (F t₀) 2 μ)
    (hF : MemLp (fun p : ℝ × X => F p.1 p.2) 2 ((volume.restrict (Icc a b)).prod μ))
    (hD : MemLp (fun p : ℝ × X => D p.1 p.2) 2 ((volume.restrict (Icc a b)).prod μ))
    (hder : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, HasDerivAt (F · x) (D t x) t) :
    ∃ G : X → ℝ, MemLp G 2 μ ∧
      ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ‖F t x‖ ≤ G x := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let R (p : ℝ × X) := F p.1 p.2 * D p.1 p.2 + F p.1 p.2 * D p.1 p.2
  have hR : Integrable R (ν.prod μ) := by
    have hprod := hF.integrable_mul hD
    exact hprod.add hprod
  let W (x : X) := F t₀ x ^ 2 + ∫ t, ‖R (t, x)‖ ∂ν
  let G (x : X) := Real.sqrt (W x)
  have hW : Integrable W μ :=
    ((memLp_two_iff_integrable_sq h₀.aestronglyMeasurable).mp h₀).add
      hR.norm.integral_prod_right
  have hn (x : X) : 0 ≤ W x := add_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  have hg : MemLp G 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hW.aestronglyMeasurable)).mpr
    simpa only [G, Real.sq_sqrt (hn _)] using hW
  refine ⟨G, hg, ?_⟩
  filter_upwards [hR.prod_left_ae, hder] with x hx hxder t ht
  have hset := uIcc_subset_Icc ht₀ ht
  have hx' : IntegrableOn (fun s => R (s, x)) (Icc a b) volume := hx
  have hI : IntervalIntegrable (fun s => R (s, x)) volume t₀ t :=
    intervalIntegrable_iff.mpr (hx'.mono_set (uIoc_subset_uIcc.trans hset))
  have hFTC : (∫ s in t₀..t, R (s, x)) = F t x ^ 2 - F t₀ x ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hI
    intro s hs
    convert (hxder s (hset hs)).pow 2 using 1
    simp only [R, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hle : ‖∫ s in t₀..t, R (s, x)‖ ≤ ∫ s, ‖R (s, x)‖ ∂ν :=
    (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
      (setIntegral_mono_set hx'.norm (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall (uIoc_subset_uIcc.trans hset)))
  have hsq : F t x ^ 2 ≤ W x := by
    rw [hFTC, Real.norm_eq_abs] at hle
    change F t x ^ 2 ≤ F t₀ x ^ 2 + ∫ s, ‖R (s, x)‖ ∂ν
    linarith [(le_abs_self (F t x ^ 2 - F t₀ x ^ 2)).trans hle]
  simpa only [G, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using Real.sqrt_le_sqrt hsq


end QG.Scalar.Geometry.Dirichlet
