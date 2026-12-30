import QG.Scalar.Geometry.Radial.Regularity.RadialWeightTimeContinuity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A uniformly bounded time secant of a spatial coefficient differentiates
strongly after multiplication by an L² path. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel
open private radial_centre_sqrt_weight_joint from QG.Scalar.Geometry.Radial.Regularity.RadialWeightTimeContinuity

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private abbrev SpatialL2Real := Lp ℝ 2 (volume : Measure Space3)
private abbrev SpatialLInftyReal := Lp ℝ ∞ (volume : Measure Space3)

private def coefficientMul : SpatialLInftyReal →L[ℝ] SpatialL2Real →L[ℝ] SpatialL2Real :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2

private theorem coefficientMul_ae (a : SpatialLInftyReal) (z : SpatialL2Real) :
    ⇑(coefficientMul a z) =ᵐ[volume] fun x => a x * z x :=
  ContinuousLinearMap.coeFn_holder (p := ∞) (q := 2) (r := 2)
    (ContinuousLinearMap.mul ℝ ℝ) a z

private theorem l2_norm_sq (z : SpatialL2Real) : ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 := by
  simpa only [Lp.toLp_coeFn] using toLp_norm_sq (Lp.memLp z)

private theorem coefficientMul_const_hasDerivAt
    (b : ℝ → Function3) (b' : Function3) (t : ℝ)
    (hb : ∀ s, MemLp (b s) ∞ volume) (hb' : MemLp b' ∞ volume) (z : SpatialL2Real)
    (hd : ∀ x, HasDerivAt (fun s => b s x) (b' x) t) {D : ℝ}
    (hDot : ∀ x, ‖b' x‖ ≤ D)
    (hSec : ∀ᶠ s in 𝓝 t, ∀ x, ‖b s x - b t x‖ ≤ D * ‖s - t‖) :
    HasDerivAt (fun s => coefficientMul ((hb s).toLp (b s)) z)
      (coefficientMul (hb'.toLp b') z) t := by
  let u (s : ℝ) := coefficientMul ((hb s).toLp (b s)) z
  let v := coefficientMul (hb'.toLp b') z
  let e (s : ℝ) (x : Space3) := (slope (fun r => b r x) t s - b' x) * z x
  have hRep (s : ℝ) : ⇑(slope u t s - v) =ᵐ[volume] e s := by
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((s-t)⁻¹ • (u s - u t)) v,
      Lp.coeFn_smul ((s-t)⁻¹) (u s - u t), Lp.coeFn_sub (u s) (u t),
      coefficientMul_ae ((hb s).toLp (b s)) z, coefficientMul_ae ((hb t).toLp (b t)) z,
      coefficientMul_ae (hb'.toLp b') z, (hb s).coeFn_toLp, (hb t).coeFn_toLp,
      hb'.coeFn_toLp] with x h₁ h₂ h₃ hs ht hv hs' ht' hv'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ h₃
    rw [h₁, h₂, h₃, show u s x = _ from hs, show u t x = _ from ht, show v x = _ from hv,
      hs', ht', hv']
    simp only [e, slope_def_field]
    rw [div_eq_mul_inv]
    ring
  have hMeas (s : ℝ) : AEStronglyMeasurable (e s) volume :=
    (Lp.aestronglyMeasurable (slope u t s - v)).congr (hRep s)
  have hDom : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ x ∂volume,
      ‖‖e s x‖ ^ 2‖ ≤ (2 * D) ^ 2 * ‖z x‖ ^ 2 := by
    filter_upwards [hSec.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hst
    have hs₀ : s - t ≠ 0 := sub_ne_zero.mpr hst
    exact Eventually.of_forall fun x => by
      have hSlope : ‖slope (fun r => b r x) t s‖ ≤ D := by
        rw [slope_def_field, norm_div]
        exact (div_le_iff₀ (norm_pos_iff.mpr hs₀)).mpr (hs x)
      have hErr := (norm_sub_le _ _).trans (add_le_add hSlope (hDot x))
      simp only [Real.norm_of_nonneg (sq_nonneg _), e, norm_mul, mul_pow]
      simpa only [mul_pow] using mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hErr.trans_eq (two_mul D).symm) 2) (sq_nonneg ‖z x‖)
  have hLimit : ∀ᵐ x ∂volume, Tendsto (fun s => ‖e s x‖ ^ 2) (𝓝[≠] t) (𝓝 0) :=
    Eventually.of_forall fun x => by
      simpa only [e, sub_self, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((((hd x).tendsto_slope.sub (tendsto_const_nhds (x := b' x))).mul
          (tendsto_const_nhds (x := z x))).norm.pow 2)
  have hSq : Tendsto (fun s => ∫ x, ‖e s x‖ ^ 2) (𝓝[≠] t) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure Space3)) (F := fun s x => ‖e s x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => (2 * D) ^ 2 * ‖z x‖ ^ 2)
      (Eventually.of_forall fun s => (hMeas s).norm.pow 2) hDom
      (((Lp.memLp z).integrable_norm_pow (by decide)).const_mul ((2 * D) ^ 2)) hLimit
    simpa only [integral_zero] using h
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  rw [Real.sqrt_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun s => by
    have he : (∫ x, ‖(slope u t s - v) x‖ ^ 2) = ∫ x, ‖e s x‖ ^ 2 :=
      integral_congr_ae ((hRep s).mono fun x hx => congrArg (fun a : ℝ => ‖a‖ ^ 2) hx)
    rw [Function.comp_apply, ← he, ← l2_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem coefficientMul_hasDerivAt
    (b : ℝ → Function3) (b' : Function3) (t : ℝ)
    (hb : ∀ s, MemLp (b s) ∞ volume) (hb' : MemLp b' ∞ volume)
    {z : ℝ → SpatialL2Real} {z' : SpatialL2Real} (hz : HasDerivAt z z' t)
    (hd : ∀ x, HasDerivAt (fun s => b s x) (b' x) t) {D : ℝ} (hD : 0 ≤ D)
    (hDot : ∀ x, ‖b' x‖ ≤ D)
    (hSec : ∀ᶠ s in 𝓝 t, ∀ x, ‖b s x - b t x‖ ≤ D * ‖s - t‖) :
    HasDerivAt (fun s => coefficientMul ((hb s).toLp (b s)) (z s))
      (coefficientMul ((hb t).toLp (b t)) z' + coefficientMul (hb'.toLp b') (z t)) t := by
  let a (s : ℝ) := (hb s).toLp (b s)
  let B (s : ℝ) := coefficientMul (a s)
  have hA : ContinuousAt a t := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h : Tendsto (fun s => D * ‖s - t‖) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => D * ‖s - t‖) := by fun_prop
      simpa only [sub_self, norm_zero, mul_zero] using hc.continuousAt (x := t).tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hSec] with s hs
    have ha : ∀ᵐ x ∂volume, ‖(a s - a t) x‖ ≤ D * ‖s - t‖ := by
      filter_upwards [Lp.coeFn_sub (a s) (a t), (hb s).coeFn_toLp, (hb t).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃]
      exact hs x
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (a s - a t))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ha)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hD (norm_nonneg _)))
  have hB : ContinuousAt B t := coefficientMul.continuous.continuousAt.comp hA
  have h₁ : Tendsto (fun s => B s (slope z t s)) (𝓝[≠] t) (𝓝 (B t z')) :=
    isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp
      ((hB.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hz.tendsto_slope)
  have h₂ := (coefficientMul_const_hasDerivAt b b' t hb hb' (z t) hd hDot hSec).tendsto_slope
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (h₁.add h₂).congr'
  exact Eventually.of_forall fun s => by
    simp only [slope_def_module, map_smul, map_sub]
    change (s-t)⁻¹ • (B s (z s) - B s (z t)) + (s-t)⁻¹ • (B s (z t) - B t (z t)) = _
    rw [← smul_add, sub_add_sub_cancel]

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_sqrt_weight_memLp (A : Canonical.BH.Continuation g J)
    (t : ℝ) (c : Component) (j : Option Axis) :
    MemLp (fun x => Real.sqrt (radialPrincipalWeight A t x c j)) ∞ volume := by
  obtain ⟨_, _, M, _, hM⟩ := radial_principal_weight_margins_on_compact A
    (K := {t}) isCompact_singleton
  have h := (radial_centre_sqrt_weight_joint A c j 1).continuous.comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : Space3 => (t,x)))
  apply memLp_top_of_bound h.aestronglyMeasurable (Real.sqrt M)
  exact Eventually.of_forall fun x => by
    change ‖Real.sqrt (radialPrincipalWeight A t x c j)‖ ≤ Real.sqrt M
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hM t (mem_singleton _) x c j).2

/-- The square-root principal weight acts on any strongly differentiable
physical Lebesgue L² path with the actual pointwise time coefficient. -/
theorem radial_weighted_L2_path_hasDerivAt (A : Canonical.BH.Continuation g J)
    (d : ℝ) (c : Component) (j : Option Axis) :
    ∃ M : ℝ → SpatialL2Real →L[ℝ] SpatialL2Real,
      (∀ s z, ⇑(M s z) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A (d+s) x c j) * z x) ∧
      ∀ (s : ℝ) (z : ℝ → SpatialL2Real) (z' : SpatialL2Real), HasDerivAt z z' s →
        ∃ v : SpatialL2Real, HasDerivAt (fun u => M u (z u)) v s ∧
          ⇑v =ᵐ[volume] fun x => Real.sqrt (radialPrincipalWeight A (d+s) x c j) * z' x +
            deriv (fun t => Real.sqrt (radialPrincipalWeight A t x c j)) (d+s) * z s x := by
  let b (s : ℝ) (x : Space3) := Real.sqrt (radialPrincipalWeight A (d+s) x c j)
  let hb (s : ℝ) : MemLp (b s) ∞ volume := radial_sqrt_weight_memLp A _ c j
  let M (s : ℝ) := coefficientMul ((hb s).toLp (b s))
  have hRep (s : ℝ) (z : SpatialL2Real) : ⇑(M s z) =ᵐ[volume] fun x => b s x * z x := by
    filter_upwards [coefficientMul_ae ((hb s).toLp (b s)) z, (hb s).coeFn_toLp] with x h₁ h₂
    exact h₁.trans (congrArg (· * z x) h₂)
  refine ⟨M, hRep, fun s z z' hz => ?_⟩
  let b' (x : Space3) := deriv (fun t => Real.sqrt (radialPrincipalWeight A t x c j)) (d+s)
  let K := Icc (d+s-1) (d+s+1)
  have hs : d+s ∈ K := ⟨by linarith, by linarith⟩
  obtain ⟨D, hD, hRate⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A
    (K := K) isCompact_Icc
  have hd (r : ℝ) (x : Space3) : HasDerivAt (fun t => Real.sqrt (radialPrincipalWeight A t x c j))
      (deriv (fun t => Real.sqrt (radialPrincipalWeight A t x c j)) r) r := by
    have hc : ContDiff ℝ 1 (fun t => Real.sqrt (radialPrincipalWeight A t x c j)) :=
      (radial_centre_sqrt_weight_joint A c j 1).comp (contDiff_id.prodMk contDiff_const)
    exact (hc.differentiable (by simp) r).hasDerivAt
  have hbD (x : Space3) : HasDerivAt (fun r => b r x) (b' x) s := by
    simpa only [b, b', Function.comp_def, mul_one] using
      (hd (d+s) x).comp s ((hasDerivAt_id s).const_add d)
  have hSec : ∀ᶠ r in 𝓝 s, ∀ x, ‖b r x - b s x‖ ≤ D * ‖r-s‖ := by
    have hNear : ∀ᶠ r in 𝓝 s, d + r ∈ K := by
      have hc : Continuous (fun r : ℝ => d + r) := continuous_const.add continuous_id
      have hi : d+s ∈ Ioo (d+s-1) (d+s+1) := ⟨by linarith, by linarith⟩
      exact (hc.continuousAt (x := s).tendsto.eventually (isOpen_Ioo.mem_nhds hi)).mono
        fun _ hr => Ioo_subset_Icc_self hr
    filter_upwards [hNear] with r hr x
    simpa only [b, add_sub_add_left_eq_sub] using Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun t => Real.sqrt (radialPrincipalWeight A t x c j))
      (fun t _ => (hd t x).differentiableAt) (fun t ht => (hRate t ht c j).2 x)
      (convex_Icc _ _) hs hr
  have hb' := memLp_top_of_bound (hRate _ hs c j).1 D
    (Eventually.of_forall ((hRate _ hs c j).2))
  let v := M s z' + coefficientMul (hb'.toLp b') (z s)
  refine ⟨v, coefficientMul_hasDerivAt b b' s hb hb' hz hbD hD (hRate _ hs c j).2 hSec, ?_⟩
  filter_upwards [Lp.coeFn_add (M s z') (coefficientMul (hb'.toLp b') (z s)), hRep s z',
    coefficientMul_ae (hb'.toLp b') (z s), hb'.coeFn_toLp] with x h₁ h₂ h₃ h₄
  change v x = b s x * z' x + b' x * z s x
  rw [show v x = _ from h₁, Pi.add_apply, h₂, h₃, h₄]

end QG.Scalar.Geometry.Dirichlet
