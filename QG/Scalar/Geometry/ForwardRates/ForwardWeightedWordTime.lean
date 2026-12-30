import QG.Scalar.Geometry.Radial.Evolution.RadialForwardWeakSlope
import QG.Scalar.Geometry.Radial.Regularity.RadialWeightStrongMultiplier
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormAtOrder

/-! Weak time differentiation of square-root weighted spatial energy rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

set_option maxHeartbeats 1100000

private theorem forward_eventually_norm_le {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {f : ι → E} {a : E} (h : Tendsto f l (𝓝 a)) :
    ∀ᶠ s in l, ‖f s‖ ≤ ‖a‖ + 1 := by
  filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with s hs
  rw [dist_eq_norm] at hs
  calc
    ‖f s‖ = ‖(f s - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖f s - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ ‖a‖ + 1 := by linarith

namespace RadialForwardWeakSlope

variable {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℝ → H} {u v : H} {t : ℝ}

/-- A strong derivative supplies the tested derivative and a local slope bound. -/
theorem of_hasDerivAt (h : HasDerivAt f u t) : RadialForwardWeakSlope f u t :=
  ⟨fun W => W.hasFDerivAt.comp_hasDerivAt t h,
    ‖u‖ + 1, by positivity, forward_eventually_norm_le h.tendsto_slope⟩

/-- Tested derivatives and bounded slopes subtract at the same date. -/
theorem sub (hf : RadialForwardWeakSlope f u t) (hg : RadialForwardWeakSlope g v t) :
    RadialForwardWeakSlope (fun s => f s - g s) (u - v) t := by
  obtain ⟨C,hC,hF⟩ := hf.bounded
  obtain ⟨D,hD,hG⟩ := hg.bounded
  refine ⟨fun W => ?_, C + D, add_nonneg hC hD, ?_⟩
  · have h := (hf.tested W).sub (hg.tested W)
    change HasDerivAt (fun s => W (f s) - W (g s)) (W u - W v) t at h
    simpa only [map_sub] using h
  · filter_upwards [hF,hG] with s hs hr
    have he : slope (fun r => f r - g r) t s = slope f t s - slope g t s := by
      simp only [slope_def_module, ← smul_sub]
      congr 1
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hs hr)

/-- A constant real factor multiplies both the row and its tested derivative. -/
theorem const_smul (hf : RadialForwardWeakSlope f u t) (z : ℝ) :
    RadialForwardWeakSlope (fun s => z • f s) (z • u) t := by
  obtain ⟨C,hC,hF⟩ := hf.bounded
  refine ⟨fun W => ?_, ‖z‖ * C, by positivity, ?_⟩
  · simpa only [map_smul, smul_eq_mul] using (hf.tested W).const_mul z
  · filter_upwards [hF] with s hs
    have he : slope (fun r => z • f r) t s = z • slope f t s := by
      simp only [slope_def_module, ← smul_sub, smul_comm z]
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg z)

/-- The linearized row can be subtracted after multiplication by the fixed
entrance parameter, using the same actual-minus-centre slope. -/
theorem sub_sub_const_smul {linear : ℝ → H} {w : H} (hf : RadialForwardWeakSlope f u t)
    (hg : RadialForwardWeakSlope g v t) (hlinear : RadialForwardWeakSlope linear w t) (z : ℝ) :
    RadialForwardWeakSlope (fun s => f s - g s - z • linear s) (u - v - z • w) t :=
  (hf.sub hg).sub (hlinear.const_smul z)

/-- An operator-norm continuous multiplier needs a strong derivative only
on the fixed input at the differentiation date. Its variation on the bounded
row slopes then tends to zero in norm. -/
theorem clm_apply_of_fixed_derivative (hf : RadialForwardWeakSlope f u t)
    {B : ℝ → H →L[ℝ] G} {w : G} (hB : ContinuousAt B t)
    (hFixed : HasDerivAt (fun s => B s (f t)) w t) :
    RadialForwardWeakSlope (fun s => B s (f s)) (B t u + w) t := by
  obtain ⟨C,hC,hSlope⟩ := hf.bounded
  have hBlim := hB.tendsto.mono_left (nhdsWithin_le_nhds (a := t) (s := ({t} : Set ℝ)ᶜ))
  have hBnorm := forward_eventually_norm_le hBlim
  have hFixedNorm := forward_eventually_norm_le hFixed.tendsto_slope
  have hSplit (s : ℝ) : slope (fun r => B r (f r)) t s =
      B s (slope f t s) + slope (fun r => B r (f t)) t s := by
    simp only [slope_def_module, map_smul, map_sub, ← smul_add, sub_add_sub_cancel]
  refine ⟨fun W => ?_, (‖B t‖ + 1) * C + (‖w‖ + 1), by positivity, ?_⟩
  · have hL := (hf.tested (W ∘L B t)).tendsto_slope
    have hR := (W.hasFDerivAt.comp_hasDerivAt t hFixed).tendsto_slope
    have hMapSlope (L : H →L[ℝ] G) (W : G →L[ℝ] ℝ) (s : ℝ) :
        slope (fun r => (W ∘L L) (f r)) t s = W (L (slope f t s)) := by
      simp only [slope_def_module, map_smul, map_sub, ContinuousLinearMap.comp_apply]
    have hL' : Tendsto (fun s => W (B t (slope f t s))) (𝓝[≠] t) (𝓝 (W (B t u))) :=
      hL.congr' (.of_forall (hMapSlope (B t) W))
    have hR' : Tendsto (fun s => W (slope (fun r => B r (f t)) t s)) (𝓝[≠] t) (𝓝 (W w)) :=
      hR.congr' (.of_forall fun _ => by simp only [slope_def_module, Function.comp_apply, map_smul, map_sub])
    have hSmall : Tendsto (fun s => W ((B s - B t) (slope f t s))) (𝓝[≠] t) (𝓝 0) := by
      have hNorm : Tendsto (fun s => ‖W‖ * C * ‖B s - B t‖) (𝓝[≠] t) (𝓝 0) := by
        simpa only [mul_zero] using ((tendsto_iff_norm_sub_tendsto_zero.mp hBlim).const_mul (‖W‖ * C))
      apply squeeze_zero_norm' _ hNorm
      filter_upwards [hSlope] with s hs
      calc
        ‖W ((B s - B t) (slope f t s))‖ ≤ ‖W‖ * (‖B s - B t‖ * ‖slope f t s‖) :=
          (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((B s - B t).le_opNorm _) (norm_nonneg _))
        _ ≤ ‖W‖ * (‖B s - B t‖ * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (norm_nonneg _)) (norm_nonneg _)
        _ = ‖W‖ * C * ‖B s - B t‖ := by ring
    apply hasDerivAt_iff_tendsto_slope.mpr
    have h := (hL'.add hR').add hSmall
    rw [add_zero, ← map_add] at h
    apply h.congr'
    exact .of_forall fun s => by
      rw [show slope (fun r => W (B r (f r))) t s =
        W (slope (fun r => B r (f r)) t s) by simp only [slope_def_module, map_smul, map_sub]]
      simp only [hSplit, map_add, _root_.sub_apply, map_sub]
      abel
  · filter_upwards [hBnorm,hFixedNorm,hSlope] with s hs hr hf
    rw [hSplit]
    calc
      _ ≤ ‖B s (slope f t s)‖ + ‖slope (fun r => B r (f t)) t s‖ := norm_add_le _ _
      _ ≤ (‖B t‖ + 1) * C + (‖w‖ + 1) :=
        add_le_add (le_trans ((B s).le_opNorm _)
          (mul_le_mul hs hf (norm_nonneg _) (by positivity))) hr

/-- Operator-norm differentiability is a sufficient multiplier hypothesis
for the weak row product rule. -/
theorem clm_apply (hf : RadialForwardWeakSlope f u t)
    {B : ℝ → H →L[ℝ] G} {B' : H →L[ℝ] G} (hB : HasDerivAt B B' t) :
    RadialForwardWeakSlope (fun s => B s (f s)) (B t u + B' (f t)) t := by
  apply hf.clm_apply_of_fixed_derivative hB.continuousAt
  simpa only [map_zero, add_zero] using hB.clm_apply (hasDerivAt_const t (f t))

end RadialForwardWeakSlope


open private coefficientMul coefficientMul_ae coefficientMul_const_hasDerivAt radial_sqrt_weight_memLp
  from QG.Scalar.Geometry.Radial.Regularity.RadialWeightStrongMultiplier
open private radial_centre_sqrt_weight_joint from QG.Scalar.Geometry.Radial.Regularity.RadialWeightTimeContinuity

private abbrev WeightedSpatialL2 := Lp ℝ 2 (volume : Measure Space3)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The radial square-root multiplier acts on a weakly differentiable
physical L² row and gives its exact time product rule. -/
theorem radial_weighted_L2_path_weakSlope (A : Canonical.BH.Continuation g J)
    (d : ℝ) (c : Component) (j : Option Axis) :
    ∃ M : ℝ → WeightedSpatialL2 →L[ℝ] WeightedSpatialL2,
      (∀ s z, ⇑(M s z) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A (d+s) x c j) * z x) ∧
      ∀ (s : ℝ) (z : ℝ → WeightedSpatialL2) (z' : WeightedSpatialL2), RadialForwardWeakSlope z z' s →
        ∃ v : WeightedSpatialL2, RadialForwardWeakSlope (fun r => M r (z r)) v s ∧
          ⇑v =ᵐ[volume] fun x => Real.sqrt (radialPrincipalWeight A (d+s) x c j) * z' x +
            deriv (fun t => Real.sqrt (radialPrincipalWeight A t x c j)) (d+s) * z s x := by
  let b (s : ℝ) (x : Space3) := Real.sqrt (radialPrincipalWeight A (d+s) x c j)
  let hb (s : ℝ) : MemLp (b s) ∞ volume := radial_sqrt_weight_memLp A _ c j
  let a (s : ℝ) := (hb s).toLp (b s)
  let M (s : ℝ) := coefficientMul (a s)
  have hRep (s : ℝ) (z : WeightedSpatialL2) : ⇑(M s z) =ᵐ[volume] fun x => b s x * z x := by
    filter_upwards [coefficientMul_ae (a s) z, (hb s).coeFn_toLp] with x h₁ h₂
    exact h₁.trans (congrArg (· * z x) h₂)
  refine ⟨M, hRep, fun s z z' hz => ?_⟩
  let b' (x : Space3) := deriv (fun t => Real.sqrt (radialPrincipalWeight A t x c j)) (d+s)
  let K := Icc (d+s-1) (d+s+1)
  have hs : d+s ∈ K := ⟨by linarith, by linarith⟩
  obtain ⟨D,hD,hRate⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A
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
  have hA : ContinuousAt a s := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h : Tendsto (fun r => D * ‖r-s‖) (𝓝 s) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => D * ‖r-s‖) := by fun_prop
      simpa only [sub_self, norm_zero, mul_zero] using hc.continuousAt (x := s).tendsto
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hSec] with r hr
    have ha : ∀ᵐ x ∂volume, ‖(a r - a s) x‖ ≤ D * ‖r-s‖ := by
      filter_upwards [Lp.coeFn_sub (a r) (a s), (hb r).coeFn_toLp, (hb s).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃]
      exact hr x
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (a r - a s))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ha)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hD (norm_nonneg _)))
  have hM : ContinuousAt M s := coefficientMul.continuous.continuousAt.comp hA
  have hb' : MemLp b' ∞ volume := memLp_top_of_bound (hRate _ hs c j).1 D
    (.of_forall (hRate _ hs c j).2)
  let v := M s z' + coefficientMul (hb'.toLp b') (z s)
  refine ⟨v, hz.clm_apply_of_fixed_derivative hM
    (coefficientMul_const_hasDerivAt b b' s hb hb' (z s) hbD (hRate _ hs c j).2 hSec), ?_⟩
  filter_upwards [Lp.coeFn_add (M s z') (coefficientMul (hb'.toLp b') (z s)), hRep s z',
    coefficientMul_ae (hb'.toLp b') (z s), hb'.coeFn_toLp] with x h₁ h₂ h₃ h₄
  change v x = b s x * z' x + b' x * z s x
  rw [show v x = _ from h₁, Pi.add_apply, h₂, h₃, h₄]

/-- Apply the same radial multiplier to each order-three row, keeping
the exact physical representative of the weighted state and its rate. -/
theorem radial_orderThree_weighted_word_weakSlope
    (A : Canonical.BH.Continuation g J) (d : ℝ) {K : Set ℝ}
    (u : ℝ → Amp) (U V : ℝ → RadialEnergySlot 3 → WeightedSpatialL2)
    (hSlope : ∀ s ∈ K, ∀ i, RadialForwardWeakSlope (fun r => U r i) (V s i) s)
    (hU : ∀ s ∈ K, ∀ i, ⇑(U s i) =ᵐ[volume] rawRadialProfile (u s) i) :
    ∃ W R : ℝ → RadialEnergySlot 3 → WeightedSpatialL2, ∀ s ∈ K, ∀ i,
      RadialForwardWeakSlope (fun r => W r i) (R s i) s ∧
      (⇑(W s i) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A (d+s) x i.1.2 i.2) * rawRadialProfile (u s) i x) ∧
      (⇑(R s i) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A (d+s) x i.1.2 i.2) * V s i x +
          deriv (fun t => Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)) (d+s) * U s i x) := by
  classical
  choose M hM hTime using fun i : RadialEnergySlot 3 =>
    radial_weighted_L2_path_weakSlope A d i.1.2 i.2
  let W (s : ℝ) (i : RadialEnergySlot 3) := M i s (U s i)
  choose R hR hRep using fun s (hs : s ∈ K) i =>
    hTime i s (fun r => U r i) (V s i) (hSlope s hs i)
  refine ⟨W, fun s i => if hs : s ∈ K then R s hs i else 0, fun s hs i => ?_⟩
  simp only [dite_eq_left hs]
  refine ⟨hR s hs i, ?_, hRep s hs i⟩
  filter_upwards [hM i s (U s i), hU s hs i] with x hx hu
  rw [show W s i x = _ from hx, hu]

end QG.Scalar.Geometry.Dirichlet
