import QG.Scalar.Scattering.Radial.RadialFreeLimit
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Strong limits of the constant-width radial transforms on the scalar
Lebesgue log-mass fibre. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology ContDiff ENNReal InnerProductSpace ComplexConjugate FourierTransform
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

private abbrev RadialL2 := Lp ℂ 2 (volume : Measure ℝ)

private theorem memLp_freeRadial (ϑ : Cutoff) (v : Space3) (t : ℝ) (u : RadialL2) :
    MemLp (freeRadialColumn ϑ v u t) 2 volume := by
  have hphase : Continuous (fun y => cis (-(t * (momentumAt ϑ v y).1))) := by
    have h : Continuous (fun y => (momentumAt ϑ v y).1) :=
      continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_momentumAt_energy ϑ v y).continuousAt)
    unfold cis
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul h).neg))
  apply (Lp.memLp u).congr_norm (hphase.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
  exact Eventually.of_forall fun y => by
    change ‖u y‖ = ‖cis (-(t * (momentumAt ϑ v y).1)) * u y‖
    rw [norm_mul, show ‖cis (-(t * (momentumAt ϑ v y).1))‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul]

private def freeRadialLinear (ϑ : Cutoff) (v : Space3) (t : ℝ) : RadialL2 →ₗ[ℂ] RadialL2 where
  toFun u := (memLp_freeRadial ϑ v t u).toLp _
  map_add' u v' := by
    apply Lp.ext
    filter_upwards [(memLp_freeRadial ϑ v t (u+v')).coeFn_toLp, Lp.coeFn_add u v',
      (memLp_freeRadial ϑ v t u).coeFn_toLp, (memLp_freeRadial ϑ v t v').coeFn_toLp,
      Lp.coeFn_add ((memLp_freeRadial ϑ v t u).toLp _)
        ((memLp_freeRadial ϑ v t v').toLp _)] with ξ hfg hsum hf hg hs
    rw [hfg, hs, freeRadialColumn, hsum]
    simp only [Pi.add_apply, hf, hg, freeRadialColumn, mul_add]
  map_smul' a u := by
    apply Lp.ext
    filter_upwards [(memLp_freeRadial ϑ v t (a • u)).coeFn_toLp, Lp.coeFn_smul a u,
      (memLp_freeRadial ϑ v t u).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_freeRadial ϑ v t u).toLp _)] with ξ haf h₁ hf h₂
    simp only [RingHom.id_apply]
    rw [haf, h₂, freeRadialColumn, h₁]
    simp only [Pi.smul_apply, hf, freeRadialColumn, smul_eq_mul]
    ring

/-- Free phase multiplication on one normalized scalar log-mass fibre. -/
def freeRadialPhase (ϑ : Cutoff) (v : Space3) (t : ℝ) : RadialL2 →ₗᵢ[ℂ] RadialL2 where
  toLinearMap := freeRadialLinear ϑ v t
  norm_map' u := by
    change ‖(memLp_freeRadial ϑ v t u).toLp _‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_freeRadial ϑ v t u).coeFn_toLp]
    congr 1
    apply eLpNorm_congr_norm_ae (memLp_freeRadial ϑ v t u).aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
    exact Eventually.of_forall fun y => by
      rw [freeRadialColumn, norm_mul, show ‖cis (-(t * (momentumAt ϑ v y).1))‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _, one_mul]

theorem freeRadialPhase_ae (ϑ : Cutoff) (v : Space3) (t : ℝ) (u : RadialL2) :
    freeRadialPhase ϑ v t u =ᵐ[volume] freeRadialColumn ϑ v u t :=
  (memLp_freeRadial ϑ v t u).coeFn_toLp

private theorem cis_add_radial (a b : ℝ) : cis a * cis b = cis (a+b) := by
  unfold cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem freeRadialPhase_neg_apply (ϑ : Cutoff) (v : Space3) (t : ℝ) (u : RadialL2) :
    freeRadialPhase ϑ v (-t) (freeRadialPhase ϑ v t u) = u := by
  apply Lp.ext
  filter_upwards [freeRadialPhase_ae ϑ v (-t) (freeRadialPhase ϑ v t u),
    freeRadialPhase_ae ϑ v t u] with y h₁ h₂
  rw [h₁, freeRadialColumn, h₂, freeRadialColumn, ← mul_assoc]
  rw [cis_add_radial, show -(-t * (momentumAt ϑ v y).1) + -(t * (momentumAt ϑ v y).1) = 0 by ring]
  simp [cis]

theorem freeRadialPhase_add (ϑ : Cutoff) (v : Space3) (s t : ℝ) (u : RadialL2) :
    freeRadialPhase ϑ v (s+t) u = freeRadialPhase ϑ v s (freeRadialPhase ϑ v t u) := by
  apply Lp.ext
  filter_upwards [freeRadialPhase_ae ϑ v (s+t) u,
    freeRadialPhase_ae ϑ v s (freeRadialPhase ϑ v t u),
    freeRadialPhase_ae ϑ v t u] with y hst hs ht
  simp only [hst, hs, freeRadialColumn, ht]
  rw [← mul_assoc, cis_add_radial]
  congr 2
  ring

/-- The exact free dispersion acts unitarily on each Lebesgue log-mass fibre. -/
def freeRadialPhaseUnitary (ϑ : Cutoff) (v : Space3) (t : ℝ) : RadialL2 ≃ₗᵢ[ℂ] RadialL2 :=
  LinearIsometryEquiv.ofLinearIsometry (freeRadialPhase ϑ v t)
    (freeRadialPhase ϑ v (-t)).toLinearMap
    (LinearMap.ext fun u => by
      change freeRadialPhase ϑ v t (freeRadialPhase ϑ v (-t) u) = u
      simpa only [neg_neg] using freeRadialPhase_neg_apply ϑ v (-t) u)
    (LinearMap.ext fun u => freeRadialPhase_neg_apply ϑ v t u)

private theorem radial_norm_sq (f : RadialL2) : ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun y => (norm_sq_eq_re_inner (𝕜 := ℂ) (f y)).symm)

/-- Strong continuity in the physical time parameter on the full scalar fibre. -/
theorem continuous_freeRadialPhase (ϑ : Cutoff) (v : Space3) (u : RadialL2) :
    Continuous (fun t => freeRadialPhase ϑ v t u) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let G (s y : ℝ) := ‖freeRadialColumn ϑ v u s y - freeRadialColumn ϑ v u t y‖ ^ 2
  have he (s : ℝ) :
      ‖freeRadialPhase ϑ v s u - freeRadialPhase ϑ v t u‖ ^ 2 = ∫ y, G s y := by
    rw [radial_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (freeRadialPhase ϑ v s u) (freeRadialPhase ϑ v t u),
      freeRadialPhase_ae ϑ v s u, freeRadialPhase_ae ϑ v t u] with y hsub hs ht
    rw [hsub, Pi.sub_apply, hs, ht]
  have hn (s y : ℝ) : ‖freeRadialColumn ϑ v u s y‖ = ‖u y‖ := by
    rw [freeRadialColumn, norm_mul, show ‖cis (-(s * (momentumAt ϑ v y).1))‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, one_mul]
  have hG (s : ℝ) : AEStronglyMeasurable (G s) (volume : Measure ℝ) := by
    have hsm (r : ℝ) := (Lp.aestronglyMeasurable (freeRadialPhase ϑ v r u)).congr
      (freeRadialPhase_ae ϑ v r u)
    exact ((hsm s).sub (hsm t)).norm.pow 2
  have hb : Integrable (fun y => (2 * ‖u y‖) ^ 2) (volume : Measure ℝ) := by
    simp only [mul_pow]
    exact ((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul _
  have hlim : Tendsto (fun s => ∫ y, G s y) (𝓝 t) (𝓝 (0 : ℝ)) := by
    have hz : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero _ _
    rw [← hz]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => (2 * ‖u y‖)^2)
      (Eventually.of_forall hG) ?_ hb ?_
    · exact Eventually.of_forall fun s => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        simpa only [hn, two_mul] using norm_sub_le (freeRadialColumn ϑ v u s y)
          (freeRadialColumn ϑ v u t y)
    · exact Eventually.of_forall fun y => by
        have h : Continuous (fun s => G s y) := by
          unfold G freeRadialColumn cis
          fun_prop
        have hx : G t y = 0 := by simp [G]
        rw [← hx]
        exact h.continuousAt
  have hn' : Tendsto (fun s => ‖freeRadialPhase ϑ v s u - freeRadialPhase ϑ v t u‖) (𝓝 t) (𝓝 0) := by
    have hs := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
    rw [Real.sqrt_zero] at hs
    refine hs.congr' (Eventually.of_forall fun s => ?_)
    change Real.sqrt (∫ y, G s y) = _
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  change Tendsto (fun s => freeRadialPhase ϑ v s u) (𝓝 t) (𝓝 (freeRadialPhase ϑ v t u))
  rw [Metric.tendsto_nhds] at hn' ⊢
  simpa only [dist_eq_norm, dist_zero_right, sub_zero, norm_norm] using hn'

private def freeRadialResidual (ϑ : Cutoff) (v : Space3) (w : ℝ) (z : ℂ) (t : ℝ) :
    RadialL2 →L[ℂ] RadialL2 :=
  (radialFourierOperator ϑ w - z • ContinuousLinearMap.id ℂ RadialL2) ∘L
    (freeRadialPhase ϑ v t).toContinuousLinearMap

private theorem freeRadialResidual_bound (ϑ : Cutoff) (v : Space3) (w : ℝ) (z : ℂ) (t : ℝ)
    (u : RadialL2) :
    ‖freeRadialResidual ϑ v w z t u‖ ≤ (radialMultiplierBound ϑ + ‖z‖) * ‖u‖ := by
  change ‖radialFourierOperator ϑ w (freeRadialPhase ϑ v t u) - z • freeRadialPhase ϑ v t u‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ radialMultiplierBound ϑ * ‖freeRadialPhase ϑ v t u‖ + ‖z‖ * ‖freeRadialPhase ϑ v t u‖ :=
      add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (radialFourierOperator_norm_le ϑ w) (norm_nonneg _))) (norm_smul_le _ _)
    _ = _ := by rw [(freeRadialPhase ϑ v t).norm_map, add_mul]

private theorem freeRadialResidual_eventually (ϑ : Cutoff) (v : Space3)
    {lo : ℝ} (hlo : 0 < lo) (outgoing : Bool) (u : RadialL2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in (if outgoing then atTop else atBot), ∀ w ≥ lo,
      ‖freeRadialResidual ϑ v w (if outgoing then Complex.I else -Complex.I) t u‖ < ε := by
  let l : Filter ℝ := if outgoing then atTop else atBot
  let z : ℂ := if outgoing then Complex.I else -Complex.I
  let K := radialMultiplierBound ϑ + ‖z‖
  have hK : 0 ≤ K := add_nonneg (radialMultiplierBound_nonneg ϑ) (norm_nonneg _)
  let r := ε / (2 * (K + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨u₀, hdist, hu₀⟩ := Metric.dense_iff.mp hd u r hr
  obtain ⟨f, hf, hfc, hfs⟩ := hu₀
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let c := max R 0 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hsup (y : ℝ) (hy : y ∉ Ioo (-c) c) : f y = 0 := by
    by_contra hne
    have he : |y| ≤ R := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hR (subset_closure hne)
    apply hy
    apply abs_lt.mp
    exact he.trans_lt ((le_max_left R 0).trans_lt (by dsimp [c]; linarith))
  have htest (t : ℝ) :
      freeRadialPhase ϑ v t u₀ = (freeRadialSchwartz ϑ v t hfs hsup).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [freeRadialPhase_ae ϑ v t u₀,
      (freeRadialSchwartz ϑ v t hfs hsup).coeFn_toLp 2 volume, hf] with y ha hb hf'
    rw [ha, hb, freeRadialColumn, hf']
    rfl
  have hlim : ∀ᶠ t : ℝ in l, ∀ w ≥ lo, ‖freeRadialResidual ϑ v w z t u₀‖ < ε / 2 := by
    have he (t w : ℝ) : freeRadialResidual ϑ v w z t u₀ =
        let g := (freeRadialSchwartz ϑ v t hfs hsup).toLp 2 volume
        radialFourierOperator ϑ w g - z • g := by
      change radialFourierOperator ϑ w (freeRadialPhase ϑ v t u₀) -
        z • freeRadialPhase ϑ v t u₀ = _
      rw [htest]
    simp_rw [he]
    have hcc : -c < c := by linarith
    cases outgoing
    · exact radialFree_atBot_uniform ϑ v hlo hcc hfs hsup (half_pos hε)
    · exact radialFree_atTop_uniform ϑ v hlo hcc hfs hsup (half_pos hε)
  filter_upwards [hlim] with t ht w hw
  let T := freeRadialResidual ϑ v w z
  change ‖T t u‖ < ε
  have htestlim : ‖T t u₀‖ < ε / 2 := ht w hw
  have he : T t u = T t (u - u₀) + T t u₀ := by rw [← map_add, sub_add_cancel]
  have hh := freeRadialResidual_bound ϑ v w z t (u - u₀)
  have hd' : ‖u - u₀‖ < r := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hdist
  have hk : K * r ≤ ε / 2 := by
    dsimp only [r]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K+1))).mpr
    nlinarith
  rw [he]
  calc
    ‖T t (u - u₀) + T t u₀‖ ≤ ‖T t (u - u₀)‖ + ‖T t u₀‖ := norm_add_le _ _
    _ < ε := by
      have hn : ‖T t (u - u₀)‖ ≤ ε / 2 := hh.trans
        ((mul_le_mul_of_nonneg_left hd'.le hK).trans hk)
      linarith

/-- Strong scalar convergence is uniform over widths with a common positive
lower bound. In particular this applies to every compact interval of positive widths. -/
theorem radialFourierOperator_free_conjugates_uniform (ϑ : Cutoff) (v : Space3)
    {lo : ℝ} (hlo : 0 < lo) (outgoing : Bool) (u : RadialL2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in (if outgoing then atTop else atBot), ∀ w ≥ lo,
      ‖freeRadialPhase ϑ v (-t) (radialFourierOperator ϑ w (freeRadialPhase ϑ v t u)) -
        (if outgoing then Complex.I else -Complex.I) • u‖ < ε := by
  filter_upwards [freeRadialResidual_eventually ϑ v hlo outgoing u hε] with t ht w hw
  let z := if outgoing then Complex.I else -Complex.I
  have he := ht w hw
  change ‖radialFourierOperator ϑ w (freeRadialPhase ϑ v t u) - z • freeRadialPhase ϑ v t u‖ < ε at he
  rw [← (freeRadialPhase ϑ v (-t)).norm_map] at he
  rwa [map_sub, map_smul, freeRadialPhase_neg_apply] at he

/-- The free conjugates of the fixed-width scalar radial operator converge
strongly to the two signed scalars on the entire log-mass fibre. -/
theorem radialFourierOperator_free_conjugates (ϑ : Cutoff) (v : Space3) {w : ℝ} (hw : 0 < w)
    (outgoing : Bool) (u : RadialL2) :
    Tendsto (fun t => freeRadialPhase ϑ v (-t) (radialFourierOperator ϑ w
      (freeRadialPhase ϑ v t u))) (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [radialFourierOperator_free_conjugates_uniform ϑ v hw outgoing u hε] with t ht
  simpa only [dist_eq_norm] using ht w le_rfl

/-- The fixed-width radial transform is skew-adjoint on the entire scalar
log-mass fibre, since its Fourier multiplier is purely imaginary. -/
theorem radialFourierOperator_adjoint (ϑ : Cutoff) (w : ℝ) :
    (radialFourierOperator ϑ w).adjoint = -radialFourierOperator ϑ w := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro u v
  rw [neg_apply, inner_neg_left]
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  rw [← F.inner_map_map (radialFourierOperator ϑ w u) v, ← F.inner_map_map u (radialFourierOperator ϑ w v)]
  change -⟪(𝓕 (radialFourierOperator ϑ w u) : RadialL2), (𝓕 v : RadialL2)⟫_ℂ =
    ⟪(𝓕 u : RadialL2), (𝓕 (radialFourierOperator ϑ w v) : RadialL2)⟫_ℂ
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [radialFourierOperator_fourier ϑ w u, radialFourierOperator_fourier ϑ w v]
    with ξ hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply]
  simp only [radialMultiplier_eq_sine, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The adjoint converges strongly under free conjugation at both ends
of the scalar Plancherel fibre. -/
theorem radialFourierOperator_adjoint_free_conjugates (ϑ : Cutoff) (v : Space3) {w : ℝ}
    (hw : 0 < w) (outgoing : Bool) (u : RadialL2) :
    Tendsto (fun t => freeRadialPhase ϑ v (-t) ((radialFourierOperator ϑ w).adjoint
      (freeRadialPhase ϑ v t u))) (if outgoing then atTop else atBot)
      (𝓝 ((-(if outgoing then Complex.I else -Complex.I)) • u)) := by
  simpa only [radialFourierOperator_adjoint, neg_apply, map_neg, neg_smul]
    using (radialFourierOperator_free_conjugates ϑ v hw outgoing u).neg

end QG.Scalar.Scattering
