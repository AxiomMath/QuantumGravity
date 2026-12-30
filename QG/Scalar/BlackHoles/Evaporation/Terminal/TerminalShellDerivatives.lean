import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellAmplitude
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! First spatial derivatives of the localized terminal wave in `sp:V:det`. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace LineDeriv SchwartzMap Topology
open QG.ScalarModel (Angle Axis Space3 Test axis cis)

namespace QG.Scalar.Evaporation.TerminalShellDerivatives

open TerminalShellCut (shellCut omittedWave)
open TerminalShellAmplitude (omittedTest omittedTest_apply)
open TerminalOuterLocalization (cartesianPhase cartesianSymbol positionWave outerRegion transportedSymbol direction)
open TerminalInnerLocalization (innerBall radialSymbol)
open TerminalRadialPacketTail (detectorInterval derivativeL1)
open TerminalRadialWindow (Taper)
open private innerBump outerBump from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShellCut

/-- Directional spatial differentiation inserts the physical momentum, with
the sign of the outgoing positive Fourier convention. -/
def momentumSymbol (u : Space3) (A : Space3 → ℂ) (k : Space3) : ℂ :=
  Complex.I * (⟪u, k⟫_ℝ : ℂ) * A k

theorem momentumSymbol_regular {A : Space3 → ℂ} (u : Space3)
    (hA : ContDiff ℝ ∞ A) (hAc : HasCompactSupport A) (hzero : (0 : Space3) ∉ tsupport A) :
    ContDiff ℝ ∞ (momentumSymbol u A) ∧ HasCompactSupport (momentumSymbol u A) ∧
      (0 : Space3) ∉ tsupport (momentumSymbol u A) := by
  have hs : tsupport (momentumSymbol u A) ⊆ tsupport A :=
    tsupport_mul_subset_right
  refine ⟨?_, hAc.of_isClosed_subset isClosed_closure hs, fun h => hzero (hs h)⟩
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (innerSL ℝ u).contDiff)).mul hA

theorem momentumSymbol_cartesian (u : Space3) (T : Taper) (physical cottonInv : Space3 → ℂ) :
    momentumSymbol u (cartesianSymbol T physical cottonInv) =
      cartesianSymbol T (momentumSymbol u physical) cottonInv := by
  funext k
  unfold momentumSymbol cartesianSymbol
  ring

/-- Exact differentiation of the actual compact-band spatial integral. -/
theorem positionWave_hasDerivAt_line {A : Space3 → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A)
    (d : ℝ) (x u : Space3) :
    HasDerivAt (fun t : ℝ => positionWave A d (x + t • u)) (positionWave (momentumSymbol u A) d x) 0 := by
  let φ (t : ℝ) (k : Space3) := cartesianPhase x d k + t * ⟪u, k⟫_ℝ
  let F (t : ℝ) (k : Space3) := cis (φ t k) * A k
  let D (t : ℝ) (k : Space3) := cis (φ t k) * momentumSymbol u A k
  have hφ (t : ℝ) (k : Space3) : cartesianPhase (x + t • u) d k = φ t k := by
    simp only [φ, cartesianPhase, inner_add_left, real_inner_smul_left]
    ring
  have hPhase (t : ℝ) : Continuous (fun k => cis (φ t k)) := by unfold cis φ cartesianPhase; fun_prop
  have hMomentum : Continuous (momentumSymbol u A) := by unfold momentumSymbol; fun_prop
  have hF (t : ℝ) : Continuous (F t) := (hPhase t).mul hA
  have hD (t : ℝ) : Continuous (D t) := (hPhase t).mul hMomentum
  have hDeriv (t : ℝ) (k : Space3) : HasDerivAt (fun s => F s k) (D t k) t := by
    have hReal : HasDerivAt (fun s => φ s k) ⟪u, k⟫_ℝ t := by
      simpa only [φ, one_mul] using
        (((hasDerivAt_id' t).mul_const ⟪u, k⟫_ℝ).const_add (cartesianPhase x d k))
    have hExp := ((hReal.ofReal_comp.const_mul Complex.I).cexp).mul_const (A k)
    simpa only [F, D, cis, momentumSymbol, mul_assoc] using hExp
  have hBound : Integrable (fun k => ‖momentumSymbol u A k‖) :=
    hMomentum.norm.integrable_of_hasCompactSupport hAc.mul_left.norm
  have hIntegral := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := fun k => ‖momentumSymbol u A k‖)
    (x₀ := (0 : ℝ)) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport hAc.mul_left)
    ((hD 0).aestronglyMeasurable)
    (ae_of_all _ fun k t _ => by
      simp only [D, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, le_rfl])
    hBound (ae_of_all _ fun k t _ => hDeriv t k)).2
  unfold positionWave
  simp_rw [hφ]
  simpa only [D, φ, zero_mul, add_zero] using hIntegral.const_mul
    ((((2 * Real.pi) ^ (-3 / 2 : ℝ) : ℝ) : ℂ))

private theorem bump_fderiv_eq_zero_of_mem_closedBall (B : ContDiffBump (0 : Space3))
    {x : Space3} (hx : x ∈ closedBall 0 B.rIn) : fderiv ℝ (B : Space3 → ℝ) x = 0 := by
  have hB : ContDiff ℝ ∞ (B : Space3 → ℝ) := B.contDiff
  have hs : IsClosed {y : Space3 | fderiv ℝ (B : Space3 → ℝ) y = 0} :=
    isClosed_eq (hB.continuous_fderiv (by simp)) continuous_const
  have hsub : ball (0 : Space3) B.rIn ⊆ {y : Space3 | fderiv ℝ (B : Space3 → ℝ) y = 0} := by
    intro y hy
    change fderiv ℝ (B : Space3 → ℝ) y = 0
    rw [(B.eventuallyEq_one_of_mem_ball hy).fderiv_eq]
    exact fderiv_const_apply _
  exact closure_minimal hsub hs (by rwa [closure_ball (0 : Space3) B.rIn_pos.ne'])

private theorem bump_fderiv_eq_zero_of_outside (B : ContDiffBump (0 : Space3))
    {x : Space3} (hx : B.rOut < ‖x‖) : fderiv ℝ (B : Space3 → ℝ) x = 0 := by
  have h : (B : Space3 → ℝ) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact B.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)
  rw [h.fderiv_eq, fderiv_const_apply]

private theorem scaled_bump_fderiv (B : ContDiffBump (0 : Space3)) (s : ℝ) (x u : Space3) :
    fderiv ℝ (fun y : Space3 => B (s • y)) x u = s * fderiv ℝ (B : Space3 → ℝ) (s • x) u := by
  have hB : ContDiff ℝ ∞ (B : Space3 → ℝ) := B.contDiff
  have h := ((hB.differentiable (by simp) (s • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul s)
  change HasFDerivAt (fun y : Space3 => B (s • y)) _ x at h
  rw [h.fderiv]
  simp [smul_eq_mul]

private theorem shellCut_fderiv_formula (C R : ℝ) (x u : Space3) :
    fderiv ℝ (shellCut C R) x u =
      (1 - innerBump ((R ^ 2)⁻¹ • x)) * (((C + 2) * R ^ 3)⁻¹ *
        fderiv ℝ (outerBump : Space3 → ℝ) (((C + 2) * R ^ 3)⁻¹ • x) u) -
      outerBump (((C + 2) * R ^ 3)⁻¹ • x) * ((R ^ 2)⁻¹ *
        fderiv ℝ (innerBump : Space3 → ℝ) ((R ^ 2)⁻¹ • x) u) := by
  let I := fun x : Space3 => innerBump ((R ^ 2)⁻¹ • x)
  let O := fun x : Space3 => outerBump (((C + 2) * R ^ 3)⁻¹ • x)
  have hi' : ContDiff ℝ ∞ I := (innerBump.contDiff.comp (by fun_prop))
  have ho' : ContDiff ℝ ∞ O := (outerBump.contDiff.comp (by fun_prop))
  have hi : DifferentiableAt ℝ I x := hi'.differentiable (by simp) x
  have ho : DifferentiableAt ℝ O x := ho'.differentiable (by simp) x
  change fderiv ℝ (fun y => (1 - I y) * O y) x u = _
  rw [fderiv_fun_mul (hi.const_sub 1) ho, add_apply, smul_apply, smul_apply,
    fderiv_const_sub, neg_apply]
  simp only [I, O, smul_eq_mul, scaled_bump_fderiv]
  ring

/-- The cutoff derivative vanishes away from the two checked error regions.
At the exterior boundary this uses continuity of the derivative from the
closed plateau. -/
theorem shellCut_fderiv_zero {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) {x : Space3}
    (hi : x ∉ innerBall R) (ho : x ∉ outerRegion C R) (u : Space3) :
    fderiv ℝ (shellCut C R) x u = 0 := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < (C + 2) * R ^ 3 := by positivity
  have hin : (innerBump.rOut : ℝ) < ‖(R ^ 2)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, lt_div_iff₀ (pow_pos hRp _)]
    simpa [innerBump, innerBall, dist_zero_right] using hi
  have hout : ((C + 2) * R ^ 3)⁻¹ • x ∈ closedBall 0 outerBump.rIn := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ← div_eq_inv_mul, div_le_iff₀ hs]
    simpa [outerBump, outerRegion] using ho
  rw [shellCut_fderiv_formula, bump_fderiv_eq_zero_of_outside innerBump hin,
    bump_fderiv_eq_zero_of_mem_closedBall outerBump hout]
  simp

/-- A scale-independent bound for the first derivatives of both physical
bump factors and their product. -/
theorem shellCut_fderiv_bounded (C : ℝ) (hC : 0 ≤ C) :
    ∃ M ≥ 0, ∀ R, 1 ≤ R → ∀ x u : Space3, ‖u‖ ≤ 1 → ‖fderiv ℝ (shellCut C R) x u‖ ≤ M := by
  have hiB : ContDiff ℝ ∞ (innerBump : Space3 → ℝ) := innerBump.contDiff
  have hoB : ContDiff ℝ ∞ (outerBump : Space3 → ℝ) := outerBump.contDiff
  obtain ⟨Mi, hi⟩ := (innerBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hiB.continuous_fderiv (by simp))
  obtain ⟨Mo, ho⟩ := (outerBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hoB.continuous_fderiv (by simp))
  have hMi : 0 ≤ Mi := (norm_nonneg _).trans (hi 0)
  have hMo : 0 ≤ Mo := (norm_nonneg _).trans (ho 0)
  refine ⟨Mo + Mi, add_nonneg hMo hMi, fun R hR x u hu => ?_⟩
  have hRi : (R ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have hRo : ((C + 2) * R ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hR))
  have hIn : 0 ≤ 1 - innerBump ((R ^ 2)⁻¹ • x) := sub_nonneg.mpr innerBump.le_one
  have hIn' : 1 - innerBump ((R ^ 2)⁻¹ • x) ≤ 1 := sub_le_self _ innerBump.nonneg
  have hi' : ‖fderiv ℝ (innerBump : Space3 → ℝ) ((R ^ 2)⁻¹ • x) u‖ ≤ Mi :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)).trans (hi _)
  have ho' : ‖fderiv ℝ (outerBump : Space3 → ℝ) (((C + 2) * R ^ 3)⁻¹ • x) u‖ ≤ Mo :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)).trans (ho _)
  rw [shellCut_fderiv_formula]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Real.norm_of_nonneg hIn, Real.norm_of_nonneg outerBump.nonneg,
    Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((C + 2) * R ^ 3)⁻¹)]
  exact add_le_add ((mul_le_of_le_one_left (by positivity) hIn').trans
      ((mul_le_of_le_one_left (norm_nonneg _) hRo).trans ho'))
    ((mul_le_of_le_one_left (by positivity) outerBump.le_one).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hRi).trans hi'))

theorem omittedTest_axis_apply {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (f : Test)
    (i : Axis) (x : Space3) :
    (∂_{axis i} (omittedTest C R hC f)) x =
      (1 - shellCut C R x) * (∂_{axis i} f) x - fderiv ℝ (shellCut C R) x (axis i) * f x := by
  have he : (omittedTest C R hC f : Space3 → ℝ) = fun y => (1 - shellCut C R y) * f y := by
    funext y
    rw [omittedTest_apply hC hR]
    rfl
  have hf := (f.smooth ⊤).differentiable (by simp) x
  have hc := (TerminalShellCut.shellCut_smooth C R).differentiable (by simp) x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [he, fderiv_fun_mul (hc.const_sub 1) hf, add_apply, smul_apply, smul_apply,
    fderiv_const_sub, neg_apply]
  simp only [smul_eq_mul]
  ring

/-- The sum of the actual squared Lebesgue losses in the two error regions. -/
def squaredTails {F : Type*} [NormedAddCommGroup F] (C R : ℝ) (w : Space3 → F) : ℝ :=
  (∫ x in innerBall R, ‖w x‖ ^ 2) + ∫ x in outerRegion C R, ‖w x‖ ^ 2

private def tailDensity {F : Type*} [NormedAddCommGroup F] (C R : ℝ) (w : Space3 → F) (x : Space3) : ℝ :=
  (innerBall R).indicator (fun y => ‖w y‖ ^ 2) x + (outerRegion C R).indicator (fun y => ‖w y‖ ^ 2) x

private theorem outer_measurable (C R : ℝ) : MeasurableSet (outerRegion C R) :=
  measurableSet_lt measurable_const measurable_norm

private theorem tailDensity_integral {F : Type*} [NormedAddCommGroup F] {C R : ℝ} {w : Space3 → F}
    (hi : IntegrableOn (fun x => ‖w x‖ ^ 2) (innerBall R))
    (ho : IntegrableOn (fun x => ‖w x‖ ^ 2) (outerRegion C R)) :
    Integrable (tailDensity C R w) ∧ (∫ x, tailDensity C R w x) = squaredTails C R w := by
  have hS : MeasurableSet (innerBall R) := measurableSet_closedBall
  have hi' := hi.integrable_indicator hS
  have ho' := ho.integrable_indicator (outer_measurable C R)
  refine ⟨hi'.add ho', ?_⟩
  unfold tailDensity squaredTails
  rw [integral_add hi' ho', integral_indicator hS, integral_indicator (outer_measurable C R)]

private theorem tailDensity_nonneg {F : Type*} [NormedAddCommGroup F] (C R : ℝ) (w : Space3 → F) (x : Space3) :
    0 ≤ tailDensity C R w x :=
  add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)

private theorem sq_le_tailDensity {F : Type*} [NormedAddCommGroup F] {C R : ℝ} (w : Space3 → F)
    {x : Space3} (hx : x ∈ innerBall R ∨ x ∈ outerRegion C R) : ‖w x‖ ^ 2 ≤ tailDensity C R w x := by
  unfold tailDensity
  rcases hx with hx | hx
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  · rw [indicator_of_mem hx]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => sq_nonneg _) _)

/-- The differentiated cutoff error is controlled by the original wave and
the once momentum-weighted wave on precisely the two error regions. -/
theorem omittedTest_axis_sq_le_tails {F : Type*} [NormedAddCommGroup F] {C R M : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hM : 0 ≤ M) (f : Test) (i : Axis) (w W : Space3 → F)
    (hcut : ∀ x, ‖fderiv ℝ (shellCut C R) x (axis i)‖ ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ ‖w x‖) (hDf : ∀ x, ‖(∂_{axis i} f) x‖ ≤ ‖W x‖)
    (hi : IntegrableOn (fun x => ‖w x‖ ^ 2) (innerBall R))
    (ho : IntegrableOn (fun x => ‖w x‖ ^ 2) (outerRegion C R))
    (hI : IntegrableOn (fun x => ‖W x‖ ^ 2) (innerBall R))
    (hO : IntegrableOn (fun x => ‖W x‖ ^ 2) (outerRegion C R)) :
    (∫ x, ‖(∂_{axis i} (omittedTest C R hC f)) x‖ ^ 2) ≤
      2 * (squaredTails C R W + M ^ 2 * squaredTails C R w) := by
  obtain ⟨hw, hW₀⟩ := tailDensity_integral hi ho
  obtain ⟨hW, hW₁⟩ := tailDensity_integral hI hO
  let g := ∂_{axis i} (omittedTest C R hC f)
  have hg : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2)
  have hmajor := (hW.add (hw.const_mul (M ^ 2))).const_mul (2 : ℝ)
  have hpt (x : Space3) : ‖g x‖ ^ 2 ≤ 2 * (tailDensity C R W x + M ^ 2 * tailDensity C R w x) := by
    rw [show g x = _ from omittedTest_axis_apply hC hR f i x]
    by_cases hx : x ∈ innerBall R ∨ x ∈ outerRegion C R
    · have hχ := TerminalShellCut.shellCut_mem_Icc C R x
      have hl : ‖(1 - shellCut C R x) * (∂_{axis i} f) x‖ ≤ ‖W x‖ := by
        rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hχ.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hχ.1)).trans (hDf x)
      have hr : ‖fderiv ℝ (shellCut C R) x (axis i) * f x‖ ≤ M * ‖w x‖ := by
        rw [norm_mul]
        exact mul_le_mul (hcut x) (hf x) (norm_nonneg _) hM
      have hsum := (norm_sub_le _ _).trans (add_le_add hl hr)
      calc
        _ ≤ (‖W x‖ + M * ‖w x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum 2
        _ ≤ 2 * (‖W x‖ ^ 2 + M ^ 2 * ‖w x‖ ^ 2) := by nlinarith [sq_nonneg (‖W x‖ - M * ‖w x‖)]
        _ ≤ _ := by gcongr <;> exact sq_le_tailDensity _ hx
    · have hi₀ : x ∉ innerBall R := fun h => hx (.inl h)
      have ho₀ : x ∉ outerRegion C R := fun h => hx (.inr h)
      rw [TerminalShellCut.shellCut_one hC hR hi₀ ho₀, shellCut_fderiv_zero hC hR hi₀ ho₀]
      simp only [sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (by norm_num) (add_nonneg (tailDensity_nonneg _ _ _ _)
        (mul_nonneg (sq_nonneg _) (tailDensity_nonneg _ _ _ _)))
  refine (integral_mono hg hmajor hpt).trans_eq ?_
  rw [integral_const_mul]
  change 2 * (∫ x, tailDensity C R W x + M ^ 2 * tailDensity C R w x) = _
  rw [integral_add hW (hw.const_mul (M ^ 2)), integral_const_mul, hW₀, hW₁]

/-- The real quadrature of the physical wave differentiates by the same
Cartesian momentum insertion as the complex Fourier integral. -/
theorem realPositionWave_axis_apply {A : Space3 → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A)
    (Λ : ℂ →L[ℝ] ℝ) (d : ℝ) (f : Test) (hf : ∀ x, f x = Λ (positionWave A d x))
    (i : Axis) (x : Space3) :
    (∂_{axis i} f) x = Λ (positionWave (momentumSymbol (axis i) A) d x) := by
  have hline' : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x)
  have hDiff : HasFDerivAt (⇑f) (fderiv ℝ (⇑f) x) (x + (0 : ℝ) • axis i) := by
    simpa only [zero_smul, add_zero] using ((f.smooth ⊤).differentiable (by simp) x).hasFDerivAt
  have h₁ := hDiff.comp_hasDerivAt 0 hline'
  have h₂ := Λ.hasFDerivAt.comp_hasDerivAt 0 (positionWave_hasDerivAt_line hA hAc d x (axis i))
  change HasDerivAt (fun t : ℝ => f (x + t • axis i)) (fderiv ℝ f x (axis i)) 0 at h₁
  have heq : (⇑Λ ∘ fun t : ℝ => positionWave A d (x + t • axis i)) =
      fun t : ℝ => f (x + t • axis i) := funext fun t => (hf (x + t • axis i)).symm
  rw [heq] at h₂
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact h₁.unique h₂

/-- Rapid squared `L²` tails in the two regions on which the cutoff and its
derivative differ from the uncut wave. -/
def RapidSquaredTails (C : ℝ) (w : ℝ → ℝ → Space3 → ℂ) : Prop :=
  ∀ L : ℝ, ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
    IntegrableOn (fun x => ‖w R d x‖ ^ 2) (innerBall R) ∧
    IntegrableOn (fun x => ‖w R d x‖ ^ 2) (outerRegion C R) ∧
    squaredTails C R (w R d) ≤ M * R ^ (-L)

/-- Supplies the exact first-derivative premise of
`TerminalShellAmplitude.omittedTest_halfWeights_rapid`. The cut derivative
uses the zero-order tails on the same two regions. -/
theorem omittedTest_axes_rapid_of_tails (C : ℝ) (hC : 0 ≤ C) (A : ℝ → Space3 → ℂ)
    (f : ℝ → ℝ → Test) (Λ : ℂ →L[ℝ] ℝ) (hΛ : ‖Λ‖ ≤ 1)
    (hA : ∀ R, 64 ≤ R → Continuous (A R) ∧ HasCompactSupport (A R))
    (hf : ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R, ∀ x, f R d x = Λ (positionWave (A R) d x))
    (hzero : RapidSquaredTails C (fun R d => positionWave (A R) d))
    (hfirst : ∀ i : Axis, RapidSquaredTails C (fun R d => positionWave (momentumSymbol (axis i) (A R)) d))
    (L : ℝ) : ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      (∑ i : Axis, ∫ x, ‖(∂_{axis i} (omittedTest C R hC (f R d))) x‖ ^ 2) ≤ D * R ^ (-L) := by
  obtain ⟨B, hB, hcut⟩ := shellCut_fderiv_bounded C hC
  obtain ⟨M, hM, hz⟩ := hzero L
  choose N hN htail using fun i : Axis => hfirst i L
  let K (i : Axis) := 2 * (N i + B ^ 2 * M)
  have hK (i : Axis) : 0 ≤ K i := mul_nonneg (by norm_num)
    (add_nonneg (hN i) (mul_nonneg (sq_nonneg _) hM))
  refine ⟨∑ i : Axis, K i, Finset.sum_nonneg (fun i _ => hK i), fun R hR d hd => ?_⟩
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨hAc, hAs⟩ := hA R hR
  obtain ⟨hi, ho, hb⟩ := hz R hR d hd
  have hΛ' (z : ℂ) : ‖Λ z‖ ≤ ‖z‖ :=
    (Λ.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hΛ)
  have haxis (i : Axis) : ‖axis i‖ ≤ 1 := by simp [axis, PiLp.norm_single]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hI, hO, hn⟩ := htail i R hR d hd
  have hf₀ (x : Space3) : ‖f R d x‖ ≤ ‖positionWave (A R) d x‖ := by
    rw [hf R hR d hd x]
    exact hΛ' _
  have hf₁ (x : Space3) : ‖(∂_{axis i} (f R d)) x‖ ≤ ‖positionWave (momentumSymbol (axis i) (A R)) d x‖ := by
    rw [realPositionWave_axis_apply hAc hAs Λ d (f R d) (hf R hR d hd)]
    exact hΛ' _
  refine (omittedTest_axis_sq_le_tails hC hR₁ hB (f R d) i _ _
    (fun x => hcut R hR₁ x (axis i) (haxis i)) hf₀ hf₁ hi ho hI hO).trans ?_
  calc
    _ ≤ 2 * (N i * R ^ (-L) + B ^ 2 * (M * R ^ (-L))) := by gcongr
    _ = K i * R ^ (-L) := by unfold K; ring

/-- Assembles existing radial and Cartesian estimates on a single physical
symbol. Applying this to a momentum-weighted physical factor uses the same
Cartesian wave via `momentumSymbol_cartesian`. -/
theorem cartesian_sq_tails_rapid (T : ℝ → Taper) (physical cottonInv : ℝ → Space3 → ℂ)
    (C Ki Ko rate : ℝ) (hC : 0 ≤ C) (hrate : rate < 3)
    (hpositive : ∀ R, 64 ≤ R → tsupport (T R).χ ⊆ Ioi 0)
    (hregular : ∀ R, 1 ≤ R →
      ContDiff ℝ ∞ (cartesianSymbol (T R) (physical R) (cottonInv R)) ∧
      HasCompactSupport (cartesianSymbol (T R) (physical R) (cottonInv R)) ∧
      (0 : Space3) ∉ tsupport (cartesianSymbol (T R) (physical R) (cottonInv R)))
    (hT : ∀ R, 64 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hp : ∀ R, 64 ≤ R → ∀ n : Angle,
      ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)^2 * physical R (r • (n : Space3))))
    (hc : ∀ R, 64 ≤ R → ∀ n : Angle,
      ContDiff ℝ ∞ (fun r : ℝ => cottonInv R (r • (n : Space3))))
    (hpm : ∀ R, 64 ≤ R → Measurable (Function.uncurry
      (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical R (r • (n : Space3)))))
    (hcm : ∀ R, 64 ≤ R → Measurable (Function.uncurry
      (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3)))))
    (hinner : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ n : Angle,
      derivativeL1 (radialSymbol (T R) (fun (n : Angle) (r : ℝ) =>
        (r : ℂ)^2 * physical R (r • (n : Space3)))
        (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3))) n) j ≤
          D * R ^ (Ki + 3 * (j : ℝ) / 2))
    (houter : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      ∀ x ∈ outerRegion C R, (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖)
        (cartesianSymbol (T R) (physical R) (cottonInv R)) j k‖) ≤
          D * R ^ (Ko + rate * (j : ℝ))) :
    RapidSquaredTails C (fun R d => positionWave (cartesianSymbol (T R) (physical R) (cottonInv R)) d) := by
  intro L
  let A R := cartesianSymbol (T R) (physical R) (cottonInv R)
  let P R (n : Angle) (r : ℝ) := (r : ℂ)^2 * physical R (r • (n : Space3))
  let V R (n : Angle) (r : ℝ) := cottonInv R (r • (n : Space3))
  obtain ⟨Mi, hMi, hI⟩ := TerminalInnerLocalization.positionWave_inner_sq_rapid
    T P V Ki hT hp hc hpm hcm hinner L
  obtain ⟨Mo, hMo, hO⟩ := TerminalOuterLocalization.positionWave_outer_sq_rapid_of_rate
    A C Ko rate hC hrate hregular houter L
  refine ⟨Mi + Mo, add_nonneg hMi hMo, fun R hR d hd => ?_⟩
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨hA, hAc, _⟩ := hregular R hR₁
  have hpolar : positionWave (A R) d = TerminalInnerLocalization.positionWave (T R) (P R) (V R) d := by
    funext x
    exact TerminalOuterLocalization.positionWave_eq_inner _ _ _ (hpositive R hR) hA.continuous hAc d x
  obtain ⟨hi, hBi⟩ := hI R hR d hd.1
  obtain ⟨ho, hBo⟩ := hO R hR₁ d hd
  rw [← hpolar] at hi hBi
  exact ⟨hi, ho, (add_le_add hBi hBo).trans_eq (add_mul ..).symm⟩

/-- First-derivative tails at a fixed spatial direction from the weighted
symbol budgets of the same physical wave. Smoothness, compact support and
vanishing near zero are inherited from the original symbol. -/
theorem cartesian_momentum_sq_tails_rapid (u : Space3) (T : ℝ → Taper)
    (physical cottonInv : ℝ → Space3 → ℂ) (C Ki Ko rate : ℝ) (hC : 0 ≤ C) (hrate : rate < 3)
    (hpositive : ∀ R, 64 ≤ R → tsupport (T R).χ ⊆ Ioi 0)
    (hregular : ∀ R, 1 ≤ R →
      ContDiff ℝ ∞ (cartesianSymbol (T R) (physical R) (cottonInv R)) ∧
      HasCompactSupport (cartesianSymbol (T R) (physical R) (cottonInv R)) ∧
      (0 : Space3) ∉ tsupport (cartesianSymbol (T R) (physical R) (cottonInv R)))
    (hT : ∀ R, 64 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hp : ∀ R, 64 ≤ R → ∀ n : Angle,
      ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)^2 * physical R (r • (n : Space3))))
    (hc : ∀ R, 64 ≤ R → ∀ n : Angle,
      ContDiff ℝ ∞ (fun r : ℝ => cottonInv R (r • (n : Space3))))
    (hpm : ∀ R, 64 ≤ R → Measurable (Function.uncurry
      (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical R (r • (n : Space3)))))
    (hcm : ∀ R, 64 ≤ R → Measurable (Function.uncurry
      (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3)))))
    (hinner : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ n : Angle,
      derivativeL1 (radialSymbol (T R) (fun (n : Angle) (r : ℝ) =>
        (r : ℂ)^2 * momentumSymbol u (physical R) (r • (n : Space3)))
        (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3))) n) j ≤
          D * R ^ (Ki + 3 * (j : ℝ) / 2))
    (houter : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      ∀ x ∈ outerRegion C R, (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖)
        (momentumSymbol u (cartesianSymbol (T R) (physical R) (cottonInv R))) j k‖) ≤
          D * R ^ (Ko + rate * (j : ℝ))) :
    RapidSquaredTails C (fun R d => positionWave
      (momentumSymbol u (cartesianSymbol (T R) (physical R) (cottonInv R))) d) := by
  let P (R : ℝ) := momentumSymbol u (physical R)
  have hSymbol (R : ℝ) : momentumSymbol u (cartesianSymbol (T R) (physical R) (cottonInv R)) =
      cartesianSymbol (T R) (P R) (cottonInv R) := momentumSymbol_cartesian _ _ _ _
  simp_rw [hSymbol] at houter ⊢
  refine cartesian_sq_tails_rapid T P cottonInv C Ki Ko rate hC hrate hpositive ?_ hT ?_ hc ?_ hcm hinner houter
  · intro R hR
    obtain ⟨hA, hAc, hz⟩ := hregular R hR
    rw [← hSymbol R]
    exact momentumSymbol_regular u hA hAc hz
  · intro R hR n
    have he (r : ℝ) : (r : ℂ)^2 * P R (r • (n : Space3)) =
        (Complex.I * ((⟪u, n.val⟫_ℝ : ℝ) : ℂ) * (r : ℂ)) *
          ((r : ℂ)^2 * physical R (r • (n : Space3))) := by
      simp only [P, momentumSymbol, inner_smul_right, Complex.ofReal_mul]
      ring
    simp_rw [he]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)))).mul (hp R hR n)
  · intro R hR
    have hcoef : Continuous (fun z : Angle × ℝ => Complex.I * (⟪u, z.2 • z.1.val⟫_ℝ : ℂ)) := by fun_prop
    have he : Function.uncurry (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * P R (r • (n : Space3))) =
        fun z : Angle × ℝ => (Complex.I * (⟪u, z.2 • z.1.val⟫_ℝ : ℂ)) *
          Function.uncurry (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical R (r • (n : Space3))) z := by
      funext z
      rcases z with ⟨n, r⟩
      simp only [Function.uncurry_apply_pair, P, momentumSymbol]
      ring
    rw [he]
    exact hcoef.measurable.mul (hpm R hR)

end QG.Scalar.Evaporation.TerminalShellDerivatives
