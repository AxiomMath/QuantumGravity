import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds

/-! Leading density and physical gradient along a shrinking strong phase. -/

noncomputable section

open Filter
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut remainderGrad strongFree_weakNorm
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialTaylorCoeff_eq from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds
open private remainder_normalized from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityBounds
open private gradientTaylor_normalized from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

set_option autoImplicit false

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private theorem taylorCutoff_tail_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (z : E) (N : ℕ), k ≤ N → ‖z‖ ≤ r / 2 →
      (∀ j < k, iteratedFDeriv ℝ j f 0 (fun _ => z) = 0) →
      ‖trialTaylorCutoff f N z - (k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k f 0 (fun _ => z)‖ ≤ 2 * C * (‖z‖ / r) ^ (k + 1) := by
  obtain ⟨p, R, hR⟩ := hf
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr' : 0 < r := by exact_mod_cast hr₀
  have hr : 0 < (r : ℝ) := by exact_mod_cast hr'
  obtain ⟨C, hC, hCoeff⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hr' (hrR.trans_le hR.r_le)
  refine ⟨r, C, hr, hC, ?_⟩
  intro z N hN hz hzero
  let t := ‖z‖ / (r : ℝ)
  have ht₀ : 0 ≤ t := div_nonneg (norm_nonneg _) hr.le
  have ht : t ≤ 1 / 2 := (div_le_iff₀ hr).2 (by linarith)
  have hterm (j : ℕ) : ‖p j (fun _ => z)‖ ≤ C * t ^ j := calc
    _ ≤ ‖p j‖ * ‖z‖ ^ j := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (p j).le_opNorm (fun _ => z)
    _ ≤ (C / (r : ℝ) ^ j) * ‖z‖ ^ j :=
      mul_le_mul_of_nonneg_right (hCoeff j) (pow_nonneg (norm_nonneg _) _)
    _ = _ := by dsimp [t]; rw [div_pow]; ring
  have hlow (j : ℕ) (hj : j ∈ Finset.range k) : p j (fun _ => z) = 0 := by
    rw [← trialTaylorCoeff_eq hR, hzero j (Finset.mem_range.1 hj), smul_zero]
  let m := N + 1 - (k + 1)
  have hsplit : N + 1 = (k + 1) + m := by dsimp [m]; omega
  simp only [trialTaylorCutoff, trialTaylorCoeff_eq hR]
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_eq_zero hlow, zero_add,
    add_sub_cancel_left]
  calc
    _ ≤ ∑ j ∈ Finset.range m, ‖p (k + 1 + j) (fun _ => z)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m, (C * t ^ (k + 1)) * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ C * t ^ (k + 1 + j) := hterm _
        _ = (C * t ^ (k + 1)) * t ^ j := by rw [pow_add, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀ ht _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (sum_geometric_two_le m)
        (show 0 ≤ C * t ^ (k + 1) by positivity)
      linarith

private theorem scaled_taylorCutoff_limit {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {k : ℕ} (hf : AnalyticAt ℝ f 0)
    (hzero : ∀ (z : E) j, j < k → iteratedFDeriv ℝ j f 0 (fun _ => z) = 0)
    {b : ℕ → ℝ} {u : ℕ → E} {N : ℕ → ℕ} {x : E}
    (hb₀ : ∀ᶠ n in atTop, b n ≠ 0) (hb : Tendsto b atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 x)) (hN : ∀ᶠ n in atTop, k ≤ N n) :
    Tendsto (fun n => (b n ^ k)⁻¹ • trialTaylorCutoff f (N n) (b n • u n)) atTop
      (𝓝 ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ => x))) := by
  obtain ⟨r, C, hr, hC, hbound⟩ := taylorCutoff_tail_bound hf k
  let A := iteratedFDeriv ℝ k f 0
  let P : E → F := fun z => (k.factorial : ℝ)⁻¹ • A (fun _ => z)
  let T : ℕ → F := fun n => (b n ^ k)⁻¹ • trialTaylorCutoff f (N n) (b n • u n)
  have hP : Continuous P :=
    (A.cont.comp (continuous_pi fun _ => continuous_id)).const_smul _
  have hPscale (a : ℝ) (z : E) : P (a • z) = a ^ k • P z := by
    have ha := A.map_smul_univ (fun _ => a) (fun _ => z)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at ha
    simp only [P, ha, smul_smul, mul_comm]
  have hz : Tendsto (fun n => b n • u n) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using hb.smul hu
  have hsmall : ∀ᶠ n in atTop, ‖b n • u n‖ ≤ r / 2 := by
    have hnorm : Tendsto (fun n => ‖b n • u n‖) atTop (𝓝 (0 : ℝ)) := by
      simpa only [norm_zero] using hz.norm
    exact (hnorm.eventually_lt_const (half_pos hr)).mono fun _ h => h.le
  have hmajor : Tendsto (fun n => (2 * C * (‖u n‖ / r) ^ (k + 1)) * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using
      (((hu.norm.div_const r).pow (k + 1)).const_mul (2 * C)).mul hb.abs
  have herror : Tendsto (fun n => ‖T n - P (u n)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmajor
    filter_upwards [hb₀, hN, hsmall] with n hbn hNn hzn
    have he : P (u n) = (b n ^ k)⁻¹ • P (b n • u n) := by
      rw [hPscale, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hbn), one_smul]
    conv_lhs => rw [he]
    change ‖(b n ^ k)⁻¹ • trialTaylorCutoff f (N n) (b n • u n) -
      (b n ^ k)⁻¹ • P (b n • u n)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow]
    calc
      _ ≤ (|b n| ^ k)⁻¹ * (2 * C * (‖b n • u n‖ / r) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (hbound _ _ hNn hzn (hzero _)) (by positivity)
      _ = _ := by
        simp only [norm_smul, Real.norm_eq_abs, mul_div_assoc, mul_pow]
        rw [pow_succ (|b n|) k]
        field_simp [abs_ne_zero.mpr hbn]
  have hdiff : Tendsto (fun n => T n - P (u n)) atTop (𝓝 (0 : F)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [sub_zero] using herror)
  have hsum := hdiff.add (hP.continuousAt.tendsto.comp hu)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, T, P, A] using hsum

/-- The degree-three homogeneous part of the physical remainder. -/
def highCubic (c : Constants) (z : freeSpace) : ℝ :=
  ((3 : ℕ).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ 3 (trialEinsteinPhysicalRemainder c) 0 (fun _ => z)

/-- The degree-two homogeneous part of the physical gradient. -/
def highQuadratic (c : Constants) (z : freeSpace) : freeSpace :=
  ((2 : ℕ).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ 2 (trialEinsteinPhysicalGradient c).gradient 0 (fun _ => z)

/-- The actual density remainder cutoff converges to its cubic part after scaling. -/
theorem high_cubic_cutoff_limit (c : Constants) {b : ℕ → ℝ} {u : ℕ → ↥freeSpace}
    {N : ℕ → ℕ} {x : ↥freeSpace} (hb₀ : ∀ᶠ n in atTop, b n ≠ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => (b n ^ 3)⁻¹ * trialTaylorCutoff (trialEinsteinPhysicalRemainder c)
      (N n + 2) (b n • u n)) atTop (𝓝 (highCubic c x)) := by
  have hdegree : ∀ᶠ n in atTop, 3 ≤ N n + 2 :=
    (tendsto_atTop.1 hN 3).mono fun _ h => by omega
  exact scaled_taylorCutoff_limit (trialEinsteinPhysicalRemainder_analytic c)
    (remainder_normalized c) hb₀ hb hu hdegree

/-- The actual density gradient cutoff converges to its quadratic part after scaling. -/
theorem high_quadratic_cutoff_limit (c : Constants) {b : ℕ → ℝ} {u : ℕ → ↥freeSpace}
    {N : ℕ → ℕ} {x : ↥freeSpace} (hb₀ : ∀ᶠ n in atTop, b n ≠ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => (b n ^ 2)⁻¹ • trialTaylorCutoff (trialEinsteinPhysicalGradient c).gradient
      (N n + 1) (b n • u n)) atTop (𝓝 (highQuadratic c x)) := by
  have hdegree : ∀ᶠ n in atTop, 2 ≤ N n + 1 :=
    (tendsto_atTop.1 hN 2).mono fun _ h => by omega
  exact scaled_taylorCutoff_limit (trialEinsteinPhysicalGradient c).analytic
    (gradientTaylor_normalized (trialEinsteinPhysicalGradient c)) hb₀ hb hu hdegree

private theorem highStrongFree_smul (a : ℝ) (z : freeSpace) :
    strongFree (a • z) = a ^ 2 * strongFree z := by
  simp only [strongFree_weakNorm, weakNorm, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The degree-five density limit with bias negligible at the incident scale. -/
theorem high_share_density_limit (c : Constants) {b β : ℕ → ℝ} {u : ℕ → ↥freeSpace}
    {N : ℕ → ℕ} {x : ↥freeSpace} (hb₀ : ∀ᶠ n in atTop, b n ≠ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hβ : Tendsto (fun n => β n / b n) atTop (𝓝 0)) :
    Tendsto (fun n => (b n ^ 5)⁻¹ * trialEinsteinDensity c (N n) (β n) (b n • u n))
      atTop (𝓝 (strongFree x * highCubic c x)) := by
  have hR : Tendsto (fun n => (b n ^ 3)⁻¹ * remainderCut c (N n) (b n • u n))
      atTop (𝓝 (highCubic c x)) := high_cubic_cutoff_limit c hb₀ hb hN hu
  have hFree : Tendsto (fun n => strongFree (u n)) atTop (𝓝 (strongFree x)) :=
    (strongFree_hasFDerivAt x).continuousAt.tendsto.comp hu
  have hBias : Tendsto (fun n => (β n / b n) * strongFree (u n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hβ.mul hFree
  have h := hFree.mul (hR.add hBias)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hb₀] with n hbn
  rw [trialEinsteinDensity, highStrongFree_smul]
  field_simp [hbn]

/-- The degree-four physical density gradient limit in the strong phase norm. -/
theorem high_share_density_gradient_limit (c : Constants) {b β : ℕ → ℝ} {u : ℕ → ↥freeSpace}
    {N : ℕ → ℕ} {x : ↥freeSpace} (hb₀ : ∀ᶠ n in atTop, b n ≠ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 x))
    (hβ : Tendsto (fun n => β n / b n) atTop (𝓝 0)) :
    Tendsto (fun n => (b n ^ 4)⁻¹ • trialEinsteinDensityGradient c (N n) (β n) (b n • u n))
      atTop (𝓝 (strongFree x • highQuadratic c x + highCubic c x • x)) := by
  have hR : Tendsto (fun n => (b n ^ 3)⁻¹ * remainderCut c (N n) (b n • u n))
      atTop (𝓝 (highCubic c x)) := high_cubic_cutoff_limit c hb₀ hb hN hu
  have hG : Tendsto (fun n => (b n ^ 2)⁻¹ • remainderGrad c (N n) (b n • u n))
      atTop (𝓝 (highQuadratic c x)) := high_quadratic_cutoff_limit c hb₀ hb hN hu
  have hFree : Tendsto (fun n => strongFree (u n)) atTop (𝓝 (strongFree x)) :=
    (strongFree_hasFDerivAt x).continuousAt.tendsto.comp hu
  have hBias : Tendsto (fun n => (2 * (β n / b n)) * strongFree (u n)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hβ.const_mul 2).mul hFree
  have h := (hFree.smul hG).add ((hR.add hBias).smul hu)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hb₀] with n hbn
  simp only [trialEinsteinDensityGradient, highStrongFree_smul, smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp [hbn]
  · congr 1
    field_simp [hbn]

end QG.Scalar.Fields
