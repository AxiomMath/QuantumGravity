import QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram

/-! The backward radial Cayley transforms and their complex half norm. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate Interval InnerProductSpace ENNReal Topology

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

open private positiveTime decay decay_integrable from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private schwartz_logFrequency from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private profileKernel profileResolvent profileCayley profileCayley_of_nonpos
  profileCayley_continuous profileCayley_integrable transform1_profileCayley
  frequencyCayley frequencyCayley_inner scaledLogResolvent logFrequencyProfile_cayley
  scaledFrequencyDilation_cayley_ae from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram

/-- A degree-lowering radial operator, evaluated on the full line by dilation. -/
def lower (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  profileCayley (k : ℝ) f

/-- Lower the degrees from `l` down to zero. -/
def lowerAll : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | l + 1, f => lowerAll l (lower (l + 1) f)

/-- On the positive ray the dilation operator is the terminal Volterra integral. -/
theorem lower_eq (k : ℕ) (hk : 0 < k) (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    lower k f r = f r - 2*(k : ℝ)*r^k*(∫ t in Ioi r, f t/t^(k+1)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let K (u : ℝ) := Real.exp (-(k : ℝ)*u) * f (Real.exp u * r)
  let P (t : ℝ) := f t / t^(k+1)
  have hs : profileResolvent (k : ℝ) f r = (k : ℝ) * ∫ u in Ioi (0 : ℝ), K u := by
    have h := integral_comp_mul_left_Ioi (profileKernel (k : ℝ) f · r) (0 : ℝ) hk'
    have he (u : ℝ) : profileKernel (k : ℝ) f ((k : ℝ)*u) r = K u := by
      simp only [profileKernel, K, mul_div_cancel_left₀ u hk'.ne', neg_mul]
    simp_rw [he] at h
    have h' : (∫ u in Ioi (0 : ℝ), K u) = (k : ℝ)⁻¹ * profileResolvent (k : ℝ) f r := by
      simpa only [profileResolvent, mul_zero, smul_eq_mul] using h
    rw [h', ← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]
  have hK : (∫ u in Ioi (0 : ℝ), K u) = r^k * ∫ t in Ioi r, P t := by
    have h : (∫ u in Ioi (0 : ℝ), K u) = ∫ x in Ioi (1 : ℝ), r^(k+1) * P (r*x) := by
      rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only [K, P, smul_eq_mul]
      have he : Real.exp (-(k : ℝ)*t) = ((Real.exp t)^k)⁻¹ := by
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul]
      rw [he, mul_pow, pow_succ (Real.exp t)]
      field_simp [hr.ne', Real.exp_ne_zero t]
    rw [h, integral_const_mul, integral_comp_mul_left_Ioi P 1 hr, mul_one, smul_eq_mul, pow_succ]
    field_simp [hr.ne']
  rw [lower, profileCayley, hs, hK]
  ring

theorem lower_zero_of_nonpos (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ t ≤ 0, f t = 0) {r : ℝ} (hr : r ≤ 0) : lower k f r = 0 :=
  profileCayley_of_nonpos (k : ℝ) hf hr

theorem lower_zero_above (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ t > b, f t = 0) {r : ℝ} (hr : b < r) : lower k f r = 0 := by
  rw [lower_eq k hk f (hb.trans_lt hr), hf r hr]
  have hi : (∫ t in Ioi r, f t / t^(k+1)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simp [hf t (hr.trans ht)]
  rw [hi, mul_zero, sub_zero]

/-- The data propagated by a backward Cayley factor. -/
structure GramData (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  integrable : Integrable f
  bound : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M
  logMem : MemLp (logFrequencyProfile (transform1 f)) 2 volume
  logBound : ∃ M : ℝ, ∀ u, ‖logFrequencyProfile (transform1 f) u‖ ≤ M

theorem GramData.logContinuous {f : ℝ → ℝ} (hf : GramData f) :
    Continuous (logFrequencyProfile (transform1 f)) :=
  (Complex.continuous_ofReal.comp Real.continuous_exp).mul
    ((transform1_of_integrable_continuous hf.integrable).comp Real.continuous_exp)

theorem gramData_of_smooth_compact {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : GramData f := by
  obtain ⟨G, hG⟩ := transform1_schwartz hf hs
  obtain ⟨_, hm, M, hb⟩ := schwartz_logFrequency G
  rw [hG] at hm hb
  exact ⟨hf.continuous, hf.continuous.integrable_of_hasCompactSupport hs,
    hs.exists_bound_of_continuous hf.continuous, hm, M, hb⟩

private theorem decay_norm_integral : (∫ t, ‖decay t‖ ∂positiveTime) = 1 := by
  simpa only [decay, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using
    integral_exp_neg_Ioi_zero

private theorem frequency_log_bound (a : ℝ) {f : ℝ → ℂ} {M : ℝ}
    (hb : ∀ u, ‖logFrequencyProfile f u‖ ≤ M) (u : ℝ) :
    ‖logFrequencyProfile (frequencyCayley a f) u‖ ≤ 3*M := by
  rw [logFrequencyProfile_cayley]
  have hL : ‖scaledLogResolvent a (logFrequencyProfile f) u‖ ≤ M := by
    unfold scaledLogResolvent
    have h := norm_integral_le_of_norm_le
      (f := fun t => decay t * logFrequencyProfile f (u-t/a)) (decay_integrable.norm.mul_const M)
      (ae_of_all _ fun t => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    rwa [integral_mul_const, decay_norm_integral, one_mul] at h
  calc
    _ ≤ ‖logFrequencyProfile f u‖ + ‖2 * scaledLogResolvent a (logFrequencyProfile f) u‖ :=
      norm_sub_le _ _
    _ ≤ 3*M := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith [hb u]

private theorem profile_bound (a : ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hb : ∀ r, ‖f r‖ ≤ M) (r : ℝ) : ‖profileCayley a f r‖ ≤ 3*M := by
  have hD : Integrable (fun t => Real.exp (-t)) positiveTime :=
    integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0 |>.congr
      (ae_of_all _ fun t => by simp)
  have hL : ‖profileResolvent a f r‖ ≤ M := by
    unfold profileResolvent
    have h := norm_integral_le_of_norm_le
      (f := fun t => profileKernel a f t r) (hD.mul_const M)
      (ae_of_all _ fun t => by
        rw [profileKernel, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le)
    rwa [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul] at h
  calc
    _ ≤ ‖f r‖ + ‖2 * profileResolvent a f r‖ := norm_sub_le _ _
    _ ≤ 3*M := by
      rw [norm_mul, Real.norm_ofNat]
      linarith [hb r]

theorem transform1_lower (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ}
    (hf : Continuous f) (hi : Integrable f) (ξ : ℝ) :
    transform1 (lower k f) ξ = frequencyCayley (k : ℝ) (transform1 f) ξ :=
  transform1_profileCayley (by exact_mod_cast hk) hf hi ξ

theorem GramData.lower (k : ℕ) (hk : 0 < k) {f : ℝ → ℝ} (hf : GramData f) :
    GramData (lower k f) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨A, hA⟩ := hf.bound
  obtain ⟨M, hM⟩ := hf.logBound
  have hFour := funext (transform1_lower k hk hf.continuous hf.integrable)
  refine ⟨profileCayley_continuous _ hf.continuous A hA,
    profileCayley_integrable hk' hf.continuous hf.integrable,
    ⟨3*A, profile_bound _ hA⟩, ?_, 3*M, ?_⟩
  · rw [hFour]
    exact (Lp.memLp _).ae_eq (scaledFrequencyDilation_cayley_ae _ hf.logContinuous hf.logMem M hM)
  · rw [hFour]
    exact frequency_log_bound _ hM

theorem GramData.lowerAll (l : ℕ) {f : ℝ → ℝ} (hf : GramData f) :
    GramData (lowerAll l f) := by
  induction l generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (hf.lower (k + 1) (Nat.succ_pos k))

/-- Complex Fourier pairing for the positive ray with weight `ξ dξ`. -/
def radialGram (f g : ℝ → ℝ) : ℂ :=
  ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 f ξ) * transform1 g ξ)

theorem lower_radialGram (k : ℕ) (hk : 0 < k) {f g : ℝ → ℝ}
    (hf : GramData f) (hg : GramData g) : radialGram (lower k f) (lower k g) = radialGram f g := by
  obtain ⟨M, hM⟩ := hf.logBound
  obtain ⟨N, hN⟩ := hg.logBound
  unfold radialGram
  simp_rw [transform1_lower k hk hf.continuous hf.integrable,
    transform1_lower k hk hg.continuous hg.integrable]
  exact frequencyCayley_inner (k : ℝ) hf.logContinuous hg.logContinuous hf.logMem hg.logMem M N hM hN

theorem lowerAll_radialGram (l : ℕ) {f g : ℝ → ℝ} (hf : GramData f) (hg : GramData g) :
    radialGram (lowerAll l f) (lowerAll l g) = radialGram f g := by
  induction l generalizing f g with
  | zero => rfl
  | succ k ih =>
    change radialGram (lowerAll k (lower (k+1) f)) (lowerAll k (lower (k+1) g)) = _
    exact (ih (hf.lower _ (Nat.succ_pos k)) (hg.lower _ (Nat.succ_pos k))).trans
      (lower_radialGram _ (Nat.succ_pos k) hf hg)

theorem GramData.weightedIntegrable {f : ℝ → ℝ} (hf : GramData f) :
    IntegrableOn (fun ξ : ℝ => ξ * ‖transform1 f ξ‖^2) (Ioi 0) := by
  apply (integrable_comp_exp (fun ξ : ℝ => ξ * ‖transform1 f ξ‖^2)).1
  have hi := (memLp_two_iff_integrable_sq_norm hf.logMem.aestronglyMeasurable).1 hf.logMem
  apply hi.congr
  exact ae_of_all _ fun u => by
    simp only [logFrequencyProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), smul_eq_mul]
    ring

end QG.Scalar.Measurements.Area.Cone
