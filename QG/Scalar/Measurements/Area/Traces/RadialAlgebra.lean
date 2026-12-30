import QG.Scalar.Measurements.Area.Traces.RadialGram

/-! Commutation and linearity of the radial Cayley factors. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate Interval InnerProductSpace ENNReal Topology

namespace QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Laboratory

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private profileKernel profileResolvent profileCayley profileCayley_continuous
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private profile_bound from QG.Scalar.Measurements.Area.Traces.RadialGram

private theorem decay_real_integrable :
    Integrable (fun t : ℝ => Real.exp (-t)) positiveTime :=
  integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0 |>.congr (ae_of_all _ fun _ => by simp)

private theorem profileKernel_integrableAt {f : ℝ → ℝ} (hc : Continuous f) {M : ℝ}
    (hf : ∀ r, ‖f r‖ ≤ M) (a r : ℝ) :
    Integrable (fun t => profileKernel a f t r) positiveTime := by
  refine (decay_real_integrable.mul_const M).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold profileKernel
    fun_prop
  · exact ae_of_all _ fun t => by
      rw [profileKernel, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hf _) (Real.exp_pos _).le

private theorem profileResolvent_smul (a c : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    profileResolvent a (c • f) r = c * profileResolvent a f r := by
  rw [profileResolvent, profileResolvent, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [profileKernel, mul_left_comm])

private theorem profileResolvent_add (a : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hN : ∀ r, ‖g r‖ ≤ N) (r : ℝ) :
    profileResolvent a (f+g) r = profileResolvent a f r + profileResolvent a g r := by
  rw [profileResolvent, profileResolvent, profileResolvent, ← integral_add
    (profileKernel_integrableAt hf hM a r) (profileKernel_integrableAt hg hN a r)]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp [profileKernel, mul_add])

theorem lower_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    lower k (c • f) = c • lower k f := by
  funext r
  unfold lower profileCayley
  rw [profileResolvent_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem lower_add (k : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hN : ∀ r, ‖g r‖ ≤ N) :
    lower k (f+g) = lower k f + lower k g := by
  funext r
  unfold lower profileCayley
  simp only [Pi.add_apply]
  rw [profileResolvent_add _ hf hg hM hN]
  ring

theorem lower_continuous_bounded (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ r, ‖f r‖ ≤ M) : Continuous (lower k f) ∧ ∀ r, ‖lower k f r‖ ≤ 3*M :=
  ⟨profileCayley_continuous _ hf _ hM, profile_bound _ hM⟩

theorem lowerAll_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    lowerAll k (c • f) = c • lowerAll k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [lowerAll, lowerAll, lower_smul, ih]

theorem lowerAll_add (k : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (hN : ∀ r, ‖g r‖ ≤ N) :
    lowerAll k (f+g) = lowerAll k f + lowerAll k g := by
  induction k generalizing f g M N with
  | zero => rfl
  | succ k ih =>
    rw [lowerAll, lowerAll, lowerAll, lower_add _ hf hg hM hN]
    obtain ⟨hf', hM'⟩ := lower_continuous_bounded (k+1) hf hM
    obtain ⟨hg', hN'⟩ := lower_continuous_bounded (k+1) hg hN
    exact ih hf' hg' hM' hN'

private theorem profileResolvent_continuous (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) : Continuous (profileResolvent a f) := by
  have h := (hf.sub (profileCayley_continuous a hf M hM)).const_mul (1/2 : ℝ)
  convert h using 1
  ext r
  simp only [profileCayley, Pi.sub_apply]
  ring

private theorem profileResolvent_bound (a : ℝ) {f : ℝ → ℝ} {M : ℝ}
    (hb : ∀ r, ‖f r‖ ≤ M) (r : ℝ) : ‖profileResolvent a f r‖ ≤ M := by
  unfold profileResolvent
  have h := norm_integral_le_of_norm_le
    (f := fun t => profileKernel a f t r) (decay_real_integrable.mul_const M)
    (ae_of_all _ fun t => by
      rw [profileKernel, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le)
  rwa [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul] at h

private theorem profileResolvent_commute (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (r : ℝ) :
    profileResolvent a (profileResolvent b f) r = profileResolvent b (profileResolvent a f) r := by
  let K : ℝ × ℝ → ℝ := fun x => Real.exp (-x.1) * Real.exp (-x.2) *
    f (Real.exp (x.2/b) * (Real.exp (x.1/a)*r))
  have hK : Continuous K := by unfold K; fun_prop
  have hKi : Integrable K (positiveTime.prod positiveTime) := by
    refine ((decay_real_integrable.mul_const M).mul_prod decay_real_integrable).mono'
      hK.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    dsimp only [K]
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_right_comm _ M]
    gcongr
    exact hM _
  have hs := integral_integral_swap (f := fun t s => K (t,s)) hKi
  calc
    _ = ∫ t, (∫ s, K (t,s) ∂positiveTime) ∂positiveTime := by
      unfold profileResolvent profileKernel
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun _ => by simp only [K, mul_assoc]
    _ = ∫ s, (∫ t, K (t,s) ∂positiveTime) ∂positiveTime := hs
    _ = _ := by
      unfold profileResolvent profileKernel
      apply integral_congr_ae
      exact ae_of_all _ fun s => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun t => by
          dsimp only [K]
          rw [mul_comm (Real.exp (-t)) (Real.exp (-s)),
            ← mul_assoc (Real.exp (s/b)), ← mul_assoc (Real.exp (t/a)),
            mul_comm (Real.exp (s/b)) (Real.exp (t/a))]
          ring

private theorem profileResolvent_cayley (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) (r : ℝ) :
    profileResolvent a (profileCayley b f) r =
      profileResolvent a f r - 2*profileResolvent a (profileResolvent b f) r := by
  let g := profileResolvent b f
  have hEq : profileCayley b f = f + (-2 : ℝ) • g := by
    ext t
    simp only [profileCayley, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g]
    ring
  have hg := profileResolvent_continuous b hf hM
  have hgM x : ‖((-2 : ℝ) • g) x‖ ≤ 2*M := by
    rw [Pi.smul_apply, norm_smul]
    norm_num
    exact profileResolvent_bound b hM x
  rw [hEq, profileResolvent_add a hf (hg.const_smul _) hM hgM, profileResolvent_smul]
  ring

theorem lower_commute (k l : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ r, ‖f r‖ ≤ M) : lower k (lower l f) = lower l (lower k f) := by
  ext r
  simp only [lower]
  change profileCayley (l : ℝ) f r -
    2 * profileResolvent (k : ℝ) (profileCayley (l : ℝ) f) r =
    profileCayley (k : ℝ) f r - 2 * profileResolvent (l : ℝ) (profileCayley (k : ℝ) f) r
  rw [profileResolvent_cayley _ _ hf hM, profileResolvent_cayley _ _ hf hM,
    profileResolvent_commute (k : ℝ) (l : ℝ) hf hM]
  unfold profileCayley
  ring

/-- Lower degrees from `n+1` to one, omitting the last degree-one factor. -/
def lowerAboveOne : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => lowerAboveOne n (lower (n+2) f)

theorem lowerAll_succ_eq (n : ℕ) {f : ℝ → ℝ} (hc : Continuous f) {M : ℝ}
    (hM : ∀ r, ‖f r‖ ≤ M) :
    lowerAll (n+1) f = lowerAboveOne n (lower 1 f) := by
  induction n generalizing f M with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hc', hM'⟩ := lower_continuous_bounded (n+2) hc hM
    change lowerAll (n+1) (lower (n+2) f) = lowerAboveOne n (lower (n+2) (lower 1 f))
    rw [ih hc' hM', lower_commute 1 (n+2) hc hM]

theorem GramData.lowerAboveOne (n : ℕ) {f : ℝ → ℝ} (hf : GramData f) :
    GramData (Cone.lowerAboveOne n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => exact ih (hf.lower (n+2) (by omega))

theorem lowerAboveOne_radialGram (n : ℕ) {f g : ℝ → ℝ} (hf : GramData f) (hg : GramData g) :
    radialGram (lowerAboveOne n f) (lowerAboveOne n g) = radialGram f g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change radialGram (lowerAboveOne n (lower (n+2) f)) (lowerAboveOne n (lower (n+2) g)) = _
    have hn : 0 < n+2 := by omega
    exact (ih (hf.lower _ hn) (hg.lower _ hn)).trans (lower_radialGram _ hn hf hg)

end QG.Scalar.Measurements.Area.Cone
