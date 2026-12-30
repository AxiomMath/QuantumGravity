import QG.Canonical.BlackHoles.BodyPlacement
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFibreCovariance
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth profiles near an eight-leg scalar shell of prescribed energy. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Binding
open scoped Classical ContDiff Topology

namespace QG.Scalar.Microscopic.PhysicalHardShellCutoffs

private theorem length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)

private def bump (a : ℝ) {r : ℝ} (hr : 0 < r) : ContDiffBump a :=
  ⟨r / 2, r, by positivity, by linarith⟩

private theorem bump_bound {a r t : ℝ} {hr : 0 < r} (h : bump a hr t ≠ 0) :
    |t - a| < r := by
  have ht : t ∈ Function.support (bump a hr) := h
  simpa only [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq, bump] using ht

private theorem bump_center (a : ℝ) {r : ℝ} (hr : 0 < r) : bump a hr a = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_self]
  exact (div_pos hr (by norm_num)).le

private def leg (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (k : Space3) : ℝ :=
  bump ((e/8)^2) (show 0 < (e/8)*(δ/16) by positivity) (frequency c k ^ 2)

private def raw (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (k : Shell 8) : ℝ :=
  (∏ i, leg c he hδ (k i)) * bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c k‖ ^ 2)

private theorem leg_bound (c : Constants) {e δ : ℝ} {he : 0 < e} {hδ : 0 < δ}
    {k : Space3} (h : leg c he hδ k ≠ 0) : |frequency c k - e/8| < δ/16 := by
  have hcut := bump_bound h
  have hf : 0 ≤ frequency c k := mul_nonneg (length_pos c).le (norm_nonneg _)
  rw [show frequency c k ^ 2 - (e/8)^2 = (frequency c k - e/8) * (frequency c k + e/8) by ring,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ frequency c k + e/8)] at hcut
  apply (lt_of_mul_lt_mul_right (a := e/8) ?_ (by positivity))
  calc
    |frequency c k - e/8| * (e/8) ≤ |frequency c k - e/8| * (frequency c k + e/8) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ < (δ/16) * (e/8) := by simpa only [mul_comm (δ/16)] using hcut

private theorem raw_pointwise (c : Constants) {e δ : ℝ} {he : 0 < e} {hδ : 0 < δ}
    {k : Shell 8} (h : raw c he hδ k ≠ 0) :
    (∀ i, |frequency c (k i) - e/8| ≤ δ/16) ∧ ‖Body.momentum c k‖ ≤ δ := by
  constructor
  · intro i
    have hp : (∏ j : Fin 8, leg c he hδ (k j)) ≠ 0 := left_ne_zero_of_mul h
    apply (leg_bound c (he := he) (hδ := hδ) (k := k i) ?_).le
    exact fun hz => hp (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  · have hr : bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c k‖ ^ 2) ≠ 0 := right_ne_zero_of_mul h
    have hs := bump_bound hr
    rw [sub_zero, abs_of_nonneg (sq_nonneg (‖Body.momentum c k‖))] at hs
    nlinarith [norm_nonneg (Body.momentum c k)]

private theorem energy_bound (c : Constants) {e δ : ℝ} {k : Shell 8}
    (h : ∀ i, |frequency c (k i) - e/8| ≤ δ/16) : |Body.energy c k - e| ≤ δ/2 := by
  have heq : Body.energy c k - e = ∑ i, (frequency c (k i) - e/8) := by
    simp [Body.energy, Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc
    _ ≤ ∑ i : Fin 8, |frequency c (k i) - e/8| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 8, δ/16 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp; ring

private theorem raw_smooth (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (raw c he hδ) := by
  unfold raw
  apply ContDiff.mul
  · apply contDiff_prod
    intro i _
    unfold leg
    apply (bump ((e/8)^2) (show 0 < (e/8)*(δ/16) by positivity)).contDiff.comp
    have h : ContDiff ℝ ∞ (fun k : Shell 8 => ‖k i‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ Space3 i)
    simpa only [frequency, mul_pow] using
      (contDiff_const (c := c.length ^ 2)).mul h
  · apply (bump 0 (sq_pos_of_pos hδ)).contDiff.comp
    apply (contDiff_norm_sq ℝ).comp
    unfold Body.momentum
    fun_prop

private theorem raw_support (c : Constants) {e δ : ℝ} {he : 0 < e} {hδ : 0 < δ} :
    tsupport (raw c he hδ) ⊆
      {k | (∀ i, |frequency c (k i) - e/8| ≤ δ/16) ∧ ‖Body.momentum c k‖ ≤ δ} := by
  apply closure_minimal (fun k hk => raw_pointwise c hk)
  change IsClosed ({k : Shell 8 | ∀ i, |frequency c (k i) - e/8| ≤ δ/16} ∩
    {k : Shell 8 | ‖Body.momentum c k‖ ≤ δ})
  apply IsClosed.inter
  · rw [show {k : Shell 8 | ∀ i, |frequency c (k i) - e/8| ≤ δ/16} =
      ⋂ i : Fin 8, {k : Shell 8 | |frequency c (k i) - e/8| ≤ δ/16} by ext k; simp]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    unfold frequency
    fun_prop
  · apply isClosed_le _ continuous_const
    unfold Body.momentum
    fun_prop

private theorem raw_compact (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    HasCompactSupport (raw c he hδ) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Shell 8) ((e/8 + δ/16)/c.length))
  intro k hk
  by_contra! hn
  apply hk
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) (length_pos c).le)).2
  intro i
  apply (le_div_iff₀ (length_pos c)).2
  have h := le_of_abs_le ((raw_pointwise c hn).1 i)
  unfold frequency at h
  linarith

theorem energy_perm (c : Constants) {n : ℕ} (k : Shell n) (p : Equiv.Perm (Fin n)) :
    Body.energy c (k ∘ p) = Body.energy c k := Equiv.sum_comp p (fun i => frequency c (k i))

private theorem momentum_perm (c : Constants) {n : ℕ} (k : Shell n) (p : Equiv.Perm (Fin n)) :
    Body.momentum c (k ∘ p) = Body.momentum c k :=
  congrArg (c.length • ·) (Equiv.sum_comp p k)

private theorem raw_perm (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ)
    (k : Shell 8) (p : Equiv.Perm (Fin 8)) : raw c he hδ (k ∘ p) = raw c he hδ k := by
  unfold raw
  rw [momentum_perm]
  exact congrArg (· * bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c k‖ ^ 2))
    (Equiv.prod_comp p (fun i => leg c he hδ (k i)))

private theorem raw_rotate (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 8) :
    raw c he hδ (vacancyShellIsometry R 8 k) = raw c he hδ k := by
  have hp : Body.momentum c (vacancyShellIsometry R 8 k) = R (Body.momentum c k) :=
    congrArg Prod.snd (vacancyTotals_isometry c R k)
  simp only [raw, hp, leg, frequency, vacancyShellIsometry_apply, R.norm_map]

private theorem raw_nonzero (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) :
    ∃ k, raw c he hδ k ≠ 0 := by
  let a : Space3 := ((e/8)/c.length) • axis 0
  let k : Shell 8 := ![a, -a, a, -a, a, -a, a, -a]
  have ha : frequency c a = e/8 := by
    unfold frequency a
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) (length_pos c))]
    have haxis : ‖axis (0 : Axis)‖ = 1 := by simp [axis]
    rw [haxis, mul_one]
    field_simp [(length_pos c).ne']
  have han : frequency c (-a) = e/8 := by simpa only [frequency, norm_neg] using ha
  have hk (i : Fin 8) : frequency c (k i) = e/8 := by
    fin_cases i <;> first | exact ha | exact han
  have hp : Body.momentum c k = 0 := by
    simp [Body.momentum, k, Fin.sum_univ_succ]
  refine ⟨k, ?_⟩
  have hone : raw c he hδ k = 1 := by
    simp [raw, leg, hk, hp, bump_center]
  rw [hone]
  exact one_ne_zero

/-- A real, smooth, normalized, rotation-invariant symmetric profile in the
Cartesian Lebesgue shell, with independently specified positive centre and width. -/
structure Profile (c : Constants) (e δ : ℝ) where
  fn : Shell 8 → ℝ
  smooth : ContDiff ℝ ∞ fn
  compact : HasCompactSupport fn
  perm : ∀ k (p : Equiv.Perm (Fin 8)), fn (k ∘ p) = fn k
  rotate : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) k, fn (vacancyShellIsometry R 8 k) = fn k
  support : ∀ k ∈ tsupport fn,
    (∀ i, |frequency c (k i) - e/8| ≤ δ/16) ∧
    |Body.energy c k - e| ≤ δ/2 ∧ ‖Body.momentum c k‖ ≤ δ
  normalized : (∫ k, fn k ^ 2) = 1

private theorem sq_integral_pos {f : Shell 8 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    {k : Shell 8} (hk : f k ≠ 0) : 0 < ∫ p, f p ^ 2 := by
  let q (p : Shell 8) := f p ^ 2
  have hq : Continuous q := hf.pow 2
  have hcq : HasCompactSupport q := hc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hi : Integrable q volume := hq.integrable_of_hasCompactSupport hcq
  exact integral_pos_of_integrable_nonneg_nonzero hq hi (fun p => sq_nonneg (f p))
    (show q k ≠ 0 from pow_ne_zero _ hk)

set_option maxHeartbeats 1000000 in
/-- The cutoff is nonzero on a configuration of four opposite equal-length
pairs. Radial and total-momentum cutoffs give compact support and exact symmetries. -/
def profile (c : Constants) {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ) : Profile c e δ := by
  let f := raw c he hδ
  let Z : ℝ := ∫ k, f k ^ 2
  have hf : ContDiff ℝ ∞ f := raw_smooth c he hδ
  have hc : HasCompactSupport f := raw_compact c he hδ
  have hZ : 0 < Z := by
    obtain ⟨k, hk⟩ := raw_nonzero c he hδ
    exact sq_integral_pos (f := f) hf.continuous hc hk
  refine ⟨fun k => (Real.sqrt Z)⁻¹ * f k, contDiff_const.mul hf,
    hc.comp_left (g := fun t => (Real.sqrt Z)⁻¹ * t) (mul_zero _), ?_, ?_, ?_, ?_⟩
  · intro k p
    rw [show f (k ∘ p) = f k from raw_perm c he hδ k p]
  · intro R k
    rw [show f (vacancyShellIsometry R 8 k) = f k from raw_rotate c he hδ R k]
  · intro k hk
    have hsubset : Function.support (fun p => (Real.sqrt Z)⁻¹ * f p) ⊆ Function.support f := by
      intro p hp hz
      change (Real.sqrt Z)⁻¹ * f p ≠ 0 at hp
      exact hp (by rw [hz, mul_zero])
    have hkf : k ∈ tsupport f :=
      closure_mono hsubset hk
    obtain ⟨hleg, hmom⟩ := raw_support c hkf
    exact ⟨hleg, energy_bound c hleg, hmom⟩
  · simp_rw [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hZ.le]
    exact inv_mul_cancel₀ hZ.ne'

end QG.Scalar.Microscopic.PhysicalHardShellCutoffs
