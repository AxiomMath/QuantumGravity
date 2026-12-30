import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis
import QG.Witness.Apparatus

/-! Volume V's smooth cutoff in the physical old-clock line coordinate. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set QG.ScalarModel QG.Recognition
open QG.ScalarModel.BH hiding HighClock
open QG.Canonical.BH (HighClock)
open QG.Canonical.MovingProduct
open scoped ContDiff Topology

namespace QG.Scalar.Binding.OccupiedTrim

private theorem radius_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem length_pos (s : Schedule) (j : ℕ) : 0 < r j * s.h j :=
  mul_pos (radius_pos j) ((s.slow s.h (by simp)).2.2 j)

/-- The lower taper rises between six and eight installed lengths. The upper
taper falls between one half and three quarters of the fourth power. -/
def w (s : Schedule) (j : ℕ) (u : ℝ) : ℝ :=
  let d := r j * s.h j
  let R := r j ^ 4
  Real.smoothTransition ((u - 6 * d) / (2 * d)) *
    Real.smoothTransition ((3 * R / 4 - u) / (R / 4))

theorem w_smooth (s : Schedule) (j : ℕ) : ContDiff ℝ ∞ (w s j) := by
  unfold w
  dsimp only
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem w_range (s : Schedule) (j : ℕ) (u : ℝ) : w s j u ∈ Icc (0 : ℝ) 1 := by
  unfold w
  dsimp only
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem w_support (s : Schedule) (j : ℕ) :
    tsupport (w s j) ⊆ Ioo (4 * r j * s.h j) (r j ^ 4) := by
  have hd := length_pos s j
  have hR : 0 < r j ^ 4 := pow_pos (radius_pos j) _
  have hsmall : tsupport (w s j) ⊆ Icc (6 * (r j * s.h j)) (3 * r j ^ 4 / 4) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    change w s j u ≠ 0 at hu
    unfold w at hu
    dsimp only at hu
    obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp hu
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact hleft (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by positivity)))
    · by_contra! h
      exact hright (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by positivity)))
  intro u hu
  obtain ⟨hl, hr⟩ := hsmall hu
  constructor <;> linarith only [hd, hR, hl, hr]

theorem w_plateau (s : Schedule) (j : ℕ) {u : ℝ}
    (hu : u ∈ Icc (8 * r j * s.h j) (r j ^ 4 / 2)) : w s j u = 1 := by
  have hd := length_pos s j
  have hR : 0 < r j ^ 4 := pow_pos (radius_pos j) _
  have hl : 1 ≤ (u - 6 * (r j * s.h j)) / (2 * (r j * s.h j)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hu.1])
  have hr : 1 ≤ (3 * r j ^ 4 / 4 - u) / (r j ^ 4 / 4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hu.2])
  simp only [w, Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hr,
    one_mul]

/-- Subpower growth separates the plateau endpoints on every sufficiently high dyad. -/
theorem w_plateau_separation (s : Schedule) :
    ∀ᶠ j in atTop, 8 * r j * s.h j < r j ^ 4 / 2 := by
  have hdyad : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(s.slow s.h (by simp)).2.1 1 one_pos,
    hdyad.eventually_ge_atTop (5 : ℝ)] with j hj hR
  have hr := radius_pos j
  have hh : s.h j ≤ r j := (le_abs_self _).trans (by simpa only [zero_add, Real.rpow_one] using hj)
  have hs : (16 : ℝ) < r j ^ 2 := by nlinarith only [hR, sq_nonneg (r j - 5)]
  have h := mul_lt_mul_of_pos_right hs (pow_pos hr (2 : ℕ))
  have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * r j by positivity)
  have hpow : r j ^ 2 * r j ^ 2 = r j ^ 4 := by ring
  nlinarith only [h, hmul, hpow]

private theorem transition_deriv_bound :
    ∃ C ≥ (0 : ℝ), ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := hs.continuous_deriv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds ht] with v hv using Real.smoothTransition.zero_of_nonpos hv.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_left _ _
  rcases le_or_gt t 1 with ht' | ht'
  · simpa only [Real.norm_eq_abs] using (hC t ⟨ht, ht'⟩).trans (le_max_right 0 C)
  · have he : Real.smoothTransition =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht'] with v hv using Real.smoothTransition.one_of_one_le hv.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_left _ _

/-- A single constant works for every schedule, at all sufficiently high dyads
of that schedule and at every point on the real line. -/
theorem w_deriv_uniform : ∃ K ≥ (0 : ℝ), ∀ s : Schedule, ∀ᶠ j in atTop, ∀ u,
    |deriv (w s j) u| ≤ K / (r j * s.h j) := by
  obtain ⟨K, hK, hstep⟩ := transition_deriv_bound
  refine ⟨K, hK, fun s => ?_⟩
  filter_upwards [w_plateau_separation s] with j hj
  intro u
  let d := r j * s.h j
  let R := r j ^ 4
  let lo : ℝ → ℝ := fun t => (t - 6 * d) / (2 * d)
  let hi : ℝ → ℝ := fun t => (3 * R / 4 - t) / (R / 4)
  have hd : 0 < d := length_pos s j
  have hR : 0 < R := pow_pos (radius_pos j) _
  have hwidth : 2 * d ≤ R / 4 := by dsimp [d, R]; linarith
  have hlo : HasDerivAt lo (1 / (2 * d)) u := by
    simpa only [lo, id] using (((hasDerivAt_id u).sub_const (6 * d)).div_const (2 * d))
  have hhi : HasDerivAt hi (-1 / (R / 4)) u := by
    simpa only [hi, id] using (((hasDerivAt_id u).const_sub (3 * R / 4)).div_const (R / 4))
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
  have hlow := (hdiff (lo u)).hasDerivAt.comp u hlo
  have hhigh := (hdiff (hi u)).hasDerivAt.comp u hhi
  have hw := hlow.mul hhigh
  have hprod (t k v : ℝ) :
      |deriv Real.smoothTransition t * k * Real.smoothTransition v| ≤ K * |k| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hstep t) (abs_nonneg k))
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by positivity)).trans_eq
        (mul_one _)
  change |deriv (Real.smoothTransition ∘ lo * Real.smoothTransition ∘ hi) u| ≤ K / d
  rw [hw.deriv]
  change |deriv Real.smoothTransition (lo u) * (1 / (2 * d)) * Real.smoothTransition (hi u) +
    Real.smoothTransition (lo u) * (deriv Real.smoothTransition (hi u) * (-1 / (R / 4)))| ≤ K / d
  rw [mul_comm (Real.smoothTransition (lo u))]
  calc
    _ ≤ |deriv Real.smoothTransition (lo u) * (1 / (2 * d)) * Real.smoothTransition (hi u)| +
        |deriv Real.smoothTransition (hi u) * (-1 / (R / 4)) * Real.smoothTransition (lo u)| :=
      abs_add_le _ _
    _ ≤ K / (2 * d) + K / (R / 4) := by
      apply add_le_add
      · simpa only [abs_of_pos (by positivity : 0 < (1 : ℝ) / (2 * d)), mul_one_div] using
          hprod (lo u) (1 / (2 * d)) (hi u)
      · simpa only [neg_div, abs_neg, abs_of_pos (by positivity : 0 < (1 : ℝ) / (R / 4)),
          mul_one_div] using hprod (hi u) (-1 / (R / 4)) (lo u)
    _ ≤ K / (2 * d) + K / (2 * d) :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hK (by positivity) hwidth)
    _ = K / d := by ring

open MovingOldAnalysis (lineEvent lineProjection)
open private lineEvent_measurable lineProjection_adjoint from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOldAnalysis

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}
  (clock : HighClock x f J) (a : Cell)

private def signedSpeed : ℝ :=
  (if a.positive then 1 else -1) * clockSpeed clock.s a.dyad

private theorem signedSpeed_ne_zero : signedSpeed clock a ≠ 0 := by
  have hs : (if a.positive then (1 : ℝ) else -1) ≠ 0 := by
    cases a.positive <;> simp
  unfold signedSpeed clockSpeed gain
  exact mul_ne_zero hs (inv_ne_zero (Real.rpow_pos_of_pos (radius_pos _) _).ne')

private def symbol (z : ℝ) : ℂ := (w clock.s a.dyad (z / signedSpeed clock a) : ℝ)

private theorem symbol_norm_le (z : ℝ) : ‖symbol clock a z‖ ≤ 1 := by
  have hw := w_range clock.s a.dyad (z / signedSpeed clock a)
  change ‖(↑(w clock.s a.dyad (z / signedSpeed clock a)) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg hw.1]
  exact hw.2

private theorem symbol_borel : IsBoundedBorel (symbol clock a) := by
  have h : Continuous (fun z : ℝ => w clock.s a.dyad (z / signedSpeed clock a)) :=
    (w_smooth clock.s a.dyad).continuous.comp (continuous_id.div_const _)
  exact ⟨(Complex.continuous_ofReal.comp h).measurable, 1, symbol_norm_le clock a⟩

private theorem symbol_zero_outside {z : ℝ} (hz : z ∉ lineEvent clock a) : symbol clock a z = 0 := by
  have h : z / signedSpeed clock a ∉ Ioo (4 * r a.dyad * clock.s.h a.dyad) (r a.dyad ^ 4) := by
    intro hu
    apply hz
    refine ⟨z / signedSpeed clock a, hu, ?_⟩
    change signedSpeed clock a * (z / signedSpeed clock a) = z
    rw [mul_comm, div_mul_cancel₀ _ (signedSpeed_ne_zero clock a)]
  unfold symbol
  rw [image_eq_zero_of_notMem_tsupport (fun hu => h (w_support clock.s a.dyad hu)),
    Complex.ofReal_zero]

/-- Evaluate the real cutoff at the signed, unwound time and pull it back
from the spectral line of the actual joined clock block. -/
def multiplier : Op (clock.H a.dyad) :=
  (clock.join a.dyad).right.pull (clock.line.X.bounded (symbol clock a))

theorem multiplier_eq : multiplier clock a = (clock.join a.dyad).right.pull
    (clock.line.X.bounded fun z => (w clock.s a.dyad
      (z / ((if a.positive then 1 else -1) * clockSpeed clock.s a.dyad)) : ℂ)) :=
  rfl

theorem multiplier_adjoint : (multiplier clock a).adjoint = multiplier clock a := by
  have hreal : star (symbol clock a) = symbol clock a := by
    funext z
    change star ((w clock.s a.dyad (z / signedSpeed clock a) : ℝ) : ℂ) = _
    simp [symbol]
  unfold multiplier
  rw [← QG.Witness.pullAdjoint, boundedAdj _ (symbol_borel clock a), hreal]

theorem multiplier_norm_le : ‖multiplier clock a‖ ≤ 1 :=
  (QG.Witness.pullNorm _ _).trans (boundedNorm _ (symbol_borel clock a) zero_le_one
    (symbol_norm_le clock a))

theorem line_mul_multiplier : lineProjection clock a * multiplier clock a = multiplier clock a := by
  let S := lineEvent clock a
  have hS : MeasurableSet S := lineEvent_measurable clock a
  have hcut : ind S * symbol clock a = symbol clock a := by
    funext z
    by_cases hz : z ∈ S
    · simp [ind, hz]
    · simp [ind, hz, symbol_zero_outside clock a hz]
  have hspectral (v : clock.line.H.E) :
      clock.line.X.P S (clock.line.X.bounded (symbol clock a) v) =
        clock.line.X.bounded (symbol clock a) v := by
    rw [← boundedInd _ hS, boundedMul _ (indBB hS) (symbol_borel clock a), hcut]
  let K := clock.join a.dyad
  change K.right.pull (clock.line.X.P S) * K.right.pull (clock.line.X.bounded (symbol clock a)) =
    K.right.pull (clock.line.X.bounded (symbol clock a))
  apply onTotal (QG.Witness.pairTotal K)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, K.second, hspectral]

theorem multiplier_mul_line : multiplier clock a * lineProjection clock a = multiplier clock a := by
  have h := congrArg star (line_mul_multiplier clock a)
  simpa only [star_mul, star_eq_adjoint, multiplier_adjoint, lineProjection_adjoint] using h

end QG.Scalar.Binding.OccupiedTrim
