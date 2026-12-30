import QG.Scalar.BlackHoles.Barriers.RadialWaves.Volterra

/-! Frequency-dependent first order systems, normalized at the left end.
We construct their solutions by ordered iteration with factorial bounds. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The estimates are local in complex frequency and global in the radial coordinate. -/
structure KernelOn (K : ℂ → ℝ → E → E) (U : Set ℂ) (m : ℝ → ℝ) : Prop where
  isOpen : IsOpen U
  cont : Continuous m
  int : Integrable m
  nonneg : ∀ t, 0 ≤ m t
  bound : ∀ z ∈ U, ∀ t q, ‖K z t q‖ ≤ m t * ‖q‖
  continuous : ∀ z ∈ U, ∀ {f : ℝ → E}, Continuous f → Continuous (fun t => K z t (f t))
  diff : ∀ t, ∀ z ∈ U, ∀ {f : ℂ → E}, DifferentiableAt ℂ f z →
    DifferentiableAt ℂ (fun w => K w t (f w)) z
  linear : ∀ z ∈ U, ∀ t, ∀ {a : ℕ → E} {y}, HasSum a y →
    HasSum (fun n => K z t (a n)) (K z t y)

variable (K : ℂ → ℝ → E → E) (b : E)

def iterateWave : ℕ → ℂ → ℝ → E
  | 0, _, _ => b
  | n+1, z, x => ∫ t in Iic x, K z t (iterateWave n z t)

def seriesWave (z : ℂ) (t : ℝ) : E := ∑' n, iterateWave K b n z t

def exitWave (z : ℂ) : E := b + ∫ t, K z t (seriesWave K b z t)

variable {K b} {U : Set ℂ} {m : ℝ → ℝ} {z : ℂ}

theorem iterate_bound (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (n : ℕ) (t : ℝ) :
    ‖iterateWave K b n z t‖ ≤ majorant m n t := by
  induction n generalizing t with
  | zero => simpa [iterateWave, majorant] using hb
  | succ n ih =>
    rw [iterateWave, ← majorant_step h.cont h.int h.nonneg n t]
    refine norm_integral_le_of_norm_le (majorant_integrable h.cont h.int h.nonneg n).integrableOn
      (.of_forall fun x => ?_)
    exact (h.bound z hz x _).trans (mul_le_mul_of_nonneg_left (ih x) (h.nonneg x))

theorem iterate_uniform (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (n : ℕ) (t : ℝ) :
    ‖iterateWave K b n z t‖ ≤ (∫ u, m u)^n / n.factorial :=
  (iterate_bound h hb hz n t).trans (majorant_bound h.int h.nonneg n t)

variable [CompleteSpace E]

theorem iterate_continuous (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (n : ℕ) :
    Continuous (iterateWave K b n z) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := h.continuous z hz ih
    have hi := (majorant_integrable h.cont h.int h.nonneg n).mono' hc.aestronglyMeasurable
      (.of_forall fun t => (h.bound z hz t _).trans
        (mul_le_mul_of_nonneg_left (iterate_bound h hb hz n t) (h.nonneg t)))
    exact continuous_iff_continuousAt.mpr fun t => (primitive_deriv hi hc t).continuousAt

theorem iterate_diff (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (n : ℕ) (x : ℝ) :
    DifferentiableOn ℂ (fun w => iterateWave K b n w x) U := by
  induction n generalizing x with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    refine holomorphic_integral (μ := volume.restrict (Iic x)) h.isOpen
      (majorant_integrable h.cont h.int h.nonneg n).integrableOn
      (fun w hw => h.continuous w hw (iterate_continuous h hb hw n)) ?_ ?_
    · exact fun t w hw => (h.diff t w hw
        ((ih t).differentiableAt (h.isOpen.mem_nhds hw))).differentiableWithinAt
    · exact fun w hw t => (h.bound w hw t _).trans
        (mul_le_mul_of_nonneg_left (iterate_bound h hb hw n t) (h.nonneg t))

theorem series_hasSum (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (t : ℝ) :
    HasSum (fun n => iterateWave K b n z t) (seriesWave K b z t) :=
  (Summable.of_norm_bounded (Real.summable_pow_div_factorial (∫ u, m u))
    (fun n => iterate_uniform h hb hz n t)).hasSum

theorem series_continuous (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) :
    Continuous (seriesWave K b z) :=
  continuous_tsum (iterate_continuous h hb hz) (Real.summable_pow_div_factorial (∫ u, m u))
    (iterate_uniform h hb hz)

theorem series_diff (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (t : ℝ) :
    DifferentiableOn ℂ (fun w => seriesWave K b w t) U :=
  Complex.differentiableOn_tsum_of_summable_norm
    (Real.summable_pow_div_factorial (∫ u, m u))
    (fun n => iterate_diff h hb n t) h.isOpen (fun n _ hw => iterate_uniform h hb hw n t)

theorem series_norm (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (t : ℝ) :
    ‖seriesWave K b z t‖ ≤ Real.exp (∫ u, m u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (series_hasSum h hb hz t).norm_le_of_bounded (NormedSpace.expSeries_div_hasSum_exp _)
    (fun n => iterate_uniform h hb hz n t)

theorem series_integrable (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) :
    Integrable (fun t => K z t (seriesWave K b z t)) :=
  (h.int.mul_const (Real.exp (∫ u, m u))).mono'
    (h.continuous z hz (series_continuous h hb hz)).aestronglyMeasurable
    (.of_forall fun t => (h.bound z hz t _).trans
      (mul_le_mul_of_nonneg_left (series_norm h hb hz t) (h.nonneg t)))

theorem exitWave_diff (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) :
    DifferentiableOn ℂ (exitWave K b) U := by
  refine (differentiableOn_const b).add (holomorphic_integral h.isOpen
    (h.int.mul_const (Real.exp (∫ u, m u))) (fun w hw =>
      h.continuous w hw (series_continuous h hb hw)) ?_ ?_)
  · exact fun t w hw => (h.diff t w hw
      ((series_diff h hb t).differentiableAt (h.isOpen.mem_nhds hw))).differentiableWithinAt
  · exact fun w hw t => (h.bound w hw t _).trans
      (mul_le_mul_of_nonneg_left (series_norm h hb hw t) (h.nonneg t))

/-- The absolutely convergent ordered series solves the Volterra equation. -/
theorem series_eq (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (x : ℝ) :
    seriesWave K b z x = b + ∫ t in Iic x, K z t (seriesWave K b z t) := by
  let f (n : ℕ) (t : ℝ) := K z t (iterateWave K b n z t)
  have bound (n t) : ‖f n t‖ ≤ m t * majorant m n t :=
    (h.bound z hz t _).trans (mul_le_mul_of_nonneg_left (iterate_bound h hb hz n t) (h.nonneg t))
  have hi (n : ℕ) : IntegrableOn (f n) (Iic x) :=
    ((majorant_integrable h.cont h.int h.nonneg n).mono'
      (h.continuous z hz (iterate_continuous h hb hz n)).aestronglyMeasurable
      (.of_forall (bound n))).integrableOn
  have hs : Summable (fun n => ∫ t in Iic x, ‖f n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) ((summable_nat_add_iff 1).mpr
        (Real.summable_pow_div_factorial (∫ t in Iic x, m t)))
    change _ ≤ majorant m (n + 1) x
    rw [← majorant_step h.cont h.int h.nonneg]
    exact integral_mono (hi n).norm (majorant_integrable h.cont h.int h.nonneg n).integrableOn
      (bound n)
  rw [seriesWave, (series_hasSum h hb hz x).summable.tsum_eq_zero_add]
  change b + (∑' n, ∫ t in Iic x, f n t) = _
  rw [integral_tsum_of_summable_integral_norm hi hs]
  exact congrArg (b + ·) <| integral_congr_ae <| .of_forall fun t =>
    (h.linear z hz t (series_hasSum h hb hz t)).tsum_eq

theorem series_deriv (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) (x : ℝ) :
    HasDerivAt (seriesWave K b z) (K z x (seriesWave K b z x)) x := by
  have hd := primitive_deriv (series_integrable h hb hz)
    (h.continuous z hz (series_continuous h hb hz)) x
  exact (hd.const_add b).congr_of_eventuallyEq (.of_forall (series_eq h hb hz))

theorem series_in (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) :
    Tendsto (seriesWave K b z) atBot (𝓝 b) := by
  have hlim : Tendsto (fun x => ∫ t in Iic x, K z t (seriesWave K b z t)) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  rw [funext (series_eq h hb hz)]
  simpa only [add_zero] using hlim.const_add b

theorem series_out (h : KernelOn K U m) (hb : ‖b‖ ≤ 1) (hz : z ∈ U) :
    Tendsto (seriesWave K b z) atTop (𝓝 (exitWave K b z)) := by
  rw [funext (series_eq h hb hz)]
  exact (primitive_limit (series_integrable h hb hz)).const_add b

end QG.Scalar.Barriers
