import QG.Recognition.TraceDistance

/-! Common normalization of all the vectors of a density. The norm factor
and the predual error are controlled on the original filter. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {T : V →L[ℂ] V} {l : Filter ι}

theorem contractionNorm (h : ‖T‖ ≤ 1) (v : V) : ‖T v‖ ≤ ‖v‖ :=
  (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) h)

def traceMass (σ : Density V) (T : V →L[ℂ] V) := ∑' n, ‖T (σ.vec n)‖ ^ 2

theorem traceSum (σ : Density V) (h : ‖T‖ ≤ 1) :
    HasSum (fun n => ‖T (σ.vec n)‖ ^ 2) (traceMass σ T) :=
  (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (contractionNorm h (σ.vec n)) 2)
    σ.trace_one.summable).hasSum

theorem traceMassPos (σ : Density V) (h : ‖T‖ ≤ 1) (hk : ∀ v, T v = 0 → v = 0) :
    0 < traceMass σ T := by
  have hn : ∃ n, σ.vec n ≠ 0 := by
    by_contra! hh
    have he := σ.trace_one.tsum_eq
    simp [hh] at he
  obtain ⟨n, hn⟩ := hn
  exact (traceSum σ h).summable.tsum_pos (fun _ => sq_nonneg _) n
    (pow_pos (norm_pos_iff.mpr (mt (hk _) hn)) 2)

def traceFactor (σ : Density V) (T : V →L[ℂ] V) := (Real.sqrt (traceMass σ T))⁻¹

theorem normScaled (a : ℝ) (v : V) : ‖(a : ℂ) • v‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

def normalized (σ : Density V) (T : V →L[ℂ] V) (h : ‖T‖ ≤ 1)
    (hk : ∀ v, T v = 0 → v = 0) : Density V where
  vec n := (traceFactor σ T : ℂ) • T (σ.vec n)
  trace_one := by
    have hp := traceMassPos σ h hk
    have he := (traceSum σ h).mul_left (traceFactor σ T ^ 2)
    have ha : traceFactor σ T ^ 2 * traceMass σ T = 1 := by
      rw [traceFactor, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    rw [ha] at he
    simpa only [normScaled] using he

variable {σ : Density V} {F : ι → V →L[ℂ] V}
    (hf : ∀ i, ‖F i‖ ≤ 1)
    (hv : ∀ n, Tendsto (fun i => F i (σ.vec n)) l (𝓝 (σ.vec n)))
include hf hv

theorem factorLimit : Tendsto (fun i => traceFactor σ (F i)) l (𝓝 1) := by
  have hl : Tendsto (fun i => traceMass σ (F i)) l (𝓝 1) := by
    apply σ.trace_one.tsum_eq ▸ tendsto_tsum_of_dominated_convergence σ.trace_one.summable
      (fun n => (hv n).norm.pow 2)
    refine Eventually.of_forall fun i n => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (contractionNorm (hf i) _) _
  simpa only [traceFactor, Real.sqrt_one, inv_one] using
    (hl.sqrt.inv₀ (by simp : Real.sqrt 1 ≠ 0))

theorem normalizedLimit (hk : ∀ i v, F i v = 0 → v = 0) :
    Tendsto (fun i => predual (normalized σ (F i) (hf i) (hk i)) σ) l (𝓝 0) := by
  have hc := (Complex.continuous_ofReal.tendsto _).comp (factorLimit hf hv)
  apply squareLimit
  · intro n
    simpa only [normalized, Function.comp_def, Complex.ofReal_one, one_smul] using hc.smul (hv n)
  · filter_upwards [hc.norm.eventually_lt_const (by simp : ‖((1 : ℝ) : ℂ)‖ < 2)] with i hi n
    simp only [normalized, norm_smul]
    exact mul_le_mul hi.le (contractionNorm (hf i) _) (norm_nonneg _) zero_le_two

end QG.Recognition
