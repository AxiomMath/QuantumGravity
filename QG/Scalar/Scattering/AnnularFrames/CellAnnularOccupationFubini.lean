import QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

/-! Exchange a countable Hilbert sum with a common L² base. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame

open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini
open private norm_lp_sq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]

private theorem integral_enorm_sq_toReal {V : Type*} [NormedAddCommGroup V] (f : Lp V 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow, ENNReal.ofReal_toReal, eLpNorm_two_pow (Lp.aestronglyMeasurable f)]
  exact ENNReal.pow_ne_top (Lp.memLp f).eLpNorm_lt_top.ne

private def occupationEvaluation (n : ℕ) :
    Lp (lp E 2) 2 μ →L[ℂ] Lp (E n) 2 μ :=
  (lp.evalCLM ℂ E 2 n).compLpL 2 μ

private theorem ae_occupationEvaluation (f : Lp (lp E 2) 2 μ) (n : ℕ) :
    ⇑(occupationEvaluation μ n f) =ᵐ[μ] fun x => f x n :=
  (lp.evalCLM ℂ E 2 n).coeFn_compLp' f

private theorem integral_sum_occupationEvaluation (f : Lp (lp E 2) 2 μ) :
    (∑' n, ENNReal.ofReal (‖occupationEvaluation μ n f‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
  simp_rw [integral_enorm_sq_toReal]
  rw [← lintegral_tsum (fun n =>
    (Lp.aestronglyMeasurable (occupationEvaluation μ n f)).enorm.pow_const 2)]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr (ae_occupationEvaluation μ f)] with x hx
  simp_rw [hx]
  have hsum : Summable (fun n => ‖f x n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (f x)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_lp_sq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖f x n‖) hsum]
  exact tsum_congr fun n => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem occupationEvaluation_summable (f : Lp (lp E 2) 2 μ) :
    Summable (fun n => ‖occupationEvaluation μ n f‖ ^ 2) := by
  have ht : (∑' n, ENNReal.ofReal (‖occupationEvaluation μ n f‖ ^ 2)) ≠ ⊤ := by
    rw [integral_sum_occupationEvaluation]
    exact ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal ht

private def occupationEvaluate :
    Lp (lp E 2) 2 μ →ₗᵢ[ℂ] lp (fun n => Lp (E n) 2 μ) 2 where
  toFun f := ⟨fun n => occupationEvaluation μ n f, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using occupationEvaluation_summable μ f)⟩
  map_add' f g := lp.ext (funext fun n => (occupationEvaluation μ n).map_add f g)
  map_smul' a f := lp.ext (funext fun n => (occupationEvaluation μ n).map_smul a f)
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_lp_sq]
    change (∑' n, ‖occupationEvaluation μ n f‖ ^ 2) = ‖f‖ ^ 2
    have h := congrArg ENNReal.toReal (integral_sum_occupationEvaluation μ f)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖occupationEvaluation μ n f‖)
      (occupationEvaluation_summable μ f), ENNReal.toReal_ofReal (tsum_nonneg fun n => sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact h

/-- Currying commutes with the Hilbert sum of countably many occupations. -/
def occupationFubini [∀ n, CompleteSpace (E n)] :
    Lp (lp E 2) 2 μ ≃ₗᵢ[ℂ] lp (fun n => Lp (E n) 2 μ) 2 := by
  classical
  apply LinearIsometryEquiv.ofSurjective (occupationEvaluate μ)
  intro f
  have hc : IsClosed (Set.range (occupationEvaluate (E := E) μ)) :=
    (occupationEvaluate (E := E) μ).isometry.antilipschitzWith.isClosed_range
      (occupationEvaluate (E := E) μ).isometry.uniformContinuous
  refine hc.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f) ?_
  apply Eventually.of_forall
  intro s
  apply (occupationEvaluate (E := E) μ).toLinearMap.range.sum_mem
  intro n _
  let i := lp.singleContinuousLinearMap ℂ E 2 n
  refine ⟨i.compLpL 2 μ (f n), ?_⟩
  apply lp.ext
  funext j
  apply Lp.ext
  filter_upwards [ae_occupationEvaluation μ (i.compLpL 2 μ (f n)) j,
    i.coeFn_compLpL (f n), Lp.coeFn_zero (E j) 2 μ] with x hx hi hz
  change occupationEvaluation μ j (i.compLpL 2 μ (f n)) x =
    (lp.single (E := fun n => Lp (E n) 2 μ) 2 n (f n) j) x
  refine hx.trans ((congrArg (fun u : lp E 2 => u j) hi).trans ?_)
  by_cases h : j = n
  · subst j
    simp [i]
  · have he := lp.single_apply_ne (E := fun n => Lp (E n) 2 μ) 2 n (f n) h
    exact (lp.single_apply_ne (E := E) 2 n (f n x) h).trans
      (hz.symm.trans (congrArg (fun u : Lp (E j) 2 μ => u x) he.symm))

theorem ae_occupationFubini [∀ n, CompleteSpace (E n)] (f : Lp (lp E 2) 2 μ) (n : ℕ) :
    ⇑(occupationFubini μ f n) =ᵐ[μ] fun x => f x n :=
  ae_occupationEvaluation μ f n

end QG.Scalar.Scattering.AnnularFrame
