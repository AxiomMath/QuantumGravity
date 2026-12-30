import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorCoefficient
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fubini for the multilinear Taylor slots. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering

variable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure X) [SigmaFinite μ]

/-- Moving the independent spatial integrals past a Taylor form
preserves the exact coefficient and introduces no combinatorial factor. -/
theorem trialMultilinearIntegral {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ)
    (f : Fin n → X → E) (hm : ∀ i, StronglyMeasurable (f i))
    (hi : ∀ i, Integrable (f i) μ) :
    (∫ k : Fin n → X, A (fun i => f i (k i)) ∂Measure.pi (fun _ => μ)) =
      A (fun i => ∫ x, f i x ∂μ) := by
  induction n with
  | zero =>
    have h : (fun k : Fin 0 → X => A (fun i => f i (k i))) =
        fun _ => A (fun i => ∫ x, f i x ∂μ) := by
      funext k
      congr 1
      exact Subsingleton.elim _ _
    rw [h, integral_const, Measure.real, Measure.pi_empty_univ, ENNReal.toReal_one, one_smul]
  | succ n ih =>
    let ρ := Measure.pi (fun _ : Fin n => μ)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0).symm
    have he : MeasurePreserving e (μ.prod ρ) (Measure.pi (fun _ => μ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
        (MeasurableEquiv.piFinSuccAbove _ _)
    let F (x : X) (k : Fin n → X) := A.curryLeft (f 0 x) (fun i => f i.succ (k i))
    have hC : (fun k : X × (Fin n → X) => A (fun i => f i (e k i))) =
        Function.uncurry F := by
      funext k
      change A (fun i => f i (e k i)) = A (Fin.cons (f 0 k.1) (fun i => f i.succ (k.2 i)))
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hF : Integrable (fun k : Fin (n+1) → X => A (fun i => f i (k i)))
        (Measure.pi (fun _ => μ)) := by
      have hf := (Integrable.fin_nat_prod (fun i => (hi i).norm)).const_mul ‖A‖
      refine hf.mono ?_ (ae_of_all _ fun k => ?_)
      · classical
        let V (i : Fin (n+1)) (k : Fin (n+1) → X) : Fin (n+1) → E := Pi.single i (f i (k i))
        have hv (k : Fin (n+1) → X) : (fun i => f i (k i)) = ∑ i, V i k := by
          funext i
          simp [V]
        have hV (i : Fin (n+1)) : StronglyMeasurable (V i) :=
          (Isometry.single i).continuous.comp_stronglyMeasurable
            ((hm i).comp_measurable (measurable_pi_apply i))
        simp_rw [hv]
        exact (A.cont.comp_stronglyMeasurable
          (Finset.stronglyMeasurable_fun_sum _ fun i _ => hV i)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg A)
          (Finset.prod_nonneg fun i _ => norm_nonneg (f i (k i))))]
        exact A.le_opNorm (fun i => f i (k i))
    rw [← he.integral_comp e.measurableEmbedding, hC,
      integral_prod _ ((he.integrable_comp_of_integrable hF).congr (ae_of_all _ (congrFun hC)))]
    let v : Fin n → E := fun i => ∫ x, f i.succ x ∂μ
    have hTail (x : X) : (∫ k, F x k ∂ρ) = A.curryLeft (f 0 x) v :=
      ih (A.curryLeft (f 0 x)) (fun i => f i.succ) (fun i => hm i.succ) (fun i => hi i.succ)
    change (∫ x, ∫ k, F x k ∂ρ ∂μ) = _
    simp_rw [hTail]
    let B := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℂ v).comp A.curryLeft
    change (∫ x, B (f 0 x) ∂μ) = _
    rw [B.integral_comp_comm (hi 0)]
    change A (Fin.cons (∫ x, f 0 x ∂μ) v) = _
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [v]

end QG.Scalar.Scattering
