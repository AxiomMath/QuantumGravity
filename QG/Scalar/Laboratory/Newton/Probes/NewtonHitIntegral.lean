import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Operator-norm approximation of a strongly integrated family with a uniform square budget. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering

set_option autoImplicit false

/-- A continuous operator family in a closed submodule integrates into that submodule
when its matrix columns have a common square-integrable scalar majorant and square budget. -/
theorem newton_hit_integral {H : Hilbert} (M : Submodule ℂ (Op H))
    (hM : IsClosed (M : Set (Op H))) (F : Space3 → Op H) (hF : Continuous F)
    (hFM : ∀ b, F b ∈ M) {g : Space3 → ℝ} (hg : MemLp g 2 volume)
    {C : ℝ} (hC : 0 ≤ C) (u : Space3 → H.E → H.E)
    (hu : ∀ v, MemLp (fun b => u b v) 2 volume ∧ ∫ b, ‖u b v‖^2 ≤ C*‖v‖^2)
    (h : ∀ b v, ‖F b v‖ ≤ ‖g b‖ * ‖u b v‖) :
    ∃ T ∈ M, ∀ v, Integrable (fun b => F b v) ∧ T v = ∫ b, F b v := by
  have hIntegrable (v : H.E) : Integrable (fun b => F b v) :=
    (hg.norm.integrable_mul (hu v).1.norm).mono'
      (hF.clm_apply continuous_const).aestronglyMeasurable (ae_of_all _ fun b => h b v)
  have hBound (s : Set Space3) (v : H.E) :
      ‖∫ b in s, F b v‖ ≤ (Real.sqrt (∫ b in s, ‖g b‖^2) * Real.sqrt C) * ‖v‖ := by
    have hRow := (hu v).1.norm
    have hSq : (∫ b in s, ‖u b v‖^2) ≤ C * ‖v‖^2 :=
      (setIntegral_le_integral hRow.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)).trans (hu v).2
    calc
      _ ≤ ∫ b in s, ‖g b‖ * ‖u b v‖ :=
        norm_integral_le_of_norm_le (hg.norm.integrable_mul hRow).integrableOn (ae_of_all _ fun b => h b v)
      _ ≤ Real.sqrt (∫ b in s, ‖g b‖^2) * Real.sqrt (∫ b in s, ‖u b v‖^2) :=
        integral_mul_le_sqrt_integral_sq_mul
          (hg.norm.mono_measure Measure.restrict_le_self) (hRow.mono_measure Measure.restrict_le_self)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      _ ≤ Real.sqrt (∫ b in s, ‖g b‖^2) * Real.sqrt (C * ‖v‖^2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSq) (Real.sqrt_nonneg _)
      _ = _ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _), mul_assoc]
  let L : H.E →ₗ[ℂ] H.E := {
    toFun := fun v => ∫ b, F b v
    map_add' := fun v w => by
      simp_rw [map_add]
      exact integral_add (hIntegrable v) (hIntegrable w)
    map_smul' := fun z v => by
      change (∫ b, F b (z • v)) = z • ∫ b, F b v
      simp_rw [map_smul]
      exact integral_smul z _ }
  let T : Op H := L.mkContinuous (Real.sqrt (∫ b, ‖g b‖^2) * Real.sqrt C) fun v => by
    change ‖∫ b, F b v‖ ≤ _
    simpa only [setIntegral_univ] using hBound univ v
  have hT (v : H.E) : T v = ∫ b, F b v := rfl
  let K (n : ℕ) : Set Space3 := Metric.closedBall 0 n
  have hCompact (n : ℕ) : IsCompact (K n) := isCompact_closedBall _ _
  have hMeas (n : ℕ) : MeasurableSet (K n) := (hCompact n).measurableSet
  let S (n : ℕ) : Op H := ∫ b in K n, F b
  have hLocal (n : ℕ) : IntegrableOn F (K n) := hF.continuousOn.integrableOn_compact (hCompact n)
  have hS (n : ℕ) : S n ∈ M := by
    let : CompleteSpace M := hM.completeSpace_coe
    let G (b : Space3) : M := ⟨F b, hFM b⟩
    have hG : Continuous G := hF.subtype_mk hFM
    have hGLocal : IntegrableOn G (K n) := hG.continuousOn.integrableOn_compact (hCompact n)
    change (∫ b in K n, M.subtypeL (G b)) ∈ M
    rw [M.subtypeL.integral_comp_comm hGLocal]
    exact (∫ b in K n, G b).property
  have hTail : Tendsto (fun n => ∫ b in (K n)ᶜ, ‖g b‖^2) atTop (𝓝 0) := by
    have hEmpty : (⋂ n, (K n)ᶜ) = ∅ := by
      rw [← compl_iUnion, Metric.iUnion_closedBall_nat (0 : Space3), compl_univ]
    have hAnti : Antitone fun n => (K n)ᶜ := fun _ _ hij =>
      compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij))
    simpa only [hEmpty, setIntegral_empty] using tendsto_setIntegral_of_antitone
      (fun n => (hMeas n).compl) hAnti ⟨0, hg.norm.integrable_sq.integrableOn⟩
  have hSmall : Tendsto (fun n => Real.sqrt (∫ b in (K n)ᶜ, ‖g b‖^2) * Real.sqrt C)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp hTail).mul_const (Real.sqrt C)
  have hDiff (n : ℕ) : ‖S n - T‖ ≤ Real.sqrt (∫ b in (K n)ᶜ, ‖g b‖^2) * Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖S n v - T v‖ ≤ _
    rw [norm_sub_rev, hT v,
      show S n v = ∫ b in K n, F b v from ContinuousLinearMap.integral_apply (hLocal n) v,
      ← setIntegral_compl (hMeas n) (hIntegrable v)]
    exact hBound (K n)ᶜ v
  have hLimit : Tendsto S atTop (𝓝 T) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hDiff hSmall)
  exact ⟨T, hM.mem_of_tendsto hLimit (Eventually.of_forall hS), fun v => ⟨hIntegrable v, hT v⟩⟩

end QG.Scalar.Laboratory
