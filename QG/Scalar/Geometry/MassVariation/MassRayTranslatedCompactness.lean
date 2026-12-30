import QG.Scalar.Geometry.MassVariation.MassRayStrongShift
import QG.Scalar.Geometry.MassVariation.MassRayJointContinuity
import QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.Normed.Module.WeakDual

/-! Bounded order-six auxiliary fields admit simultaneous locally uniform
subsequences of their translated classical spatial jets. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BoundedContinuousFunction NNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096

open private scalarValue_lipschitz_uniform from QG.Scalar.Geometry.MassVariation.MassRayJointContinuity
open private dirichletWord_value from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance

private theorem weak_subsequence_of_norm_bounded_of_separable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {u : ℕ → H} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : H, ‖v‖ ≤ M ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (u (k n))) atTop (𝓝 (L v)) := by
  let D := InnerProductSpace.toDual ℝ H
  let F (n : ℕ) : WeakDual ℝ H := WeakDual.toStrongDual.symm (D (u n))
  have hF (n : ℕ) : F n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M := by
    simpa only [F, mem_preimage, LinearEquiv.apply_symm_apply, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map] using hM n
  obtain ⟨w, hw, k, hk, hkw⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 M) hF
  let v := D.symm (WeakDual.toStrongDual w)
  have hv : ‖v‖ ≤ M := by
    simpa only [v, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hw
  refine ⟨v, hv, k, hk, fun L => ?_⟩
  let z := D.symm L
  have he (x : H) : D x z = L x := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have h' := ((WeakDual.eval_continuous z).continuousAt.tendsto).comp hkw
  have hew : w z = D v z := by
    change (WeakDual.toStrongDual w) z = D (D.symm (WeakDual.toStrongDual w)) z
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hew, he] at h'
  apply h'.congr'
  exact Eventually.of_forall fun n => by
    change (WeakDual.toStrongDual (WeakDual.toStrongDual.symm (D (u (k n))))) z = L (u (k n))
    rw [LinearEquiv.apply_symm_apply, he]

private theorem weak_subsequence_of_norm_bounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → H} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : H, ‖v‖ ≤ M ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ L : H →L[ℝ] ℝ, Tendsto (fun n => L (u (k n))) atTop (𝓝 (L v)) := by
  let Y := (Submodule.span ℝ (range u)).topologicalClosure
  let _ : CompleteSpace Y := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let _ : SecondCountableTopology Y := (countable_range u).isSeparable.span.closure.secondCountableTopology
  let U (n : ℕ) : Y := ⟨u n, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨v, hv, k, hk, hweak⟩ := weak_subsequence_of_norm_bounded_of_separable (u := U) hM
  exact ⟨v, hv, k, hk, fun L => hweak (L ∘L Y.subtypeL)⟩

private theorem locally_uniform_of_tendsto_eval {A : Type*} [PseudoMetricSpace A]
    {F : ℕ → A → ℝ} {f : A → ℝ} {L : ℝ≥0}
    (hL : ∀ n, LipschitzWith L (F n))
    (hF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (K : Set A) (hK : IsCompact K) : TendstoUniformlyOn F f atTop K := by
  let S : Set (Set A) := {K | IsCompact K}
  have hS : ⋃₀ S = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_sUnion_of_mem (mem_singleton x) (show {x} ∈ S from isCompact_singleton)
  have hEqui : Equicontinuous F := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε / (L + 1 : ℝ), by positivity, fun y hy n => ?_⟩
    have hd : dist x y < ε / (L + 1 : ℝ) := by rwa [dist_comm]
    calc
      dist (F n x) (F n y) ≤ (L : ℝ) * dist x y := (hL n).dist_le_mul x y
      _ ≤ (L + 1 : ℝ) * dist x y := by gcongr; linarith
      _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hd
  have hu := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi
    (F := F) (𝔖 := S) (fun _ h => h) hS (fun K _ => hEqui.equicontinuousOn K) atTop f).mpr
      (tendsto_pi_nhds.mpr hF)
  exact (UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp hu) K hK

private def profileEvaluation (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 3) (x : Space3) :
    PiLp 2 (fun _ : AuxiliarySlot => ScalarCompletion 6) →L[ℝ] ℝ :=
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AuxiliarySlot => ScalarCompletion 6)).toContinuousLinearMap
  BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 0 ∘L
    dirichletWord l 2 (by omega) ∘L ContinuousLinearMap.proj q ∘L E

private theorem profileEvaluation_eq (v : PiLp 2 (fun _ : AuxiliarySlot => ScalarCompletion 6))
    (q : AuxiliarySlot) (l : List Axis) (hl : l.length ≤ 3) (x : Space3) :
    profileEvaluation q l hl x v = spatialDerivative (dirichletValue 4 (v q)) l x := by
  change dirichletValue 0 (dirichletWord l 2 (by omega) (v q)) x = _
  exact congrFun (dirichletWord_value l (m := 0) (n := 4) (by omega) (v q)) x

/-- The order-six Lebesgue Dirichlet bound is unchanged by translations.
Any sequence of translated fields has a single subsequence converging on
each compact spatial set in every slot and in every classical derivative
through order three. Its limit has an actual order-six representative. -/
theorem strongAuxiliaryShift_subsequence_tendstoUniformlyOn
    (u : ℕ → AuxiliarySlot → ScalarCompletion 6) (shift : ℕ → Space3)
    {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : AuxiliarySlot → ScalarCompletion 6, ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 3 →
        ∀ K : Set Space3, IsCompact K →
        TendstoUniformlyOn
          (fun n => spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift (k n)) (u (k n)) q)) l)
          (spatialDerivative (dirichletValue 4 (v q)) l) atTop K := by
  let H := PiLp 2 (fun _ : AuxiliarySlot => ScalarCompletion 6)
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : AuxiliarySlot => ScalarCompletion 6)
  let U (n : ℕ) : H := E.symm (strongAuxiliaryShift (shift n) (u n))
  have hB (n : ℕ) : ‖U n‖ ≤ ‖E.symm.toContinuousLinearMap‖ * M := by
    apply (E.symm.toContinuousLinearMap.le_opNorm _).trans
    rw [norm_strongAuxiliaryShift]
    exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg E.symm.toContinuousLinearMap)
  obtain ⟨v, _, k, hk, hweak⟩ := weak_subsequence_of_norm_bounded hB
  refine ⟨fun q => v q, k, hk, fun q l hl K hK => ?_⟩
  let F (n : ℕ) := spatialDerivative (dirichletValue 4 (strongAuxiliaryShift (shift (k n)) (u (k n)) q)) l
  let f := spatialDerivative (dirichletValue 4 (v q)) l
  have hF (x : Space3) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    have hh := hweak (profileEvaluation q l hl x)
    have hvf : profileEvaluation q l hl x v = f x := profileEvaluation_eq v q l hl x
    rw [hvf] at hh
    exact hh.congr' (Eventually.of_forall fun n => profileEvaluation_eq (U (k n)) q l hl x)
  let W := dirichletWord l 2 (show l.length + 2 ≤ 6 by omega)
  let D := dirichletForget (le_refl 2) ∘L W
  have hM₀ : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  obtain ⟨L, hL⟩ := scalarValue_lipschitz_uniform (mul_nonneg (norm_nonneg D) hM₀)
  apply locally_uniform_of_tendsto_eval (L := L) _ hF K hK
  intro n
  let p := strongAuxiliaryShift (shift (k n)) (u (k n)) q
  have hp : ‖D p‖ ≤ ‖D‖ * M := by
    apply (D.le_opNorm p).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg D)
    exact (norm_le_pi_norm (strongAuxiliaryShift (shift (k n)) (u (k n))) q).trans
      ((norm_strongAuxiliaryShift _ _).le.trans (hM (k n)))
  have he : F n = ⇑(dirichletValue 0 (W p)) :=
    (dirichletWord_value l (m := 0) (n := 4) (by omega) p).symm
  rw [he]
  exact hL (D p) hp

end QG.Scalar.Geometry.Dirichlet
