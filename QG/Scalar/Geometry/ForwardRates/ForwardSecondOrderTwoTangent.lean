import QG.Scalar.Geometry.ForwardRates.ForwardSecondSelectedTangent
import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedPhysical

/-! The actual selected tangent in the homogeneous order-two norm
and its three positive spatial words. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The order-two auxiliary estimate supplies bounded values and all three positive
ordered gradient words of the same physical tangent. -/
theorem continuation_selected_tangent_orderTwo_jets
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t + s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      ∀ q : AuxiliarySlot,
        let f := auxiliarySlot (nativeAuxiliaryIncrement v) q
        (∀ x, ‖f x‖ ≤ B * xNorm 2 w) ∧
        ∀ l : List Axis, 0 < l.length → l.length ≤ 3 →
          MemLp (spatialDerivative f l) 2 volume ∧ lpNorm (spatialDerivative f l) 2 volume ≤ B * xNorm 2 w := by
  classical
  obtain ⟨N,hN,hLoad⟩ := continuation_mixed_load_order_two A hK
  obtain ⟨B,hB,hV⟩ := continuation_selected_tangent_orderTwo_norm_of_mixed_load A hK hN hLoad
  let G (a : List Axis) (h₁ : 0 < a.length) (h₂ : a.length ≤ 3) :=
    ‖scalarDerivativeL2 a h₁ h₂‖
  let E (a : Orders 3) : ℝ :=
    if h : 0 < (List.ofFn a.2).length then
      G (List.ofFn a.2) h (by simpa using Nat.le_of_lt_succ a.1.2) else 0
  have hE (a : Orders 3) : 0 ≤ E a := by
    dsimp only [E]
    split
    · exact (scalarDerivativeL2 _ _ _).opNorm_nonneg
    · rfl
  let D := ‖dirichletValue 0‖ + ∑ a : Orders 3, E a
  have hD : 0 ≤ D := add_nonneg (dirichletValue 0).opNorm_nonneg (Finset.sum_nonneg fun a _ => hE a)
  refine ⟨D * B, mul_nonneg hD hB, fun t ht w hw v hv q => ?_⟩
  obtain ⟨u,hu,hValue⟩ := hV t ht w hw v hv
  have huq := (norm_le_pi_norm u q).trans hu
  have hVal : ‖dirichletValue 0‖ ≤ D :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hE a)
  have hf := continuation_selected_tangent_smooth A t w hw v hv q
  refine ⟨fun x => ?_, fun l hl hl' => ?_⟩
  · rw [← hValue q, mul_assoc]
    exact ((BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      ((dirichletValue 0).le_opNorm _)).trans
      (mul_le_mul hVal huq (norm_nonneg _) hD)
  · let Q := scalarDerivativeL2 l hl hl'
    have hForget : dirichletForget (le_refl 2) (u q) = u q := by
      refine (dense_scalar 2).induction_on (u q)
        (isClosed_eq (dirichletForget (le_refl 2)).continuous continuous_id) ?_
      intro f
      simp
    have hVal : (fun x => scalarValue x (u q)) = ⇑(dirichletValue 0 (u q)) := by
      funext x
      change scalarDerivativeBCF [] (by simp) (u q) x =
        scalarDerivativeBCF [] (by simp) (dirichletForget (le_refl 2) (u q)) x
      rw [hForget]
    have hEq := scalarDerivativeL2_of_smooth (u q)
      (by rw [hVal, hValue q]; exact hf) l hl hl'
    rw [hVal] at hEq
    rw [hValue q] at hEq
    have hM : MemLp (spatialDerivative (auxiliarySlot (nativeAuxiliaryIncrement v) q) l) 2 volume :=
      (Lp.memLp (Q (u q))).ae_eq hEq
    refine ⟨hM, ?_⟩
    have hQ : ‖Q‖ ≤ D := by
      let a : Orders 3 := ⟨⟨l.length,Nat.lt_succ_of_le hl'⟩,l.get⟩
      have hl₀ : l ≠ [] := by
        intro he
        simp [he] at hl
      have he : ‖Q‖ = E a := by simp [Q,a,E,G,hl₀]
      rw [he]
      exact (Finset.single_le_sum (fun a _ => hE a) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (dirichletValue 0).opNorm_nonneg)
    change ⇑(Q (u q)) =ᵐ[volume] _ at hEq
    rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hEq, ← Lp.norm_def, mul_assoc]
    exact (Q.le_opNorm _).trans (mul_le_mul hQ huq (norm_nonneg _) hD)

end QG.Scalar.Geometry.Dirichlet
