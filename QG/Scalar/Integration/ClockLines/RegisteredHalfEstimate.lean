import QG.Scalar.Integration.Placement.RegisteredBlockHalves
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

/-! The signed sum of the positive read and its physical mate on the original clock cut. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson ContinuousLinearMap
open private mateConjugate from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private mate_norm from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}
local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- A positive read with orthogonal reflected output yields a contraction supported on the full
clock cut. On the positive range the signed read agrees with the original one. -/
theorem half_estimate (Z : RegisteredClockBlocks) (V : FactorMap (elementaryBoundary c)) (j : ℕ)
    (h : Z.s.floor ≤ j → Z.Reverses c j) (T : Op completedHilbert)
    (hNorm : ∀ v, ‖T v‖ ≤ ‖Z.half V.map true j v‖)
    (hApart : ∀ u v, ⟪T u, (X).θ.boundary.symmetry.mate (T v)⟫_ℂ = 0) :
    let S := T + (show Op completedHilbert from mateConjugate (x := X) T)
    S * Z.Q V.map j = S ∧ ‖S‖ ≤ 1 ∧
      (∀ v, Z.half V.map true j v = v → S v = T v) ∧
      ∀ v, ‖S v‖ ≤ ‖Z.Q V.map j v‖ := by
  let Q : Op completedHilbert := Z.Q V.map j
  let P : Op completedHilbert := Z.half V.map true j
  let N : Op completedHilbert := Z.half V.map false j
  let S : Op completedHilbert := T + (show Op completedHilbert from mateConjugate (x := X) T)
  let M : completedHilbert.E →SL[starRingEnd ℂ] completedHilbert.E :=
    QG.Scalar.Binding.RowMate.mateOp (X).θ.boundary.symmetry
  change S * Q = S ∧ ‖S‖ ≤ 1 ∧ (∀ v, P v = v → S v = T v) ∧ ∀ v, ‖S v‖ ≤ ‖Q v‖
  have hApply (v : completedHilbert.E) : S v = T v + M (T (M v)) := rfl
  have hMateNorm (u : completedHilbert.E) : ‖M u‖ = ‖u‖ := mate_norm (x := X) u
  have hTwice (u : completedHilbert.E) : M (M u) = u := (X).θ.boundary.symmetry.involutive u
  have hExchange (u : completedHilbert.E) : M (P u) = N (M u) := Z.half_mate V j h u
  have hReflect (v : completedHilbert.E) : P (M v) = M (N v) := by
    simpa only [hTwice] using congrArg M (hExchange (M v))
  have hP : Body.project P := Z.half_project V.map true j
  have hN : Body.project N := Z.half_project V.map false j
  have hPN : P * N = 0 := Z.half_apart V.map j
  have hNP : N * P = 0 := by
    simpa only [star_mul, hP.1.star_eq, hN.1.star_eq, star_zero] using congrArg star hPN
  have hQ : IsStarProjection Q := ⟨(Z.project V.map j).2, (Z.project V.map j).1⟩
  have hPoint (v : completedHilbert.E) : ‖S v‖ ≤ ‖Q v‖ := by
    have hFull : Q v = P v + N v := DFunLike.congr_fun (Z.half_sum V.map j) v
    have hNormPos : ‖T v‖ ≤ ‖P v‖ := hNorm v
    have hNormNeg : ‖M (T (M v))‖ ≤ ‖N v‖ := calc
      _ = ‖T (M v)‖ := hMateNorm _
      _ ≤ ‖P (M v)‖ := hNorm _
      _ = ‖N v‖ := (congrArg norm (hReflect v)).trans (hMateNorm _)
    have hOrthogonal : ⟪P v, N v⟫_ℂ = 0 := by
      rw [← P.adjoint_inner_right, hP.1.adjoint_eq]
      change ⟪v, (P * N) v⟫_ℂ = 0
      rw [hPN, zero_apply, inner_zero_right]
    have hOutputApart : ⟪T v, M (T (M v))⟫_ℂ = 0 := hApart v (M v)
    have hOutput : ‖T v + M (T (M v))‖ ^ 2 = ‖T v‖ ^ 2 + ‖M (T (M v))‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOutputApart
    have hInput : ‖P v + N v‖ ^ 2 = ‖P v‖ ^ 2 + ‖N v‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrthogonal
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hApply, hOutput, hFull, hInput]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hNormPos 2)
      (pow_le_pow_left₀ (norm_nonneg _) hNormNeg 2)
  refine ⟨?_, ?_, ?_, hPoint⟩
  · apply ContinuousLinearMap.ext
    intro v
    change S (Q v) = S v
    rw [← sub_eq_zero, ← map_sub]
    have hZero : Q (Q v - v) = 0 := by
      rw [map_sub, show Q (Q v) = Q v from DFunLike.congr_fun hQ.isIdempotentElem.eq v, sub_self]
    apply norm_eq_zero.mp
    exact le_antisymm ((hPoint (Q v - v)).trans_eq (by rw [hZero, norm_zero])) (norm_nonneg _)
  · apply opNorm_le_bound _ zero_le_one
    intro v
    exact (hPoint v).trans (Q.le_of_opNorm_le hQ.norm_le v)
  · intro v hv
    have hZero : N v = 0 := by
      have he := DFunLike.congr_fun hNP v
      simpa only [mul_apply_eq_comp, hv, zero_apply] using he
    have hPosZero : P (M v) = 0 := by rw [hReflect, hZero, map_zero]
    have hRead : T (M v) = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm ((hNorm (M v)).trans_eq (by rw [hPosZero, norm_zero])) (norm_nonneg _)
    rw [hApply, hRead, map_zero, add_zero]

end QG.Scalar.Integration.RegisteredClockBlocks
