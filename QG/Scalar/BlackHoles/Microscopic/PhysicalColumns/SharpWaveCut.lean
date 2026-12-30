import QG.ScalarModel.Realization
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! The closed-threshold projection in Volume V, gates. The kernel of
the negative part keeps the entire equality fibre. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace ComplexOrder

namespace QG.Scalar.Microscopic

variable {H : Hilbert}

private def centered (A : Op H) (a : ℝ) : Op H := A - (a : ℂ) • 1

private def lowPart (A : Op H) (a : ℝ) : Op H := (centered A a)⁻

private def highPart (A : Op H) (a : ℝ) : Op H := (centered A a)⁺

private abbrev highSpace (A : Op H) (a : ℝ) : Submodule ℂ H.E :=
  LinearMap.ker (lowPart A a).toLinearMap

private noncomputable instance highSpaceComplete (A : Op H) (a : ℝ) :
    CompleteSpace (highSpace A a) :=
  (lowPart A a).isClosed_ker.completeSpace_coe

/-- Projection onto the nonnegative spectral side of the shifted
self-adjoint operator, including the endpoint. -/
def sharpWaveCut (A : Op H) (a : ℝ) : Op H := (highSpace A a).starProjection

theorem sharpWaveCut_project (A : Op H) (a : ℝ) :
    IsStarProjection (sharpWaveCut A a) :=
  isStarProjection_starProjection

private theorem centered_selfAdjoint {A : Op H} (hA : IsSelfAdjoint A) (a : ℝ) :
    IsSelfAdjoint (centered A a) := by
  change star (centered A a) = centered A a
  simp [centered, star_sub, star_smul, hA.star_eq]

private theorem centered_decompose {A : Op H} (hA : IsSelfAdjoint A) (a : ℝ) :
    centered A a = highPart A a - lowPart A a :=
  (CFC.posPart_sub_negPart _ (centered_selfAdjoint hA a)).symm

private theorem low_mul_high (A : Op H) (a : ℝ) : lowPart A a * highPart A a = 0 :=
  CFC.negPart_mul_posPart _

private theorem high_mul_low (A : Op H) (a : ℝ) : highPart A a * lowPart A a = 0 :=
  CFC.posPart_mul_negPart _

private theorem low_nonneg (A : Op H) (a : ℝ) : 0 ≤ lowPart A a := CFC.negPart_nonneg _
private theorem high_nonneg (A : Op H) (a : ℝ) : 0 ≤ highPart A a := CFC.posPart_nonneg _

private theorem complex_inner_self_re (u : H.E) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private theorem positive_pair_strict {L : Op H} (hL : 0 ≤ L) {v : H.E} (hv : L v ≠ 0) :
    0 < (⟪v, L v⟫_ℂ).re := by
  let S := CFC.sqrt L
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg L).isSelfAdjoint
  have hSS : S * S = L := CFC.sqrt_mul_sqrt_self L hL
  have hz : S v ≠ 0 := by
    intro hz
    apply hv
    rw [← hSS]
    change S (S v) = 0
    rw [hz, map_zero]
  have he : ⟪v, L v⟫_ℂ = ⟪S v, S v⟫_ℂ := by
    rw [← hSS]
    change ⟪v, S (S v)⟫_ℂ = _
    calc
      _ = ⟪v, S.adjoint (S v)⟫_ℂ := by rw [hS.adjoint_eq]
      _ = _ := S.adjoint_inner_right _ _
  rw [he, complex_inner_self_re]

  exact pow_pos (norm_pos_iff.mpr hz) _

theorem sharpWaveCut_commutes {A : Op H} (hA : IsSelfAdjoint A) (a : ℝ) :
    Commute (sharpWaveCut A a) A := by
  let S := highSpace A a
  have hmem (v : H.E) (hv : v ∈ S) : A v ∈ S := by
    have hz : lowPart A a v = 0 := hv
    have hc : A = highPart A a - lowPart A a + (a : ℂ) • 1 := by
      rw [← centered_decompose hA a, centered, sub_add_cancel]
    change lowPart A a (A v) = 0
    conv_lhs => arg 2; rw [hc]
    change lowPart A a (highPart A a v - lowPart A a v + (a : ℂ) • v) = 0
    rw [map_add, map_sub, map_smul, hz, map_zero, smul_zero, sub_zero, add_zero]
    exact DFunLike.congr_fun (low_mul_high A a) v
  change sharpWaveCut A a * A = A * sharpWaveCut A a
  ext v
  change S.starProjection (A v) = A (S.starProjection v)
  refine S.eq_starProjection_of_mem_orthogonal (hmem _ (S.starProjection_apply_mem v)) ?_
  rw [← map_sub, Submodule.mem_orthogonal]
  intro u hu
  rw [show ⟪u, A (v - S.starProjection v)⟫_ℂ =
      ⟪A u, v - S.starProjection v⟫_ℂ by
    calc
      _ = ⟪u, A.adjoint (v - S.starProjection v)⟫_ℂ := by rw [hA.adjoint_eq]
      _ = _ := A.adjoint_inner_right _ _]
  exact ((S.mem_orthogonal _).mp (S.sub_starProjection_mem_orthogonal v)) _ (hmem u hu)

theorem sharpWaveCut_right {A : Op H} (hA : IsSelfAdjoint A) (a : ℝ) (v : H.E) :
    let u := sharpWaveCut A a v
    a * ‖u‖ ^ 2 ≤ (⟪u, A u⟫_ℂ).re := by
  let u := sharpWaveCut A a v
  have hz : lowPart A a u = 0 := (highSpace A a).starProjection_apply_mem v
  have he : (⟪u, centered A a u⟫_ℂ).re = (⟪u, highPart A a u⟫_ℂ).re := by
    rw [centered_decompose hA a]
    change (⟪u, highPart A a u - lowPart A a u⟫_ℂ).re = _
    rw [hz, sub_zero]
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp (high_nonneg A a)).re_inner_nonneg_right u
  change 0 ≤ (⟪u, highPart A a u⟫_ℂ).re at hp
  rw [← he] at hp
  change a * ‖u‖ ^ 2 ≤ (⟪u, A u⟫_ℂ).re
  change 0 ≤ (⟪u, A u - (a : ℂ) • u⟫_ℂ).re at hp
  rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul,
    complex_inner_self_re] at hp
  linarith

theorem sharpWaveCut_left {A : Op H} (hA : IsSelfAdjoint A) (a : ℝ) (v : H.E)
    (hn : v - sharpWaveCut A a v ≠ 0) :
    let u := v - sharpWaveCut A a v
    (⟪u, A u⟫_ℂ).re < a * ‖u‖ ^ 2 := by
  let S := highSpace A a
  let u := v - sharpWaveCut A a v
  have hu : u ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hz : lowPart A a u ≠ 0 := by
    intro hz
    have hp : u ∈ S := hz
    exact hn (inner_self_eq_zero.mp (((S.mem_orthogonal u).mp hu) u hp))
  have hhigh : highPart A a u = 0 := by
    have hself := (high_nonneg A a).isSelfAdjoint
    -- The high part also maps every test vector into the high subspace.
    apply ext_inner_left ℂ
    intro w
    rw [inner_zero_right, show ⟪w, highPart A a u⟫_ℂ = ⟪highPart A a w, u⟫_ℂ by
      calc
        _ = ⟪w, (highPart A a).adjoint u⟫_ℂ := by rw [hself.adjoint_eq]
        _ = _ := (highPart A a).adjoint_inner_right _ _]
    exact ((S.mem_orthogonal u).mp hu) _
      (show highPart A a w ∈ S from DFunLike.congr_fun (low_mul_high A a) w)
  have hp := positive_pair_strict (low_nonneg A a) hz
  have he : (⟪u, centered A a u⟫_ℂ).re = -(⟪u, lowPart A a u⟫_ℂ).re := by
    rw [centered_decompose hA a]
    change (⟪u, highPart A a u - lowPart A a u⟫_ℂ).re = _
    rw [hhigh, zero_sub, inner_neg_right, Complex.neg_re]
  change (⟪u, A u⟫_ℂ).re < a * ‖u‖ ^ 2
  change (⟪u, A u - (a : ℂ) • u⟫_ℂ).re = _ at he
  rw [inner_sub_right, Complex.sub_re, inner_smul_right, Complex.re_ofReal_mul,
    complex_inner_self_re] at he
  linarith

end QG.Scalar.Microscopic
