import QG.Scalar.Integration.Splitting.RegisteredAnchorPair
import QG.Scalar.Integration.Splitting.RegisteredAnchorCreationCuts
import QG.Scalar.Integration.Splitting.RegisteredAnchorMixed
import QG.Scalar.Fields.Occupation.OccupiedAnchorRows

/-! Apply the two group actions to the actual raised rows and the
whole adjoints, with the original occupation and energy gates. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Removal Fields OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open private cubicJoin_preserving cubicProductTerm CubicTermIndex from
  QG.Scalar.Fields.Occupation.OccupiedCubicTransfer

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants}

theorem anchor_mixed_pair (x : Realized c) (out : Bool) (N : ℕ) (cut : ShearCut) (k L : ℕ) :
    AnchorPair x out N (cubicMixedRaise x.F c cut k L) := by
  refine AnchorPair.sum _ _ fun m _ => AnchorPair.sum _ _ fun a _ => ?_
  obtain ⟨T, hT, he⟩ := anchor_mixed_cuts x.F c cut k m a
  rw [he]
  exact anchorLeg_pair x out N (k := 1) T hT

private theorem anchor_labelled_pair (x : Realized c) (out : Bool) (N n : ℕ)
    {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ} (hΛ : 0 < Λ) (η : ℝ) :
    AnchorPair x out N (hardFockCollision x.F (anchoredCubicLabelled (n := n) hK hΛ η)) := by
  let e := joinEquiv 3 n
  let U : Lp ℂ 2 (cubicProductMeasure n) →ₗᵢ[ℂ] Lp ℂ 2 (dm (3+n)) :=
    Lp.compMeasurePreservingₗᵢ ℂ e.symm ((cubicJoin_preserving n).symm e)
  let term (t : CubicTermIndex n) := cubicProductTerm hK hΛ η t.1 t.2.1 t.2.2.1 t.2.2.2
  have he : hardFockCollision x.F (anchoredCubicLabelled (n := n) hK hΛ η) =
      ∑ t, hardFockCollision x.F (U.toContinuousLinearMap.comp (term t)) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [hardFockCollision, anchoredCubicLabelled, ContinuousLinearMap.comp_apply,
      _root_.sum_apply, map_sum, U, e, term]
  rw [he]
  refine AnchorPair.sum _ _ fun t _ => ?_
  dsimp only [U, e, term]
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by have := t.2.1.isLt; omega⟩
  obtain ⟨T, hT, heq⟩ := anchor_creation_cuts x.F c hK hΛ η t.1 t.2.1 t.2.2.1 t.2.2.2
  rw [heq]
  exact anchorLeg_pair x out N (k := 3) T hT

theorem anchor_raising_pair (x : Realized c) (out : Bool) (N L k : ℕ)
    (S : CubicShellInput) (D : CubicDefectBump) :
    AnchorPair x out N (S.raise x.F L k D) := by
  refine AnchorPair.sum _ _ fun n _ => ?_
  exact (anchor_labelled_pair x out N n _ _ _).smul _

private theorem pair_add {x : Realized c} {out : Bool} {N : ℕ} {A B : Op x.H}
    (hA : AnchorPair x out N A) (hB : AnchorPair x out N B) :
    AnchorPair x out N (A + B) := by
  simp only [AnchorPair, map_add, mul_add, add_mul]
  exact ⟨hA.1.add hB.1, hA.2.add hB.2⟩

private theorem pair_adjoint {x : Realized c} {out : Bool} {N : ℕ} {A : Op x.H}
    (hA : AnchorPair x out N A) : AnchorPair x out N A.adjoint := by
  simp only [AnchorPair, ContinuousLinearMap.adjoint_adjoint]
  exact ⟨hA.2, hA.1⟩

theorem anchor_shell_pair (x : Realized c) (out : Bool) (N : ℕ) (cut : ShearCut)
    (i : Fin 3) (j k : ℕ) : AnchorPair x out N (occupiedAnchorShell x cut i j k) := by
  let L := ⌈((22/10 : ℝ) * anchorDyad i j) ^ 3⌉₊
  have hm := anchor_mixed_pair x out N cut k L
  have hr := (anchor_raising_pair x out N L k
    (annularCanonicalCubicShellInput c cut k) occupiedCubicDefectBump).scaling
      (anchorShellScale_pos k)
  exact pair_add (pair_add (pair_add hm (pair_adjoint hm)) hr) (pair_adjoint hr)

/-- Any finite count ceiling may be used for the exterior compression.
The inner limits are exactly those of the given anchor class. -/
theorem anchor_cubic_group (c : Constants) (out : Bool) (N : ℕ) (cut : ShearCut) (j : ℕ) :
    let P : Op completedHilbert := (base c).F.number.P (Ioc 4 (N : ℝ))
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c))
      (P * occupiedAnchorCubic c cut j * P) := by
  intro P
  have h : AnchorPair (base c) out N (occupiedAnchorCubic c cut j) :=
    AnchorPair.sum _ _ fun k _ => anchor_shell_pair (base c) out N cut (anchorClass j) (j/3) k
  exact h.1

end QG.Scalar.Integration.RegisteredSplitting
