import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTrace
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! Basis-independent trace estimates and compactness of the filling Gram. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingGramTrace

open private basis_row_hasSum from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {I J : Type*}

/-- Parseval on the codomain basis and the adjoint identity exchange the
two Hilbert–Schmidt readings, without any summability assumption. -/
theorem hilbertSchmidt_ennreal_adjoint (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ H)
    (T : H →L[ℂ] H) :
    (∑' j, ENNReal.ofReal (‖T.adjoint (d j)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
  let f (i : I) (j : J) := ENNReal.ofReal (‖⟪T (b i), d j⟫_ℂ‖ ^ 2)
  have hRow (i : I) : (∑' j, f i j) = ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
    have h := basis_row_hasSum d (T (b i))
    dsimp only [f]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable, h.tsum_eq]
  have hCol (j : J) : (∑' i, f i j) = ENNReal.ofReal (‖T.adjoint (d j)‖ ^ 2) := by
    have h := basis_row_hasSum b (T.adjoint (d j))
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
    refine tsum_congr fun i => ?_
    dsimp only [f]
    rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm (T (b i)) (d j),
      Complex.norm_conj]
  simp_rw [← hCol, ← hRow]
  exact ENNReal.tsum_comm (f := fun j i => f i j)

/-- The finite squared Hilbert–Schmidt norm is independent of the Hilbert basis. -/
theorem hilbertSchmidt_basis (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ H)
    (T : H →L[ℂ] H) (hb : Summable fun i => ‖T (b i)‖ ^ 2) :
    HasSum (fun j => ‖T (d j)‖ ^ 2) (∑' i, ‖T (b i)‖ ^ 2) := by
  have hEq : (∑' j, ENNReal.ofReal (‖T (d j)‖ ^ 2)) =
      ∑' i, ENNReal.ofReal (‖T (b i)‖ ^ 2) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (hilbertSchmidt_ennreal_adjoint b d T.adjoint).trans
        (hilbertSchmidt_ennreal_adjoint b b T)
  have hd : Summable fun j => ‖T (d j)‖ ^ 2 := by
    have hs := ENNReal.summable_toReal (hEq.trans_ne hb.tsum_ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hs
  have hReal := congrArg ENNReal.toReal hEq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hd,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hb,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _)] at hReal
  exact hReal ▸ hd.hasSum

/-- The Gram of a Hilbert–Schmidt operator is an operator-norm sum
of its adjoint-column rank-one operators and hence compact. -/
theorem compact_gram_of_hilbertSchmidt (b : HilbertBasis I ℂ H)
    (T : H →L[ℂ] H) (hb : Summable fun i => ‖T (b i)‖ ^ 2) :
    IsCompactOperator (T.adjoint.comp T) := by
  let S := compactOperator (RingHom.id ℂ) H H
  let : CompleteSpace S := isClosed_setOfPred_isCompactOperator.completeSpace_coe
  let v (i : I) := T.adjoint (b i)
  let F (i : I) : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (v i) (v i)
  have hF (i : I) : F i ∈ S := by
    change IsCompactOperator (InnerProductSpace.rankOne ℂ (v i) (v i))
    rw [InnerProductSpace.rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (v i))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (v i))
  let f (i : I) : S := ⟨F i, hF i⟩
  have hSummable : Summable (fun i => ‖v i‖ ^ 2) := by
    have hs := ENNReal.summable_toReal ((hilbertSchmidt_ennreal_adjoint b b T).trans_ne
      hb.tsum_ofReal_ne_top)
    simpa only [v, ENNReal.toReal_ofReal (sq_nonneg _)] using hs
  have hSum : Summable f := Summable.of_norm (by
    convert hSummable using 1
    ext i
    change ‖InnerProductSpace.rankOne ℂ (v i) (v i)‖ = ‖v i‖ ^ 2
    rw [InnerProductSpace.norm_rankOne, pow_two])
  have hTotal : S.subtypeL (∑' i, f i) = T.adjoint.comp T := by
    ext1 x
    have hEval := ((hSum.hasSum.mapL S.subtypeL).mapL (ContinuousLinearMap.apply ℂ H x))
    have hRep := (b.hasSum_repr (T x)).mapL T.adjoint
    apply hEval.unique
    refine hRep.congr_fun fun i => ?_
    change F i x = T.adjoint (b.repr (T x) i • b i)
    change (InnerProductSpace.rankOne ℂ (v i) (v i)) x =
      T.adjoint (b.repr (T x) i • b i)
    rw [InnerProductSpace.rankOne_apply, map_smul, b.repr_apply_apply]
    have hi : ⟪v i, x⟫_ℂ = ⟪b i, T x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T _ _
    rw [hi]
  rw [← hTotal]
  exact (∑' i, f i).property

/-- Summability and the values of both positive Gram traces transfer
from the physical product basis to any Hilbert eigenbasis. -/
theorem gram_traces_basis (b : HilbertBasis I ℂ H) (d : HilbertBasis J ℂ H)
    (T : H →L[ℂ] H) :
    let A := T.adjoint.comp T
    Summable (fun i => (⟪b i, A (b i)⟫_ℂ).re) →
    Summable (fun i => (⟪b i, A (A (b i))⟫_ℂ).re) →
    HasSum (fun j => (⟪d j, A (d j)⟫_ℂ).re) (∑' i, (⟪b i, A (b i)⟫_ℂ).re) ∧
      HasSum (fun j => (⟪d j, A (A (d j))⟫_ℂ).re)
        (∑' i, (⟪b i, A (A (b i))⟫_ℂ).re) := by
  intro A
  have h₁ (v : H) : (⟪v, A v⟫_ℂ).re = ‖T v‖ ^ 2 := by
    change (⟪v, T.adjoint (T v)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hA : A.adjoint = A := by simp [A, ContinuousLinearMap.adjoint_comp]
  have h₂ (v : H) : (⟪v, A (A v)⟫_ℂ).re = ‖A v‖ ^ 2 := by
    rw [← hA, ContinuousLinearMap.adjoint_inner_right, hA]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  intro h1 h2
  change Summable (fun i => (⟪b i, A (b i)⟫_ℂ).re) at h1
  change Summable (fun i => (⟪b i, A (A (b i))⟫_ℂ).re) at h2
  simp only [h₁, h₂] at h1 h2 ⊢
  exact ⟨hilbertSchmidt_basis b d T h1, hilbertSchmidt_basis b d A h2⟩

end QG.Scalar.Binding.PressureFillingGramTrace
