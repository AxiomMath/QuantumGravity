import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.BlackHoles.Records.Memory.ChoiEntries
import QG.Witness.Processing

/-! Slices of an isometric column across the finite leg of a physical split. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {ι α : Type} [Fintype ι] [Fintype α] {K L : Hilbert}

/-- Take the coefficient of the finite-leg basis vector in the output of the isometry. -/
def slice (J : Split K (Register α) L) (V : Iso (Register ι) L) (j : α) :
    Between (Register ι) K :=
  (pairWith J (ket j)).adjoint.comp V.toContinuousLinearMap

theorem slice_gram [Nonempty ι] (J : Split K (Register α) L) (V : Iso (Register ι) L)
    {σ : Density (Idle (Register α) ι)} (h : Applies (process J.right V) (bellDensity ι) σ)
    (i i' : ι) (j j' : α) :
    ⟪slice J V j (ket i), slice J V j' (ket i')⟫_ℂ = (Fintype.card ι : ℂ) *
      σ.read (outer (H := joint (Register α) ι) (K := joint (Register α) ι)
        (choiBasis ι α (i, j)) (choiBasis ι α (i', j'))) := by
  rw [← choi_entry (process J.right V) h i i' j j']
  change _ = ⟪ket i, sandwich V.toContinuousLinearMap (J.right.pull (outer (ket j) (ket j')))
    (ket i')⟫_ℂ
  rw [sandwichEntry (H := Register ι) (K := L), right_outer, ContinuousLinearMap.comp_apply]
  exact ContinuousLinearMap.adjoint_inner_left (pairWith J (ket j)) (slice J V j' (ket i')) _

private theorem sum_mu_diagonal (α : Type) [Fintype α] :
    (∑ j : α, mu j j) = (1 : Op (Register α)) := by
  apply ContinuousLinearMap.ext
  intro x
  simpa only [mu, outer, ket, sum_apply, InnerProductSpace.rankOne_apply, one_apply_eq_self] using
    (EuclideanSpace.basisFun α ℂ).sum_repr' x

/-- The retained reading is the sum of readings through the finite-leg slices. -/
theorem slice_read (J : Split K (Register α) L) (V : Iso (Register ι) L)
    (T : Op K) (x y : (Register ι).E) :
    ⟪x, (process J.left V).pull T y⟫_ℂ =
      ∑ j, ⟪slice J V j x, T (slice J V j y)⟫_ℂ := by
  have hdiag : (∑ j : α, J.right.pull (mu j j)) = 1 := by
    rw [← map_sum, sum_mu_diagonal, J.right.total]
  change ⟪x, sandwich V.toContinuousLinearMap (J.left.pull T) y⟫_ℂ = _
  rw [sandwichEntry (H := Register ι) (K := L)]
  change ⟪V x, J.left.pull T (V y)⟫_ℂ = _
  calc
    _ = ⟪V x, J.left.pull T ((∑ j : α, J.right.pull (mu j j)) (V y))⟫_ℂ := by
      rw [hdiag, one_apply_eq_self]
    _ = _ := by
      rw [sum_apply, map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show mu j j = outer (ket j) (ket j) from rfl, right_outer,
        ContinuousLinearMap.comp_apply]
      change ⟪V x, J.left.pull T (J.pair (slice J V j y) (ket j))⟫_ℂ = _
      rw [J.first]
      exact (ContinuousLinearMap.adjoint_inner_left (pairWith J (ket j)) _ _).symm

theorem slice_mass (J : Split K (Register α) L) (V : Iso (Register ι) L) (x : (Register ι).E) :
    ∑ j, ‖slice J V j x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := congrArg Complex.re (slice_read J V 1 x x)
  simpa only [(process J.left V).total, one_apply_eq_self, Complex.re_sum,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] using h.symm

end QG.Scalar.Records
