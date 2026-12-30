import QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel

/-! The report marginal uses the same complete error and tested input
promise as the original full flag comparison. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab QG.Scalar.Records

private theorem labLetter_diagonal_sum :
    (∑ l : ScalarModel.Lab.Letter, mu l l) = (1 : Op (Register ScalarModel.Lab.Letter)) := by
  ext z : 1
  change (∑ l : ScalarModel.Lab.Letter, mu l l) z = z
  simp only [sum_apply, mu, outer, InnerProductSpace.rankOne_apply]
  exact (EuclideanSpace.basisFun ScalarModel.Lab.Letter ℂ).sum_repr' z

private theorem labMissed_identity :
    (∑ i : ScalarModel.Lab.Letter, ∑ j : ScalarModel.Lab.Letter,
      ⟪ket (some i), (1 : Op (Register Flag)) (ket (some j))⟫_ℂ • mu i j) = 1 := by
  have h (i j : ScalarModel.Lab.Letter) :
      ⟪ket (some i), (1 : Op (Register Flag)) (ket (some j))⟫_ℂ =
        if i = j then 1 else 0 := by
    rw [one_apply_eq_self, show ⟪ket (some i), ket (some j)⟫_ℂ =
      if some i = some j then 1 else 0 from
      orthonormal_iff_ite.mp (EuclideanSpace.basisFun Flag ℂ).orthonormal _ _]
    simp only [Option.some.injEq]
  calc
    _ = ∑ i : ScalarModel.Lab.Letter, mu i i := Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_eq_single i]
      · simp only [h, ite_true, one_smul]
      · intro j _ hj
        simp only [h, ite_eq_right (Ne.symm hj), zero_smul]
      · simp
    _ = 1 := labLetter_diagonal_sum

/-- Taking the report marginal of the actual full flag comparison
preserves its complete error on the original input promise. -/
theorem labOpening_error_of_flags {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {A : OscFrame w ι} (o : Opening A) (s : Program) (k : Use)
    (D : Channel x.H (Register Report)) (t δ : ℝ) (h : o.flags s k D t δ) :
    ErrorLE (o.actual D t) (ideal s k) δ allowed := by
  obtain ⟨K, R, Φ, Ψ, hΦ, hΨ, he⟩ := h
  obtain ⟨V, W, hVW, hErr⟩ := ErrorLE_post R.left he
  refine ⟨V, W, fun B => ?_, hErr⟩
  have hprod : R.left.pull B * R.right.pull 1 = R.left.pull B := by rw [R.right.total, mul_one]
  refine ⟨?_, ?_⟩
  · rw [← (hVW B).1]
    change o.actual D t B = Φ (R.left.pull B)
    rw [← hprod, hΦ.2.2 B 1, o.split.right.total, mul_one]
    rfl
  · rw [← (hVW B).2]
    change ideal s k B = Ψ (R.left.pull B)
    rw [← hprod, hΨ B 1]
    by_cases hs : s.accept
    · rw [ite_eq_left hs, ev, one_apply_eq_self]
      have hn : ⟪ket (none : Flag), ket none⟫_ℂ = 1 := by
        change ⟪(EuclideanSpace.basisFun Flag ℂ) none, (EuclideanSpace.basisFun Flag ℂ) none⟫_ℂ = 1
        exact (orthonormal_iff_ite.mp (EuclideanSpace.basisFun Flag ℂ).orthonormal none none).trans (by simp)
      rw [hn, one_smul]
    · rw [ite_eq_right hs, labMissed_identity]
      simp [ideal, hs]

end QG.Scalar.Laboratory
