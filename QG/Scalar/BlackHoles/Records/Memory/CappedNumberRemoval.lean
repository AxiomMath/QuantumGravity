import QG.Scalar.BlackHoles.Records.Memory.FixedNumberRemoval

/-! The capped quadratic form in the finite removal array. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {I : Type} [Fintype I]

/-- Every nonzero capped number sector retains all of its residual occupations. -/
abbrev CappedRemovalIndex (I : Type) [Fintype I] (N : ℕ) :=
  Σ m : Fin N, FixedNumberString I m.val

/-- Literal removal array for the entire ordinary count cutoff. -/
def cappedRemovalColumn (N : ℕ) (v : (Register (CappedNumberString I N)).E)
    (a : CappedRemovalIndex I N) : (Register I).E :=
  fixedNumberRemoval a.2 (cappedNumberSector N a.1.succ v)

private def capSectionRead (N : ℕ) (m : Fin (N + 1)) :
    Between (Register (CappedNumberString I N)) (Register (FixedNumberString I m.val)) :=
  (labelIso (⟨fun a : FixedNumberString I m.val =>
      (cappedNumberDegreeEquiv (ι := I) N).symm ⟨m, a⟩,
    fun _ _ h => by simpa using (cappedNumberDegreeEquiv (ι := I) N).symm.injective h⟩ :
    FixedNumberString I m.val ↪ CappedNumberString I N)).toContinuousLinearMap.adjoint

private theorem cappedSectorRead_address (N : ℕ) (m : Fin (N + 1))
    (v : (Register (CappedNumberString I N)).E) :
    capSectionRead N m v = cappedNumberSector N m v := by
  let e := cappedNumberDegreeEquiv (ι := I) N
  let S := registerNumberRelabel e
  apply eqByTotal (ket_total (FixedNumberString I m.val))
  intro a
  rw [capSectionRead, ContinuousLinearMap.adjoint_inner_right]
  change ⟪labelIso _ (ket a), v⟫_ℂ = _
  rw [labelIso_ket]
  change ⟪ket (e.symm ⟨m, a⟩), v⟫_ℂ = _
  rw [← S.inner_map_map, show S (ket (e.symm ⟨m, a⟩)) = ket ⟨m, a⟩ from
    (registerNumberRelabel_ket e _).trans (congrArg ket (e.apply_symm_apply _))]
  change ⟪ket ⟨m, a⟩, S v⟫_ℂ =
    ⟪ket a, WithLp.toLp 2 (fun j => (S v).ofLp ⟨m, j⟩)⟫_ℂ
  simp only [ket, EuclideanSpace.basisFun_inner]

/-- The capped number form is the sum of the one-particle form over all
literal residual slots. The vacuum has zero ordinary price. -/
theorem cappedNumberPrice_eq_removal_sum (N : ℕ) (T : Op (Register I))
    (v : (Register (CappedNumberString I N)).E) :
    ⟪v, cappedNumberPrice N T v⟫_ℂ =
      ∑ a : CappedRemovalIndex I N, ⟪cappedRemovalColumn N v a, T (cappedRemovalColumn N v a)⟫_ℂ := by
  change ⟪v, (∑ m : Fin (N + 1),
    sandwich (capSectionRead (I := I) N m) (numberSectorPrice m.val T)) v⟫_ℂ = _
  rw [sum_apply, inner_sum, Fin.sum_univ_succ, Fintype.sum_sigma]
  have hvac : ⟪v, sandwich (capSectionRead (I := I) N 0)
      (numberSectorPrice (0 : Fin (N + 1)).val T) v⟫_ℂ = 0 := by
    have hz : numberSectorPrice (0 : Fin (N + 1)).val T = 0 := rfl
    rw [hz, map_zero, zero_apply, inner_zero_right]
  rw [hvac, zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : numberSectorPrice m.succ.val T = fixedNumberPrice m.val T := rfl
  rw [sandwichEntry, cappedSectorRead_address, hm,
    fixedNumberPrice_eq_removal, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact sandwichEntry _ _ _ _

end QG.Scalar.Records
