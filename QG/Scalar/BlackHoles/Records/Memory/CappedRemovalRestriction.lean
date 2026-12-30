import QG.Scalar.BlackHoles.Records.Memory.CappedNumberRemoval

/-! Number truncation and one-particle removal use the same residual labels. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition
open private capSectionRead cappedSectorRead_address from QG.Scalar.BlackHoles.Records.Memory.CappedNumberRemoval

variable {I : Type} [Fintype I]

private def cappedOccupationInclusion {N M : ℕ} (h : N ≤ M) :
    CappedNumberString I N ↪ CappedNumberString I M :=
  ⟨fun a => ⟨fun j => Fin.castLE (Nat.succ_le_succ h) (a.val j), a.property.trans h⟩,
    fun _ _ hab => Subtype.ext (funext fun j => Fin.ext
      (congrArg (fun s : CappedNumberString I M => (s.val j).val) hab))⟩

/-- Restrict a finite occupation vector to the smaller total count. -/
def cappedNumberRestriction {N M : ℕ} (h : N ≤ M) :
    Between (Register (CappedNumberString I M)) (Register (CappedNumberString I N)) :=
  (labelIso (cappedOccupationInclusion (I := I) h)).toContinuousLinearMap.adjoint

private theorem cappedNumberRestriction_entry {N M : ℕ} (h : N ≤ M)
    (v : (Register (CappedNumberString I M)).E) (a : CappedNumberString I N) :
    (cappedNumberRestriction h v).ofLp a = v.ofLp (cappedOccupationInclusion h a) := by
  rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner]
  change ⟪ket a, (labelIso (cappedOccupationInclusion h)).toContinuousLinearMap.adjoint v⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪labelIso (cappedOccupationInclusion h) (ket a), v⟫_ℂ = _
  rw [labelIso_ket]
  rfl

def cappedRemovalIndexEmbedding {N M : ℕ} (h : N ≤ M) :
    CappedRemovalIndex I N ↪ CappedRemovalIndex I M :=
  ⟨fun a => ⟨Fin.castLE h a.1, a.2⟩, fun _ _ hab => Sigma.ext
    (Fin.ext (congrArg (fun s : CappedRemovalIndex I M => s.1.val) hab))
    (Sigma.ext_iff.mp hab).2⟩

/-- A removed mode coefficient is the restored occupation coefficient
with its square-root multiplicity, on every retained number sector. -/
theorem cappedRemovalColumn_entry (N : ℕ) (v : (Register (CappedNumberString I N)).E)
    (a : CappedRemovalIndex I N) (i : I) :
    (cappedRemovalColumn N v a).ofLp i = (Real.sqrt ((a.2.val i : ℝ) + 1) : ℂ) *
      v.ofLp ((cappedNumberDegreeEquiv N).symm ⟨a.1.succ, restoreOne a.2 i⟩) := by
  rw [cappedRemovalColumn, ← cappedSectorRead_address]
  let b := restoreOne a.2 i
  have hsec : (capSectionRead N a.1.succ v).ofLp b =
      v.ofLp ((cappedNumberDegreeEquiv N).symm ⟨a.1.succ, b⟩) := by
    rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner]
    change ⟪ket b, capSectionRead N a.1.succ v⟫_ℂ = _
    rw [capSectionRead, ContinuousLinearMap.adjoint_inner_right]
    change ⟪labelIso _ (ket b), v⟫_ℂ = _
    rw [labelIso_ket]
    rfl
  change (Real.sqrt ((a.2.val i : ℝ) + 1) : ℂ) * (capSectionRead N a.1.succ v).ofLp b = _
  rw [hsec]

/-- Applying the smaller cap before removal keeps exactly the residual
occupations below that cap in the larger removal array. -/
theorem cappedRemovalColumn_restrict {N M : ℕ} (h : N ≤ M)
    (v : (Register (CappedNumberString I M)).E) (a : CappedRemovalIndex I N) :
    cappedRemovalColumn N (cappedNumberRestriction h v) a =
      cappedRemovalColumn M v (cappedRemovalIndexEmbedding h a) := by
  apply PiLp.ext
  intro i
  rw [cappedRemovalColumn_entry, cappedRemovalColumn_entry, cappedNumberRestriction_entry]
  rfl

/-- Requiring the same number cutoff on both inputs contracts their
weighted one-removal difference. The same one-particle price and rotation
act on both caps. -/
theorem cappedRemoval_restrict_difference_le {N M : ℕ} (h : N ≤ M)
    (U : Unitary (Register I) (Register I)) (S : Op (Register I))
    (v w : (Register (CappedNumberString I M)).E) :
    ∑ a : CappedRemovalIndex I N,
        ‖S (U (cappedRemovalColumn N (cappedNumberRestriction h v) a -
          cappedRemovalColumn N (cappedNumberRestriction h w) a))‖ ^ 2 ≤
      ∑ a : CappedRemovalIndex I M, ‖S (U (cappedRemovalColumn M v a - cappedRemovalColumn M w a))‖ ^ 2 := by
  simp only [cappedRemovalColumn_restrict h v, cappedRemovalColumn_restrict h w]
  let f (a : CappedRemovalIndex I M) := ‖S (U (cappedRemovalColumn M v a - cappedRemovalColumn M w a))‖ ^ 2
  change (∑ a, f (cappedRemovalIndexEmbedding h a)) ≤ ∑ a, f a
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

end QG.Scalar.Records
