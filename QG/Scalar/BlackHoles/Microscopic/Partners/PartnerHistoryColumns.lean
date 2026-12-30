import QG.Canonical.BlackHoles.PartnerHistory
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! Fixed history columns on the physical family of stationary ports. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic

private abbrev TimedBin := VisitPositiveBin × ℤ

private def historySlot (j : ℕ) : VisitPositiveBin ↪ TimedBin where
  toFun i := (i, -(j : ℤ))
  inj' := fun _ _ h => congrArg Prod.fst h

private def historyWord (u : ℕ → VisitSlotWord) (N : ℕ) : TimedBin →₀ ℕ :=
  ∑ j ∈ Finset.range N, (visitPositiveOccupation (u j)).embDomain (historySlot j)

private theorem historySlot_support (u : ℕ → VisitSlotWord) (j : ℕ) {i : TimedBin}
    (hi : i ∈ ((visitPositiveOccupation (u j)).embDomain (historySlot j)).support) :
    i.2 = -(j : ℤ) := by
  rw [Finsupp.support_embDomain] at hi
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hi
  rfl

private theorem historyWord_support (u : ℕ → VisitSlotWord) (N : ℕ) {i : TimedBin}
    (hi : i ∈ (historyWord u N).support) : ∃ j < N, i.2 = -(j : ℤ) := by
  classical
  by_contra! h
  apply Finsupp.mem_support_iff.mp hi
  unfold historyWord
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  exact Finsupp.notMem_support_iff.mp (fun hh => h j (Finset.mem_range.mp hj) (historySlot_support u j hh))

private theorem historyWord_prod (u : ℕ → VisitSlotWord) (z : TimedBin → ℂ) (N : ℕ) :
    visitOccupationCoefficient z (historyWord u N) =
      ∏ j ∈ Finset.range N, (u j).val.prod
        (fun i n => (if h : 0 < i.2 then z (⟨i,h⟩, -(j : ℤ)) else 0) ^ n /
          (Real.sqrt n.factorial : ℂ)) := by
  induction N with
  | zero =>
    change (historyWord u 0).prod (fun i n => z i ^ n / (Real.sqrt n.factorial : ℂ)) = _
    simp [historyWord]
  | succ N ih =>
    rw [show historyWord u (N + 1) = historyWord u N +
        (visitPositiveOccupation (u N)).embDomain (historySlot N) by
      rw [historyWord, Finset.sum_range_succ, historyWord]]
    have hdisj : Disjoint (historyWord u N).support
        ((visitPositiveOccupation (u N)).embDomain (historySlot N)).support := by
      rw [Finset.disjoint_left]
      intro i hi hiN
      obtain ⟨j, hj, h⟩ := historyWord_support u N hi
      have h' := historySlot_support u N hiN
      omega
    change Finsupp.prod (_ + _) (fun i n => z i ^ n / (Real.sqrt n.factorial : ℂ)) = _
    rw [Finsupp.prod_add_index_of_disjoint hdisj, Finset.prod_range_succ]
    change visitOccupationCoefficient z (historyWord u N) * _ = _
    rw [ih, Finsupp.prod_embDomain]
    congr 1
    have hm := visitPositiveOccupation_prod (u N) (fun i =>
      if h : 0 < i.2 then z (⟨i,h⟩, -(N : ℤ)) else 0)
    rw [← hm]
    apply Finsupp.prod_congr
    intro i _
    rw [dite_eq_left i.property]
    rfl

variable {c : Constants} (x : Realized c) {s : IdleLaw.Setting}
  (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s)

private abbrev historyMode (i : TimedBin) : Amp := IdleLaw.wave c H d i.1.val i.2

include hs in
private theorem historyMode_valid (i : TimedBin) : Amplitude (historyMode (c := c) H d i) :=
  visitWave_valid d hs c H i.1.val i.1.property i.2

include hs in
private theorem historyMode_gram (i j : TimedBin) :
    pairAmp (historyMode (c := c) H d i) (historyMode (c := c) H d j) = if i = j then 1 else 0 := by
  rw [visitWave_orthonormal d hs c H _ _ i.1.property j.1.property]
  simp only [Prod.ext_iff, Subtype.ext_iff]

/-- The physical outgoing column for any finite sequence of occupations.
Visit \(j\) uses the slot at \(-j\). -/
def physicalHistory (N : ℕ) (u : ℕ → VisitSlotWord) : x.H.E :=
  visitOccupationVector (visitSectors x) (historyMode (c := c) H d)
    (historyMode_valid (c := c) H d hs) (historyMode_gram (c := c) H d hs) (historyWord u N)

theorem physicalHistory_norm (N : ℕ) (u : ℕ → VisitSlotWord) :
    ‖physicalHistory x H d hs N u‖ = 1 := by
  have h := visitOccupationVector_inner (visitSectors x) (historyMode (c := c) H d)
    (historyMode_valid (c := c) H d hs) (historyMode_gram (c := c) H d hs) (historyWord u N) (historyWord u N)
  change ⟪physicalHistory x H d hs N u, physicalHistory x H d hs N u⟫_ℂ =
    (if _ then 1 else 0) at h
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
  have hr : ‖physicalHistory x H d hs N u‖ ^ 2 = (1 : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).mp (hr.trans (one_pow 2).symm)

theorem physicalHistory_coherent (N : ℕ) (u : ℕ → VisitSlotWord) (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, physicalHistory x H d hs N u⟫_ℂ =
      PartnerHistory.ordinaryOverlap c H d N (fun j => (u j).val) f := by
  unfold physicalHistory
  rw [← visitSectors_expVec x f hf, visitOccupationVector_coherent _ _ _ _ f hf,
    historyWord_prod, map_prod]
  unfold PartnerHistory.ordinaryOverlap
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  unfold PartnerPorts.wordOverlap
  apply Finsupp.prod_congr
  intro i hi
  rw [dite_eq_left ((u j).property i hi)]

end QG.Scalar.Microscopic
