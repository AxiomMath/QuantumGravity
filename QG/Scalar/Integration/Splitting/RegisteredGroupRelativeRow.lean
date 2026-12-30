import QG.Scalar.Integration.Splitting.RegisteredGroupCompact
import QG.Scalar.Integration.Splitting.RegisteredGroupCompactDual
import QG.Scalar.Integration.Splitting.RegisteredGroupDual
import QG.Scalar.Integration.Splitting.RegisteredGroupSliceNorm
import QG.Scalar.Integration.Splitting.RegisteredGroupSingle

/-! Relative compactness at fixed physical momentum, with both
orientations of the same Hilbert-space row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Scattering
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2_ae)
open private groupBase_sigma from QG.Scalar.Integration.Splitting.RegisteredGroupActive

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {c : Constants} {k l : ℕ}
  {A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1))}

/-- A physical row at fixed spectator data. The relative operator can
depend on the total momentum, with no pointwise representative assumed
on a null set. -/
def CompactGroupRow (c : Constants) {k l : ℕ}
    (A : Lp ℂ 2 (dm (k+1)) →L[ℂ] Lp ℂ 2 (dm (l+1))) : Prop :=
  ∃ D : Space3 → Lp ℂ 2 (groupMeasure k) →L[ℂ] Lp ℂ 2 (groupMeasure l),
    (∀ u, ∀ᵐ P ∂trialSpatialMeasure c, groupChart c l (A u) P = D P (groupChart c k u P)) ∧
      ∀ᵐ P ∂trialSpatialMeasure c, IsCompactOperator (D P)

theorem CompactGroupRow.adjoint (h : CompactGroupRow c A) : CompactGroupRow c A.adjoint := by
  let : SigmaFinite (trialSpatialMeasure c) := groupBase_sigma c
  let : IsSeparable (groupMeasure k) := isSeparable_of_sigmaFinite _
  obtain ⟨D, hD, hc⟩ := h
  exact ⟨fun P => (D P).adjoint, groupSlice_adjoint (groupChart c k) (groupChart c l) A D hD,
    hc.mono fun P hp => groupCompact_adjoint _ hp⟩

theorem CompactGroupRow.cut (h : CompactGroupRow c A)
    (B : Set Space3) (hB : MeasurableSet B) (u : Lp ℂ 2 (dm (k+1))) :
    A (groupSpatialCut c (k+1) hB u) = groupSpatialCut c (l+1) hB (A u) := by
  obtain ⟨D, hD, _⟩ := h
  apply (groupChart c l).injective
  rw [groupChart_cut]
  have hi := hD (groupSpatialCut c (k+1) hB u)
  rw [groupChart_cut] at hi
  apply Lp.ext
  filter_upwards [hi, hD u, indicatorL2_ae hB (groupChart c l (A u)),
    indicatorL2_ae hB (groupChart c k u)] with P hi' ho hp hq
  rw [hi', hp, hq]
  by_cases hP : P ∈ B
  · rw [indicator_of_mem hP, indicator_of_mem hP, ho]
  · rw [indicator_of_notMem hP, indicator_of_notMem hP, map_zero]

theorem CompactGroupRow.decay (h : CompactGroupRow c A) {n : ℕ}
    (π : SignedPhasePartition (k+1+n)) (w : Shell n)
    (hac : (volume : Measure (Shell (k+1))).map (fun u =>
      ((total u).2, signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • u) w))) ≪
        (volume : Measure Space3).prod (volume : Measure ℝ))
    (out : Bool) (u : Lp ℂ 2 (dm (k+1))) :
    Tendsto (fun t => A (groupActivePhase c w π t u)) (times out) (𝓝 0) := by
  let : SigmaFinite (trialSpatialMeasure c) := groupBase_sigma c
  let : IsSeparable (groupMeasure k) := isSeparable_of_sigmaFinite _
  obtain ⟨D, hD, hc⟩ := h
  exact groupActive_compact_decay c A D hD (norm_nonneg A)
    (groupSlice_norm (groupChart c k) (groupChart c l) A D hD) hc π w hac out u

end QG.Scalar.Integration.RegisteredSplitting
