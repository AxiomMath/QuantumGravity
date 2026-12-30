import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
import QG.Scalar.Scattering.Reserves.FourReservePhysicalSection

/-! The installed fine trial event fixes the physical four-leg reserve at
almost every eligible momentum in every axial and parity class. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve
open private trialEvent_commutes_vacuum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private ae_freeCellInternalCut_column from QG.Scalar.Scattering.Reserves.FourReserveTrialClosure
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

variable {c : Constants} (x : Realized c) {W : Windows} {a : ℝ} {m : ℕ}

private def fittedCellEvent (c : Constants) (M : UpperMesh) (j : ℕ) : Set Four :=
  {p | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}

private theorem fittedCellEvent_measurable (c : Constants) (M : UpperMesh) (j : ℕ) :
    MeasurableSet (fittedCellEvent c M j) :=
  ((measurable_fst.max (measurable_snd.norm)).div_const c.mass) measurableSet_Ico

/-- The field is the actual lifted fine decision. Its fixed space contains
the whole closed four-leg reserve simultaneously in all eligible classes. -/
theorem exists_installedFineReserveFibre (A : CellRegion.Data x W a m)
    (J : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (M : UpperMesh) (ϑ : LogMass.Cutoff) (j : ℕ) :
    ∃ L : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, StronglyMeasurable (fun P => L P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (L P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x
        (trialPositiveRestrict x (UpperClock.fittedCell J M j)
          (trialEvent_commutes_vacuum x A J hOutside (fittedCellEvent_measurable c M j))) u
        =ᵐ[volume] fun P => L P (u P)) ∧
      ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ s odd,
        L P * fourReserveSpanProjection c M ϑ j s odd P = fourReserveSpanProjection c M ϑ j s odd P := by
  let T := trialPositiveRestrict x (UpperClock.fittedCell J M j)
    (trialEvent_commutes_vacuum x A J hOutside (fittedCellEvent_measurable c M j))
  obtain ⟨L, hL, hProj, hRep⟩ := exists_installedTrialEventFibre x A J hOutside hSpatial
    (fittedCellEvent_measurable c M j)
  refine ⟨L, hL, hProj, hRep, ?_⟩
  let B (n : ℕ) := spanningSets (volume : Measure Space3) n ∩ {P | eligible c M j P}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_spanningSets volume n).inter (measurableSet_eligible c M j)
  have hFin (n : ℕ) : volume (B n) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top volume n)
  have hOne (n : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
      ∀ᵐ P : Space3 ∂volume, P ∈ B n →
        L P (fourReserveInternalColumn c M ϑ j right s odd k P) =
          fourReserveInternalColumn c M ϑ j right s odd k P := by
    let f := fourReserveInternalColumn c M ϑ j right s odd k
    obtain ⟨v, h4, hv⟩ := exists_fourReservePhysicalSection x M ϑ j right s odd k
      (hB n) inter_subset_right (hFin n)
    have hFree : trialFreeCell x M j v = v := by
      apply (trialPositiveBundle x).injective
      apply Lp.ext
      filter_upwards [trialPositiveBundle_freeCell x M j v, hv, ae_freeCellInternalCut_column c M ϑ j]
        with P h₁ h₂ h₃
      rw [h₁, h₂]
      by_cases hp : P ∈ B n
      · rw [indicator_of_mem hp]
        exact h₃ hp.2 right s odd k
      · rw [indicator_of_notMem hp, map_zero]
    have hT : T v = v := by
      apply Subtype.ext
      have h := DFunLike.congr_fun (fittedCell_fourOccupation_of_outside (M := M) A J hOutside j) v.val
      have h₄ : x.F.number.P {(4 : ℝ)} v.val = v.val := congrArg Subtype.val h4
      change UpperClock.fittedCell J M j (x.F.number.P {(4 : ℝ)} v.val) =
        cellProjection x M j (x.F.number.P {(4 : ℝ)} v.val) at h
      rw [h₄] at h
      exact h.trans (congrArg Subtype.val hFree)
    have hr := hRep (trialPositiveBundle x v)
    change trialBundleLift x T (trialPositiveBundle x v) =ᵐ[volume] _ at hr
    rw [trialBundleLift_apply, hT] at hr
    filter_upwards [hr, hv] with P h₁ h₂ hP
    change trialPositiveBundle x v P = L P (trialPositiveBundle x v P) at h₁
    rw [h₂, indicator_of_mem hP] at h₁
    exact h₁.symm
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun right =>
    ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun odd => ae_all_iff.mpr (hOne n right s odd)))))]
    with P hP hEligible s odd
  apply mul_fourReserveSpanProjection_eq
  intro right k
  have hCover : P ∈ ⋃ n, spanningSets (volume : Measure Space3) n := by
    rw [iUnion_spanningSets]
    exact mem_univ P
  obtain ⟨n, hn⟩ := mem_iUnion.mp hCover
  exact hP n right s odd k ⟨hn, hEligible⟩

end QG.Scalar.Scattering
