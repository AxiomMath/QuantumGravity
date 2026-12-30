import QG.Scalar.Scattering.Reserves.LargeReservePhysicalSection
import QG.Scalar.Scattering.Reserves.LargeReserveSpan
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLargeReserveInactive

/-! Lift the fixed-vector law of the inactive exterior to the closed
two-lane large-count reserve on the physical momentum fibres. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open RadialDelay CellReserve UpperClock Boson
open private fittedCellEvent fittedCellEvent_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
open private trialEvent_commutes_vacuum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private trialSectors from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

variable {c : Constants} (x : Realized c) {M : UpperMesh} {W : Windows}
variable (C : Blocks M) (A : CellRegion.Data x W C.a C.trialPower)
variable (J : Spectral x.H Four)

private theorem fittedCell_fixes_supportedReserve
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hA : C.a ≤ 4) (hFloor : 16 ≤ C.Eres) (hSoft : 16 / C.a ≤ C.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    (hSlow : ∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (j : ℕ) (v : x.H.E)
    (hv : ∀ n, ∀ᵐ q : Shell n ∂volume, x.F.wave n v q ≠ 0 →
      freeReserve c C q ∧ energy c q ∈ M.cell j) :
    fittedCell J M j v = v := by
  have hInactive : A.active v = 0 := by
    apply wave_extensionality x.F
    intro n
    have hzero : x.F.wave n 0 =ᵐ[volume] 0 := by
      simpa only [zero_smul, trialSectors] using (trialSectors x).wave_smul n 0 (0 : x.H.E)
    filter_upwards [A.wave n v, hv n, hzero] with q hq hs hz
    rw [hq, hz]
    change _ = (0 : Spins n → ℂ)
    by_cases hn : x.F.wave n v q = 0
    · rw [hn, ite_self]
    · exact ite_eq_right (freeReserve_not_activeSet C W A.profiles hA hFloor hSoft hStage hSlow (hs hn).1)
  let D := fittedCellEvent c M j
  have hD := fittedCellEvent_measurable c M j
  have hFree : x.F.charge.P D v = v := by
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.particles D hD n v, hv n] with q hq hs
    rw [hq]
    by_cases hn : x.F.wave n v q = 0
    · rw [hn, ite_self]
    · have hqD : freeTotal c.hbar q ∈ D := by
        change max (freeTotal c.hbar q).1 ‖(freeTotal c.hbar q).2‖ / c.mass ∈ M.cell j
        rw [max_eq_left (freeTotal_mem_cone c.quantum.le q)]
        exact (hs hn).2
      exact ite_eq_left hqD
  have h := DFunLike.congr_fun (hOutside D hD) v
  change J.P D ((1 - A.active) v) = x.F.charge.P D ((1 - A.active) v) at h
  rw [sub_apply, one_apply_eq_self, hInactive, sub_zero, hFree] at h
  exact h

private theorem ae_fibre_fixes_supportedLargeReserve
    (x : Realized c) (C : Blocks M) (ϑ : LogMass.Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (hj : C.active j) (hm : (C.d j)^8 < (m : ℝ))
    (T : trialPositive x →L[ℂ] trialPositive x) (L : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (hRep : ∀ u : MomentumBundle, trialBundleLift x T u =ᵐ[volume] fun P => L P (u P))
    (hFix : ∀ v : trialPositive x,
      (∀ n, ∀ᵐ q : Shell n ∂volume, x.F.wave n (v : x.H.E) q ≠ 0 →
        freeReserve c C q ∧ energy c q ∈ M.cell j) →
      (∀ n ≠ (2 + (m + 1)) + 1, x.F.wave n (v : x.H.E) =ᵐ[volume] 0) → T v = v) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ s odd,
      L P * largeReserveSpanProjection (c := c) C ϑ j m s odd P =
        largeReserveSpanProjection (c := c) C ϑ j m s odd P := by
  let B (n : ℕ) := spanningSets (volume : Measure Space3) n ∩ {P | eligible c M j P}
  have hB (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_spanningSets volume n).inter (measurableSet_eligible c M j)
  have hFin (n : ℕ) : volume (B n) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top volume n)
  have hOne (n : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) :
      ∀ᵐ P : Space3 ∂volume, P ∈ B n →
        let u := largeReserveInternalColumn (c := c) C ϑ j m right s odd k P
        L P u = u := by
    obtain ⟨v, hsupp, hzero, hv⟩ := exists_supportedLargeReservePhysicalSection x C ϑ j m right s odd k
      hfloor hj hm (hB n) inter_subset_right (hFin n)
    have hr := hRep (trialPositiveBundle x v)
    rw [trialBundleLift_apply, hFix v hsupp hzero] at hr
    filter_upwards [hr, hv] with P h₁ h₂ hP
    change trialPositiveBundle x v P = L P (trialPositiveBundle x v P) at h₁
    rw [h₂, indicator_of_mem hP] at h₁
    exact h₁.symm
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun right =>
    ae_all_iff.mpr (fun s => ae_all_iff.mpr (fun odd => ae_all_iff.mpr (hOne n right s odd)))))]
    with P hP hEligible s odd
  apply mul_largeReserveSpanProjection_eq
  intro right k
  have hCover : P ∈ ⋃ n, spanningSets (volume : Measure Space3) n := by
    rw [iUnion_spanningSets]
    exact mem_univ P
  obtain ⟨n, hn⟩ := mem_iUnion.mp hCover
  exact hP n right s odd k ⟨hn, hEligible⟩

set_option maxHeartbeats 650000 in
/-- The fine decision of the installed spectrum fixes both physical
large-count reserve lanes in every eligible axial and parity class.
The field represents the actual lifted decision on the whole momentum bundle. -/
theorem exists_installedLargeReserveFibre
    (hOutside : ∀ D, MeasurableSet D →
      J.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hA : C.a ≤ 4) (hFloor : 16 ≤ C.Eres) (hSoft : 16 / C.a ≤ C.Eres)
    (hStage : ∀ r > (0 : ℝ), 3 ≤ W.stage r)
    (hSlow : ∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1 + r))
    (ϑ : LogMass.Cutoff) (j : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) (hj : C.active j) :
    ∃ L : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, StronglyMeasurable (fun P => L P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (L P)) ∧
      (∀ u : MomentumBundle, trialBundleLift x
        (trialPositiveRestrict x (fittedCell J M j)
          (trialEvent_commutes_vacuum x A J hOutside (fittedCellEvent_measurable c M j))) u
        =ᵐ[volume] fun P => L P (u P)) ∧
      ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ m : ℕ, (C.d j)^8 < (m : ℝ) → ∀ s odd,
        L P * largeReserveSpanProjection (c := c) C ϑ j m s odd P =
          largeReserveSpanProjection (c := c) C ϑ j m s odd P := by
  let T := trialPositiveRestrict x (fittedCell J M j)
    (trialEvent_commutes_vacuum x A J hOutside (fittedCellEvent_measurable c M j))
  obtain ⟨L, hL, hProj, hRep⟩ := exists_installedTrialEventFibre x A J hOutside hSpatial
    (fittedCellEvent_measurable c M j)
  refine ⟨L, hL, hProj, hRep, ?_⟩
  have hCount (m : ℕ) : ∀ᵐ P : Space3 ∂volume, (C.d j)^8 < (m : ℝ) → eligible c M j P →
      ∀ s odd, L P * largeReserveSpanProjection (c := c) C ϑ j m s odd P =
        largeReserveSpanProjection (c := c) C ϑ j m s odd P := by
    by_cases hm : (C.d j)^8 < (m : ℝ)
    · have h := ae_fibre_fixes_supportedLargeReserve x C ϑ j m hfloor hj hm T L hRep
        (fun v hsupp _ => Subtype.ext
          (fittedCell_fixes_supportedReserve x C A J hOutside hA hFloor hSoft hStage hSlow j v hsupp))
      exact h.mono fun _ hP _ => hP
    · exact ae_of_all _ fun _ h => (hm h).elim
  filter_upwards [ae_all_iff.mpr hCount] with P hP hEligible m hm
  exact hP m hm hEligible

end QG.Scalar.Scattering
