import QG.Scalar.Scattering.Reserves.FourReserveSpan
import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier

/-! Fixed-momentum reserve inclusion from the exact four-occupation decision. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Scattering

open CellFrame RadialDelay CellReserve
open BindingSourceBundle (InternalFibre OccupationFibre)
open private fourOccupation from QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
open private fibreMask fibreMask_ae from QG.Scalar.Scattering.Reserves.PhysicalAxialCuts

/-- The fine free energy cell on the positive-occupation Cartesian fibre. -/
def freeCellInternalCut (c : Constants) (M : UpperMesh) (j : ℕ) (P : Space3) :
    Op internalFibreHilbert :=
  fibreMask (fun n => {q : Shell n | energy c (atSpatial c P q) ∈ M.cell j})
    (fun n => ((CellRegion.energy_measurable c (n+1)).comp
      ((measurable_atSpatial c n).comp (measurable_const.prodMk measurable_id))) measurableSet_Ico)

/-- The four-particle occupation projection in the same coordinates. -/
def fourOccupationInternalCut : Op internalFibreHilbert :=
  fibreMask (fun n => { _q : Shell n | n = 3})
    (fun n => MeasurableSet.const (n = 3))

private theorem fourOccupationInternalCut_column (c : Constants) (M : UpperMesh)
    (ϑ : LogMass.Cutoff) (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) (P : Space3) :
    let u := fourReserveInternalColumn c M ϑ j right s odd k P
    fourOccupationInternalCut u = u := by
  let u₃ := fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)
  let u := fourReserveInternalColumn c M ϑ j right s odd k P
  change fourOccupationInternalCut u = u
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  refine (fibreMask_ae _ _ u n σ).trans ?_
  by_cases h : n = 3
  · exact ae_of_all _ fun q => indicator_of_mem (show q ∈ {r : Shell n | n = 3} from h) _
  · rw [show u = lp.single 2 3 u₃ from rfl, lp.single_apply_ne 2 3 u₃ h]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell n)))]
      with q hq
    change ({r : Shell n | n = 3}).indicator (⇑(0 : BindingSourceFubini.Fibre n)) q =
      (0 : BindingSourceFubini.Fibre n) q
    rw [indicator_of_notMem (show q ∉ {r : Shell n | n = 3} from h), hq]
    rfl

private theorem ae_freeCellInternalCut_column (c : Constants) (M : UpperMesh)
    (ϑ : LogMass.Cutoff) (j : ℕ) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      let u := fourReserveInternalColumn c M ϑ j right s odd k P
      freeCellInternalCut c M j P u = u := by
  have hw (right : Bool) (s : ℤ) (odd : Bool) :=
    ae_fourReserveInternalColumn_wave c M ϑ j right s odd
  filter_upwards [ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hw right s)))]
    with P hP he right s odd k
  let u₃ := fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)
  let u := fourReserveInternalColumn c M ϑ j right s odd k P
  change freeCellInternalCut c M j P u = u
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  refine (fibreMask_ae _ _ u n σ).trans ?_
  by_cases hn : n = 3
  · subst n
    filter_upwards [hP right s odd he k] with q hq
    by_cases hcell : q ∈ {r : Shell _ | energy c (atSpatial c P r) ∈ M.cell j}
    · exact indicator_of_mem hcell _
    · rw [indicator_of_notMem hcell, hq σ,
        fourReserveCartesianRealColumn_cellSupport c M ϑ j right s odd k P q hcell]
      rfl
  · rw [show u = lp.single 2 3 u₃ from rfl, lp.single_apply_ne 2 3 u₃ hn]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell n)))]
      with q hq
    by_cases hcell : q ∈ {r : Shell _ | energy c (atSpatial c P r) ∈ M.cell j}
    · exact indicator_of_mem hcell _
    · change ({r : Shell n | energy c (atSpatial c P r) ∈ M.cell j}).indicator
        (⇑(0 : BindingSourceFubini.Fibre n)) q = (0 : BindingSourceFubini.Fibre n) q
      rw [indicator_of_notMem hcell, hq]
      rfl

/-- Once the fibre realization of the fine trial cut agrees with the free
cut on occupation four, it contains the entire closed reserve of every
axial/parity class, on a common conull set. -/
theorem ae_fourReserveSpanProjection_trial_of_fourOccupation (c : Constants) (M : UpperMesh)
    (ϑ : LogMass.Cutoff) (j : ℕ) (X : Space3 → Op internalFibreHilbert)
    (hFour : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      X P * fourOccupationInternalCut = freeCellInternalCut c M j P * fourOccupationInternalCut) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ s odd,
      X P * fourReserveSpanProjection c M ϑ j s odd P = fourReserveSpanProjection c M ϑ j s odd P := by
  filter_upwards [hFour, ae_freeCellInternalCut_column c M ϑ j] with P hf hz he s odd
  apply mul_fourReserveSpanProjection_eq
  intro right k
  let u := fourReserveInternalColumn c M ϑ j right s odd k P
  change X P u = u
  have hOcc := fourOccupationInternalCut_column c M ϑ j right s odd k P
  have h := DFunLike.congr_fun (hf he) u
  change X P (fourOccupationInternalCut u) = freeCellInternalCut c M j P (fourOccupationInternalCut u) at h
  rw [hOcc] at h
  exact h.trans (hz he right s odd k)

end QG.Scalar.Scattering
