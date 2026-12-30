import QG.Scalar.Scattering.Reserves.FourReserveAxialClasses
import QG.Scalar.Scattering.Reserves.PhysicalAxialCuts

/-! The installed four-leg reserve in the fitted Cartesian axial classes. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Scalar.Binding QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open RadialDelay LogMass CellReserve CellFrame UpperClock
open BindingSourceBundle (InternalFibre OccupationFibre)
open private fourOccupation from QG.Scalar.Scattering.Reserves.FourReserveAxialClasses

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}

theorem ae_fittedInternalCut_fourReserveInternalColumn (d : Design c M)
    (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j : ℕ)
    (hj : V.blocks.active j) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P → ∀ right s odd k,
      fittedInternalCut d V A P (fourReserveInternalColumn c M ϑ j right s odd k P) =
        fourReserveInternalColumn c M ϑ j right s odd k P := by
  have hw (right : Bool) (s : ℤ) (odd : Bool) :=
    ae_fourReserveInternalColumn_wave c M ϑ j right s odd
  filter_upwards [ae_all_iff.mpr (fun right => ae_all_iff.mpr (fun s => ae_all_iff.mpr (hw right s)))]
    with P hP hE right s odd k
  let v := fourReserveInternalColumn c M ϑ j right s odd k P
  let u : OccupationFibre 3 :=
    fourOccupation (fourReserveHilbertColumn c M ϑ j right s odd k P)
  have hv : v = lp.single 2 3 u := rfl
  change fittedInternalCut d V A P v = v
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  refine (fittedInternalCut_ae d V A P v n σ).trans ?_
  by_cases hn : n = 3
  · subst n
    filter_upwards [hP right s odd hE k] with q hq
    by_cases hreg : q ∈ atSpatial c P ⁻¹' fittedRegion d V A 4
    · exact indicator_of_mem hreg _
    · rw [indicator_of_notMem hreg, hq σ]
      have hcell : energy c (atSpatial c P q) ∉ M.cell j := fun h =>
        hreg (Or.inl ⟨j, hj, h, Or.inl rfl⟩)
      rw [fourReserveCartesianRealColumn_cellSupport c M ϑ j right s odd k P q hcell]
      rfl
  · rw [hv, lp.single_apply_ne 2 3 u hn]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Shell n)))]
      with q hq
    change (atSpatial c P ⁻¹' fittedRegion d V A (n+1)).indicator
      (⇑(0 : BindingSourceFubini.Fibre n)) q = (0 : BindingSourceFubini.Fibre n) q
    by_cases hq' : q ∈ atSpatial c P ⁻¹' fittedRegion d V A (n+1)
    · rw [indicator_of_mem hq']
    · rw [indicator_of_notMem hq', hq]
      rfl

/-- In every eligible active cell the two four-leg families give mutually
orthogonal orthonormal sequences in each fitted joint class. -/
theorem ae_fourReserve_fittedClassSequences (d : Design c M)
    (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (j : ℕ)
    (hj : V.blocks.active j) :
    ∀ᵐ P : Space3 ∂volume, P ≠ 0 → eligible c M j P →
      (∀ right s odd, Orthonormal ℂ (fun k => fourReserveInternalColumn c M ϑ j right s odd k P)) ∧
      (∀ s t odd even k l, ⟪fourReserveInternalColumn c M ϑ j false s odd k P,
        fourReserveInternalColumn c M ϑ j true t even l P⟫_ℂ = 0) ∧
      (∀ right s odd k,
        let v := fourReserveInternalColumn c M ϑ j right s odd k P
        fittedInternalCut d V A P v = v ∧ v ∈ (physicalAxialAction P).classSpace (-s) odd) := by
  filter_upwards [ae_fourReserveInternalColumn_orthonormal c M ϑ j,
    ae_fourReserveInternalColumn_mem_class c M ϑ j,
    ae_fittedInternalCut_fourReserveInternalColumn d V A j hj] with P hort hclass hfit hn he
  exact ⟨(hort he).1, (hort he).2, fun right s odd k =>
    ⟨hfit he right s odd k, hclass hn he right s odd k⟩⟩

end QG.Scalar.Scattering
