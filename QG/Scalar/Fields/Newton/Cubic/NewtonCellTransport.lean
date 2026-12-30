import QG.Scalar.Fields.Newton.Cubic.NewtonCellEnergy
import QG.Scalar.Fields.Newton.Cubic.NewtonRadialCell
import QG.Spectral.Continuous
import QG.Spectral.Transport

/-! The rounded joint trial and the true radial energy have identical cell laws. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical Canonical.RadialDelay Canonical.UpperClock QG.Spectral
open private newtonCellEnergy_hasSum_on_cell newtonCellEnergy_hasSum_off_cells
  from QG.Scalar.Fields.Newton.Cubic.NewtonCellEnergy
open private boundedAdd from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c} {pack : Packets x}
  {collision : CollisionData} {F : Factors x}

/-- The maximum used by the fitted upper spectral resolution. -/
def newtonTrialEnergy (p : Four) : ℝ := max p.1 ‖p.2‖

theorem measurable_newtonTrialEnergy : Measurable newtonTrialEnergy :=
  measurable_fst.max measurable_snd.norm

private theorem newtonCell_preimage (c : Constants) (M : UpperMesh) {s : Set ℂ} (hs : 0 ∉ s) :
    newtonCellEnergy c M ⁻¹' s =
      ⋃ j, if ((c.mass * M.edge j : ℝ) : ℂ) ∈ s then cellEvent c M j else ∅ := by
  ext e
  rw [mem_preimage, mem_iUnion]
  constructor
  · intro he
    by_cases h : ∃ j, e ∈ cellEvent c M j
    · obtain ⟨j,hj⟩ := h
      rw [(newtonCellEnergy_hasSum c M e).unique
        (newtonCellEnergy_hasSum_on_cell c M hj)] at he
      exact ⟨j, by rwa [ite_eq_left he]⟩
    · rw [(newtonCellEnergy_hasSum c M e).unique
        (newtonCellEnergy_hasSum_off_cells c M (not_exists.mp h))] at he
      exact (hs he).elim
  · rintro ⟨j,hj⟩
    split_ifs at hj with h
    · rwa [(newtonCellEnergy_hasSum c M e).unique (newtonCellEnergy_hasSum_on_cell c M hj)]
    · exact hj.elim

private theorem newton_projection_compl {H : Hilbert} {Y : Type} [MeasurableSpace Y]
    (E : Spectral H Y) {s : Set Y} (hs : MeasurableSet s) (v : H.E) :
    E.P s v + E.P sᶜ v = v := by
  have h : ind s + ind sᶜ = (1 : Y → ℂ) := by
    funext e
    by_cases he : e ∈ s <;> simp [ind, he]
  rw [← boundedInd E hs, ← boundedInd E hs.compl,
    ← boundedAdd _ (indBB hs) (indBB hs.compl), h, boundedOne]

/-- The exact matching survives the swap, lower clock and compressed
upper insertion. Zero represents the full region below the first cell. -/
theorem newton_cell_transport (R : RadialProduct.Data pack collision F) :
    Transported (marginal R.upper.fit.flat
      ((measurable_newtonCellEnergy c R.M).comp measurable_newtonTrialEnergy)).spectral
      (marginal x.F.energy (measurable_newtonCellEnergy c R.M)).spectral
      (R.pulse.apply.symm.trans F.radial) := by
  let U := R.pulse.apply.symm.trans F.radial
  let A := R.upper.fit.flat
  let E := x.F.energy
  let C := newtonCellEnergy c R.M
  let t := newtonTrialEnergy
  have hC := measurable_newtonCellEnergy c R.M
  have ht := measurable_newtonTrialEnergy
  have h₀ (s : Set ℂ) (hs : 0 ∉ s) (v : x.H.E) :
      U (A.P (t ⁻¹' (C ⁻¹' s)) v) = E.P (C ⁻¹' s) (U v) := by
    let D (j : ℕ) := if ((c.mass * R.M.edge j : ℝ) : ℂ) ∈ s then cellEvent c R.M j else ∅
    have hD (j) : MeasurableSet (D j) := by
      unfold D
      split
      · exact cellEvent_measurable _ _ _
      · exact MeasurableSet.empty
    have hsub (j) : D j ⊆ cellEvent c R.M j := by
      unfold D
      split
      · exact Subset.rfl
      · exact empty_subset _
    have hdis : Pairwise fun i j => Disjoint (D i) (D j) :=
      fun i j hij => (cellEvent_pairwiseDisjoint c R.M hij).mono (hsub i) (hsub j)
    have hU (j) : U (A.P (t ⁻¹' D j) v) = E.P (D j) (U v) := by
      unfold D
      split
      · exact newton_radial_fitted_cell R j v
      · rw [preimage_empty, (lawZero A MeasurableSet.empty v).mp measure_empty,
          (lawZero E MeasurableSet.empty (U v)).mp measure_empty, map_zero]
    have hSum := A.add (fun j => t ⁻¹' D j) (fun j => ht (hD j))
      (fun _ _ hij => (hdis hij).preimage t) v
    rw [show C ⁻¹' s = ⋃ j, D j from newtonCell_preimage c R.M hs, preimage_iUnion]
    exact ((hSum.mapL (unitaryOp U)).congr_fun (fun j => (hU j).symm)).unique
      (E.add D hD hdis (U v))
  intro s hs v
  change U (A.P (t ⁻¹' (C ⁻¹' s)) v) = E.P (C ⁻¹' s) (U v)
  by_cases hz : 0 ∈ s
  · have hc := h₀ sᶜ (notMem_compl_iff.mpr hz) v
    rw [preimage_compl, preimage_compl] at hc
    apply add_right_cancel (b := E.P (C ⁻¹' s)ᶜ (U v))
    rw [newton_projection_compl E (hC hs) (U v), ← hc, ← map_add,
      newton_projection_compl A (ht (hC hs)) v]
  · exact h₀ s hz v

/-- Equality of the maximal graphs includes unbounded cell functions. -/
theorem newton_cell_graph (R : RadialProduct.Data pack collision F)
    {φ : ℂ → ℂ} (hφ : Measurable φ) (v y : x.H.E) :
    let U := R.pulse.apply.symm.trans F.radial
    let C := newtonCellEnergy c R.M
    Graph (R.upper.fit.flat.mult (φ ∘ C ∘ newtonTrialEnergy)) v y ↔
      Graph (x.F.energy.mult (φ ∘ C)) (U v) (U y) := by
  intro U C
  exact (marginalGraph _ ((measurable_newtonCellEnergy c R.M).comp
    measurable_newtonTrialEnergy) hφ v y).symm.trans
    ((transportGraph (newton_cell_transport R) hφ v y).trans
      (marginalGraph _ (measurable_newtonCellEnergy c R.M) hφ (U v) (U y)))

end QG.Scalar.Fields
