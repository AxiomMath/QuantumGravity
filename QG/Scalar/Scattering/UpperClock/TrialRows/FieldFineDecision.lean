import QG.Scalar.Scattering.UpperClock.TrialRows.FieldCoarseDecision
import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree

/-! Field action of the installed clipped fine decision on the rounded mesh. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Scattering

open QG.Canonical
open QG.Canonical.UpperClock (fittedCell cellEvent_measurable)
open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator boundedSpectrum_commutes)
open FixedSpectrumAssembly (restrictOp_apply)
open private trialRowResolution_bounded from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondRowCut
open private secondTrialBlock_reduces_row from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondBlock
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private clippedTrialEnergyBelow clippedTrialEnergyBelow_measurable charge_fittedCell_free
  fittedBoundary_coordinate
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree
open private fittedCellEvent fittedCellEvent_measurable from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreReserve
open private event_union from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private complement_upper_cut from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails

set_option autoImplicit false

/-- The ambient second block and the installed row operator give the same
Borel decisions on vectors of the row. -/
private theorem secondTrialBlock_cut_row {H : Hilbert}
    (F : FixedRowHilbertSum H) (i : Option ℕ) {E C : Op H}
    (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ)
    {D : Set ℝ} (hD : MeasurableSet D) (v : (F.block i).E) :
    let T := secondTrialBlock (F.projection i) E C s
    let S := boundedSpectrum T (secondTrialBlock_selfAdjoint (F.isStarProjection i) hE hC s)
    S.P D v.val = ((boundedSpectrum (secondTrialRowOperator F i E C hE hC s)
      (secondTrialRowOperator_selfAdjoint F i E C hE hC s)).P D v).val := by
  intro T S
  let R := secondTrialRowOperator F i E C hE hC s
  let hR := secondTrialRowOperator_selfAdjoint F i E C hE hC s
  have hS (B : Set ℝ) (hB : MeasurableSet B) : Commute (F.projection i) (S.P B) :=
    boundedSpectrum_commutes T _ _ (F.isStarProjection i)
      (secondTrialBlock_reduces_row (F.isStarProjection i) hE hC s).symm hB |>.symm
  let P : Spectrum (F.block i) := trialRowResolution F S i hS
  have hOp : P.operator = everywhere R := by
    apply graphExt
    intro u w
    have hr : Graph S.operator u.val (R u).val := by
      rw [boundedSpectrum_operator T _, everywhereGraph]
      exact (secondTrialRowOperator_apply F i E C hE hC s u).symm
    have h : Graph P.operator u (R u) := by
      apply (graphCuts P freqMeas _ _).mpr
      apply tendsto_subtype_rng.mpr
      simpa only [P, trialRowResolution_bounded F S i hS (cutBB freqMeas _)] using
        (graphCuts S freqMeas _ _).mp hr
    rw [everywhereGraph]
    exact ⟨fun hw => graphUnique h hw, fun hw => hw ▸ h⟩
  rw [← boundedCoordinate_cut_eq hOp (boundedSpectrum_operator R hR) hD,
    trialRowResolution_cut _ _ _ _ hD, restrictOp_apply]

variable {c : Constants} {x : Realized c}

private theorem fieldClippedTrialEnergyBelow (S : Spectrum x.H) (q : ℕ → ℝ) (i : ℕ)
    {p : ℝ} (hpq : p ≤ q i) (out : Bool)
    (hp : FieldAction out (fieldFamilies x) (fieldFamilies x) (S.P (Iio p)))
    (hq : FieldAction out (fieldFamilies x) (fieldFamilies x) (S.P (Iio (q i)))) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (S.P (clippedTrialEnergyBelow q i p)) := by
  unfold clippedTrialEnergyBelow
  split_ifs
  · rw [jointEvent_empty]
    simpa only [sub_self] using hp.sub hp
  · have hDisj : Disjoint (Iio p) (Ici (q i)) :=
      disjoint_left.mpr fun _ he hl => (show _ < p from he).not_ge (hpq.trans hl)
    rw [← event_union S measurableSet_Iio measurableSet_Ici hDisj, ← complement_upper_cut S]
    exact hp.add ((FieldAction.one _ _).sub hq)
  · exact hp

/-- The actual fitted fine cell preserves the signed field closure if the
coarse rows and the ambient second-trial cuts at the mesh and coarse
boundaries act on that closure. -/
theorem fieldFineDecision {M : RadialDelay.UpperMesh} (d : RadialDelay.Design c M)
    {a : ℝ} {m : ℕ} (A : CellRegion.Data x d.windows a m) {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) (hFloor : 4 / c.mass ≤ V.blocks.Eres)
    {r ζ : ℝ} {C : ℕ → Op x.H} (G : TrialShellBounds x.F.energy C r ζ)
    (F : FixedRowHilbertSum x.H) (hFixed : F.fixed = 1) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four) (s₁ : ℕ → ℝ)
    (hq : ∀ i, 0 < trialPhysicalCoarseEdge c V.blocks i)
    (hRowSpatial : ∀ i, coarseSpatialCut x (trialPhysicalCoarseEdge c V.blocks i) * F.row i = F.row i)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hActive : ∀ D, MeasurableSet D → Commute A.active (E.P D))
    (hOutside : ∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hCoordinates : ∀ i : ℕ, ∀ D, MeasurableSet D → ∀ v,
      F.coordinates (E.P D (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge (trialPhysicalCoarseEdge c V.blocks) i ⁻¹' D)
          (F.coordinates (A.active v) (some i)))
    (hEnergy : ∀ i B, MeasurableSet B →
      (R i).P (Prod.fst ⁻¹' B) =
        (boundedSpectrum (shellSecondTrialRow x G F (trialPhysicalCoarseEdge c V.blocks) hq s₁ i)
          (shellSecondTrialRow_selfAdjoint x G F (trialPhysicalCoarseEdge c V.blocks) hq s₁ i)).P B)
    (out : Bool)
    (hRowAct : ∀ i, FieldAction out (fieldFamilies x) (fieldFamilies x) (F.row i))
    (hCutAct :
      let q := trialPhysicalCoarseEdge c V.blocks
      ∀ (i : ℕ) (p : ℝ), p ∈ range (fun k : ℕ => c.mass * M.edge k) ∪ range q →
        FieldAction out (fieldFamilies x) (fieldFamilies x)
          ((boundedSpectrum
            (secondTrialBlock (F.row i) (coarseFreeEnergy x (q i)) (G.compression (32*q i)) (s₁ i))
            (secondTrialBlock_selfAdjoint (F.rowProjection i) (coarseFreeEnergy_selfAdjoint x (hq i))
              (G.compression_selfAdjoint (32*q i)) (s₁ i))).P (Iio p)))
    (j : ℕ) : FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedCell E M j) := by
  classical
  let q := trialPhysicalCoarseEdge c V.blocks
  let i := V.blocks.block j
  let S := boundedSpectrum
    (secondTrialBlock (F.row i) (coarseFreeEnergy x (q i)) (G.compression (32*q i)) (s₁ i))
    (secondTrialBlock_selfAdjoint (F.rowProjection i) (coarseFreeEnergy_selfAdjoint x (hq i))
      (G.compression_selfAdjoint (32*q i)) (s₁ i))
  have hInside := roundedTrial_fittedCell_coarseRow x A V.blocks hFloor F hFixed E R
    hRowSpatial hSpatial hActive hCoordinates j
  obtain ⟨_, _, _, _, hHeadroom, _⟩ := trialPhysicalCoarseEdge_spec c V.blocks hFloor
  have hActiveAct : FieldAction out (fieldFamilies x) (fieldFamilies x) A.active := by
    apply fieldFamilies_diagonal
    intro n
    refine ⟨fun k => if k ∈ CellRegion.activeSet c d.windows A.profiles a A.carrierStart m n
      then 1 else 0, fun v => ?_⟩
    filter_upwards [A.wave n v] with k hk
    rw [hk]
    split_ifs <;> simp
  let below (p : ℝ) : Set Four := {u | max u.1 ‖u.2‖ < p}
  have hBoundary (p : ℝ) (hp : 0 < p) (hpq : p ≤ q i)
      (hMesh : p ∈ range (fun k : ℕ => c.mass * M.edge k)) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (F.row i * (E.P (below p) * A.active)) := by
    let B := clippedTrialEnergyBelow q i p
    have hB := clippedTrialEnergyBelow_measurable q i p
    have hEq : F.row i * (E.P (below p) * A.active) =
        S.P B * (F.row i * (coarseSpatialCut x p * A.active)) := by
      apply ContinuousLinearMap.ext
      intro v
      have h := fittedBoundary_coordinate A F E R q hHeadroom hSpatial hCoordinates i hp hpq v
      change _ = (R (some i)).P (Prod.fst ⁻¹' B)
        (F.coordinates (coarseSpatialCut x p (A.active v)) (some i)) at h
      rw [hEnergy _ B hB] at h
      have hVal := congrArg Subtype.val h
      rw [F.coordinates_some] at hVal
      have hRow := secondTrialBlock_cut_row F (some i) (coarseFreeEnergy_selfAdjoint x (hq i))
        (G.compression_selfAdjoint (32*q i)) (s₁ i) hB
        (F.coordinates (coarseSpatialCut x p (A.active v)) (some i))
      change S.P B (F.coordinates (coarseSpatialCut x p (A.active v)) (some i)).val = _ at hRow
      rw [F.coordinates_some] at hRow
      exact hVal.trans hRow.symm
    have hpAct : FieldAction out (fieldFamilies x) (fieldFamilies x) (S.P (Iio p)) :=
      hCutAct i p (Or.inl hMesh)
    have hqAct : FieldAction out (fieldFamilies x) (fieldFamilies x) (S.P (Iio (q i))) :=
      hCutAct i (q i) (Or.inr ⟨i, rfl⟩)
    rw [hEq]
    exact (fieldClippedTrialEnergyBelow S q i hpq out hpAct hqAct).mul
      ((hRowAct i).mul ((fieldCoarseSpatialCut x p out).mul hActiveAct))
  let b := c.mass * M.edge j
  let e := c.mass * M.edge (j+1)
  let D := fittedCellEvent c M j
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hb : 0 < b := mul_pos hm (M.low.trans_le (M.first ▸ M.ordered.monotone (Nat.zero_le j)))
  have hbe : b < e := mul_lt_mul_of_pos_left (M.ordered (Nat.lt_succ_self j)) hm
  have he : e ≤ q i := by
    have h : M.edge (j+1) ≤ CellReserve.coarseEdge V.blocks.firstPower i := by
      by_contra! hn
      let t := max (M.edge j) (CellReserve.coarseEdge V.blocks.firstPower i)
      have ht : t ∈ M.cell j :=
        ⟨le_max_left _ _, max_lt_iff.mpr ⟨M.ordered (Nat.lt_succ_self j), hn⟩⟩
      exact (not_lt_of_ge (le_max_right (M.edge j) (CellReserve.coarseEdge V.blocks.firstPower i)))
        (V.blocks.cellInBlock j ht).2
    exact mul_le_mul_of_nonneg_left h hm.le
  have hD : MeasurableSet D := fittedCellEvent_measurable c M j
  have hBelow (p : ℝ) : MeasurableSet (below p) :=
    (measurable_fst.max measurable_snd.norm) measurableSet_Iio
  have hMem (u : Four) : u ∈ D ↔ b ≤ max u.1 ‖u.2‖ ∧ max u.1 ‖u.2‖ < e := by
    change (M.edge j ≤ max u.1 ‖u.2‖ / c.mass ∧ max u.1 ‖u.2‖ / c.mass < M.edge (j+1)) ↔ _
    rw [le_div_iff₀ hm, div_lt_iff₀ hm, mul_comm (M.edge j), mul_comm (M.edge (j+1))]
  have hUnion : below b ∪ D = below e := by
    ext u
    change (max u.1 ‖u.2‖ < b ∨ u ∈ D) ↔ max u.1 ‖u.2‖ < e
    rw [hMem]
    exact ⟨fun h => h.elim (fun h => h.trans hbe) And.right,
      fun h => (lt_or_ge (max u.1 ‖u.2‖) b).imp id (fun hl => ⟨hl,h⟩)⟩
  have hDisj : Disjoint (below b) D :=
    disjoint_left.mpr fun u hu hv => (show max u.1 ‖u.2‖ < b from hu).not_ge ((hMem u).mp hv).1
  have hDiff : E.P (below e) - E.P (below b) = E.P D := by
    rw [← hUnion, ← event_union E (hBelow b) hD hDisj]
    abel
  have hCell : F.row i * (E.P (below e) * A.active) - F.row i * (E.P (below b) * A.active) =
      fittedCell E M j * A.active := by
    rw [← mul_sub, ← sub_mul, hDiff]
    exact hInside
  have hOn : FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedCell E M j * A.active) := by
    rw [← hCell]
    exact (hBoundary e (hb.trans hbe) he ⟨j+1, rfl⟩).sub
      (hBoundary b hb (hbe.le.trans he) ⟨j, rfl⟩)
  have hOff : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (x.F.charge.P D * (1 - A.active)) := by
    have hFree : FieldAction out (fieldFamilies x) (fieldFamilies x) (x.F.charge.P D) := by
      change FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedCell x.F.charge M j)
      rw [charge_fittedCell_free x]
      exact fieldFamilies_energy x (cellEvent_measurable c M j) out
    exact hFree.mul ((FieldAction.one _ _).sub hActiveAct)
  have hSplit : fittedCell E M j = fittedCell E M j * A.active + x.F.charge.P D * (1 - A.active) := by
    rw [← hOutside D hD]
    change E.P D = E.P D * A.active + E.P D * (1 - A.active)
    rw [← mul_add, add_sub_cancel, mul_one]
  rw [hSplit]
  exact hOn.add hOff

end QG.Scalar.Scattering
