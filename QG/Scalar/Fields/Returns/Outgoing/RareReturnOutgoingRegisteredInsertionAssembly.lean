import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredBoundedUpper
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
import QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

/-! Orthogonal assembly of the applied energy defects for the exact
upper insertion on the original physical mesh. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation
open UpperClock RadialDelay

open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private fixedSubspace mem_fixedSubspace fixedSubspaces_orthogonal from
  QG.Scalar.Scattering.Delay.DelayOrthogonalPieces

variable {c : Constants} {x : Realized c} {M : UpperMesh}

/-- A single coefficient for every original physical upper cell, applied
to its projected input in the inverse occupation norm. -/
def RareReturnUpperCellInsertionGain (M : UpperMesh) (I : Op x.H) (S : Sectors x.H) : Prop :=
  ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ i (v : x.H.E),
    let Q := cellProjection x M i
    let E := rareReturnUpperCellEnergy x M i
    ‖E (I (Q v)) - I (E (Q v))‖ ≤ C * ‖closingInverseNumber S c.hbar j (Q v)‖

private theorem upperCell_sum_of_capped {a : ℝ} {N : ℕ}
    (hN : a < c.mass * M.edge N) {v : x.H.E}
    (hv : x.F.energy.P (Icc (c.mass * M.B) a) v = v) :
    ∑ i ∈ Finset.range N, cellProjection x M i v = v := by
  let E := x.F.energy
  let A := Icc (c.mass * M.B) a
  have ha : MeasurableSet A := measurableSet_Icc
  have hvHi : E.P (Ici (c.mass * M.B)) v = v := by
    calc
      E.P (Ici (c.mass * M.B)) v = (E.P (Ici (c.mass * M.B)) * E.P A) v :=
        congrArg (E.P (Ici (c.mass * M.B))) hv.symm
      _ = v := by
        rw [← E.inter _ _ measurableSet_Ici ha, inter_eq_right.mpr (fun _ h => h.1)]
        exact hv
  have hsum := E.add (cellEvent c M) (cellEvent_measurable c M)
    (cellEvent_pairwiseDisjoint c M) v
  rw [iUnion_cellEvent, hvHi] at hsum
  change HasSum (fun i => cellProjection x M i v) v at hsum
  refine (tsum_eq_sum (s := Finset.range N) ?_).symm.trans hsum.tsum_eq
  intro i hi
  have hNi : N ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  have hEdge := hN.trans_le (mul_le_mul_of_nonneg_left (M.ordered.monotone hNi)
    (upperMass_pos c).le)
  have hEmpty : cellEvent c M i ∩ A = ∅ := by
    rw [cellEvent_eq_Ico]
    exact eq_empty_iff_forall_notMem.mpr fun _ h => (hEdge.trans_le h.1.1).not_ge h.2.2
  calc
    cellProjection x M i v = (E.P (cellEvent c M i) * E.P A) v :=
      congrArg (cellProjection x M i) hv.symm
    _ = 0 := by
      rw [← E.inter _ _ (cellEvent_measurable c M i) ha, hEmpty]
      exact (lawZero E MeasurableSet.empty v).mp measure_empty

private theorem upperCell_norm_sum_sq (s : Finset ℕ) {u : ℕ → x.H.E}
    (hu : ∀ i, cellProjection x M i (u i) = u i) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
  let Q := cellProjection x M
  have hDisjoint {i k : ℕ} (hik : i ≠ k) (w : x.H.E) : Q i (Q k w) = 0 := by
    change (x.F.energy.P (cellEvent c M i) * x.F.energy.P (cellEvent c M k)) w = 0
    rw [← x.F.energy.inter _ _ (cellEvent_measurable c M i) (cellEvent_measurable c M k),
      disjoint_iff_inter_eq_empty.mp (cellEvent_pairwiseDisjoint c M hik)]
    exact (lawZero x.F.energy MeasurableSet.empty w).mp measure_empty
  let z (i : ℕ) : fixedSubspace (Q i) := ⟨u i, (mem_fixedSubspace _ _).mpr (hu i)⟩
  exact (fixedSubspaces_orthogonal Q (fun i => (cellProjection_selfAdjoint x M i).adjoint_eq)
    (fun _ _ h => hDisjoint h)).norm_sum z s

private theorem upperCell_inverseNumber_commute (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (j i : ℕ) : Commute (cellProjection x M i) (closingInverseNumber S c.hbar j) := by
  unfold closingInverseNumber
  rw [← hF]
  exact bounded_commutes_of_events x.F.number (cellProjection x M i)
    (fun _ h => energy_number_commute x (cellEvent_measurable c M i) h)
    (closingInverseNumberSymbol_borel j)

variable {factors : Factors x} {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 1000000 in
/-- The one-cell coefficient also bounds the full applied defect on every
capped upper energy graph, with no factor depending on the cap. -/
theorem rareReturn_upperInsertionGain_of_cell_gain
    (radial : RadialProduct.Data pack collision factors) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar)
    (hCell : RareReturnUpperCellInsertionGain (x := x) radial.M
      (unitaryOp (radial.upper.insert.run 1)) S) :
    RareReturnUpperInsertionGain radial S := by
  intro j
  obtain ⟨C, hC, hBound⟩ := hCell j
  refine ⟨C, hC, ?_⟩
  intro a v y hv hy
  let Q := cellProjection x radial.M
  let E := rareReturnUpperCellEnergy x radial.M
  let I := unitaryOp (radial.upper.insert.run 1)
  let W := closingInverseNumber S c.hbar j
  have hyCap : x.F.energy.P (Icc (c.mass * radial.M.B) a) y = y := by
    have h := projectionGraph (s := Icc (c.mass * radial.M.B) a) measurableSet_Icc freqMeas hy
    rw [hv] at h
    exact graphUnique h hy
  obtain ⟨N, hN⟩ := (radial.M.unbounded.eventually (eventually_gt_atTop (a / c.mass))).exists
  have hCap : a < c.mass * radial.M.edge N := by
    simpa only [div_lt_iff₀ (upperMass_pos c), mul_comm c.mass] using hN
  have hvSum : ∑ i ∈ Finset.range N, Q i v = v := upperCell_sum_of_capped hCap hv
  have hySum : ∑ i ∈ Finset.range N, Q i y = y := upperCell_sum_of_capped hCap hyCap
  let e (i : ℕ) := E i (I (Q i v)) - I (E i (Q i v))
  have hFixed (i : ℕ) : Q i (Q i v) = Q i v :=
    DFunLike.congr_fun (cellProjection_idempotent x radial.M i) v
  have hI (i : ℕ) (w : x.H.E) (hw : Q i w = w) : Q i (I w) = I w := by
    have hc := DFunLike.congr_fun (radial.upper.cells i).symm.eq w
    change Q i (I w) = I (Q i w) at hc
    rwa [hw] at hc
  have hEnergy (i : ℕ) : E i (Q i v) = Q i y :=
    graphUnique (rareReturn_upperCellEnergy_graph i (Q i v) (hFixed i))
      (projectionGraph (cellEvent_measurable c radial.M i) freqMeas hy)
  have hG (i : ℕ) : Graph x.F.energy.operator (I (Q i v)) (I (Q i y) + e i) := by
    have h := rareReturn_upperCellEnergy_graph i (I (Q i v)) (hI i _ (hFixed i))
    convert h using 1
    dsimp only [e]
    rw [hEnergy]
    abel
  have hDefectFixed (i : ℕ) : Q i (e i) = e i := by
    have h := projectionGraph (cellEvent_measurable c radial.M i) freqMeas (hG i)
    change Graph x.F.energy.operator (Q i (I (Q i v))) (Q i (I (Q i y) + e i)) at h
    rw [hI i _ (hFixed i)] at h
    have he := graphUnique h (hG i)
    have hyFix : Q i (Q i y) = Q i y :=
      DFunLike.congr_fun (cellProjection_idempotent x radial.M i) y
    rwa [map_add, hI i _ hyFix, add_right_inj] at he
  have hWeightFixed (i : ℕ) : Q i (W (Q i v)) = W (Q i v) := by
    have h := DFunLike.congr_fun (upperCell_inverseNumber_commute (M := radial.M) S hF j i).eq (Q i v)
    change Q i (W (Q i v)) = W (Q i (Q i v)) at h
    rwa [hFixed i] at h
  refine ⟨∑ i ∈ Finset.range N, e i, ?_, ?_⟩
  · have h := graphSum (Finset.range N) (fun _ => (1 : ℂ)) hG
    simp only [one_smul, Finset.sum_add_distrib, ← map_sum, hvSum, hySum] at h
    exact h
  · change ‖∑ i ∈ Finset.range N, e i‖ ≤ C * ‖W v‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    have hWeightSum : ∑ i ∈ Finset.range N, W (Q i v) = W v := by
      rw [← map_sum, hvSum]
    rw [upperCell_norm_sum_sq (M := radial.M) _ hDefectFixed, mul_pow, ← hWeightSum,
      upperCell_norm_sum_sq (M := radial.M) _ hWeightFixed, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBound i v) 2

section Registration

open RadialRegistration

set_option maxHeartbeats 1000000 in
/-- Registration copies the physical mesh and the exact time-one insertion
on the same Fock coordinates, so the original one-cell estimate applies. -/
theorem rareReturn_registered_upperInsertionGain_of_cell_gain
    (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
    (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)
    {p : Packets (before c o.comparison)}
    (R : RadialProduct.Data p collision (RadialRegistration.factors F o))
    (S : Sectors completedHilbert) (hF : (before c o.comparison).F = S.fock c.hbar)
    (hCell : RareReturnUpperCellInsertionGain (x := before c o.comparison)
      R.M (unitaryOp (R.upper.insert.run 1)) S) :
    RareReturnUpperInsertionGain (RadialRegistration.product F plan o R) S := by
  refine rareReturn_upperInsertionGain_of_cell_gain
    (RadialRegistration.product F plan o R) S ?_ ?_
  · exact hF
  · intro j
    obtain ⟨C, hC, hBound⟩ := hCell j
    refine ⟨C, hC, fun i v => ?_⟩
    let Q := cellProjection (before c o.comparison) R.M i
    let E := rareReturnUpperCellEnergy (before c o.comparison) R.M i
    let I := R.upper.insert.run 1
    change ‖E (I (Q v)) - I (E (Q v))‖ ≤ C * ‖closingInverseNumber S c.hbar j (Q v)‖
    exact hBound i v

end Registration

end QG.Scalar.Fields
