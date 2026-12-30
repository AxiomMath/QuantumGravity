import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryInitialBand
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupportCells
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-! Initial-band exclusion yields completeness of the fitted trial cells on
the fitted carrier and their exact equality with the free cells below the
reserve start. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock

open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private charge_fittedCell_free from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree
open private jointEvent_compl from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private event_mul_zero from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
variable (d : Design c M) (V : CellReserve.Data x M ϑ)
variable (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)

private theorem spectralEvent_sub_mul_zero {H : Hilbert} {Y : Type} [MeasurableSpace Y]
    (E : Spectral H Y) {B D : Set Y} (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hDB : D ⊆ B) {Q : Op H} (hBzero : E.P B * Q = 0) : E.P D * Q = 0 := by
  have h : E.P D * E.P B = E.P D := by
    rw [← E.inter _ _ hD hB, inter_eq_left.mpr hDB]
  calc
    _ = E.P D * (E.P B * Q) := by rw [← mul_assoc, h]
    _ = 0 := by rw [hBzero, mul_zero]

/-- The trial cells resolve the fitted carrier. The inactive exterior uses
the free resolution, while the active range is above the mesh start by the
initial-band exclusion. -/
theorem fittedProjection_trialCell_hasSum (E : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hInitial : E.P {p : Four | max p.1 ‖p.2‖ < c.mass * V.blocks.Eres} * A.active = 0)
    (v : x.H.E) :
    HasSum (fun j => (fittedProjection d V A * fittedCell E M j) v)
      (fittedProjection d V A v) := by
  let X := fittedProjection d V A
  let Q := A.active
  let f (p : Four) := max p.1 ‖p.2‖
  let D j := f ⁻¹' cellEvent c M j
  let S := f ⁻¹' Ici (c.mass * M.B)
  let L := f ⁻¹' Iio (c.mass * M.B)
  have hf : Measurable f := measurable_fst.max measurable_snd.norm
  have hD (j : ℕ) : MeasurableSet (D j) := hf (cellEvent_measurable c M j)
  have hS : MeasurableSet S := hf measurableSet_Ici
  have hL : MeasurableSet L := hf measurableSet_Iio
  have hunion : (⋃ j, D j) = S := by
    simp only [D, ← preimage_iUnion, iUnion_cellEvent, S]
  have hApart : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact (cellEvent_pairwiseDisjoint c M hij).preimage f
  have hAbove : c.mass * M.B ≤ c.mass * V.blocks.Eres := by
    obtain ⟨k, hk⟩ := V.blocks.reserveBoundary
    have h : M.B ≤ V.blocks.Eres := by
      rw [← M.first]
      exact (M.ordered.monotone (Nat.zero_le k)).trans_eq hk
    exact mul_le_mul_of_nonneg_left h (upperMass_pos c).le
  have hLzero : E.P L * Q = 0 :=
    spectralEvent_sub_mul_zero E (hf measurableSet_Iio) hL
      (fun p hp => (show f p < c.mass * M.B from hp).trans_le hAbove) hInitial
  have hSQ : E.P S * Q = Q := by
    have h : S = Lᶜ := by
      dsimp only [S, L]
      rw [← preimage_compl, compl_Iio]
    rw [h, jointEvent_compl E hL, sub_mul, one_mul, hLzero, sub_zero]
  have hFree (u : x.H.E) : X (x.F.charge.P S u) = X u := by
    have hs := x.F.charge.add D hD hApart u
    rw [hunion] at hs
    have ht := hs.mapL X
    have ht' : HasSum (fun j => (X * cellProjection x M j) u) (X (x.F.charge.P S u)) := by
      apply ht.congr_fun
      intro j
      change X (cellProjection x M j u) = X (fittedCell x.F.charge M j u)
      rw [charge_fittedCell_free x j]
    exact ht'.unique (fittedProjection_freeCell_hasSum d V A u)
  have hOp : X * E.P S = X := by
    have hSum : Q + (1-Q) = 1 := add_sub_cancel Q 1
    calc
      _ = X * (E.P S * (Q + (1-Q))) := by rw [hSum, mul_one]
      _ = X * Q + X * (x.F.charge.P S * (1-Q)) := by
        rw [mul_add, hSQ, hOutside S hS, mul_add]
      _ = _ := by
        ext u : 1
        change X (Q u) + X (x.F.charge.P S ((1-Q) u)) = X u
        rw [hFree, ← map_add]
        congr 1
        rw [sub_apply, one_apply_eq_self]
        abel
  have hs := E.add D hD hApart v
  rw [hunion] at hs
  have ht := hs.mapL X
  change HasSum (fun j => (X * fittedCell E M j) v) ((X * E.P S) v) at ht
  rwa [hOp] at ht

private theorem inactiveCell_energy_lt {j : ℕ} (hj : ¬V.blocks.active j)
    {e : ℝ} (he : e ∈ cellEvent c M j) :
    e < c.mass * V.blocks.Eres := by
  obtain ⟨k, hk⟩ := V.blocks.reserveBoundary
  have hjk : j < k := M.ordered.lt_iff_lt.mp
    ((lt_of_not_ge hj).trans_eq hk.symm)
  have hUpper : M.edge (j+1) ≤ V.blocks.Eres :=
    (M.ordered.monotone (Nat.succ_le_of_lt hjk)).trans_eq hk
  have he' : e / c.mass < M.edge (j+1) := he.2
  exact (div_lt_iff₀ (upperMass_pos c)).mp (he'.trans_le hUpper) |>.trans_eq (mul_comm _ _)

/-- For an inactive cell, neither the fitted nor the free event has an active
column, so the full operators agree by the exterior law. -/
theorem fittedCell_eq_free_of_inactive (E : Spectral x.H Four)
    (hOutside : ∀ D, MeasurableSet D →
      E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hInitial : E.P {p : Four | max p.1 ‖p.2‖ < c.mass * V.blocks.Eres} * A.active = 0)
    {j : ℕ} (hj : ¬V.blocks.active j) :
    fittedCell E M j = cellProjection x M j := by
  let f (p : Four) := max p.1 ‖p.2‖
  let D := f ⁻¹' cellEvent c M j
  let Q := A.active
  let T := fittedCell E M j
  let G := cellProjection x M j
  let r := c.mass * V.blocks.Eres
  have hf : Measurable f := measurable_fst.max measurable_snd.norm
  have hD : MeasurableSet D := hf (cellEvent_measurable c M j)
  have hr : 0 ≤ r := by
    change 0 ≤ c.mass * (V.blocks.a * 2 ^ V.blocks.trialPower / 4)
    positivity [upperMass_pos c, V.blocks.a_pos]
  have hT : T * Q = 0 :=
    spectralEvent_sub_mul_zero E (hf measurableSet_Iio) hD
      (fun _ hp => inactiveCell_energy_lt V hj hp) hInitial
  have hG : G * Q = 0 := by
    let P := x.F.energy.P (Ici (2*r))
    have hPQ : P * Q = Q := activeProjection_above_reserveStart d V A
    have hGP : G * P = 0 :=
      event_mul_zero x.F.energy (cellEvent_measurable c M j) measurableSet_Ici
        (disjoint_left.mpr fun e he hge => (inactiveCell_energy_lt V hj he).not_ge
          ((by linarith : r ≤ 2*r).trans (show 2*r ≤ e from hge)))
    rw [← hPQ, ← mul_assoc, hGP, zero_mul]
  have hOut : T * (1-Q) = G * (1-Q) := by
    change E.P D * (1-Q) = cellProjection x M j * (1-Q)
    rw [← charge_fittedCell_free x j]
    exact hOutside D hD
  calc
    T = T * Q + T * (1-Q) := by rw [← mul_add, add_sub_cancel, mul_one]
    _ = G * Q + G * (1-Q) := by rw [hT, hG, hOut]
    _ = G := by rw [← mul_add, add_sub_cancel, mul_one]

end QG.Scalar.Scattering
