import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupportCells
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

/-! The fitted unitary carries bounded free energy into an affine band, in both
directions. Completeness is needed only for the free cells. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock
open QG.Scalar.Binding (FixedRowHilbertSum)

open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private charge_fittedCell_free from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialClippedFree
open private upperMass_pos from QG.Scalar.Scattering.UpperClock.Operators.UpperInsertionGraph
open private event_projection event_mul_zero coarse_energy_partition lower_middle_disjoint
  lower_upper_disjoint middle_upper_disjoint from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}

private theorem coarseEdge_bounds (B : CellReserve.Blocks M) :
    let q := trialPhysicalCoarseEdge c B
    (∀ i, 0 < q i) ∧ Monotone q ∧ Tendsto q atTop atTop := by
  intro q
  have hPos (i : ℕ) : 0 < q i :=
    mul_pos (upperMass_pos c) (zpow_pos (by norm_num) _)
  have hRec : ∀ i, q (i+1) = 8 * q i := trialPhysicalCoarseEdge_succ c B
  refine ⟨hPos, monotone_nat_of_le_succ fun i => by rw [hRec]; linarith [hPos i], ?_⟩
  have hForm (i : ℕ) : q i = q 0 * 8^i := by
    induction i with
    | zero => simp
    | succ i hi => rw [hRec, hi, pow_succ]; ring
  rw [show q = (fun i : ℕ => q 0 * 8^i) from funext hForm]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)).const_mul_atTop (hPos 0)

private theorem coarseEdge_affine_band (B : CellReserve.Blocks M) {D : ℝ} (hD : 0 ≤ D) :
    let q := trialPhysicalCoarseEdge c B
    ∃ i, D < q i / 2 ∧ 2 * q i ≤ max 32 (2 * q 0) * (1 + D) := by
  intro q
  obtain ⟨_, _, hLim⟩ := coarseEdge_bounds (c := c) B
  have hex : ∃ i, 2 * D < q i := (hLim.eventually (eventually_gt_atTop (2 * D))).exists
  let i := Nat.find hex
  have hi : 2 * D < q i := Nat.find_spec hex
  refine ⟨i, by linarith, ?_⟩
  have hOne : 1 ≤ 1 + D := by linarith
  cases hi₀ : i with
  | zero =>
    exact (le_max_right 32 (2 * q 0)).trans
      (le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 32).trans (le_max_left _ _)) hOne)
  | succ k =>
    have hk : k < Nat.find hex := by omega
    have hPrev : q k ≤ 2 * D := le_of_not_gt (Nat.find_min hex hk)
    change 2 * q (k+1) ≤ _
    rw [show q (k+1) = 8 * q k from trialPhysicalCoarseEdge_succ c B k]
    exact (show 2 * (8 * q k) ≤ 32 * (1 + D) by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private theorem coarseFreeCell_bounds (B : CellReserve.Blocks M) (j : ℕ) {e : ℝ}
    (he : e ∈ cellEvent c M j) :
    let q := trialPhysicalCoarseEdge c B
    e < q (B.block j) ∧ ∀ i < B.block j, q i ≤ e := by
  intro q
  obtain ⟨_, hMono, _⟩ := coarseEdge_bounds (c := c) B
  have hc := B.cellInBlock j he
  refine ⟨?_, ?_⟩
  · simpa only [q, trialPhysicalCoarseEdge, mul_comm c.mass] using (div_lt_iff₀ (upperMass_pos c)).mp hc.2
  · intro i hi
    cases hb : B.block j with
    | zero => omega
    | succ k =>
      rw [hb] at hc
      have hk : q k ≤ e := by
        simpa only [q, trialPhysicalCoarseEdge, Nat.casesOn, mul_comm c.mass] using
          (le_div_iff₀ (upperMass_pos c)).mp hc.1
      exact (hMono (by omega : i ≤ k)).trans hk

private theorem spectralEvent_mul_subset {H : Hilbert} (E : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (h : T ⊆ S) :
    E.P S * E.P T = E.P T := by
  rw [← E.inter S T hS hT, inter_eq_right.mpr h]

/-- A physical rounded coarse cut fixes the bottom of its transition band. -/
theorem roundedCoarseEnergyCut_mul_lower {H : Hilbert} (E : Spectrum H) {r : ℝ} (hr : 0 < r)
    {P : Op H} (hP : CellFrame.IsProjection P) :
    roundedCoarseEnergyCut E r P * E.P (Iio (r / 2)) = E.P (Iio (r / 2)) := by
  have hL : CellFrame.IsProjection (E.P (Iio (r / 2))) :=
    event_projection E measurableSet_Iio
  have hM : CellFrame.IsProjection (E.P (Ico (r / 2) (2 * r))) :=
    event_projection E measurableSet_Ico
  exact (coarseTrialCut_localization hL hM hP (coarse_energy_partition E hr)
    (lower_middle_disjoint E r) (lower_upper_disjoint E hr) (middle_upper_disjoint E r)).1

/-- The lower sandwich for cumulative cuts passes to the adjacent rows.
The row numbered `i+1` annihilates the exact lower band at boundary `i`. -/
theorem coarseTrialRow_mul_lower {H : Hilbert} (E : Spectrum H) (q : ℕ → ℝ)
    (hq : Monotone q) (R : ℕ → Op H)
    (hR : ∀ i, R i * E.P (Iio (q i / 2)) = E.P (Iio (q i / 2))) (i : ℕ) :
    coarseTrialRow R (i+1) * E.P (Iio (q i / 2)) = 0 := by
  let L k := E.P (Iio (q k / 2))
  have hL : L (i+1) * L i = L i :=
    spectralEvent_mul_subset E measurableSet_Iio measurableSet_Iio
      (Iio_subset_Iio (by linarith [hq (Nat.le_succ i)]))
  have hNext : R (i+1) * L i = L i := by
    calc
      _ = R (i+1) * (L (i+1) * L i) := by rw [hL]
      _ = _ := by rw [← mul_assoc, hR, hL]
  change (R (i+1) - R i) * L i = 0
  rw [sub_mul, hNext, hR, sub_self]

private theorem hasSum_fixed_of_termwise {H : Hilbert} (P : Op H) {f : ℕ → H.E} {u : H.E}
    (hs : HasSum f u) (hf : ∀ j, P (f j) = f j) : P u = u :=
  ((hs.mapL P).congr_fun fun j => (hf j).symm).unique hs

private theorem unitary_fixed_complement {H : Hilbert} (U : Unitary H H)
    {X : Op H} (hX : IsSelfAdjoint X) (hFix : ∀ v, U ((1 - X) v) = (1 - X) v) :
    ∀ v, (1 - X) (U v) = (1 - X) v := by
  have hInv : unitaryOp U.symm * (1 - X) = 1 - X := by
    ext v : 1
    change U.symm ((1 - X) v) = (1 - X) v
    exact (congrArg U.symm (hFix v).symm).trans (U.symm_apply_apply _)
  have hAdj : star (unitaryOp U.symm) = unitaryOp U := U.symm.adjoint_eq_symm
  have h := congrArg star hInv
  have hComp : star (1-X) = 1-X := by rw [star_sub, star_one, hX.star_eq]
  rw [star_mul, hAdj, hComp] at h
  exact fun v => DFunLike.congr_fun h v

variable (d : Design c M) (V : CellReserve.Data x M ϑ)
variable (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)

/-- If the fitted trial cells on the active part lie in their rounded coarse
rows, both fitted directions preserve an affine free-energy bound. The row
sandwiches concern the actual free energy in the original Hilbert space. -/
theorem fittedUnitary_boundedEnergy (E : Spectral x.H Four) (F : FixedRowHilbertSum x.H)
    (U : Unitary x.H x.H)
    (hOutside : ∀ D, MeasurableSet D →
      E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (hUpper : ∀ i, x.F.energy.P (Iio (2 * trialPhysicalCoarseEdge c V.blocks i)) * F.row i = F.row i)
    (hLower : ∀ i, F.row (i+1) * x.F.energy.P (Iio (trialPhysicalCoarseEdge c V.blocks i / 2)) = 0)
    (hRow : ∀ j, F.row (V.blocks.block j) * (fittedCell E M j * A.active) =
      fittedCell E M j * A.active)
    (hFix : ∀ v, U (v - fittedProjection d V A v) = v - fittedProjection d V A v)
    (hMatch : ∀ j, unitaryOp U * (fittedProjection d V A * fittedCell E M j) =
      (fittedProjection d V A * cellProjection x M j) * unitaryOp U) :
    ∃ C ≥ (1 : ℝ), ∀ D ≥ (0 : ℝ), ∀ v, boundedEnergy x D v →
      boundedEnergy x (C * (1 + D)) (U v) ∧ boundedEnergy x (C * (1 + D)) (U.symm v) := by
  let X := fittedProjection d V A
  let q := trialPhysicalCoarseEdge c V.blocks
  let C := max 32 (2 * q 0)
  let Q := A.active
  let T := fittedCell E M
  let G := cellProjection x M
  let S j := X * T j
  let Z j := X * G j
  have hX := (fittedProjection_projection d V A).1
  have hFix' (v : x.H.E) : U ((1 - X) v) = (1 - X) v := by
    simpa only [sub_apply, one_apply_eq_self, X] using hFix v
  have hOff (v : x.H.E) : (1 - X) (U v) = (1-X) v := unitary_fixed_complement U hX hFix' v
  have hFixInv (v : x.H.E) : U.symm ((1-X) v) = (1-X) v := by
    exact (congrArg U.symm (hFix' v).symm).trans (U.symm_apply_apply _)
  have hSplit (v : x.H.E) : X v + (1-X) v = v := by
    rw [sub_apply, one_apply_eq_self]
    abel
  have hFwd (j : ℕ) (v : x.H.E) : U (S j v) = Z j (U v) :=
    DFunLike.congr_fun (hMatch j) v
  have hInv (j : ℕ) (v : x.H.E) : U.symm (Z j v) = S j (U.symm v) := by
    have h := hFwd j (U.symm v)
    rw [U.apply_symm_apply] at h
    rw [← h, U.symm_apply_apply]
  have hCellEvent (j : ℕ) : MeasurableSet {p : Four | max p.1 ‖p.2‖ / c.mass ∈ M.cell j} :=
    ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  have hT (j : ℕ) : IsSelfAdjoint (T j) := E.symm _ (hCellEvent j)
  have hG (j : ℕ) : IsSelfAdjoint (G j) :=
    x.F.energy.symm _ (cellEvent_measurable c M j)
  have hOutsideCell (j : ℕ) : T j * (1-Q) = G j * (1-Q) := by
    change T j * (1-Q) = cellProjection x M j * (1-Q)
    rw [← charge_fittedCell_free x j]
    exact hOutside _ (hCellEvent j)
  have hActive {B : Set ℝ} (hB : MeasurableSet B) : Commute Q (x.F.energy.P B) := by
    rw [x.F.totalEnergy B hB]
    exact active_commutes_charge x A (measurable_fst hB)
  have hTQ (j : ℕ) : Commute (T j) Q := by
    have hFree : Commute (G j) Q := (hActive (cellEvent_measurable c M j)).symm
    have hAdj : (1-Q) * T j = (1-Q) * G j := by
      simpa only [star_mul, star_sub, star_one, A.projection.1.star_eq,
        (hT j).star_eq, (hG j).star_eq, Q] using congrArg star (hOutsideCell j)
    have hComm : Commute (T j) (1-Q) :=
      (hOutsideCell j).trans (((Commute.one_right _).sub_right hFree).eq.trans hAdj.symm)
    have h := (Commute.one_right (T j)).sub_right hComm
    rwa [sub_sub_cancel] at h
  have hSsplit (j : ℕ) : S j = X * (T j * Q + G j * (1-Q)) := by
    change X * T j = _
    rw [← hOutsideCell j, ← mul_add, add_sub_cancel, mul_one]
  refine ⟨C, (by norm_num : (1 : ℝ) ≤ 32).trans (le_max_left _ _), ?_⟩
  intro D hD v hv
  obtain ⟨i, hi, hC⟩ := coarseEdge_affine_band (c := c) V.blocks hD
  change D < q i / 2 at hi
  change 2 * q i ≤ C * (1 + D) at hC
  obtain ⟨hPos, hMono, _⟩ : (∀ n, 0 < q n) ∧ Monotone q ∧ Tendsto q atTop atTop :=
    coarseEdge_bounds (c := c) V.blocks
  let L := x.F.energy.P (Iic D)
  let N := x.F.energy.P (Iic (C * (1 + D)))
  change L v = v at hv
  have hNL : N * L = L :=
    spectralEvent_mul_subset x.F.energy measurableSet_Iic measurableSet_Iic
      (Iic_subset_Iic.mpr (by linarith [hPos i]))
  have hXL : Commute X L := fittedProjection_commutes_energy d V A measurableSet_Iic
  have hXN : Commute X N := fittedProjection_commutes_energy d V A measurableSet_Iic
  have hOffN : N ((1-X) v) = (1-X) v := by
    have hOffL := (Commute.one_right L).sub_right hXL.symm
    have hl : L ((1-X) v) = (1-X) v := by
      rw [show L ((1-X) v) = (1-X) (L v) from DFunLike.congr_fun hOffL.eq v, hv]
    calc
      _ = (N * L) ((1-X) v) := by change _ = N (L ((1-X) v)); rw [hl]
      _ = _ := by rw [hNL, hl]
  have hFreeUpper (j : ℕ) (hj : V.blocks.block j ≤ i) : N * G j = G j :=
    spectralEvent_mul_subset x.F.energy measurableSet_Iic (cellEvent_measurable c M j)
      (fun _ he => (coarseFreeCell_bounds V.blocks j he).1.le.trans
        (by linarith [hMono hj, hPos i]))
  have hFreeLower (j : ℕ) (hj : i < V.blocks.block j) : G j * L = 0 :=
    event_mul_zero x.F.energy (cellEvent_measurable c M j) measurableSet_Iic
      (Set.disjoint_left.mpr fun _ he hle => by
        have h := (coarseFreeCell_bounds V.blocks j he).2 i hj
        change _ ≤ D at hle
        linarith [hPos i])
  have hRowUpper (n : ℕ) (hn : n ≤ i) : N * F.row n = F.row n := by
    let P := x.F.energy.P (Iio (2 * q n))
    have hBound : 2 * q n ≤ C * (1 + D) := (by linarith [hMono hn] : 2 * q n ≤ 2 * q i).trans hC
    have hNP : N * P = P :=
      spectralEvent_mul_subset x.F.energy measurableSet_Iic measurableSet_Iio
        (fun e he => (show e < 2 * q n from he).le.trans hBound)
    calc
      _ = N * (P * F.row n) := by rw [hUpper n]
      _ = _ := by rw [← mul_assoc, hNP, hUpper n]
  have hRowLower (n : ℕ) (hn : i < n) : L * F.row n = 0 := by
    cases n with
    | zero => omega
    | succ k =>
      let P := x.F.energy.P (Iio (q k / 2))
      have hBound : D < q k / 2 := by linarith [hMono (by omega : i ≤ k)]
      have hPL : P * L = L :=
        spectralEvent_mul_subset x.F.energy measurableSet_Iio measurableSet_Iic
          (fun e he => (show e ≤ D from he).trans_lt hBound)
      have h := calc
        F.row (k+1) * L = F.row (k+1) * (P * L) := by rw [hPL]
        _ = 0 := by rw [← mul_assoc, hLower k, zero_mul]
      simpa only [L, star_mul, (F.rowProjection (k+1)).isSelfAdjoint.star_eq,
        (x.F.energy.symm _ measurableSet_Iic).star_eq, star_zero] using congrArg star h
  have hZUpper (j : ℕ) (hj : V.blocks.block j ≤ i) : N * Z j = Z j := by
    change N * (X * G j) = X * G j
    rw [← mul_assoc, ← hXN.eq, mul_assoc, hFreeUpper j hj]
  have hSLower (j : ℕ) (hj : i < V.blocks.block j) : S j * L = 0 := by
    have hLeft : L * (T j * Q) = 0 := by
      rw [← hRow j, ← mul_assoc, hRowLower _ hj, zero_mul]
    have hRight : T j * Q * L = 0 := by
      simpa only [L, star_mul, (hT j).star_eq, A.projection.1.star_eq, Q,
        (x.F.energy.symm _ measurableSet_Iic).star_eq, star_zero, ← (hTQ j).eq] using congrArg star hLeft
    have hOffL : Commute (1-Q) L := (Commute.one_left L).sub_left (hActive measurableSet_Iic)
    rw [hSsplit j, mul_assoc, add_mul, hRight, mul_assoc, hOffL.eq, ← mul_assoc,
      hFreeLower j hj, zero_mul, zero_add, mul_zero]
  have hSUpper (j : ℕ) (hj : V.blocks.block j ≤ i) : N * S j = S j := by
    have hAct : N * (T j * Q) = T j * Q := by
      rw [← hRow j, ← mul_assoc, hRowUpper _ hj]
    rw [hSsplit j, ← mul_assoc, ← hXN.eq, mul_assoc, mul_add, hAct,
      ← mul_assoc, hFreeUpper j hj]
  have hForward : N (X (U v)) = X (U v) := by
    apply hasSum_fixed_of_termwise N (fittedProjection_freeCell_hasSum d V A (U v))
    intro j
    by_cases hj : V.blocks.block j ≤ i
    · exact DFunLike.congr_fun (hZUpper j hj) (U v)
    · have hz : S j v = 0 := by
        rw [← hv]
        exact DFunLike.congr_fun (hSLower j (lt_of_not_ge hj)) v
      change N (Z j (U v)) = Z j (U v)
      rw [← hFwd, hz, map_zero, map_zero]
  have hBack : N (U.symm (X v)) = U.symm (X v) := by
    apply hasSum_fixed_of_termwise N ((fittedProjection_freeCell_hasSum d V A v).mapL (unitaryOp U.symm))
    intro j
    change N (U.symm (Z j v)) = U.symm (Z j v)
    by_cases hj : V.blocks.block j ≤ i
    · rw [hInv]
      exact DFunLike.congr_fun (hSUpper j hj) (U.symm v)
    · have hz : Z j v = 0 := by
        rw [← hv]
        change X ((G j * L) v) = 0
        rw [hFreeLower j (lt_of_not_ge hj), zero_apply, map_zero]
      rw [hz, map_zero, map_zero]
  change N (U v) = U v ∧ N (U.symm v) = U.symm v
  constructor
  · rw [← hSplit (U v), map_add, hForward, hOff, hOffN]
  · have heq : U.symm v = U.symm (X v) + (1-X) v := by
      calc
        _ = U.symm (X v + (1-X) v) := by rw [hSplit]
        _ = _ := by rw [map_add, hFixInv]
    rw [heq, map_add, hBack, hOffN]

end QG.Scalar.Scattering
