import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseSpatialSupport
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalCoarseMesh

/-! The clipped fine-cell decision on the active summand has only its
assigned coarse coordinate. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open Canonical.CellReserve (Blocks coarseEdge)

variable {c : Constants} (x : Realized c) {W : Canonical.RadialDelay.Windows} {a : ℝ} {m : ℕ}
  (A : Canonical.CellRegion.Data x W a m)

def roundedCoarseBand (q : ℕ → ℝ) (i : ℕ) : Set Four :=
  {p | max p.1 ‖p.2‖ ∈ Ico (Nat.casesOn i 0 q) (q i)}

theorem roundedCoarseBand_measurable (q : ℕ → ℝ) (i : ℕ) :
    MeasurableSet (roundedCoarseBand q i) :=
  (measurable_fst.max measurable_snd.norm) measurableSet_Ico

private theorem roundedCoarseBand_disjoint {q : ℕ → ℝ} (hq : Monotone q)
    {i k : ℕ} (h : i ≠ k) : Disjoint (roundedCoarseBand q i) (roundedCoarseBand q k) := by
  have hlt {j k : ℕ} (hlt : j < k) :
      Disjoint (roundedCoarseBand q j) (roundedCoarseBand q k) := by
    cases k with
    | zero => omega
    | succ k =>
      refine Set.disjoint_left.mpr fun p hp hk => ?_
      exact (not_lt_of_ge (hq (by omega : j ≤ k) |>.trans hk.1)) hp.2
  rcases lt_or_gt_of_ne h with hj | hk
  · exact hlt hj
  · exact (hlt hk).symm

private theorem fittedCellEvent_coarseBand {M : Canonical.RadialDelay.UpperMesh}
    (C : Blocks M) (j : ℕ) :
    {p : Four | max p.1 ‖p.2‖ / c.mass ∈ M.cell j} ⊆
      roundedCoarseBand (trialPhysicalCoarseEdge c C) (C.block j) := by
  intro p hp
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have h := C.cellInBlock j hp
  change max p.1 ‖p.2‖ ∈ Ico (Nat.casesOn (C.block j) 0 (trialPhysicalCoarseEdge c C))
    (trialPhysicalCoarseEdge c C (C.block j))
  refine ⟨?_, by simpa only [trialPhysicalCoarseEdge, mul_comm c.mass] using (div_lt_iff₀ hm).mp h.2⟩
  cases hBlock : C.block j with
  | zero =>
    exact (norm_nonneg _).trans (le_max_right _ _)
  | succ k =>
    simpa only [hBlock, Nat.casesOn, trialPhysicalCoarseEdge, mul_comm c.mass] using
      (le_div_iff₀ hm).mp h.1

/-- For an event inside its assigned coarse band, all other coordinates
of the installed active decision are zero. -/
theorem roundedTrial_event_offCoarseRow (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (q : ℕ → ℝ) (hMono : Monotone q)
    (hActive : ∀ D, MeasurableSet D → Commute A.active (E.P D))
    (hBand : ∀ i v,
      F.coordinates (E.P (roundedCoarseBand q i) (A.active v)) (some i) =
        F.coordinates (A.active v) (some i))
    {D : Set Four} (hD : MeasurableSet D) {i : ℕ}
    (hInside : D ⊆ roundedCoarseBand q i) {k : ℕ} (hOff : i ≠ k) (v : x.H.E) :
    F.coordinates (E.P D (A.active v)) (some k) = 0 := by
  have hdisj := (roundedCoarseBand_disjoint hMono hOff.symm).mono_right hInside
  have hZero : E.P (roundedCoarseBand q k) * E.P D = 0 := by
    rw [← E.inter _ _ (roundedCoarseBand_measurable q k) hD, hdisj.inter_eq]
    ext u : 1
    exact (lawZero E MeasurableSet.empty u).mp measure_empty
  have h := hBand k (E.P D v)
  have hComm : A.active (E.P D v) = E.P D (A.active v) :=
    DFunLike.congr_fun (hActive D hD).eq v
  rw [hComm] at h
  have hz : E.P (roundedCoarseBand q k) (E.P D (A.active v)) = 0 :=
    DFunLike.congr_fun hZero (A.active v)
  rw [hz, map_zero] at h
  simpa using h.symm

/-- A fine-cell cut restricted to the original active region lies
in the corresponding physical rounded coarse block. There are no
additional coordinates introduced by either endpoint move. -/
theorem roundedTrial_fittedCell_coarseRow {M : Canonical.RadialDelay.UpperMesh}
    (C : Blocks M) (hFloor : 4 / c.mass ≤ C.Eres)
    (F : FixedRowHilbertSum x.H) (hFixed : F.fixed = 1) (E : Spectral x.H Four)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four)
    (hRow : ∀ i, coarseSpatialCut x (trialPhysicalCoarseEdge c C i) * F.row i = F.row i)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hActive : ∀ D, MeasurableSet D → Commute A.active (E.P D))
    (hCoordinates : ∀ i : ℕ, ∀ D, MeasurableSet D → ∀ v,
      F.coordinates (E.P D (A.active v)) (some i) =
        (R (some i)).P (coarseRowTrialCharge (trialPhysicalCoarseEdge c C) i ⁻¹' D)
          (F.coordinates (A.active v) (some i)))
    (j : ℕ) :
    F.row (C.block j) * (Canonical.UpperClock.fittedCell E M j * A.active) =
      Canonical.UpperClock.fittedCell E M j * A.active := by
  let q := trialPhysicalCoarseEdge c C
  obtain ⟨_, hMono, _, _, hHeadroom, _⟩ := trialPhysicalCoarseEdge_spec c C hFloor
  have hBand (i : ℕ) (u : x.H.E) :
      F.coordinates (E.P (roundedCoarseBand q i) (A.active u)) (some i) =
        F.coordinates (A.active u) (some i) :=
    roundedTrial_coarseBand_coordinate x A q hHeadroom F E R hRow hSpatial hCoordinates i u
  let D := {p : Four | max p.1 ‖p.2‖ / c.mass ∈ M.cell j}
  have hD : MeasurableSet D :=
    ((measurable_fst.max measurable_snd.norm).div_const c.mass) measurableSet_Ico
  ext v : 1
  let u := E.P D (A.active v)
  change F.row (C.block j) u = u
  have hOff (k : ℕ) (hk : C.block j ≠ k) : F.coordinates u (some k) = 0 :=
    roundedTrial_event_offCoarseRow x A F E q hMono hActive hBand hD
      (fittedCellEvent_coarseBand C j) hk v
  have hOnly (k : Option ℕ) (hk : k ≠ some (C.block j)) : (F.coordinates u k).val = 0 := by
    cases k with
    | none => rw [F.coordinates_none, hFixed, sub_self, zero_apply]
    | some n => rw [hOff n (by intro h; exact hk (congrArg some h.symm))]; rfl
  rw [← F.coordinates_some]
  exact ((F.hasSum_coordinates u).unique (hasSum_single (some (C.block j)) fun k hk => hOnly k hk)).symm

end QG.Scalar.Scattering
