import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseRows
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds

/-! Partition by the rounded coarse decisions. The given tail bounds certify that each
rounded compression is an orthogonal projection. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Classical Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum_commutes)
open private boundedAdd from QG.Spectral.Continuous
open private coarseTrialEnergy_selfAdjoint coarseSpatialCut_measurable from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseTrialEnergy_commutes_of_events from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision

variable {H : Hilbert}

private theorem event_projection {X : Type} [MeasurableSpace X] (A : Spectral H X)
    {B : Set X} (hB : MeasurableSet B) : CellFrame.IsProjection (A.P B) := by
  refine ⟨A.symm B hB, ?_⟩
  rw [← A.inter _ _ hB hB, inter_self]

private theorem event_union {X : Type} [MeasurableSpace X] (A : Spectral H X)
    {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C) :
    A.P B + A.P C = A.P (B ∪ C) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [← boundedInd _ hB, ← boundedInd _ hC, ← boundedInd _ (hB.union hC),
    add_apply, ← boundedAdd A (indBB hB) (indBB hC)]
  rw [show ind (B ∪ C) = ind B + ind C from Set.indicator_union_of_disjoint hd _]

private theorem event_mul_zero {X : Type} [MeasurableSpace X] (A : Spectral H X)
    {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C) :
    A.P B * A.P C = 0 := by
  rw [← A.inter _ _ hB hC, disjoint_iff_inter_eq_empty.mp hd]
  apply ContinuousLinearMap.ext
  intro v
  exact (lawZero A MeasurableSet.empty v).mp measure_empty

private def lower (A : Spectrum H) (d : ℝ) : Op H := A.P (Iio (d / 2))
private def middle (A : Spectrum H) (d : ℝ) : Op H := A.P (Ico (d / 2) (2 * d))
private def upper (A : Spectrum H) (d : ℝ) : Op H := A.P (Ici (2 * d))

private theorem lower_middle (A : Spectrum H) {d : ℝ} (hd : 0 < d) :
    lower A d + middle A d = A.P (Iio (2 * d)) := by
  have hdisj : Disjoint (Iio (d / 2)) (Ico (d / 2) (2 * d)) :=
    disjoint_left.mpr fun _ h₁ h₂ => h₁.not_ge h₂.1
  change A.P (Iio (d / 2)) + A.P (Ico (d / 2) (2 * d)) = _
  rw [event_union A measurableSet_Iio measurableSet_Ico hdisj]
  congr 1
  ext e
  change (e < d / 2 ∨ d / 2 ≤ e ∧ e < 2 * d) ↔ e < 2 * d
  constructor
  · rintro (hl | hm)
    · linarith
    · exact hm.2
  · intro he
    exact (lt_or_ge e (d / 2)).imp id (fun hl => ⟨hl, he⟩)

private theorem coarse_energy_partition (A : Spectrum H) {d : ℝ} (hd : 0 < d) :
    lower A d + middle A d + upper A d = 1 := by
  rw [lower_middle A hd]
  change A.P (Iio (2 * d)) + A.P (Ici (2 * d)) = 1
  rw [event_union A measurableSet_Iio measurableSet_Ici
    (disjoint_left.mpr fun e h₁ h₂ => (show e < 2 * d from h₁).not_ge h₂)]
  have h : Iio (2 * d) ∪ Ici (2 * d) = univ := by
    ext e
    exact ⟨fun _ => mem_univ _, fun _ => lt_or_ge e (2 * d)⟩
  rw [h, A.unit]

/-- Rounded compression at a single coarse energy boundary. -/
def roundedCoarseEnergyCut (A : Spectrum H) (d : ℝ) (P : Op H) : Op H :=
  roundedTrialCut (coarseTrialCompression (lower A d) (middle A d) P)

private theorem lower_middle_disjoint (A : Spectrum H) (d : ℝ) :
    lower A d * middle A d = 0 :=
  event_mul_zero A measurableSet_Iio measurableSet_Ico
    (disjoint_left.mpr fun _ h₁ h₂ => h₁.not_ge h₂.1)

private theorem lower_upper_disjoint (A : Spectrum H) {d : ℝ} (hd : 0 < d) :
    lower A d * upper A d = 0 :=
  event_mul_zero A measurableSet_Iio measurableSet_Ici
    (disjoint_left.mpr fun _ h₁ h₂ => by linarith [show _ < d / 2 from h₁, show 2 * d ≤ _ from h₂])

private theorem middle_upper_disjoint (A : Spectrum H) (d : ℝ) :
    middle A d * upper A d = 0 :=
  event_mul_zero A measurableSet_Ico measurableSet_Ici
    (disjoint_left.mpr fun e h₁ h₂ => (show e < 2 * d from h₁.2).not_ge h₂)

/-- The adjacent rows from the exact energy bands and rounded trial cuts.
The upper endpoint of one transition band must be below the start of the
next one. The manuscript choice `d (i+1) = 8 * d i` has this property. -/
theorem exists_roundedCoarseEnergyRows (A : Spectrum H) (d : ℕ → ℝ)
    (hd : ∀ i, 0 < d i) (hSep : ∀ i, 2 * d i ≤ d (i+1) / 2)
    (hLim : Tendsto d atTop atTop) (P : ℕ → Op H)
    (hP : ∀ i, CellFrame.IsProjection (P i))
    (hTails : ∀ i, ‖(1 - P i) * A.P (Iio (d i / 2))‖ +
      ‖P i * A.P (Ici (2 * d i))‖ < 1 / 32) :
    ∃ D : FixedRowHilbertSum H, D.fixed = 1 ∧
      D.row = coarseTrialRow (fun i => roundedCoarseEnergyCut A (d i) (P i)) ∧
      (∀ i, A.P (Iio (2 * d i)) * D.row i = D.row i) ∧
      ∀ Q : Op H, (∀ B, MeasurableSet B → Commute (A.P B) Q) →
        (∀ i, Commute (P i) Q) → ∀ i, Commute (D.projection i) Q := by
  let R i := roundedCoarseEnergyCut A (d i) (P i)
  have hL (i : ℕ) : CellFrame.IsProjection (lower A (d i)) := event_projection A measurableSet_Iio
  have hF (i : ℕ) : CellFrame.IsProjection (middle A (d i)) := event_projection A measurableSet_Ico
  have hU (i : ℕ) : CellFrame.IsProjection (upper A (d i)) := event_projection A measurableSet_Ici
  have hR (i : ℕ) : IsStarProjection (R i) := by
    have h := (coarseTrialCut_of_tails (hL i) (hF i) (hU i) (hP i) (coarse_energy_partition A (hd i))
      (lower_middle_disjoint A (d i)) le_rfl le_rfl (hTails i)).1
    exact ⟨h.2, h.1⟩
  have hStep (i : ℕ) : R (i+1) * R i = R i := by
    have hn : lower A (d (i+1)) * (lower A (d i) + middle A (d i)) =
        lower A (d i) + middle A (d i) := by
      rw [lower_middle A (hd i)]
      change A.P (Iio (d (i+1) / 2)) * A.P (Iio (2 * d i)) = _
      rw [← A.inter _ _ measurableSet_Iio measurableSet_Iio,
        inter_eq_right.mpr (Iio_subset_Iio (hSep i))]
    exact coarseTrialCut_nested (hL i) (hF i) (hP i) (coarse_energy_partition A (hd i))
      (lower_middle_disjoint A (d i)) (lower_upper_disjoint A (hd i)) (middle_upper_disjoint A (d i))
      (hL (i+1)) (hF (i+1)) (hP (i+1)) (coarse_energy_partition A (hd (i+1)))
      (lower_middle_disjoint A (d (i+1))) (lower_upper_disjoint A (hd (i+1)))
      (middle_upper_disjoint A (d (i+1))) hn
  have hEx := coarseTrialCuts_exhaust A d hLim R hR (fun i =>
    (coarseTrialCut_localization (hL i) (hF i) (hP i) (coarse_energy_partition A (hd i))
      (lower_middle_disjoint A (d i)) (lower_upper_disjoint A (hd i))
      (middle_upper_disjoint A (d i))).1)
  have hUpper (i : ℕ) : A.P (Iio (2 * d i)) * R i = R i := by
    rw [← lower_middle A (hd i)]
    exact (coarseTrialCut_localization (hL i) (hF i) (hP i) (coarse_energy_partition A (hd i))
      (lower_middle_disjoint A (d i)) (lower_upper_disjoint A (hd i))
      (middle_upper_disjoint A (d i))).2.2.2
  have hSupport (i : ℕ) : A.P (Iio (2 * d i)) * coarseTrialRow R i = coarseTrialRow R i := by
    cases i with
    | zero => exact hUpper 0
    | succ i =>
      have hi : A.P (Iio (2 * d (i+1))) * A.P (Iio (2 * d i)) = A.P (Iio (2 * d i)) := by
        rw [← A.inter _ _ measurableSet_Iio measurableSet_Iio, inter_eq_right.mpr
          (Iio_subset_Iio (by linarith [hSep i, hd (i+1)]))]
      have hPrev : A.P (Iio (2 * d (i+1))) * R i = R i := by
        calc
          _ = A.P (Iio (2 * d (i+1))) * (A.P (Iio (2 * d i)) * R i) := by rw [hUpper i]
          _ = _ := by rw [← mul_assoc, hi, hUpper i]
      change A.P (Iio (2 * d (i+1))) * (R (i+1) - R i) = _
      rw [mul_sub, hUpper (i+1), hPrev]
      rfl
  refine ⟨coarseTrialRows R hR hStep hEx, rfl, rfl, hSupport, ?_⟩
  intro Q hQ hPQ
  apply coarseTrialRows_commute
  intro i
  have hLC : Commute (lower A (d i)) Q := hQ _ measurableSet_Iio
  have hFC : Commute (middle A (d i)) Q := hQ _ measurableSet_Ico
  have h := hLC.add_left ((hFC.mul_left (hPQ i)).mul_left hFC)
  exact h.cfc_real _

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

/-- The physical initial row and adjacent differences of the coarse trial decisions. These
rows reduce the active projection and every canonical spatial momentum cut. -/
theorem exists_roundedPhysicalCoarseRows (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (hSep : ∀ i, 2 * d i ≤ d (i+1) / 2) (hLim : Tendsto d atTop atTop)
    (C : ℕ → Op x.H) (s : ℕ → ℝ) (hC : ∀ i, IsSelfAdjoint (C i))
    (hCA : ∀ i, Commute (C i) A.active)
    (hCP : ∀ i B, MeasurableSet B → Commute (C i) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hTails : ∀ i, ‖(1 - coarseTrialJointCut x (hd i) (hC i) (s i)) *
      x.F.energy.P (Iio (d i / 2))‖ + ‖coarseTrialJointCut x (hd i) (hC i) (s i) *
      x.F.energy.P (Ici (2 * d i))‖ < 1 / 32) :
    ∃ D : FixedRowHilbertSum x.H, D.fixed = 1 ∧
      D.row = coarseTrialRow (fun i => coarseRoundedTrialCut x (hd i) (hC i) (s i)) ∧
      (∀ i, x.F.energy.P (Iio (2 * d i)) * D.row i = D.row i) ∧
      (∀ i, Commute (D.projection i) A.active) ∧
      (∀ i B, MeasurableSet B →
        Commute (D.projection i) (x.F.charge.P (Prod.snd ⁻¹' B))) := by
  let P i := coarseTrialJointCut x (hd i) (hC i) (s i)
  have hCsp (i : ℕ) : Commute (C i) (coarseSpatialCut x (d i)) :=
    hCP i {p | ‖p‖ < d i} (measurableSet_lt measurable_id.norm measurable_const)
  have hP (i : ℕ) : CellFrame.IsProjection (P i) :=
    coarseTrialJointCut_projection x (hd i) (hC i) (s i) (hCsp i)
  have hComm (Q : Op x.H) (hQ : IsStarProjection Q)
      (hQC : ∀ B, MeasurableSet B → Commute Q (x.F.charge.P B))
      (hCQ : ∀ i, Commute (C i) Q) (i : ℕ) : Commute (P i) Q := by
    have hQE (B : Set ℝ) (hB : MeasurableSet B) : Commute Q (x.F.energy.P B) := by
      rw [x.F.totalEnergy B hB]
      exact hQC _ (measurable_fst hB)
    have hEnergy := boundedSpectrum_commutes _ (coarseTrialEnergy_selfAdjoint x (hd i) (hC i) (s i))
      Q hQ (coarseTrialEnergy_commutes_of_events x (hd i) (C i) Q (s i) (hCQ i) hQE)
      (U := Iio (d i)) measurableSet_Iio
    exact hEnergy.mul_left (hQC _ (coarseSpatialCut_measurable (d i))).symm
  obtain ⟨D, hFixed, hRows, hSupport, hReduce⟩ :=
    exists_roundedCoarseEnergyRows x.F.energy d hd hSep hLim P hP hTails
  refine ⟨D, hFixed, hRows, hSupport, ?_, ?_⟩
  · have hActive (B : Set Four) (hB : MeasurableSet B) : Commute A.active (x.F.charge.P B) :=
      active_commutes_charge x A hB
    refine hReduce A.active (fun B hB => ?_)
      (hComm A.active ⟨A.projection.2, A.projection.1⟩ hActive hCA)
    rw [x.F.totalEnergy B hB]
    exact (hActive _ (measurable_fst hB)).symm
  · intro i B hB
    let Q := x.F.charge.P (Prod.snd ⁻¹' B)
    have hB' : MeasurableSet ((Prod.snd : Four → Space3) ⁻¹' B) := measurable_snd hB
    have hQ₀ := event_projection x.F.charge hB'
    have hQC (U : Set Four) (hU : MeasurableSet U) : Commute Q (x.F.charge.P U) :=
      projectionsCommute x.F.charge hB' hU
    refine hReduce Q (fun U hU => ?_) (hComm Q ⟨hQ₀.2, hQ₀.1⟩ hQC (fun i => hCP i B hB)) i
    rw [x.F.totalEnergy U hU]
    exact (hQC _ (measurable_fst hU)).symm

end QG.Scalar.Scattering
