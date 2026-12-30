import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitaryInitialBand
import QG.Scalar.Scattering.UpperClock.Operators.FittedUnitarySupport
import QG.Scalar.Scattering.UpperClock.TrialRows.FieldFineDecision
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialIncidentCount
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveCountCommutation

/-! Integrate the strong free limits on the physical reserve mesh of the
literal ordered Taylor rows. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum)
open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
variable {c : Constants} (x : Realized c) {a : ℝ} {m : ℕ}

open private shellCompression_spatial from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly
open private shellLegCountEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount

/-- The two energy sandwiches for the fitted unitary, together with the
actual row resolutions used to transport spatial symmetries. Both
decisions are made for the same compressed interaction. -/
structure TrialRoundedControls {M : Canonical.RadialDelay.UpperMesh} (d : Design c M)
    (A : Data x d.windows a m) {ϑ : Canonical.LogMass.Cutoff}
    (V : Canonical.CellReserve.Data x M ϑ) {r ε : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ε)
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four) : Prop where
  floor : 4 / c.mass ≤ V.blocks.Eres
  upper : ∀ i, x.F.energy.P (Iio (2 * trialPhysicalCoarseEdge c V.blocks i)) * F.row i = F.row i
  lower : ∀ i, F.row (i+1) * x.F.energy.P (Iio (trialPhysicalCoarseEdge c V.blocks i / 2)) = 0
  initial : V.blocks.a = a → V.blocks.trialPower = m →
    E.P {p : Four | max p.1 ‖p.2‖ < c.mass * V.blocks.Eres} * A.active = 0
  fixed : F.fixed = 1
  resolution :
    let q := trialPhysicalCoarseEdge c V.blocks
    ∃ (hq : ∀ i, 0 < q i) (s₀ s₁ : ℕ → ℝ) (R : ∀ i : Option ℕ, Spectral (F.block i) Four),
      F.row = coarseTrialRow
        (fun i => coarseRoundedTrialCut x (hq i) (G.compression_selfAdjoint (32*q i)) (s₀ i)) ∧
      (∀ i U, MeasurableSet U → (R i).P (Prod.fst ⁻¹' U) =
        (boundedSpectrum (shellSecondTrialRow x G F q hq s₁ i)
          (shellSecondTrialRow_selfAdjoint x G F q hq s₁ i)).P U) ∧
      (∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
        F.coordinates (E.P B (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge q i ⁻¹' B) (F.coordinates (A.active v) (some i)))
  cells : ∀ j out, FieldAction out (fieldFamilies x) (fieldFamilies x)
    (Canonical.UpperClock.fittedCell E M j)

/-- The two rounded decisions for the literal selected Taylor rows, at
the physical boundaries of the same reserve mesh. The active fine
decision takes place in its assigned coarse block. -/
theorem exists_trialOrderedGramRounded_withCount
    {M : Canonical.RadialDelay.UpperMesh} (d : Design c M)
    (A : Data x d.windows a m) {ϑ : Canonical.LogMass.Cutoff}
    (V : Canonical.CellReserve.Data x M ϑ) (hFloor : 4 / c.mass ≤ V.blocks.Eres)
    {C₀ b₀ ε : ℝ} (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ}
    (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18)
    (hL : ∀ j ≥ J, 0 < L j)
    (S : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
    (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
      (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)
    (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (hε : 0 ≤ ε) (hsmall : 24*ε/c.mass ≤ 1/200) :
    let q := trialPhysicalCoarseEdge c V.blocks
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0
    ∃ (G : TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass))
      (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
      (R : ∀ i : Option ℕ, Spectral (F.block i) Four),
      IsSelfAdjoint G.operator ∧ F.fixed = 1 ∧
      (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
        Tendsto (fun t => ∑' i, C i (x.F.free t v)) (times out) (𝓝 0)) ∧
      (∀ B : Set Space3, MeasurableSet B →
        E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ D, MeasurableSet D → Commute A.active (E.P D)) ∧
      (∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) ∧
      (∀ i : ℕ, ∀ D, MeasurableSet D → ∀ v,
        F.coordinates (E.P D (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge q i ⁻¹' D) (F.coordinates (A.active v) (some i))) ∧
      (∀ i j, (R (some i)).P (Prod.fst ⁻¹' {c.mass * M.edge j}) = 0) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * x.F.number.P {(4 : ℝ)} =
        cellProjection x M j * x.F.number.P {(4 : ℝ)}) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * V.R4 j = V.R4 j) ∧
      (∀ j, F.row (V.blocks.block j) * (Canonical.UpperClock.fittedCell E M j * A.active) =
        Canonical.UpperClock.fittedCell E M j * A.active) ∧
      (∀ j (out : Bool) (v : x.H.E),
        Tendsto (fun t => delayFreeConjugate x (Canonical.UpperClock.fittedCell E M j) t v)
          (times out) (𝓝 (cellProjection x M j v))) ∧
      TrialRoundedControls x d A V G F E ∧
      (16 / a ≤ V.blocks.Eres → (∀ i ≥ m, Real.exp ((d.windows.stage (scale i) : ℝ)^4) ≤ scale i) →
        ∀ j I, Commute (shellLegCountProjection x (trialSmallLegRegion_measurable c (V.blocks.d j)) I)
        (Canonical.UpperClock.fittedCell E M j)) := by
  intro q C
  obtain ⟨hq, hMono, hLim, hSep, _, _⟩ := trialPhysicalCoarseEdge_spec c V.blocks hFloor
  obtain ⟨G, s₀, s₁, F, E, R, hG, hFree, hFixed, hRows, hUpper, _, hFine, hEnergy,
    hSpatial, hActive, hOutside, hCoordinates, hFour, hReserve, hRowAct, hCutAct⟩ :=
    exists_trialOrderedGramRounded x d A b L ps hJ hb hbj hL S hpay ζ hζ
      V q hq hSep hLim hε hsmall
  have hRowCharge (i : ℕ) (B : Set Space3) (hB : MeasurableSet B) :
      Commute (C i) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    dsimp only [C]
    split_ifs with hi
    · exact trialOrderedGramShell_charge x d A i (hζ i) hB
        ((trialOrderedGramDyadic_spec x d A b L ps hJ hb hbj hL S hpay i hi).2.2.1 B hB)
    · exact Commute.zero_left _
  have hCompress (i : ℕ) : Commute (G.compression (32*q i)) (coarseSpatialCut x (q i)) :=
    shellCompression_spatial x G hRowCharge (32*q i) _ (measurableSet_lt continuous_norm.measurable measurable_const)
  have hRow (i : ℕ) : coarseSpatialCut x (q i) * F.row i = F.row i := by
    rw [hRows]
    exact coarseTrialRow_spatialSupport x q (fun i => by linarith [hq i]) hMono
      (fun i => G.compression (32*q i)) (fun i => G.compression_selfAdjoint (32*q i)) s₀ hCompress i
  have hInside := roundedTrial_fittedCell_coarseRow x A V.blocks hFloor F hFixed E R hRow
    hSpatial hActive hCoordinates
  have hq₀ (i : ℕ) : 0 < q i := by linarith [hq i]
  obtain ⟨_, _, hShell, _⟩ := trialOrderedGramDyadic_graph x d A b L ps hJ hb hbj hL S hpay
    ζ hζ hε (hsmall.trans_lt (by norm_num))
  have hDecay (i : ℕ) : decaysOnFree x (C i) := (hShell i).2.2.1
  have hCoarse (i k : ℕ) : Commute (C k) (coarseSpatialCut x (q i)) :=
    hRowCharge k _ (measurableSet_lt continuous_norm.measurable measurable_const)
  refine ⟨G, F, E, R, hG, hFixed, hFree, hSpatial, hActive, hOutside, hCoordinates,
    fun i j => ((hFine i).2.2 j).2, hFour, hReserve, hInside, ?_, ?_, ?_⟩
  · intro j out v
    refine roundedTrial_fittedCell_free x A V.blocks hFloor F E R hSpatial hOutside hCoordinates
      j (hInside j) out v (coarseRoundedShellTrialRow_free x G F q hq₀ hMono s₀ hRows hCoarse
        hDecay (V.blocks.block j) out) ?_
    intro u hu hu' w
    dsimp only
    rw [hEnergy (some (V.blocks.block j)) _ measurableSet_Iio]
    exact shellSecondTrialRow_cut_free x G F q hq₀ hMono s₀ s₁ hRows hCoarse hDecay
      (V.blocks.block j) hu (hu'.trans_lt (by linarith [hq₀ (V.blocks.block j)])) out w

  · refine ⟨hFloor, hUpper, ?_, ?_, hFixed,
      ⟨hq₀, s₀, s₁, R, hRows, hEnergy, hCoordinates⟩, ?_⟩
    · rw [hRows]
      exact coarseTrialRow_mul_lower x.F.energy q hMono _ (fun i =>
        roundedCoarseEnergyCut_mul_lower x.F.energy (hq₀ i)
          (coarseTrialJointCut_projection x (hq₀ i) (G.compression_selfAdjoint (32*q i))
            (s₀ i) (hCompress i)))
    · intro ha hm
      subst a
      subst m
      exact fittedTrial_initialBand_exclusion d V A G hsmall hFloor hq₀ F E R s₁
        (hFine 0).1.le hFixed hUpper hActive hEnergy hCoordinates
    · intro j out
      exact fieldFineDecision d A V hFloor G F hFixed E R s₁ hq₀ hRow hSpatial hActive
        hOutside hCoordinates hEnergy out (fun i => hRowAct i out)
        (fun i p hp => hCutAct i p hp out) j

  · intro hCountFloor hCountStage j I
    let U := trialSmallLegRegion c (V.blocks.d j)
    let hU := trialSmallLegRegion_measurable c (V.blocks.d j)
    let Q := shellLegCountProjection x hU I
    have hQ := shellLegCountProjection_projection x hU I
    have hLocal (i : ℕ) (hi : (c.mass*a) * scale i / 2 ≤ 32*q (V.blocks.block j)) :
        Commute (C i) Q := by
      dsimp only [C]
      split_ifs
      · exact trialOrderedGramShell_legCount x hU I d A i (hζ i)
          (trialOrderedGramDyadic_legCount x d A b L ps hJ hb hbj hL S hpay
            V.blocks hCountFloor hCountStage j i I hi)
      · exact Commute.zero_left _
    have hLocalActive (i : ℕ) : Commute (C i) A.active :=
      (hShell i).2.1.trans (hShell i).1.symm
    exact (roundedShell_fittedCell_commutes_of_shellMultiplier x A V.blocks hFloor G F
      hFixed E R s₀ s₁ hq₀ hRows hRow hSpatial hActive hOutside hCoordinates j
      (hEnergy (some (V.blocks.block j))) Q ⟨hQ.2, hQ.1⟩ (shellLegCountEvent U I)
      (shellLegCountProjection_wave x hU I) (fun i _ => hLocalActive i) hLocal).2

/-- The two rounded decisions for the literal selected Taylor rows, at
the physical boundaries of the same reserve mesh. The active fine
decision takes place in its assigned coarse block. -/
theorem exists_trialOrderedGramRounded_onReserveMesh
    {M : Canonical.RadialDelay.UpperMesh} (d : Design c M)
    (A : Data x d.windows a m) {ϑ : Canonical.LogMass.Cutoff}
    (V : Canonical.CellReserve.Data x M ϑ) (hFloor : 4 / c.mass ≤ V.blocks.Eres)
    {C₀ b₀ ε : ℝ} (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ}
    (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18)
    (hL : ∀ j ≥ J, 0 < L j)
    (S : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
    (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
      (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)
    (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (hε : 0 ≤ ε) (hsmall : 24*ε/c.mass ≤ 1/200) :
    let q := trialPhysicalCoarseEdge c V.blocks
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0
    ∃ (G : TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass))
      (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
      (R : ∀ i : Option ℕ, Spectral (F.block i) Four),
      IsSelfAdjoint G.operator ∧ F.fixed = 1 ∧
      (∀ (out : Bool) (v w : x.H.E), Graph x.F.energy.operator v w →
        Tendsto (fun t => ∑' i, C i (x.F.free t v)) (times out) (𝓝 0)) ∧
      (∀ B : Set Space3, MeasurableSet B →
        E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ D, MeasurableSet D → Commute A.active (E.P D)) ∧
      (∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active)) ∧
      (∀ i : ℕ, ∀ D, MeasurableSet D → ∀ v,
        F.coordinates (E.P D (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge q i ⁻¹' D) (F.coordinates (A.active v) (some i))) ∧
      (∀ i j, (R (some i)).P (Prod.fst ⁻¹' {c.mass * M.edge j}) = 0) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * x.F.number.P {(4 : ℝ)} =
        cellProjection x M j * x.F.number.P {(4 : ℝ)}) ∧
      (∀ j, Canonical.UpperClock.fittedCell E M j * V.R4 j = V.R4 j) ∧
      (∀ j, F.row (V.blocks.block j) * (Canonical.UpperClock.fittedCell E M j * A.active) =
        Canonical.UpperClock.fittedCell E M j * A.active) ∧
      (∀ j (out : Bool) (v : x.H.E),
        Tendsto (fun t => delayFreeConjugate x (Canonical.UpperClock.fittedCell E M j) t v)
          (times out) (𝓝 (cellProjection x M j v))) := by
  obtain ⟨G,F,E,R,hG,hFixed,hFree,hSpatial,hActive,hOutside,hCoord,hAtoms,hFour,
    hReserve,hInside,hEnds,_⟩ :=
    exists_trialOrderedGramRounded_withCount x d A V hFloor b L ps hJ hb hbj hL S hpay ζ hζ hε hsmall
  exact ⟨G,F,E,R,hG,hFixed,hFree,hSpatial,hActive,hOutside,hCoord,hAtoms,hFour,hReserve,hInside,hEnds⟩

end QG.Scalar.Scattering
