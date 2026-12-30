import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedReserve
import QG.Scalar.Integration.SlowRows.RegisteredShellFineTrial

/-! The registered fine trial on the ordered Gram shell used by the fitted cells. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical Topology

namespace QG.Scalar.Scattering

open Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame

open private shellCompression_spatial from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellAssembly
open private shellLegCountEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount

/-- Keep the rounding coefficients and row resolutions for the very same
joint spectrum that supplies the fitted-cell properties. -/
theorem exists_registeredTrialRounding
    {c : Constants} (x : Realized c)
    {M : Canonical.RadialDelay.UpperMesh} (d : Design c M)
    {ϑ : Canonical.LogMass.Cutoff} {V : Canonical.CellReserve.Data x M ϑ}
    (A : Data x d.windows V.blocks.a V.blocks.trialPower) (hFloor : 4 / c.mass ≤ V.blocks.Eres)
    {C₀ b₀ ε : ℝ} (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ}
    (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18)
    (hL : ∀ j ≥ J, 0 < L j)
    (S : ∀ j : {j : ℕ // J ≤ j},
      TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε (hJ.trans j.property)
        (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
    (hpay : ∀ i ≥ V.blocks.trialPower, ∃ hj : J ≤ d.windows.stage (scale i),
      (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)
    (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (hε : 0 ≤ ε) (hsmall : 24*ε/c.mass ≤ 1/200) :
    let C := fun i => if V.blocks.trialPower ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0
    ∃ (G : TrialShellBounds x.F.energy C (c.mass*V.blocks.a) (24*ε/c.mass))
      (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A G),
      (∀ j, T.rows.row (V.blocks.block j) * (Canonical.UpperClock.fittedCell T.joint M j * A.active) =
        Canonical.UpperClock.fittedCell T.joint M j * A.active) ∧
      (∀ j (out : Bool) (v : x.H.E),
        Tendsto (fun t => delayFreeConjugate x (Canonical.UpperClock.fittedCell T.joint M j) t v)
          (times out) (𝓝 (cellProjection x M j v))) ∧
      TrialRoundedControls x d A V G T.rows T.joint ∧
      (16 / V.blocks.a ≤ V.blocks.Eres →
        (∀ i ≥ V.blocks.trialPower, Real.exp ((d.windows.stage (scale i) : ℝ)^4) ≤ scale i) →
        ∀ j I, Commute (shellLegCountProjection x (trialSmallLegRegion_measurable c (V.blocks.d j)) I)
        (Canonical.UpperClock.fittedCell T.joint M j)) := by
  intro C
  let q := trialPhysicalCoarseEdge c V.blocks
  obtain ⟨hq, hMono, hLim, hSep, _, _⟩ := trialPhysicalCoarseEdge_spec c V.blocks hFloor
  have hq₀ (i : ℕ) : 0 < q i := by linarith [hq i]
  obtain ⟨G, s₀, s₁, F, E, R, _, _, hFixed, hRows, hUpper, hFirst, hFine, hEnergy,
    hSpatial, hActive, hOutside, hCoordinates, _, _, hRowAct, hCutAct⟩ :=
    exists_trialOrderedGramRounded x d A b L ps hJ hb hbj hL S hpay ζ hζ
      V q hq hSep hLim hε hsmall
  let T : QG.Scalar.Integration.RegisteredShellFineTrial (d := d) (V := V) A G :=
    { firstCoefficient := s₀
      secondCoefficient := s₁
      rows := F
      joint := E
      rowJoint := R
      exhausts := hFixed
      decisions := hRows
      energySupport := hUpper
      firstChoice := hFirst
      secondBudget := fun i => ⟨(hFine i).1, (hFine i).2.1⟩
      secondEnergy := hEnergy
      rawAtoms := fun i j => (hFine i).2.2 j
      spatial := hSpatial
      reducesActive := hActive
      outside := hOutside
      activeEvent := hCoordinates }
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
    exact coarseTrialRow_spatialSupport x q hq₀ hMono
      (fun i => G.compression (32*q i)) (fun i => G.compression_selfAdjoint (32*q i)) s₀ hCompress i
  have hInside := roundedTrial_fittedCell_coarseRow x A V.blocks hFloor F hFixed E R hRow
    hSpatial hActive hCoordinates
  obtain ⟨_, _, hShell, _⟩ := trialOrderedGramDyadic_graph x d A b L ps hJ hb hbj hL S hpay
    ζ hζ hε (hsmall.trans_lt (by norm_num))
  have hDecay (i : ℕ) : decaysOnFree x (C i) := (hShell i).2.2.1
  have hCoarse (i k : ℕ) : Commute (C k) (coarseSpatialCut x (q i)) :=
    hRowCharge k _ (measurableSet_lt continuous_norm.measurable measurable_const)
  refine ⟨G, T, hInside, ?_, ?_, ?_⟩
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
    · intro i
      change F.row (i+1) * x.F.energy.P (Iio (q i / 2)) = 0
      rw [hRows]
      exact coarseTrialRow_mul_lower x.F.energy q hMono _ (fun k =>
        roundedCoarseEnergyCut_mul_lower x.F.energy (hq₀ k)
          (coarseTrialJointCut_projection x (hq₀ k) (G.compression_selfAdjoint (32*q k))
            (s₀ k) (hCompress k))) i
    · intro _ _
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
    have hLocal (i : ℕ) (hi : (c.mass*V.blocks.a) * scale i / 2 ≤ 32*q (V.blocks.block j)) :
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

end QG.Scalar.Scattering
