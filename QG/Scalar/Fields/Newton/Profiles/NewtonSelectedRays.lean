import QG.Scalar.Fields.Newton.Profiles.NewtonFittedRms
import QG.Scalar.Fields.Newton.Profiles.NewtonTurnTemporal
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinWait

/-! All seven terminal RMS readings on the selected two-sided word. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Witness Scattering QG.Approximation QG.Spectral QG.Scalar.Integration QG.Scalar.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- The selected clock and one physical word suffice for all strengths,
dates and accuracies in the calibration. The opening, the two turns and
the reading use the original field, at arbitrary compatible cut and
operating data. -/
theorem newton_selected_rays (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (trial : ChosenTrial S.fit completedSectors b widths C)
      {n j₀ : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
      {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
      {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell)
      {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)), F.radial = RadialRegistration.factor S.core bnd →
      F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert), RegisteredCutOrders (D.final F p o) →
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) →
      NewtonTrialFits D.e D.S D.δ (fun z _ t => z ≠ 0 →
        NewtonTurnFlight s visible (fun j => S.design.windows.stage (r j)) Y.K (Y.A true)
          (nearTest c S.design.g d) (lateShear c) (c.mass * S.blocks.a) (trial.stages.rows S.design)
          z (D.e.flow (energyData c z) t) t) →
      ∀ a q f E, calibrationData a q f E →
        NewtonCalibrationTerminalRMS (D.field F p o) (D.background F p o) a q f E := by
  filter_upwards [newton_ray_spectral_rows c] with visible spect
  intro r₀ cap horizon D A S b widths C trial n j₀ η δ cube Z Y motion rotation s
  filter_upwards [Y.raw] with first raw
  intro d d' shell word U bnd hU F hF hReg axes m p o ho hl flights
  let R := newtonRestrictedRadial D.positive D.chart (rareReturnRegisteredRadial S bnd F hF p o)
  let ops := RadialRegistration.operating S.core o
  let R₀ := Canonical.RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hF)
  have hFlat : U.fit.flat = trial.trial.joint := by rw [hU,trial.resolution]
  have cost : NewtonDyadResidual c completedSectors R.upper.fit.flat R.pulse.apply
      (c.mass * S.blocks.a) (trial.stages.rows S.design) .joint :=
    newton_full_dyad_residual R₀ trial.trial completedSectors rfl hFlat
      (fun i => (trial.stages.support S.design i).1) (trial.stages.spatial S.design)
      (EinsteinStages.small c) (fun i => (trial.stages.support S.design i).2.mono
        (Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num)))) .joint
  have hf : Assigned (D.final F p ops) (D.factors F p ops) :=
    (F.finalLaws.registeredAssignment p ops (registeredFactors F p ops) rfl rfl).1.2.2
  have ho' : RegisteredCutOrders (D.final F p ops) := ⟨ho.forward,ho.inverse,ho.joint⟩
  have hl' : NewtonLowSquare (D.factors F p ops) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)) := fun v => hl v
  have hp : Canonical.BH.protectedCentres (D.field F p ops) (D.background F p ops)
      (Barriers.threshold c (D.e.bound * D.e.small)) := D.centres F p ops le_rfl
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have hMap : (D.factors F p ops).regular =
      (Z.regular (word.U₀.inverse.trans word.Ug)).map.trans
        ((word.Sa.map.trans word.Ss.map).symm.trans word.R.map.symm) := by
    change F.regular.map = _
    rw [hReg]
    exact LinearIsometryEquiv.ext fun _ => rfl
  intro a q f E hCal
  have reading (z h : Label) (hz : NewtonTrial a q f E z h) :
      NewtonTerminalRMS (D.field F p o) (D.background F p o) z h := by
    filter_upwards [newton_rays_entrance (x := finalCut F p o) D.e D.linearizes a q f E D.entranceSize,
      newton_rays_entrance (x := D.final F p ops) (D.background F p ops) D.linearizes a q f E D.entranceSize,
      newton_hit_positive D.e D.S D.δ a q f E hCal, word.fitted.trials flights a q f E hCal]
      with y hy hy' positive path
    have entry := hy.2.2 z h hz
    have initial := (positive hy.1 hy.2.1 z h hz entry).1
    have turn := path hy.1 hy.2.1 z h hz entry (smul_ne_zero hy.1.ne' (hz.ne_zero hCal))
    have temporal := newton_turn_temporal (U₀ := word.U₀) (Ug := word.Ug) rotation
      (fun i => spect Y.windows i (Y.common i)) word.localRows word.globalRows word.position
      zero_le_one hB Y.hidden (raw false) Y.ray (word.forms false) (word.forms true)
      (S.design.windows.unbounded.comp radialDyad_tendsto) cost word.soft turn
    refine newton_fitted_rms R hf ho' (D.field F p ops) (D.background F p ops)
      (lateShear c) completedSectors whiteBasis rfl hp hl'
      (hy'.2.2 z h hz) (t := y.2) (abs_of_pos hy.2.1).le hz.commuting initial (hz.momentum3 y.1) ?_
    unfold newtonRegularFrame
    rw [hMap]
    exact temporal
  exact ⟨fun i j => reading _ _ (.inl ⟨i,j,rfl,rfl⟩),
    fun j => reading _ _ (.inr (.inl ⟨j,rfl,rfl⟩)), reading _ _ (.inr (.inr ⟨rfl,rfl⟩))⟩

end QG.Scalar.Fields
