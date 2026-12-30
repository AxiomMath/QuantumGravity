import QG.Scalar.Fields.Newton.Cubic.NewtonAffineKicks
import QG.Scalar.Fields.Newton.Cubic.NewtonInitialJointRate
import QG.Scalar.Fields.Newton.Cubic.NewtonKickCentre
import QG.Scalar.Fields.Newton.Cubic.NewtonKickSlab
import QG.Scalar.Fields.Newton.Cubic.NewtonOrderSupply
import QG.Scalar.Fields.Newton.Cubic.NewtonShearedBand
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinWait

/-! Uniform affine opening RMS on the selected physical word, for every operating record. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Witness Scattering QG.Approximation QG.Spectral QG.Scalar.Integration QG.Scalar.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private newtonOpening_compact_center from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3900000

/-- Choose the common chart at the trial scale. The opening allows a
general configuration and momentum and an arbitrary Schwartz direction.
Its radius precedes the tolerance and the real dilation limit. -/
theorem newton_selected_kicks {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)), F.radial = RadialRegistration.factor S.core bnd →
      F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert),
      let D := newtonKickSlab D₀ S.fit.region.a_pos
      RegisteredCutOrders (D.final F p o) →
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) →
      NewtonKicks (D.field F p o) (D.background F p o) := by
  filter_upwards [newton_ray_spectral_rows c] with visible spect
  filter_upwards [newton_order_profiles_high c cube] with j₀ profiles
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ E cost rate windows motion rotation s
  filter_upwards [Y.raw, eventually_ge_atTop S.blocks.trialPower] with first raw hfirst
  intro d d' shell word arcs U bnd hU F hF hReg axes m p o D ho hl
  let R := newtonRestrictedRadial D.positive D.chart (rareReturnRegisteredRadial S bnd F hF p o)
  let ops := RadialRegistration.operating S.core o
  let R₀ := Canonical.RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hF)
  have hFlat : U.fit.flat = trial.trial.joint := by rw [hU,trial.resolution]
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
  have paid : WindowTests E (newtonWindowCost cost rate) S.design.windows first :=
    fun r hr => windows r ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hfirst).trans hr)
  have step : NewtonOrderProfiles c (Y.A true) S.design.windows rate 320 323 :=
    profiles Y hδ S.fit.region.a_pos rate 323 (by decide)
  refine newton_kicks_of_pulsed_trials R hf ho' (D.field F p ops) (D.background F p ops)
    (lateShear c) completedSectors whiteBasis rfl hp hl' ?_
  intro z hz hq K hK ε hε
  have hChart := QG.Geometry.smallData_mono D.chart hz
  have hSize := newton_kick_size D₀ S.fit.region.a_pos hz
  have hPos : 0 < normAmp (energyData c z) := by
    apply lt_of_le_of_ne (show 0 ≤ normAmp (energyData c z) from Real.sqrt_nonneg _)
    intro hZero
    have h : z = 0 := (QG.Geometry.freeEnergy_eq_zero_iff z).mp (by
      rw [freeEnergy_eq_normAmp_sq c, ← hZero, zero_pow (by decide)])
    change 0 < (QG.Geometry.einsteinChart c).energy z at hq
    rw [h,QG.Geometry.energy_zero] at hq
    exact (lt_irrefl _ hq)
  obtain ⟨M,hM,centre⟩ := newtonOpening_compact_center (lateShear c) K hK 323
  obtain ⟨τ,hτ,J,hJ,graph⟩ := newton_kick_centre S trial R₀ hFlat hChart hPos hSize (M+1+2) hε
  obtain ⟨ρ,hρ,band⟩ := newton_sheared_band (U₀ := word.U₀) (Ug := word.Ug) rotation
    (fun i => spect Y.windows i (Y.common i)) word.localRows word.globalRows word.position
    zero_le_one hB Y.hidden (raw false) Y.ray (word.forms false) (word.forms true)
    (S.design.windows.unbounded.comp radialDyad_tendsto) step arcs paid word.fitted word.soft
    (Canonical.CarrierLabels.smoothLabels c z 2) hPos (show 0 < M+1 by positivity) hτ
  refine ⟨ρ,hρ,J,hJ,?_⟩
  filter_upwards [graph,band,eventually_gt_atTop (0:ℝ),
    newton_compact_joint_rate (D.factors F p ops) (lateShear c) completedSectors whiteBasis
      K hK (by norm_num : (0:ℝ) < 1/(64*320))]
    with L applyGraph applyBand hL start v hv close
  obtain ⟨v₀,hcut,hv₀,initial⟩ := start hL v hv
  unfold newtonRegularFrame at initial
  rw [hMap] at initial
  obtain ⟨f,hfAmp,hw,h323,hX,near,w,hBand,hwN,hFit⟩ := applyBand hL
    (amplitude_valid c.quantum v) (fun j => weighted_amplitude_valid j c.quantum v)
    (Canonical.CarrierLabels.smoothLabels c v 2) close
    ((centre hL v hv).2.trans (le_add_of_nonneg_right zero_le_one)) hcut hv₀ initial
  exact applyGraph hfAmp hw h323 hX near hBand hwN hFit

end QG.Scalar.Fields
