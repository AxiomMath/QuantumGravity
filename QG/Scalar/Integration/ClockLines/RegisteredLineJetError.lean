import QG.Scalar.Integration.ClockLines.RegisteredLineCorrection
import QG.Scalar.Integration.ClockLines.RegisteredLineExteriorRead
import QG.Scalar.Integration.ClockLines.RegisteredLineIntegratedJet
import QG.Scalar.Integration.ClockLines.RegisteredLineTranslatedJet
import QG.Scalar.Integration.ClockLines.RegisteredLineWhiteAction

/-! The registered scalar and vector symbols recover the correction and
its full first derivative to every inverse power on the active paths. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Canonical.BH.FractionSymbol
open Canonical.BH (FittedPath native)
open Canonical.ClockMargins (referencePath)
open Fields QG.Scalar.Geometry
open scoped InnerProductSpace
open Witness QG.Scalar.Laboratory PhysicalCorrectionWeightedLabel
open NativeAntiWickCoherent (label)
open private nativeLength_pos from QG.Scalar.Integration.Calibration.RegisteredNativeAntiWick
open private weight_measurable weight_bounds from QG.Scalar.Geometry.CalibrationNative.PhysicalCorrectionCappedStage
open private amplitude_congr from QG.Scalar.Geometry.Spacetime.Restart
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private registeredCorrection_length_pos from QG.Scalar.Geometry.CalibrationNative.RegisteredCorrectionCommonClockSeed
open private physical_mem_screenSpace from QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}
  {D : RegisteredClockStarts a A extra} {N : ℕ}

variable {c : Constants} {L : LineLaunch D N} (K : LineCorrection L c)

/-- This same white contraction acts by the actual quadratic factor
of the boundary displacement on every live native band. -/
theorem LineCorrection.action {j : ℕ} (hj : (D.schedule N).floor ≤ j)
    (u : SignedFreeNativeBand ((D.schedule N).band j)) (x : screenSpace) (v : completedHilbert.E) :
    let z := (signedFreeNativeEnergyRead ((D.schedule N).band j)).rangeRestrict u
    let P := signedFreeNativeWickForm (lateShear c) (registeredCorrection_length_pos c j) (r j) (frameRep u)
    let Q := P.action completedSectors whiteBasis (-1 / c.hbar)
    Q (completedSectors.displacement (frameRep x) v) =
      completedSectors.displacement (frameRep (x + K.U j z x)) (Q v) := by
  dsimp only
  rw [K.wick j hj u]
  exact lineWhite_action _ _ _ _ _ _ _ x v

/-- Scalar and vector reads use precisely the translated high-band
amplitude, with the vector paired against the physical energy weight. -/
def LineCorrection.labJet (j : ℕ) (x : screenSpace) : ℝ :=
  let s := D.schedule N
  let S := L.V.stage j
  let T := nativeRadialScalarStage S
  let hb := registeredCorrection_commonClock_band D N j
  let z := signedFreeNativeHighEnergy (s.band j) x
  let a (y : Space3) := r j • dilate (length c (r j))
    (DS.translate y (registeredTrace_highBand (s.band j) (frameRep x)))
  let ha (y : Space3) : Amplitude (a y) :=
    amplitude_smul (r j : ℂ) (dilate_valid (nativeLength_pos c j)
      (amplitude_translated ((amplitude_congr (signedFreeNativeHighBand_read (s.band j) x)).mp
        (faceOneBodyBand_valid (signedFreeNativeHighBand (s.band j) x))) y))
  let q (y : Space3) := label (registeredAntiWickModes c j T.modes) (a y)
  let w (y : Space3) := weightedLabel (weight_measurable c s j) (fun k => (weight_bounds c s j k).2.2) (ha y)
  let U := L.localized K.H j
  ∫ y : Space3, physicalTrace_installedExteriorWeight T z y *
    (physicalTraceRegisteredCorrectionScalar c S hb U (q y) +
      2 * (⟪physicalTraceRegisteredCorrectionVector c S hb U (q y), w y⟫_ℂ).re)

theorem LineCorrection.labJet_eq (j : ℕ) :
    K.labJet j = lineIntegratedJet (L.V.stage j) (registeredCorrection_commonClock_band D N j)
      (L.localized K.H j) := by
  funext x
  let T := nativeRadialScalarStage (L.V.stage j)
  let z := signedFreeNativeHighEnergy ((D.schedule N).band j) x
  exact (integral_congr_ae (.of_forall fun y =>
    congrArg (fun t => physicalTrace_installedExteriorWeight T z y * t)
      (lineTranslated_jet c (L.V.stage j) (registeredCorrection_commonClock_band D N j)
        (L.localized K.H j) x y))).symm

/-- Full-space differential, with the norm on the real dual of the
screened Fourier space. The same clock, floor and symbol work at
every order and on both the fitted and reference paths. -/
theorem LineCorrection.jet_error (P : FittedPath (D.schedule N) a)
    (hP : P.symbols.energy = nativeCollarFittedEnergy L.V.stage L.F) (i : Bool) (n : ℕ) :
    let s := D.schedule N
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j → ∀ f : Bool,
      let u := native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)
      let J := L.numerator K.H j ∘ signedFreeNativeHighEnergy (s.band j)
      ∃ x : screenSpace, frameRep x =ᵐ[volume] u ∧
        DifferentiableAt ℝ (K.labJet j) x ∧
        ‖K.labJet j x - J x‖ + ‖fderiv ℝ (K.labJet j) x - fderiv ℝ J x‖ ≤
          (3 * (4 : ℝ)^n + 24) * (R^n)⁻¹ := by
  intro s
  obtain ⟨_, P₁, P₂, _, _, h₁, h₂, _, slope, second⟩ := K.bounds
  have rapid := (physicalTrace_registered_jet_rapid a).choose_spec.2 D N L.referencePrice
    L.V L.collar P (L.localized K.H) K.localSmooth P₁ P₂ h₁ h₂ slope second i n
  filter_upwards [L.margins P hP i, rapid] with R margins estimate t ht j hj f u J
  obtain ⟨live, hu, aperture, exterior⟩ := margins t ht j hj f
  let x : screenSpace := ⟨ampLp u, physical_mem_screenSpace hu⟩
  have hx : frameRep x =ᵐ[volume] u := frameRep_ampLp hu
  let hb := registeredCorrection_commonClock_band D N j
  let V := L.V.stage j
  have edge : V.edge / 2 ≤ 3 * V.edge / 4 := by linarith [V.edgePositive]
  obtain ⟨ρ, pos, small, vanish⟩ := lineExterior_read V hb (L.V.modes j) (L.V.project j)
    (L.support j live) x u hx (fun e => s.χ j (r j * e)) (L.scalarFit j) (K.H j) (L.δ j) 2
    (fun y hy => (exterior y hy).1.trans edge) (fun y hy => (exterior y hy).2.trans edge)
  obtain ⟨diff, err⟩ := estimate t ht j hj hb f x hx pos small
    (fun w hw y hy => (vanish w hw y hy).1)
  have germ : (fun v => K.labJet j v - J v) =ᶠ[𝓝 x]
      physicalTraceRegisteredJetDifference V hb (L.localized K.H j) := by
    rw [K.labJet_eq]
    exact lineIntegratedJet_germ V hb _ (K.localSmooth j) x (L.numerator K.H j)
      (L.orbit_germ K.H j (K.move j) (aperture x hx))
      (mem_of_superset (ball_mem_nhds _ pos) vanish)
  have hJ : DifferentiableAt ℝ J x :=
    ((K.smooth j).differentiable (by decide) _).comp x
      (signedFreeNativeHighEnergy (s.band j)).differentiableAt
  have hD := (diff.hasFDerivAt.congr_of_eventuallyEq germ).add hJ.hasFDerivAt
  have hJet : DifferentiableAt ℝ (K.labJet j) x := by
    simpa only [Pi.add_def, sub_add_cancel] using hD.differentiableAt
  refine ⟨x, hx, hJet, ?_⟩
  rw [← fderiv_fun_sub hJet hJ, germ.fderiv_eq, show K.labJet j x - J x = _ from germ.eq_of_nhds]
  exact err

end QG.Scalar.Integration.RegisteredClockBlocks
