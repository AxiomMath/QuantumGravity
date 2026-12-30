import QG.Scalar.Dynamics.Einstein.ScheduledApplication
import QG.Scalar.Dynamics.Einstein.ApertureChosen
import QG.Scalar.Dynamics.Einstein.ApertureReference
import QG.Scalar.Scattering.RegisteredBookPair

/-! Volume II · Motion, stress, causal response and radiation. The aperture is installed on
the polynomials before both decisions. Choose one chart before the plans, probes and
grants, retaining the physical resolution. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The new trial fixes the exterior price before the mesh and the
same calibration cost in the unit and shrinking comparisons. -/
def Scheduled.rate (c : Constants) {ℓ : ℕ → ℝ} (hℓ : ∀ j, 0 < ℓ j) :=
  Scheduled.measuredRate c 1 (highConeFloor c) (Radiation.broadThinJointCost
    (highConeFloor c) (orbitCalibrationCost c hℓ))

set_option backward.isDefEq.respectTransparency false in
/-- The physical Einstein limit below any prescribed scale ceiling.
The two decisions precede the restricted slab. The local laboratory has
identity placement, the private binding and the same calibrated particle
and signed radial factors on both cuts for every allowed width. -/
theorem exists_einstein_dynamics (c : Constants) {aCap : ℝ} (haCap : 0 < aCap) :
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ)
      (bits : ℕ → ℕ) (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (trial : Radiation.Aperture.Trial S.fit completedSectors bits (highConeFloor c) 1)
      (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j),
      S.blocks.a ≤ aCap ∧
      S.fit.region.profiles = selectedAperture c S.blocks.a (fun j => bits j) (highConeFloor c) 1 ∧
      ApertureTrial S.fit bits (highConeFloor c) 1 ∧ Radiation.Aperture.Angular S.design trial.stages ∧
      Scheduled.Band S.design trial.stages completedSectors ∧
      Scheduled.Curves (b := bits) S.design trial.stages ∧
      FittedFieldAction S.fit ∧ TrialOnsets S.design.windows ∧ (∀ᶠ j in atTop, bits j ≤ j) ∧
      WindowTests pairSchedule (newtonWindowCost (bindingStageCost c hℓ)
        (Scheduled.rate c hℓ S.blocks.a bits)) S.design.windows S.blocks.trialPower ∧
    ∀ {r₀ cap horizon : ℝ}, 0 < r₀ → 0 < cap → 0 < horizon →
    ∃ D : RegisteredSlab c r₀ cap horizon, ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
    ∃ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ))
      (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit) (F : FactorFamily (elementaryBoundary c)),
      U.fit.flat = trial.trial.joint ∧ F.particle = cal.particle ∧
      F.radial = RadialRegistration.factor S.core (S.bounds U hU) ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let w := D.field F p o
      let e := D.background F p o
      BindingReadings S D F m k ps G ∧ Canonical.EinsteinLimit w e D.S ∧ Canonical.Radiation w e := by
  obtain ⟨a,ha,width,hw,application⟩ := Scheduled.binding_dynamics c
  have hℓ : ∀ j, 0 < width j := fun j => lt_of_lt_of_le (by positivity) (hw j)
  have half : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  obtain ⟨_,_,A,ρ,collision,hAdj,_,_,_,_,_,ordinary,bits,n,j₀,visible,cube,motion,S,Z,Y,
    ready,tends,slow,_,_,_,hScale,hOne,margin,hm,high,_,_,_,_,_,_,hLayer,start,onsets,late,_,
    windows,wick,rotation,calibrate,_,_,fit,paid,_,chosen⟩ :=
    exists_aperture_reference c (1/2) 1 half one_pos (fun _ => 1) (fun _ => one_pos)
      1 1 1 1 one_pos one_pos (min aCap a) 1 (lt_min haCap ha) one_pos (fun _ _ => 1)
      pairSchedule (highConeFloor c)
      (bindingStageCost c hℓ) (fun a b _ => Scheduled.rate c hℓ a b) (high_cone_floor c)
      width hℓ half.1 half.1 half 1 1 16 16 _ (fun cube => (application cube).choose_spec)
  obtain ⟨trial,angular,band,curves⟩ :=
    aperture_chosen_trial S paid chosen one_pos tends slow (high_cone_floor c) hOne margin wick windows
  obtain ⟨size,small⟩ := le_min_iff.mp hScale
  refine ⟨A,ρ,collision,bits,S,trial,width,hℓ,size,chosen,paid,angular,band,curves,fit,onsets,slow,
    windows,?_⟩
  intro r₀ cap horizon hr₀ hcap hhorizon
  have hh := (le_max_left _ _).trans_lt high
  obtain ⟨D,applyAt⟩ := ready collision hAdj ordinary S trial small slow (.of_forall fun _ => le_rfl)
    angular hm hh hLayer fit start Y (by norm_num) (fun _ => le_rfl) windows onsets late rotation
    hr₀ hcap hhorizon
  refine ⟨D,?_⟩
  intro σ hσ large
  obtain ⟨cal⟩ := calibrate σ
  obtain ⟨s,first,d,d',word,N,τ,sched,T,I,U,hU,_,flat,allCuts⟩ := applyAt hσ large cal
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) I
  exact ⟨cal,U,hU,P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I,flat,rfl,rfl,allCuts⟩

end QG.Scalar.Dynamics.Einstein
