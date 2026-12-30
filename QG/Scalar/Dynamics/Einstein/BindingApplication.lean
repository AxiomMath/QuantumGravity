import QG.Scalar.Dynamics.Einstein.MarkedWords.BindingWord
import QG.Scalar.Dynamics.Einstein.MeasuredPrices

/-! Volume II · Motion, stress, causal phase and response on the fitted trial. The two cuts
use one weighted chart and the same signed flight. Choose the physical word only after
intersecting the two detector prices. -/

noncomputable section

open Filter Set
namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false in
/-- The local Einstein limit on every paid angular trial. The two
polynomials, widths, paid windows and calibration refer to this very
fit. The word, the binding table and the radial frame are chosen
before either plan, probe list or operating grant. -/
theorem eventually_binding_dynamics (c : Constants) :
    ∃ a₀ > (0:ℝ), ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {n : ℕ} (cube : WickVertexCubeFamily n), ∃ shell : ℕ → Op completedHilbert,
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 →
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment)) →
    ∀ (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (trial : ChosenTrial S.fit completedSectors bits widths C),
      S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, bits j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ widths j) → HighTrialAngular S.design trial.stages →
      S.mesh.B < 1 → S.mesh.B < S.design.windows.high →
      (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high → FittedFieldAction S.fit →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
    ∀ {E : ScheduleInputs} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}, (∀ j, width j ≤ ℓ j) →
      WindowTests E (newtonWindowCost (bindingStageCost c hℓ)
        (QG.Scalar.Integration.Marked.measuredRate c C widths (Radiation.broadThinJointCost widths
          (orbitCalibrationCost c hℓ)) S.blocks.a bits))
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows → S.design.windows.stage (2^S.blocks.trialPower) < j₀ →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      ∀ {r₀ cap horizon : ℝ}, 0 < r₀ → 0 < cap → 0 < horizon →
    ∃ D : RegisteredSlab c r₀ cap horizon,
    ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
    ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ)),
    ∃ (s : Schedule) (first : ℕ) (d d' : ℕ → ℝ)
      (word : PhysicalWord S Y motion s first d d' shell)
      (N : ℕ) (τ : ℝ)
      (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ)
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (I : FactorMap (elementaryBoundary c))
      (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧ U.fit.flat = trial.trial.joint ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let w := D.field F p o
      let e := D.background F p o
      BindingReadings S D F m k ps G ∧ Canonical.EinsteinLimit w e D.S ∧ Canonical.Radiation w e := by
  obtain ⟨a,ha,hOpen,width,hw,steps⟩ := eventually_measured_steps c
  refine ⟨a,ha,width,hw,?_⟩
  intro n cube
  obtain ⟨shell,words⟩ := eventually_binding_word c cube
  refine ⟨shell,?_⟩
  filter_upwards [words] with visible stages
  filter_upwards [stages,steps cube] with j₀ ready visit
  intro A ρ collision hAdj ordinary S bits widths C trial hScale slow wide angular hm hh hLayer
    fitted start η δ Z Y hδ E ℓ hℓ hWidth windows onsets late motion rotation r₀ cap horizon
    hr₀ hcap hhorizon
  obtain ⟨r₁,hr₁,δ₁,hδ₁,τ₁,hτ₁,use⟩ := visit S trial hScale slow wide angular
  obtain ⟨D₀⟩ := exists_registeredSlab c (lt_min hr₀ hr₁) (lt_min hcap hδ₁) (lt_min hhorizon hτ₁)
  let slab := newtonKickSlab D₀ S.fit.region.a_pos
  let D : RegisteredSlab c r₀ cap horizon :=
    { slab with radius_le := slab.radius_le.trans (min_le_left _ _)
                size_le := slab.size_le.trans (min_le_left _ _)
                time_le := slab.time_le.trans (min_le_left _ _) }
  have hPay : ∀ᶠ t in atTop,
      Radiation.rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t :=
    eventually_atTop.2 ⟨_,fun t ht => (le_max_left _ _).trans ((newton_window_rate windows).1 t ht).1⟩
  have dates := use D₀ (min_le_right ..) (min_le_right ..) (min_le_right ..) Y hδ hWidth
    windows onsets hPay rotation
  refine ⟨D,?_⟩
  intro σ hσ large cal
  obtain ⟨s,first,d,d',word,hd,N,τ,sched,T,I,U,hU,hI,allCuts⟩ :=
    ready collision hAdj ordinary S trial (hScale.trans hOpen) hm hh hLayer fitted start Y hδ
      windows onsets late rotation hσ.le cal D₀ (fun s => (dates s).choose)
  refine ⟨s,first,d,d',word,N,τ,sched,T,I,U,hU,?_⟩
  intro Q P F
  refine ⟨hI,by rw [hU]; exact trial.resolution,?_⟩
  intro m k ps G p o w e
  obtain ⟨readings,finish⟩ := allCuts m k ps G
  have reached := (dates s).choose_spec word hd (S.bounds U hU) hU hσ large cal F p o rfl rfl
  exact ⟨readings,finish reached⟩

end QG.Scalar.Dynamics.Einstein
