import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRun
import QG.Scalar.Dynamics.Einstein.Transport.OrbitObservation

/-! `sp:II:dy:calibration`. On the restricted registration only the classical limit and the
raw time reading enter the last observation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open Witness QG.Approximation QG.Scalar.Integration
open QG.Scalar.Geometry (AmpCore xNorm_eq_of_ae)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Laboratory (newtonStrongCentre)
open private X_ae toEnergy_toAmp normAmp_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L : ℕ → ℝ} {y g : ℕ → ℝ → Amp} {p r z : ℕ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Ical" => uIcc 0 (-1:ℝ)

theorem OrbitCalibrationArc.endpoint (hL : Tendsto L atTop atTop)
    (arc : OrbitCalibrationArc W first i F L p r) :
    ∃ u, FittedCentre c L u ∧ u =ᶠ[atTop] r := by
  obtain ⟨y,g,track,_,he⟩ := arc
  let u n := y n (-1)
  have hx := (track.moving (fun _ => -1) (fun _ => right_mem_uIcc)).entry
  have h := (orbit_entry_labels W hL hx).1
  refine ⟨u,⟨fun n m => X_ae (h.smooth n m) (toEnergy_toAmp c (u n)),hx.input.valid,?_⟩,
    he.mono fun _ hn => hn.2⟩
  intro m ε hε
  filter_upwards [h.size m ε hε] with n hn
  rw [← normAmp_ae (toAmp_toEnergy c (toAmp c (u n))),
    ← xNorm_eq_of_ae m (toEnergy_toAmp c (u n))]
  exact hn

/-- The two time-minus-one classical Hamilton maps at the reached
centre. Only the order-zero convergence of their composite is needed. -/
def OrbitCalibrationLimit (W : Windows) (first : ℕ) (F : Table c) (δ : ℝ) : Prop :=
  ∀ {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
    OrbitCalibrationPoint c L p → AmpCore c v → xNorm 6 v ≤ δ →
    xNorm 2 (newtonStrongCentre c v) ≤ 1/4 →
    Tendsto (fun n => xNorm 2 (toEnergy c (p n) - newtonStrongCentre c v)) atTop (𝓝 0) →
    ∃ r z, OrbitCalibrationArc W first 0 F L (fun n => toEnergy c (p n)) r ∧
      OrbitCalibrationArc W first 1 F L r z ∧
      Tendsto (fun n => normAmp (z n - v)) atTop (𝓝 0)

/-- The time insertion in particle coordinates before applying the
calibration. Its scalar must converge on the very same fitted exits. -/
def OrbitTime {X : Realized c} (e : Canonical.Background X) (f : Factors X) (A : Shear c)
    (S : Sectors X.H) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop :=
  ∀ {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
    P L p → BroadEntry c L (fun _ => 1) p → OrbitGap c p →
    AmpCore c v → xNorm 6 v ≤ e.bound * e.small →
    xNorm 2 (newtonStrongCentre c v) ≤ 1/4 →
    Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) - v)) atTop (𝓝 0) →
    ∃ (grad : ℕ → Amp) (a : ℕ → ℝ),
      (∀ᶠ n in atTop, ScalarModel.X 2 (grad n)) ∧ subpower atTop L (fun n => xNorm 2 (grad n)) 0 ∧
      (∃ k, ∀ᶠ n in atTop, BroadTimeBand f S (L n) 1 (toEnergy c (p n)) (grad n) (a n) k) ∧
      Tendsto a atTop (𝓝 (e.E v))

theorem orbit_calibration_observation (cal : Calibration c W start D first F)
    (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationPrice F) j ≤ |rate j|)
    {r₀ cap horizon : ℝ} (A : RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (Y : FactorFamily (elementaryBoundary c))
    (q : CutPlan Y.finalLaws axes m) (o : OperatingData completedHilbert)
    (hf : Y.particle.map = cal.particle.map)
    {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    (hClassical : OrbitCalibrationLimit W first F (A.e.bound * A.e.small))
    (hTime : OrbitTime (A.background Y q o) (A.factors Y q o) (lateShear c) completedSectors P) :
    OrbitObservation (A.background Y q o) (A.factors Y q o) (lateShear c) completedSectors P := by
  intro L p v hL hl hp hx hg hv hδ hCap hLimit
  have hPoint := orbit_calibration_exit (lateShear c) hL hl hx hg (hv.1 2) hCap hLimit
  obtain ⟨r,z,h₀,h₁,hZ⟩ := hClassical hL hl hPoint hv hδ hCap
    (orbit_unshear_limit (lateShear c) hL hl hx (hv.1 2) hLimit)
  obtain ⟨grad,a,hTime⟩ := hTime hL hl hp hx hg hv hδ hCap hLimit
  obtain ⟨u,hu,he⟩ := h₁.endpoint hL
  have hApprox := orbit_calibration_approx cal hD hLarge hw hRate hL h₀ h₁ A Y q o hf
  refine ⟨u,grad,a,hu,?_,?_,hTime⟩
  · intro w hw b hb
    obtain ⟨t,ht,hNear⟩ := hApprox w hw b hb
    refine ⟨t,ht,?_⟩
    filter_upwards [hNear,he] with n hn h
    rwa [h]
  let y n := toEnergy c (responseUndo (lateShear c) (L n) (p n))
  have hy : FittedCentre c L y :=
    (orbit_entry_labels W hL (orbit_bounded_undo (lateShear c) hL hl hx)).1
  have hU : Tendsto (fun n => normAmp (u n - v)) atTop (𝓝 0) :=
    hZ.congr' (he.symm.mono fun _ h => by rw [h])
  have hAdd := hU.add hLimit
  rw [add_zero] at hAdd
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hAdd
  have h := xNorm_sub_le_add (x_sub (hu.smooth n 0) (hv.1 0)) (x_sub (hy.smooth n 0) (hv.1 0))
  rw [sub_sub_sub_cancel_right, xNorm_zero_eq_normAmp, xNorm_zero_eq_normAmp,
    xNorm_zero_eq_normAmp] at h
  exact h.trans (add_le_add le_rfl (amplitude_norm_of_order (x_sub (hy.smooth n 2) (hv.1 2))).2)

end QG.Scalar.Dynamics.Einstein
