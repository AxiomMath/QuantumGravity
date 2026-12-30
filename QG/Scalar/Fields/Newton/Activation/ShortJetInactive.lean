import QG.Scalar.Fields.Newton.Activation.ShortEnergyCut
import QG.Scalar.Fields.Newton.Activation.NewtonMassSmooth
import QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard
import QG.Scalar.Scattering.RadialRegistration
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! The actual right exterior on dyads above the upper mass collar. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- For a displaced centre above the dyad, the physical right exterior
inherits the inactive mass bound at the requested order under a fixed label cap. -/
theorem short_jet_inactive (q j : ℕ) (c : Constants) {M : UpperMesh} (d : Design c M)
    (F : Profiles) (start : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) → Amplitude (toEnergy c f) →
      normAmp (weightAmp (labelWeight (q+2)) f) ≤ j+1 →
      let e := normAmp (toEnergy c f)^2
      b ≤ e → ∀ (i : ℕ), 2 * (c.mass*a) * scale i ≤ L*e →
      ∀ {v z : completedHilbert.E}, Graph ((completedSectors.fock c.hbar).energy.power (q+1 : ℕ)) v z →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      let G := movingOrderedWait_strongGuard completedSectors d F a start i
        (trialOrderedExteriorTaper d.windows i) (trialOrderedExteriorTaper_measurable d.windows i)
      let D : Op completedHilbert := movingOrderedWaitMassGate (RadialRegistration.base c) i
        (c.mass*a/16) (cut := fun _ => 0) measurable_const
        (movingOrderedWaitTaylorMassProfile c a) movingOrderedWaitHardCapProfile
      ‖(D*G) u‖ ≤ K * (L⁻¹^(q+1) * ‖z‖) := by
  obtain ⟨K, hK, energyCut⟩ := short_jet_energy_cut (c := c) completedSectors ha hb j (q+1)
  refine ⟨K, hK, ?_⟩
  intro L hL f hf hfW hfEnergy hSize e he i hFar v z hz u G D
  let p (s : ℝ) : ℂ := movingOrderedWaitTaylorMassProfile c a (s / scale i)
  let B := (completedSectors.fock c.hbar).energy.bounded p
  have hp : IsBoundedBorel p := by
    refine ⟨((movingOrderedWaitTaylorMassProfile_measurable c a).comp
      (measurable_id.div_const _)).complex_ofReal, 2/a, fun s => ?_⟩
    simp only [p, Complex.norm_real, Real.norm_eq_abs]
    exact movingOrderedWaitTaylorMassProfile_bound c ha _
  have hD : D = B := by
    apply ContinuousLinearMap.ext
    intro y
    apply completedSectors.ext
    intro n
    filter_upwards [newton_mass_zero_wave (x := RadialRegistration.base c) completedSectors
      rfl i (c.mass*a/16) ha y n,
      fock_energy_bounded_wave (completedSectors.fock c.hbar) hp n y] with k hMass hBounded
    change completedSectors.wave n (B y) k =
      p (freeTotal c.hbar k).1 • completedSectors.wave n y k at hBounded
    exact hMass.trans (by simpa only [p, freeTotal_time] using hBounded.symm)
  have hComm : Commute G B := movingOrderedWait_strongGuard_commutes completedSectors d F a start i
    (trialOrderedExteriorTaper d.windows i) (trialOrderedExteriorTaper_measurable d.windows i) hp
  have hG : ‖G‖ ≤ 1 := movingOrderedWait_strongGuard_norm completedSectors d F a start i
    (trialOrderedExteriorTaper d.windows i) (trialOrderedExteriorTaper_measurable d.windows i)
  have hr : 0 < scale i := by unfold scale; positivity
  calc
    ‖(D * G) u‖ = ‖G (B u)‖ := by rw [hD, ← hComm.eq]; rfl
    _ ≤ ‖G‖ * ‖B u‖ := G.le_opNorm _
    _ ≤ ‖B u‖ := mul_le_of_le_one_left (norm_nonneg _) hG
    _ ≤ _ := (energyCut hL hf hfW hfEnergy hSize he hr hz).2 hFar

end QG.Scalar.Fields
