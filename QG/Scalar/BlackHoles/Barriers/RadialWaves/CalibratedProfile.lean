import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiAssembly
import QG.Scalar.BlackHoles.Barriers.RadialWaves.LateProfile
import QG.Scalar.BlackHoles.Barriers.RadialWaves.LateMaskRates
import QG.Scalar.BlackHoles.Records.Outgoing.Settings
import QG.Canonical.BlackHoles.Aperture

/-! A common late profile before the setting or the measured lines are
chosen. Use precisely the switches of the pressure correction. -/

noncomputable section
open Filter QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.Aperture (Family PressureSteps)
open QG.Canonical.MaterialDomain (Controls)
open QG.Canonical.BH.Late (Profile calibrated exhausts)
open QG.Scalar.Records (settings settings_collar)
open scoped Topology

namespace QG.Scalar.Barriers

theorem pressure_inner_step (P : PressureSteps) : step P.inner 3 5 := by
  obtain ⟨_, _, ha, hb, _, hs, hm, hz, ho⟩ := P.innerMargins
  exact ⟨by norm_num, hs, hm, fun x hx => hz x (hx.trans ha.le),
    fun x hx => ho x (hb.le.trans hx)⟩

theorem pressure_outer_step (P : PressureSteps) : step P.outer 1 2 := by
  obtain ⟨_, hb, _, hs, hm, hz, ho⟩ := P.outerMargin
  exact ⟨by norm_num, hs, hm, hz, fun x hx => ho x (hb.le.trans hx)⟩

variable {F : Barrier}

private theorem response_exists (E : Family F) (n : ℕ) (i : ModeIndex) (k : ℝ) :
    ∃ Q, 0 < k → calibrated F i k (lateCollar (E.reference.design n))
      (E.reference.static n).b E.pressureSteps.inner Q := by
  by_cases hk : 0 < k
  · obtain ⟨ha₀, ha⟩ := lateCollar_spec (E.reference.design n)
    obtain ⟨Q, hQ⟩ := calibrated_at F i hk (lt_of_le_of_lt (le_max_left _ _) ha₀) ha
      (E.reference.static n).shift (pressure_inner_step E.pressureSteps)
    exact ⟨Q, fun _ => hQ⟩
  · exact ⟨0, fun h => (hk h).elim⟩

/-- A fixed response for every stage, including modes before their first
appearance in the list. -/
def lateResponse (E : Family F) (n : ℕ) (i : ModeIndex) (k : ℝ) :=
  Classical.choose (response_exists E n i k)

theorem lateResponse_calibrated (E : Family F) (n : ℕ) (i : ModeIndex) {k : ℝ} (hk : 0 < k) :
    calibrated F i k (lateCollar (E.reference.design n)) (E.reference.static n).b
      E.pressureSteps.inner (lateResponse E n i k) :=
  Classical.choose_spec (response_exists E n i k) hk

def calibratedProfile (E : Family F) (stage : ℝ → ℕ) (material : ℝ → Controls) (R : ℝ) :
    Profile F :=
  lateProfileAt E.reference (stage R) (material R) E.pressureSteps.outer E.pressureSteps.inner
    (pressure_outer_step E.pressureSteps) (pressure_inner_step E.pressureSteps)
    (lateResponse E (stage R)) (fun i _ _ => lateResponse_calibrated E (stage R) i)

/-- Both final conjuncts of the canonical fixed choices on one aperture
family. The stage can be slowed to accommodate other estimates. -/
theorem calibratedProfile_fixed (E : Family F) {stage : ℝ → ℕ}
    (hstage : Tendsto stage atTop atTop) (material : ℝ → Controls) :
    exhausts E (calibratedProfile E stage material) ∧
      ∀ᶠ R in atTop, (calibratedProfile E stage material R).β = E.pressureSteps.inner :=
  ⟨lateProfileAt_exhausts E.reference hstage material _ _ (pressure_outer_step E.pressureSteps)
    (pressure_inner_step E.pressureSteps) (fun R => lateResponse E (stage R))
    (fun R i _ _ => lateResponse_calibrated E (stage R) i), Eventually.of_forall fun _ => rfl⟩

/-- Use the same collar in the material controls as in the smooth
incoming extension. -/
def commonProfile (E : Family F) (stage : ℝ → ℕ) (centre : ℝ)
    (hc : centre ∈ Set.Ioo 1.9694 1.9709) (slow opening : ℝ → ℝ) : ℝ → Profile F :=
  calibratedProfile E stage (settings centre hc (fun R => lateCollar (E.reference.design (stage R)))
    (fun R => (lateCollar_spec (E.reference.design (stage R))).2) slow opening)

theorem commonProfile_spec (E : Family F) {stage : ℝ → ℕ}
    (hstage : Tendsto stage atTop atTop) (centre : ℝ)
    (hc : centre ∈ Set.Ioo 1.9694 1.9709) (slow opening : ℝ → ℝ) :
    let p := commonProfile E stage centre hc slow opening
    exhausts E p ∧ (∀ R, (p R).β = E.pressureSteps.inner ∧
      (p R).taper = E.pressureSteps.outer ∧ (p R).collar ≤ (p R).material.inner) ∧
    Tendsto (fun R => maskedPower F (p R).mask) atTop (𝓝 (alpha F)) ∧
    Tendsto (fun R => maskedEntropy F (p R).mask) atTop (𝓝 (sigmaRate F)) := by
  let c := fun R => lateCollar (E.reference.design (stage R))
  have h : ∀ R, c R < 2 := fun R => (lateCollar_spec _).2
  have he := (calibratedProfile_fixed E hstage (settings centre hc c h slow opening)).1
  exact ⟨he, fun R => ⟨rfl, rfl, settings_collar centre hc c h slow opening R⟩,
    tendsto_late_profile_rates he⟩

end QG.Scalar.Barriers
