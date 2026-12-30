import QG.Scalar.Fields.Newton.Angular.HighConeMargin
import QG.Scalar.Fields.Newton.Cubic.HighOrbitScalar
import QG.Scalar.Fields.Newton.Evolution.HighSelectedTime
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientMatch
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationObservation

/-! The fitted time reading before the final two calibration colours. The signed scalar and
its raw gradient are taken on the same live list. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Witness QG.Approximation Scattering Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry (phaseGradient_exists lower_X)
open QG.Scalar.Geometry.Dirichlet (einsteinStationary)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost newtonSignedValue newtonStrongCentre)
open private centre_bound_le from QG.Scalar.Fields.Newton.Spin.NewtonCentreLimit
open private newton_energy_match from QG.Scalar.Laboratory.Newton.Flow.NewtonGradientMatch

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

/-- The time chart is selected before both delays and the fitted
field. Only the actual radius of the final evolution is tested. -/
theorem high_orbit_time_before_delays (c : Constants) :
    ∀ {a : ℝ}, 0 < a → a ≤ highConeCap c → ∃ δ > (0:ℝ),
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A), S.blocks.a = a →
      ∀ {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
        (_trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      TrialOnsets S.design.windows → (∀ᶠ j in atTop, bits j ≤ j) → (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) →
      ∀ {U : UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
        {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
        (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
        F.radial = RadialRegistration.factor S.core bnd → D.e.radius ≤ δ →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ},
        WindowTests E (newtonWindowCost cost rate) S.design.windows first →
        (∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|) →
      ∀ P,
        let ops := RadialRegistration.operating S.core o
        OrbitTime (D.background F p ops) (D.factors F p ops) (lateShear c) completedSectors P := by
  intro a ha₀ ha
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  let r := (newton_shear_margin c ha₀).choose
  have hr : 0 < r := (newton_shear_margin c ha₀).choose_spec.1
  refine ⟨min r G.radius, lt_min hr G.positive,?_⟩
  intro A S he
  subst a
  intro bits ℓ C₀ trial hW hSlow hWide U r₀ cap horizon D axes m F p o bnd hU hF hRadius₀
    E cost rate old first windows hRate P ops
    L x v hL hl _ hx hg hv hSize hCap hLimit
  change xNorm 6 v ≤ D.e.bound * D.e.small at hSize
  have hδ := (lt_min_iff.mp D.interior).1.trans_le hRadius₀
  have hSmall := hSize.trans_lt (lt_min_iff.mp hδ).1
  have hLower := (lower_X (by decide : 2 ≤ 6) (hv.1 6)).2.trans hSize
  have hEq := newton_energy_match D.e G
    ⟨hv.1 2,hLower.trans_lt (lt_min_iff.mp D.interior).1⟩
    ⟨hv.1 2,hLower.trans_lt (lt_min_iff.mp hδ).2⟩
  let y := fun n => toEnergy c (x n)
  have hEntry := (orbit_entry_labels S.design.windows hL hx).1
  have hInput := orbit_bounded_input (orbit_entry_energy hx)
  have hY := ((QG.Scalar.Laboratory.newton_strong_centre c).choose_spec.2 (hv.1 2)).1
  have hLim := orbit_unshear_limit (lateShear c) hL hl hx (hv.1 2) hLimit
  have hNorm := orbit_norm_limit (fun n => hEntry.smooth n 2) hY hLim
  have hYSmall := ((newton_shear_margin c S.blocks.a_pos).choose_spec.2 hv.1 hSmall.le).2.1
  have hRadius := hNorm.eventually_le_const (hYSmall.trans_le (centre_bound_le c S.blocks.a))
  have hEnergy : ∀ᶠ n in atTop, xNorm 0 (y n)^2 ≤ 2 := by
    filter_upwards [hNorm.eventually_le_const (hCap.trans_lt (by norm_num : (1:ℝ)/4 < 1))]
      with n hn
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((lower_X (by decide : 0 ≤ 2) (hEntry.smooth n 2)).2.trans hn) 2).trans (by norm_num)
  have hHigh := high_orbit_gap hL hg S.design.windows
  have hClock := high_orbit_entrance hW hL hHigh
  obtain ⟨B,hB⟩ := high_live_bank S trial L x
  have hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (y n)^2) (B n) :=
    hClock.mono fun n hn => hB n ((Real.rpow_pos_of_pos (hl n) _).trans_le hn.2.1)
  have hGap : ∀ᶠ n in atTop, ‖L n • flux (y n)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n)^2 + L n * (∑ i ∈ B n,
        newtonSignedValue S.design trial.stages (toAmp c (y n)) (L n) i) := by
    filter_upwards [hClock,hLive,hRadius,hEnergy,hL.eventually_ge_atTop 1,
      hL.eventually (high_cone_margin c S trial hW ha hSlow hWide zero_lt_one)]
      with n hn hB hSmall hEnergy hnL hPay
    have hd := (Real.rpow_pos_of_pos (hl n) _).trans_le hn.2.1
    apply hPay (y := y n) (hEntry.smooth n) (hInput.valid n) (hInput.weighted n) hSmall hEnergy
      (by rw [one_mul]; exact hn.1.le)
      ((div_le_self (Real.rpow_nonneg (hl n).le _) (by norm_num : (1:ℝ) ≤ 4)).trans hn.2.1)
      ((Real.rpow_le_rpow_of_exponent_le hnL (by norm_num : (94/100 : ℝ) ≤ 95/100)).trans hn.2.2.le)
      hd _ hB
    constructor <;> linarith only [hd]
  obtain ⟨g,hg',hPrice,_,hBand⟩ := high_bounded_time S trial D F p o bnd hU hF
    windows hRate hW hL hx (high_orbit_floor hW hL hHigh) hLive (b' := fun _ => 1)
    (.of_forall fun _ => one_ne_zero) (.of_forall fun _ => abs_one.le) hEnergy hRadius hGap
  refine ⟨fun n => y n + g n, _, hg'.mono (fun _ hn => hn.2.1 2),hPrice 2,hBand,?_⟩
  change Tendsto _ atTop (𝓝 (D.e.E v))
  rw [hEq]
  exact high_orbit_scalar S trial hL hx hg hv.1 hSmall.le hLim hLive

/-- One preselection cap and width floor, then one upper bound for
the slab radius, work on every reached family in the observation.
No convergence assumption on the time reading is needed. -/
theorem high_orbit_time (c : Constants) :
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A), S.blocks.a ≤ highConeCap c →
      ∃ δ > (0:ℝ), ∀ {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
        (_trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      TrialOnsets S.design.windows → (∀ᶠ j in atTop, bits j ≤ j) → (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) →
      ∀ {U : UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
        {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
        (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
        F.radial = RadialRegistration.factor S.core bnd → r₀ ≤ δ →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ},
        WindowTests E (newtonWindowCost cost rate) S.design.windows first →
        (∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|) →
      ∀ P,
        let ops := RadialRegistration.operating S.core o
        OrbitTime (D.background F p ops) (D.factors F p ops) (lateShear c) completedSectors P := by
  intro A S ha
  obtain ⟨δ,hδ,h⟩ := high_orbit_time_before_delays c S.blocks.a_pos ha
  refine ⟨δ,hδ,?_⟩
  intro bits ℓ C₀ trial hW hSlow hWide U r₀ cap horizon D axes m F p o bnd hU hF hRadius₀
    E cost rate old first windows hRate P
  exact h S rfl trial hW hSlow hWide D F p o bnd hU hF (D.radius_le.trans hRadius₀) windows hRate P

end QG.Scalar.Fields
