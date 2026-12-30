import QG.Scalar.Measurements.Survey.Rim.PilotRimGridCalibrationGraph
import QG.Scalar.Measurements.Survey.Rim.PilotChosenDesign

/-! The stationary norm bound and the corresponding installed pilot design. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical
open QG.Canonical.Stations QG.Canonical.PilotSettings
open QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel.Stations (frequency)
open scoped InnerProductSpace Interval

set_option autoImplicit false

/-- Choose the rim norm bound before the saturation radius and reserve
the offsets and endpoint widths on the same design. -/
theorem SeedPilotAnnulus.installedDesign {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center} (J : SeedPilotAnnulus B)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 0 < κ i) (K lower : ℝ) :
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ R ≥ (1:ℝ), lower ≤ R ∧ ∃ D : Design, D.depth = 1 ∧ D.grazingSine = 1 ∧
    (∀ i, D.rimX i = 1) ∧ (∀ i, D.bump i = D.bump 0) ∧
    (∀ i, (2*J.M)*D.width i ≤ D.depth/16) ∧
    (∀ i, D.width i ≤ 1/(1024*(|J.M|+1))) ∧
    (∀ t, |D.saturation t| ≤ D.saturationRadius+1) ∧
    (∀ i : Fin 6, i.val < 2 → ∀ j, (D.saturationRadius+1)*|pilotChosenPulse_train.weight j| ≤ D.offset i) ∧
    2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ D.saturationRadius-1 ∧
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, i.val < 2 →
      let k := κ i * frequency N i
      let radius := D.depth/(8*(N:ℝ))
      ∀ (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → ‖p‖ = k → ⟪y,p⟫_ℝ = 0 →
      ∀ (hr : 0 < radius)
        (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y radius, χrim.rOut < ‖q‖),
      let f := pilotRimNormalize (pilotRimTensor χrim y p hr k hAnn)
      Amplitude (pilotChosenRimAxis c i k f) ∧ normAmp (pilotChosenRimAxis c i k f) ≤ R := by
  intro χrim
  obtain ⟨M, _, graph⟩ :=
    pilotRimGridCalibration_graph c χrim (hi := b) J.posRadius
      (show 0 < (1/8:ℝ) by norm_num) κ hκ
  let R := max 1 (max lower M)
  let cost := 2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|)
  let satRadius := 1 + |cost|
  let width := 1/(1024*(|J.M|+1))
  have hDen : 0 < 1024*(|J.M|+1) := by positivity
  have hSatRadius : 1 ≤ satRadius := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨D, hRim, hWidth, hDepth, hSine, hRadius, hSat, hOffset, hBump⟩ :=
    exists_pilotChosenDesign (fun _ => 1) (fun _ => width)
      (fun _ => pilotChosenPulse_offsetFloor satRadius) 1 1 satRadius hSatRadius
      (fun _ => zero_lt_one) (fun _ => div_pos zero_lt_one hDen) zero_lt_one zero_lt_one
  refine ⟨R, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    D, hDepth, hSine, (fun i => congrFun hRim i), hBump, ?_,
    fun i => (congrFun hWidth i).le, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hWidth, hDepth]
    change (2*J.M)* (1/(1024*(|J.M|+1))) ≤ 1/16
    rw [mul_one_div]
    apply (div_le_iff₀ hDen).mpr
    calc
      2*J.M ≤ 2*|J.M| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ 2*(|J.M|+1) := by linarith only
      _ ≤ 1/16*(1024*(|J.M|+1)) := by linarith only [abs_nonneg J.M]
  · intro t
    rw [hRadius]
    exact hSat t
  · intro i _ j
    rw [hRadius]
    exact pilotChosenPulse_offset_le hSatRadius (hOffset i).le j
  · change cost ≤ D.saturationRadius-1
    rw [hRadius]
    change cost ≤ 1+|cost|-1
    linarith only [le_abs_self cost]
  · filter_upwards [graph] with N graphAt
    simp only [hDepth, ← div_div]
    intro i hi y p hLo hHi hp hTan hr hAnn
    obtain ⟨_, hAmp, _, hBound, _⟩ := graphAt i hi y p hLo hHi hp hTan hr hAnn
    exact ⟨hAmp, hBound.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end QG.Scalar.Measurements.Stations
