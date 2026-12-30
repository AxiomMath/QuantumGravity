import QG.Scalar.Fields.Newton.Angular.HighDirectionalQuadratic
import QG.Scalar.Fields.Newton.Readings.HighPhasePlateau

/-! Directional prices, shell bounds and the subtraction plateau for the ordered readings. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory QG.Scalar.Geometry.Dirichlet
open Canonical.CellRegion (Profiles scale)
open Canonical.RadialDelay (Design UpperMesh)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_nonneg weakPair_abs
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The five additive readings have one directional price, uniform in
profiles, stage, lower edge, width and the two laboratory scales. -/
theorem high_directional_ordered_read (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : Constants) (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ (F : Profiles) (j : ℕ) (q : ℝ) {r L h : ℝ}
      (hr : 0 < r) (hL : 0 < L) (hh : 1 ≤ h) (T : P →L[ℝ] E) {d : ℝ},
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d) → L / r * d ^ 2 ≤ B →
      ∀ u, ‖u‖ ≤ 1 → ∀ p, HighDirectionalJets k u T d (highPhaseOrdered c F j q hr hL hh p) C := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨C₀, hC₀, hRead⟩ := high_directional_reading P k
  refine ⟨C₀ * (B / c.mass), mul_pos hC₀ (div_pos hB hm), ?_⟩
  intro F j q r L h hr hL hh T d hT hD u hu p
  have hReading := hRead hL hr (div_nonneg zero_le_one hm.le)
    (newtonOrderedLeg_measurable c F j q r h p) (abs_newtonOrderedLeg_le c F j q r h p) T hT u hu
  refine hReading.mono (mul_le_mul_of_nonneg_left ?_ hC₀.le)
  rw [show L / r * (1 / c.mass) * d ^ 2 = (L / r * d ^ 2) / c.mass by ring]
  exact div_le_div_of_nonneg_right hD hm.le

/-- On the free-energy shell, the recombined ordered measurement lies in
the fixed ball used for the outer symbols. -/
theorem high_ordered_point_bound (c : Constants) (F : Profiles) (j : ℕ) (q : ℝ)
    {r L h a : ℝ} (hr : 0 < r) (hL : 0 < L) (hh : 1 ≤ h) (ha : 0 < a)
    (x : E) (hShell : L / r * strongFree x ≤ 2 * (c.mass * a)) :
    ‖newtonOrderedPoint (fun p => highPhaseOrdered c F j q hr hL hh p x)‖ ≤ 16 * a := by
  let v (p : Fin 5) := highPhaseOrdered c F j q hr hL hh p x
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hCoordinate (p : Fin 5) : ‖v p‖ ≤ 2 * a := by
    let M := newtonEnergyMultiplier hL hr (div_nonneg zero_le_one hm.le)
      (newtonOrderedLeg_measurable c F j q r h p) (abs_newtonOrderedLeg_le c F j q r h p)
    have hWeak : weakNorm (M x) ≤ L / r * (1 / c.mass) * weakNorm x :=
      newtonEnergyMultiplier_weak_bound hL hr (div_nonneg zero_le_one hm.le)
        (newtonOrderedLeg_measurable c F j q r h p) (abs_newtonOrderedLeg_le c F j q r h p) x
    change ‖(2 : ℝ)⁻¹ * trialWeakPhasePair (M x) x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    calc
      _ ≤ (2 : ℝ)⁻¹ * (2 * (weakNorm (M x) * weakNorm x)) :=
        mul_le_mul_of_nonneg_left (weakPair_abs _ _) (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ * (2 * ((L / r * (1 / c.mass) * weakNorm x) * weakNorm x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWeak (weakNorm_nonneg x))
            (by norm_num)) (by norm_num)
      _ = (L / r * strongFree x) / c.mass := by rw [strongFree_weakNorm]; ring
      _ ≤ _ := (div_le_iff₀ hm).mpr (by nlinarith only [hShell])
  have hv : ‖v‖ ≤ 2 * a := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hCoordinate
  have hPoint : ‖newtonOrderedPoint v‖ ≤ 3 * ‖v‖ := by
    simpa only [newtonOrderedPoint_zero, sub_zero] using newtonOrderedPoint_lipschitz v 0
  exact hPoint.trans ((mul_le_mul_of_nonneg_left hv (by norm_num)).trans
    (by linarith only [ha]))

/-- Above the height threshold on the strong plateau ball, the reserve
reading is strictly below the subtraction onset. Its continuity gives
vanishing on a neighborhood of the point. -/
theorem high_ordered_subtraction_zero {c : Constants} {M : UpperMesh} (dsg : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ dsg.windows.stage (scale i)) (q : ℝ)
    {L h a : ℝ} (hL : 0 < L) (hh : 1 ≤ h) (ha : 0 < a)
    (x : E) (hx : ‖x‖ ≤ (high_phase_plateau c ha).choose)
    (hScale : (4 * c.length ^ 2 / c.mass / (a / 8)) * h ^ 2 < L / scale i) :
    let r := scale i
    let j := dsg.windows.stage r
    let hr : 0 < r := by unfold r scale; positivity
    (fun y => trialOrderedSubtractionSymbol a
      (newtonOrderedPoint (fun p => highPhaseOrdered c F j q hr hL hh p y))) =ᶠ[𝓝 x] 0 := by
  intro r j hr
  let f := highPhaseOrdered c F j q hr hL hh 4
  have hPlateau := (high_phase_plateau c ha).choose_spec.2 dsg F i hj hL x hx
  have hBelow : f x < a / 8 := lt_of_not_ge fun hReading =>
    hScale.not_ge (hPlateau.2.2 q hh hReading)
  have hCont : ContinuousAt f x :=
    ((high_phase_ordered c F hj q hr hL hh 4).1.1 x).continuousAt
  filter_upwards [hCont.eventually_lt continuousAt_const hBelow] with y hy
  change Real.smoothTransition (8 * f y / a - 1) = 0
  exact Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith only [hy])))

end QG.Scalar.Fields
