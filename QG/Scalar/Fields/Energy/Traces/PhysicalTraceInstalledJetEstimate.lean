import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetTransfer
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledExteriorWeight

/-! The price of the integrated complementary-mesh transfer on the actual stage. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativeAperture
open ScalarModel.BH (Schedule units r active)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ}

/-- The fixed-order cost keeps the translated Lebesgue volume, both exterior
jet prices, both local derivative prices and the full amplitude conversion. -/
def physicalTrace_installedJetPrice (S : Stage s j) (R C₁ C₂ : ℝ) : ℝ :=
  let C := 2 * (S.count : ℝ) * registeredTraceProbePrice S ^ 2
  let B₀ := C ^ 2 * R ^ 4
  let B₁ := 4 * C ^ 2 * R ^ 3
  volume.real (closedBall (0 : Space3) (s.band j)) *
    (B₀ * (2 * C₁) + (2 * C₁ * B₁ + B₀ * (C₂ * 3)) * |s.band j|)

/-- Estimate the value and full physical-label derivative of the translated
error with the literal four exterior probes. The exterior margin for the
local extension and the complementary tail are supplied on the same strip. -/
theorem physicalTrace_installed_jet_estimate (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (hU : ContDiff ℝ 2 U)
    (x : screenSpace) {ρ C₁ C₂ ε : ℝ} (hρ : 0 < ρ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ w : SignedFreeNativeEnergy (s.band j), ‖fderiv ℝ U w‖ ≤ C₁)
    (h₂ : ∀ w : SignedFreeNativeEnergy (s.band j), ‖iteratedFDeriv ℝ 2 U w‖ ≤ C₂) :
    let S := nativeRadialScalarStage S₀
    let K := closedBall (0 : Space3) (s.band j)
    let W := signedFreeNativeHighEnergy (s.band j)
    let z := W x
    let P := physicalTrace_installedMeshEnergy S₀ hb
    let H := physicalTrace_translateNativeEnergy (s.band j)
    let I (w : SignedFreeNativeEnergy (s.band j)) (y : Space3) :=
      physicalTrace_installedExteriorWeight S w y * (regularEnergyCorrectionLocalJet U (P y) (H y) w - U (H y w))
    (∀ w ∈ ball z ρ, ∀ y ∉ K, I w y = 0) →
    (∀ y ∈ K, xNorm 0 (toEnergy units
      (registeredTrace_highBand (s.band j) (DS.translate y (frameRep x)) -
        nativeRadialPhysicalProject s j (DS.translate y (frameRep x)))) ≤ ε) →
    let D (w : SignedFreeNativeEnergy (s.band j)) := ∫ y, I w y
    DifferentiableAt ℝ D z ∧ DifferentiableAt ℝ (D ∘ W) x ∧
      ‖D z‖ + ‖fderiv ℝ (D ∘ W) x‖ ≤ physicalTrace_installedJetPrice S (‖z‖ + ρ) C₁ C₂ * ε := by
  intro S K W z P H I hOutside hTail D
  let A := physicalTrace_installedExteriorWeight S
  let A' := physicalTrace_installedExteriorWeightDerivative S
  let R := ‖z‖ + ρ
  let C := 2 * (S.count : ℝ) * registeredTraceProbePrice S ^ 2
  let B₀ := C ^ 2 * R ^ 4
  let B₁ := 4 * C ^ 2 * R ^ 3
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀, R]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, R]; positivity
  have hRad (w : SignedFreeNativeEnergy (s.band j)) (hw : w ∈ ball z ρ) : ‖w‖ ≤ R := by
    have hw' : ‖w - z‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hw
    have htri := norm_add_le (w - z) z
    rw [sub_add_cancel] at htri
    exact htri.trans (by dsimp only [R]; linarith)
  have hW₀ (w : SignedFreeNativeEnergy (s.band j)) (hw : w ∈ ball z ρ) (y : Space3) : ‖A w y‖ ≤ B₀ :=
    (physicalTrace_installedExteriorWeight_price S w y).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRad w hw) _) (sq_nonneg _))
  have hW₁ (w : SignedFreeNativeEnergy (s.band j)) (hw : w ∈ ball z ρ) (y : Space3) : ‖A' w y‖ ≤ B₁ :=
    (physicalTrace_installedExteriorWeight_price S w y).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRad w hw) _) (by positivity))
  obtain ⟨hd, hv, hDerivative⟩ := physicalTrace_installed_integrated_jet_error S₀ hb U hU A A'
    (fun w => (physicalTrace_installedExteriorWeight_continuous S w).1)
    (fun w => (physicalTrace_installedExteriorWeight_continuous S w).2)
    (fun y w => physicalTrace_installedExteriorWeight_hasFDerivAt S w y) z (frameRep x)
    (signedFreeNativeHighEnergy_read _ x) hρ hC₁ hC₂ h₁ h₂ hB₀ hB₁ hW₀ hW₁ hOutside hTail
  have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hTail 0 (mem_closedBall_self (by linarith)))
  have hB : 0 ≤ volume.real K * ((2 * C₁ * B₁ + B₀ * (C₂ * 3)) * ε) := by positivity
  have hFull := physicalTrace_installed_label_derivative D x hd hB hDerivative
  refine ⟨hd, hd.comp x W.differentiableAt, (add_le_add hv hFull).trans_eq ?_⟩
  change volume.real K * (B₀ * (2 * C₁) * ε) +
    volume.real K * ((2 * C₁ * B₁ + B₀ * (C₂ * 3)) * ε) * |s.band j| =
      (volume.real K * (B₀ * (2 * C₁) + (2 * C₁ * B₁ + B₀ * (C₂ * 3)) * |s.band j|)) * ε
  ring

/-- A paid fixed-order stage price preserves the rapid rate from the selected mesh accuracy
on both edges of each active dyadic overlap. -/
theorem physicalTrace_installed_jet_plateau (s : Schedule)
    (hBand : ∀ᶠ j in atTop, s.band j = (2 : ℝ) ^ (j / s.m j))
    (price : ℕ → ℝ) (k n : ℕ)
    (hPaid : ∀ᶠ j in atTop, price j ≤ r j ^ k) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      price j * (s.band j ^ (s.m j ^ 2))⁻¹ ≤ (4 : ℝ) ^ n * (R ^ n)⁻¹ := by
  have hStage := eventually_active_stage_of_eventually
    (p := fun j _ => price j ≤ r j ^ k ∧ (s.band j ^ (s.m j ^ 2))⁻¹ ≤ (r j ^ (k + n))⁻¹)
    (((hPaid.and (physicalTrace_mesh_plateau_accuracy s hBand (k + n))).mono fun _ h _ _ => h))
  filter_upwards [hStage, eventually_gt_atTop (0 : ℝ)] with R hR hPos j hj
  have hr : 0 < r j := by unfold r; positivity
  have hBound := mul_le_mul (hR j hj).1 (hR j hj).2
    (inv_nonneg.mpr (pow_nonneg ((s.slow s.band (by simp)).2.2 j).le _))
    (pow_nonneg hr.le _)
  have hDyad : (R / 4) ^ n ≤ r j ^ n := pow_le_pow_left₀ (by positivity) hj.1 n
  refine hBound.trans ?_
  rw [pow_add, mul_inv_rev, ← mul_assoc, mul_comm (r j ^ k) (r j ^ n)⁻¹,
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
  calc
    _ ≤ ((R / 4) ^ n)⁻¹ := inv_anti₀ (by positivity) hDyad
    _ = (4 : ℝ) ^ n * (R ^ n)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv]

/-- The low edge retains its logarithmic amplitude loss. The high edge uses the original
`b^(-m²)` accuracy with the same paid stage price. -/
theorem physicalTrace_installed_jet_plateau_two_scales (s : Schedule)
    (hBand : ∀ᶠ j in atTop, s.band j = (2 : ℝ) ^ (j / s.m j))
    (price : ℕ → ℝ) (k n : ℕ) (hPaid : ∀ᶠ j in atTop, price j ≤ r j ^ k) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      price j * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) ≤
          2 * (4 : ℝ) ^ n * (R ^ n)⁻¹ ∧
      price j * (s.band j ^ (s.m j ^ 2))⁻¹ ≤ (4 : ℝ) ^ n * (R ^ n)⁻¹ := by
  have hOrder := s.slow (fun j => (s.m j : ℝ)) (by simp)
  have hLo : ∀ᶠ j in atTop, price j * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) ≤
      2 * (r j ^ n)⁻¹ := by
    filter_upwards [hPaid, hOrder.1.eventually_ge_atTop ((k + n + 2 : ℕ) : ℝ),
      hOrder.2.1 1 zero_lt_one] with j hp hOrd hSmall
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hr₀ : 0 < r j := zero_lt_one.trans_le hr
    have hm : k + n + 2 ≤ s.m j := Nat.cast_le.mp hOrd
    have hm₀ : (0 : ℝ) ≤ (s.m j : ℝ) := Nat.cast_nonneg _
    have hm₁ : (s.m j : ℝ) ≤ r j := by
      simpa only [zero_add, Real.rpow_one, abs_of_nonneg hm₀] using hSmall
    have hlog₀ := Real.log_nonneg hr
    have hlog : Real.log (r j) ≤ r j := (Real.log_le_sub_one_of_pos hr₀).trans (by linarith)
    have hnum : 1 + (s.m j : ℝ) * Real.log (r j) ≤ 2 * r j ^ 2 := by
      have h := mul_le_mul hm₁ hlog hlog₀ hr₀.le
      have hSq : 1 ≤ r j ^ 2 := one_le_pow₀ hr
      nlinarith
    have hden : r j ^ (k + n + 2) ≤ r j ^ s.m j := pow_le_pow_right₀ hr hm
    have hLowNonneg : 0 ≤ (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j := by positivity
    calc
      _ ≤ r j ^ k * ((2 * r j ^ 2) / r j ^ s.m j) :=
        (mul_le_mul_of_nonneg_right hp hLowNonneg).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity)) (by positivity))
      _ ≤ r j ^ k * ((2 * r j ^ 2) / r j ^ (k + n + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden) (by positivity)
      _ = _ := by rw [pow_add, pow_add]; field_simp
  have hOnActive := eventually_active_stage_of_eventually
    (p := fun j _ => price j * ((1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j) ≤
      2 * (r j ^ n)⁻¹) (hLo.mono fun _ h _ _ => h)
  filter_upwards [hOnActive, physicalTrace_installed_jet_plateau s hBand price k n hPaid,
    eventually_gt_atTop (0 : ℝ)] with R hL hH hPos j hj
  have hPhysical : (r j ^ n)⁻¹ ≤ (4 : ℝ) ^ n * (R ^ n)⁻¹ := by
    calc
      _ ≤ ((R / 4) ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hj.1 n)
      _ = _ := by rw [div_pow, inv_div, div_eq_mul_inv]
  refine ⟨(hL j hj).trans ?_, hH j hj⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPhysical (show (0 : ℝ) ≤ 2 by norm_num)

end QG.Scalar.Fields
