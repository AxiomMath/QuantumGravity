import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLocalizedFillingPrice
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior

/-! Translation and ordinary number-graph bounds for the same pure filling isometry. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice

open QG.Canonical.BodyPlacement (Supported nearestScale)
open PhysicalFillingExterior (exteriorMass positionCoefficient exteriorShell)
open PhysicalFillingRestored (integrable_of_energy restored_exteriorMass_le)
open PhysicalFillingWindowTransfer (restore_supported)
open PhysicalFillingGraph (graph_witness)
open PhysicalLargeFilling (target)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

variable {c : Constants} {x : Realized c} {radius : Radius} {p : Body.Calibration radius}
variable {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

theorem FillingShell.restored_support (W : FillingShell x p m τ rate count ext bound)
    (u : W.coefficients) (X : Space3) :
    Supported x (restore x 0 X (W.install u)) (fun n k _ =>
      n = W.degree ∧ Body.energy c k ≤ target p m + windowWidth m τ) := by
  apply restore_supported
  intro n
  exact (W.support u n).mono fun _ h σ hne => by
    obtain ⟨hd, _, hE, _⟩ := h σ hne
    exact ⟨hd, by linarith [lt_of_abs_lt hE]⟩

/-- The actual restored coefficient in its fixed degree has the same rapid
exterior test through the physical Cartesian Fourier transform. -/
theorem FillingShell.restored_exterior (W : FillingShell x p m τ rate count ext bound)
    (u : W.coefficients) (X : Space3) {aperture : ℝ}
    (hRadius : W.chartLength * ext / c.length + ‖X‖ ≤ aperture) (j : ℕ) :
    exteriorMass aperture (positionCoefficient x W.degree (restore x 0 X (W.install u))) ≤
      ENNReal.ofReal ((bound j / m ^ (2*j) * ‖u‖) ^ 2) := by
  have hInt (σ : Spins W.degree) : Integrable (fun k => x.F.wave W.degree (W.install u) k σ) :=
    integrable_of_energy x ((W.support u W.degree).mono fun _ h ς hne =>
      show Body.energy c _ ≤ target p m + windowWidth m τ by
        have hE := (h ς hne).2.2.1
        linarith [lt_of_abs_lt hE]) σ
  have h := restored_exteriorMass_le x W.chartLength_pos W.degree ext aperture (W.install u) hInt X
    hRadius
  have hTest := W.exterior j u
  exact h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hTest 2))

/-- This is the ordinary Cartesian number-graph integral, uniform over the
unit ball of the chosen shell and over the actual common translations. -/
def FillingShell.Interior (W : FillingShell x p m τ rate count ext bound)
    (aperture shift δ : ℝ) (l : ℕ) : Prop :=
  ∀ X : Space3, ‖X‖ ≤ shift → ∀ u : W.coefficients, ‖u‖ ≤ 1 →
    let v := restore x 0 X (W.install u)
    ∃ z : ∀ n, Spins n → Shell n → ℂ,
      (∀ n σ, positionWave c (fun k => x.F.wave n v k σ) (z n σ)) ∧
      (∑' n, ∫⁻ y in exteriorShell n aperture,
        ∑ σ, ENNReal.ofReal ((1+(n:ℝ))^(2*l)*‖z n σ y‖^2)) ≤ ENNReal.ofReal (δ^2)

theorem eventually_chart_collar {ext aperture : ℝ}
    (hext : 0 < ext) (hAperture : ext < aperture) :
    ∀ᶠ m : ℝ in atTop, ∀ s : IdleLaw.Setting, threshold s ≤ m →
      nearestScale m * ext + (r s.1)^(1/4:ℝ) ≤ aperture*m := by
  let mid := (ext + aperture) / 2
  have hmid : 1 < mid / ext := (lt_div_iff₀ hext).mpr (by dsimp [mid]; linarith)
  filter_upwards [nearestScale_div_tendsto.eventually_lt_const hmid,
    common_displacement_small (aperture-ext) (sub_pos.mpr hAperture),
    eventually_gt_atTop (0 : ℝ)] with m hNear hShift hm s hThreshold
  have hSize := (div_lt_iff₀ hm).mp hNear
  have hExt : nearestScale m * ext ≤ mid*m := by
    calc
      _ ≤ (mid / ext * m) * ext := mul_le_mul_of_nonneg_right hSize.le hext.le
      _ = _ := by field_simp [hext.ne']
  have hDisplacement := hShift s hThreshold
  dsimp [mid] at hExt
  linarith

set_option maxHeartbeats 800000 in
theorem eventually_interior (x : Realized c) (p : Body.Calibration radius)
    {τ rate count ext aperture N : ℝ} {bound : ℕ → ℝ}
    (hcount : 0 ≤ count) (hb : ∀ j, 0 ≤ bound j)
    (hext : 0 < ext) (hAperture : ext < aperture) (hN : 0 < N) (l : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ W : FillingShell x p m τ rate count ext bound,
      ∀ s : IdleLaw.Setting, threshold s ≤ m →
        W.Interior (aperture*m) ((r s.1)^(1/4:ℝ)) (m^(-N)) l := by
  obtain ⟨k, hk⟩ := exists_nat_ge (N+1)
  let j := l + k
  let F := count ^ l * bound j
  filter_upwards [eventually_chart_collar hext hAperture, eventually_ge_atTop (max 1 F)]
    with m hCollar hm W s hThreshold X hX u hu
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hF : F ≤ m := (le_max_right _ _).trans hm
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hRadius : W.chartLength * ext / c.length + ‖X‖ ≤ aperture*m := by
    have hFirst : W.chartLength * ext / c.length ≤ nearestScale m * ext := calc
      _ ≤ nearestScale m * c.length * ext / c.length :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right W.chartLength_le hext.le) hc.le
      _ = _ := by field_simp [hc.ne']
    exact (add_le_add hFirst hX).trans (hCollar s hThreshold)
  obtain ⟨z, hz, hGraph⟩ := graph_witness x _ (W.restored_support u X) (aperture*m) l
  refine ⟨z, hz, ?_⟩
  rw [hGraph]
  have hDegree : 1+(W.degree:ℝ) ≤ count*m^2 := by linarith [W.count_with_marker]
  have hDegreePow : (1+(W.degree:ℝ))^l ≤ count^l * m^(2*l) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hDegree l
  have hCoeff : 0 ≤ bound j / m ^ (2*j) := div_nonneg (hb _) (pow_nonneg hm₀.le _)
  have hWeighted : (1+(W.degree:ℝ))^l * (bound j / m^(2*j) * ‖u‖) ≤ m ^ (-N) := calc
    _ ≤ (count^l * m^(2*l)) * (bound j / m^(2*j)) :=
      mul_le_mul hDegreePow (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu hCoeff)
        (by positivity) (by positivity)
    _ = F / m^(2*k) := by
      rw [show 2*j = 2*l + 2*k by dsimp [j]; omega, pow_add]
      dsimp [F]
      field_simp [hm₀.ne']
    _ ≤ m / m^(2*k) := div_le_div_of_nonneg_right hF (by positivity)
    _ = m ^ (1 - ((2*k : ℕ) : ℝ)) := by rw [Real.rpow_sub hm₀, Real.rpow_one, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm₁ (by push_cast; linarith)
  have hMass := W.restored_exterior u X hRadius j
  have hMul : ENNReal.ofReal ((1+(W.degree:ℝ))^(2*l)) *
      exteriorMass (aperture*m) (positionCoefficient x W.degree (restore x 0 X (W.install u))) ≤
      ENNReal.ofReal ((1+(W.degree:ℝ))^(2*l)) *
        ENNReal.ofReal ((bound j / m ^ (2*j) * ‖u‖)^2) := by gcongr
  refine hMul.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), Nat.mul_comm 2 l, pow_mul, ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hWeighted 2)

end QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice
