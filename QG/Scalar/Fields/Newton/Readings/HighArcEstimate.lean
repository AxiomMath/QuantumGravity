import QG.Scalar.Fields.Newton.Readings.HighArcTerms
import QG.Scalar.Fields.Newton.Readings.HighLeading

/-! The outgoing quadratic error with the radial replacement error included. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- The radial replacement error fits within the same broad bound as the
scaled Taylor error after multiplication by a fixed complex coefficient. -/
theorem HighExpansion.arc_estimate {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T : ℕ → Op completedHilbert} {t : ℕ → Amp → ℝ} {B Q : ℕ → ℝ → EndJ}
    (h : HighExpansion c I L y T t B Q) (hL : Tendsto L atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ I)
    (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c (L ∘ φ) (fun n => y (φ n) (s n)))
    {R D : ℕ → ℝ} {v : ℕ → Core}
    (hv : BroadInputs (base c) (L ∘ φ) R D (fun n => (v n).val)) {ξ : ℝ} (hξ : 0 < ξ)
    (κ : ℂ) :
    ∀ᶠ n in atTop,
      let l := L (φ n)
      let u := y (φ n) (s n)
      ∀ r : completedHilbert.E, ‖r‖ ≤ l * ((l^4)⁻¹ * D n) →
        ‖κ • (highJetError c l u (T (φ n)) (t (φ n) (toAmp c u))
            (B (φ n) (s n)) (Q (φ n) (s n)) (v n) + r)‖ ≤
          l^(-1+ξ) * (R n)^(3/2:ℝ) * D n := by
  have hTop := hL.comp hφ
  have hHalf := half_pos hξ
  filter_upwards [h.leading hL hφ hs hy hv hHalf, hv.1, hTop.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hHalf).comp hTop).eventually_ge_atTop (2 * ‖κ‖)]
    with n hLead hInput hOne hScale
  intro l u r hr
  have hl₁ : 1 ≤ l := hOne
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  have hR : 0 ≤ R n := zero_le_one.trans hInput.1
  have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  let q := l^(-1+ξ/2) * (R n)^(3/2:ℝ) * D n
  let err := highJetError c l u (T (φ n)) (t (φ n) (toAmp c u))
    (B (φ n) (s n)) (Q (φ n) (s n)) (v n)
  have hError : ‖err‖ ≤ q := by
    let V : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors l (l • toAmp c u)
    let e : ℂ := (l⁻¹ : ℝ)
    let A := (t (φ n) (toAmp c u) : ℂ) • (1 : EndJ) +
      e • B (φ n) (s n) + e^2 • Q (φ n) (s n)
    change ‖(l : ℂ)^2 • (V.symm (T (φ n) (V (v n).val)) - (A (v n)).val)‖ ≤ q
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl.le,
      ← V.norm_map (_ - _), map_sub, V.apply_symm_apply]
    exact hLead
  have hRadial : ‖r‖ ≤ q := calc
    _ ≤ l * ((l^4)⁻¹ * D n) := hr
    _ = (l * (l^4)⁻¹) * D n := by ring
    _ ≤ l^(-1+ξ/2) * D n := by
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc
        _ = l ^ ((1:ℝ) - 4) := by
          rw [sub_eq_add_neg, Real.rpow_add hl, Real.rpow_one, Real.rpow_neg hl.le]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl₁ (by linarith)
    _ ≤ q := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.rpow_nonneg hl.le _) (Real.one_le_rpow hInput.1 (by norm_num))) hD
  change ‖κ • (err + r)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖κ‖ * (q + q) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add hError hRadial)) (norm_nonneg κ)
    _ = (2 * ‖κ‖) * q := by ring
    _ ≤ l^(ξ/2:ℝ) * q := mul_le_mul_of_nonneg_right hScale (by dsimp only [q]; positivity)
    _ = (l^(ξ/2:ℝ) * l^(-1+ξ/2)) * (R n)^(3/2:ℝ) * D n := by dsimp only [q]; ring
    _ = _ := by rw [← Real.rpow_add hl, show ξ/2 + (-1+ξ/2) = -1+ξ by ring]

end QG.Scalar.Fields
