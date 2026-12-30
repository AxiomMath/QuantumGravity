import QG.Scalar.Fields.Newton.Spin.HighRawPrice
import QG.Scalar.Fields.Newton.Spin.HighSpinFinite
import QG.Scalar.Fields.Newton.Readings.HighExpansion

/-! Fixed order estimates for the moving raw trial polynomials. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

variable {I : Set ℝ} {L R D : ℕ → ℝ}

variable {B : ℕ → ℕ → ℝ}

theorem high_log_price {C : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (h : subpower atTop (Real.log ∘ L) C 0) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, C n ≤ (L n)^ξ := by
  filter_upwards [h ξ hξ,hL.eventually_ge_atTop 1] with n hn hl
  rw [zero_add] at hn
  exact (le_abs_self _).trans (hn.trans (Real.rpow_le_rpow (Real.log_nonneg hl)
    (Real.log_le_self (zero_le_one.trans hl)) hξ.le))

/-- The bound for a fixed finite set of degrees is simultaneous in
the date and the two graph tests. -/
theorem high_raw_transfer (hL : Tendsto L atTop atTop) (hB : ∀ n p, 1 ≤ B n p)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L) (fun n => highRawPrice c (B n) (hB n) p) 0)
    {A : ℕ → ℕ → ℝ → EndJ} (hA : ∀ᶠ n in atTop, ∀ q,
      HighSpinBand completedSectors c q (B n 0) (B n 0) (A n q))
    (m k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ q ≤ k, ∀ s, ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
      ∀ {R D : ℝ}, 1 ≤ R → ∀ v : Core, HighBall G (m+q+2) R D v.val →
        HighBall G m R ((L n)^ξ * Real.sqrt (R^q) * D) (A n q s v).val := by
  filter_upwards [high_log_price hL (hPay (m+k)) hξ,hA] with n hC ha
  intro q hq s G hG R D hR v hv
  have h := (high_raw_price c (B n) (hB n) (m+k)).choose_spec.2.2.1
    q (by omega) (ha q) s G hG m (by omega) hR v hv
  exact h.mono (zero_le_one.trans hR)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
      ((norm_nonneg _).trans hv.norm))

/-- A fixed band of retained degrees starts at the order of its lowest
term. The graph loss is independent of the inverse-power precision. -/
theorem high_raw_order (hL : Tendsto L atTop atTop) (hB : ∀ n p, 1 ≤ B n p)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L) (fun n => highRawPrice c (B n) (hB n) p) 0)
    {A : ℕ → ℕ → ℝ → EndJ} (hA : ∀ᶠ n in atTop, ∀ q,
      HighSpinBand completedSectors c q (B n 0) (B n 0) (A n q))
    (q₀ k : ℕ) :
    HighOrder c I L q₀ (fun n s =>
      ∑ q ∈ Finset.Ico q₀ k, (((L n)⁻¹:ℝ):ℂ)^q • A n q s) := by
  intro m
  refine ⟨m+k+2,?_⟩
  intro ξ hξ
  have hξ' := half_pos hξ
  filter_upwards [high_raw_transfer hL hB hPay hA m k hξ', hL.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hξ').comp hL).eventually_ge_atTop (k:ℝ)] with n prices hl hk
  intro s _ G R hG hRmax D v hv
  have hl₀ := zero_lt_one.trans_le hl
  have hR : 1 ≤ R := hG.elim (fun h => h.2) (fun h => h.2.ge)
  have hG' : G = J ∨ G = E := hG.elim (fun h => .inr h.1) (fun h => .inl h.1)
  have hD := (norm_nonneg _).trans hv.norm
  have hSmall : (L n)⁻¹ * Real.sqrt R ≤ 1 := by
    rw [inv_mul_le_iff₀ hl₀,mul_one,Real.sqrt_le_left hl₀.le,← Real.rpow_two]
    exact hRmax.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hPrice : (k:ℝ)*(L n)^(ξ/2) ≤ (L n)^ξ :=
    (mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hl₀.le (ξ/2))).trans_eq
      (by rw [Function.comp_apply,← Real.rpow_add hl₀,add_halves])
  have hSum := high_spin_finite (G := G) (fun q => A n q s) (inv_nonneg.mpr hl₀.le)
    (Real.rpow_nonneg hl₀.le (ξ/2)) hR hSmall q₀ k m v hD
    (fun q hq => prices q hq.le s G hG' hR v (hv.lower (by omega)))
  refine hSum.mono (zero_le_one.trans hR) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice (by positivity)) hD

end QG.Scalar.Fields
