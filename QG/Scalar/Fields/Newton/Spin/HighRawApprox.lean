import QG.Scalar.Fields.Newton.Spin.HighRawOrder
import QG.Scalar.Fields.Newton.Spin.HighSpinApprox

/-! Removal of the compression on all six raw operators. -/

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

variable {a : ℝ} {r : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T Z : ℕ → Op completedHilbert} {B : ℕ → ℕ → ℝ} {N : ℕ → ℕ}

set_option quotPrecheck false in
local notation "cap(" n ")" => (E).P (Iic (c.mass*(4*a*r n)))

/-- The degree of the displaced Wick word can grow with the stage.
The fixed-order price also pays the number of terms in the tail. -/
theorem high_raw_approx (hL : Tendsto L atTop atTop) (hB : ∀ n p, 1 ≤ B n p)
    (hPay : ∀ p, subpower atTop (Real.log ∘ L) (fun n => highRawPrice c (B n) (hB n) p) 0)
    (hEdge : ∀ᶠ n in atTop, ∀ s ∈ I,
      L n*xNorm 0 (y n s)^2 + L n^(9/10:ℝ) ≤ c.mass*(4*a*r n))
    {A : ℕ → ℕ → ℝ → EndJ} (hA : ∀ᶠ n in atTop, ∀ q,
      HighSpinBand completedSectors c q (B n 0) (B n 0) (A n q))
    (hN : ∀ᶠ n in atTop, (N n:ℝ) ≤ B n 0)
    (hZ : ∀ᶠ n in atTop, ‖Z n‖ ≤ B n 0 ∧ T n = cap(n) * Z n * cap(n))
    (hZero : ∀ᶠ n in atTop, ∀ q > N n, ∀ s, A n q s = 0)
    (hEval : ∀ᶠ n in atTop, ∀ s ∈ I,
      let V := (completedSectors.displacement (L n • toAmp c (y n s))).trans (completedSectors.scaling (L n))
      ∀ w : Core, cap(n) (Z n (V w.val)) = cap(n) (V
        ((∑ q ∈ Finset.range (N n+1), (((L n)⁻¹:ℝ):ℂ)^q • A n q s) w).val))
    (k : ℕ) :
    HighApprox c I L y T k (fun n s =>
      ∑ q ∈ Finset.range k, (((L n)⁻¹:ℝ):ℂ)^q • A n q s) := by
  intro φ hφ s hs hy R D v hv ξ hξ
  have h₀ (n : ℕ) := zero_le_one.trans (hB n 0)
  have budget (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, B n 0 ≤ (L n)^η := by
    filter_upwards [high_log_price hL (hPay 0) hη] with n hn
    exact (high_raw_price c (B n) (hB n) 0).choose_spec.1.trans hn
  have price (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ((N n:ℝ)+1)*B n 0 ≤ (L n)^η := by
    have h : 0 < η/3 := by positivity
    filter_upwards [budget (η/3) h,hN,hL.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop h).comp hL).eventually_ge_atTop 2] with n hn hd hl ht
    have h₂ : 2 ≤ (L n)^(η/3) := ht
    have h₁ : (N n:ℝ)+1 ≤ (L n)^(η/3)*(L n)^(η/3) :=
      by nlinarith only [hd,hn,h₂]
    exact (mul_le_mul h₁ hn (h₀ n) (by positivity)).trans_eq (by
      rw [← Real.rpow_add hl,← Real.rpow_add hl,show η/3+η/3+η/3 = η by ring])
  have hB₀ : ∀ᶠ n in atTop, B n 0 ≤ L n := by
    simpa only [Real.rpow_one] using budget 1 zero_lt_one
  have hApprox := high_spin_approx
    (A := fun n q => A (φ n) q (s n)) (N := N ∘ φ) (v := v)
    (a := fun n => c.mass*(4*a*r (φ n))) (Z := Z ∘ φ)
    (C := fun n => B (φ n) 0) (d := fun n => B (φ n) 0)
    (hL.comp hφ) hy hv
    (by filter_upwards [hφ.eventually hEdge,hs] with n h hn; exact h _ hn)
    (hφ.eventually ((hZ.and hB₀).mono fun _ h => h.1.1.trans h.2))
    (by
      filter_upwards [hφ.eventually hA] with n hn
      exact fun q _ => (hn q).cap (s n) E (.inr rfl))
    (by filter_upwards [hφ.eventually hZero] with n h; exact fun q hq => h q hq _)
    (.of_forall fun n => ⟨h₀ _,h₀ _⟩)
    (fun η hη => hφ.eventually (budget η hη)) (fun η hη => hφ.eventually (price η hη))
    (by filter_upwards [hφ.eventually hEval,hs] with n h hn; exact h _ hn)
    k (by
      filter_upwards [hφ.eventually (high_raw_transfer hL hB hPay hA 0 k zero_lt_one),hv.1]
        with n h hR
      intro q hq D' w hw
      simpa only [Real.rpow_one,Function.comp_apply] using h q hq.le (s n) E (.inr rfl)
        (R := R n) (D := D') hR.1 w (by simpa only [zero_add] using hw)) hξ
  filter_upwards [hApprox,hφ.eventually hZ] with n hn hZ'
  rw [hZ'.2]
  exact hn

end QG.Scalar.Fields
