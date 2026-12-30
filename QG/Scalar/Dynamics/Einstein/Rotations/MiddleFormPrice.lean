import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDyadicPrice
import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShell

/-! The pulse form prices on the scheduled middle radii. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private middle_center from QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolar

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The weighted pulse form price is small at the opening radius, uniformly
over finite sets of scheduled shells. -/
theorem middle_form_price {N j₀ : ℕ} {c : Constants} {W : Windows}
    {w : SplittingWindows N c} (hw : Scheduled W j₀ w) (p : ℕ) {D ε : ℝ}
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ I : Finset ℕ, ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (p+2)) f) →
      normAmp (weightAmp (labelWeight (p+2)) f) ≤ D * openingRadius W 1 L →
      (∑ i ∈ I, pulseShellCost w i (dilate L (L • f)) *
        (1+L/idealColourCutRadius w i)^p) ≤ ε := by
  let C := (2 : ℝ)^p * (6 : ℝ)^(3/4 : ℝ) + (144 : ℝ)^(p+2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let δ := ε / (1+C*D)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), middle_dyadic_price hw (122+(p+2)) hδ]
    with L hL hSum
  intro I f hf hfW hfSize
  let F := normAmp (weightAmp (labelWeight (p+2)) f)
  let S := Real.sqrt (1+(W.stage (L^5) : ℝ))
  let price (i : ℕ) := wickVertexDyadicStageLength (w.J i)^(122+(p+2)) *
    min (L/idealColourCutRadius w i) (idealColourCutRadius w i/L)
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hEach (i : ℕ) :
      pulseShellCost w i (dilate L (L • f)) * (1+L/idealColourCutRadius w i)^p ≤
        C*F*price i := by
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let x := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
    let a := L/R
    let b := R/L
    have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
    have hu : 1 ≤ u := (idealColourCut_stage w i).1
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have ha : 0 < a := div_pos hL hR
    have hb : 0 < b := div_pos hR hL
    have hab : a*b = 1 := by dsimp only [a, b]; field_simp
    have hRatio : 6*L/R = 6*a := by dsimp only [a]; ring
    obtain ⟨hHigh,hLow⟩ := middle_center w i (p+2) hL hf hfW
    change (1+6*L/R)^(p+2)*x ≤ L*(144*u)^(p+2)*F at hHigh
    change x ≤ L*(6*L/R)^(3/4 : ℝ)*F at hLow
    rw [hRatio] at hHigh hLow
    change (u^122 * R⁻¹ * x) * (1+a)^p ≤ C*F*(u^(122+(p+2))*min a b)
    by_cases ha₁ : a ≤ 1
    · have hb₁ : 1 ≤ b := (one_le_div hL).mpr ((div_le_one hR).mp ha₁)
      rw [min_eq_left (ha₁.trans hb₁)]
      have hWeight : (1+a)^p ≤ (2 : ℝ)^p :=
        pow_le_pow_left₀ (by positivity) (by linarith only [ha₁]) p
      have hPower : (6*a)^(3/4 : ℝ) ≤ (6 : ℝ)^(3/4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith only [ha₁]) (by norm_num)
      have hRaise : u^122 ≤ u^(122+(p+2)) := pow_le_pow_right₀ hu (by omega)
      have hCenter : x ≤ L * (6 : ℝ)^(3/4 : ℝ) * F :=
        hLow.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hL.le) hF)
      calc
        _ ≤ (u^122 * R⁻¹ * (L * (6 : ℝ)^(3/4 : ℝ) * F)) * (2 : ℝ)^p := by gcongr
        _ = ((2 : ℝ)^p * (6 : ℝ)^(3/4 : ℝ)) * F * (u^122*a) := by
          dsimp only [a]; ring
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity : 0 ≤ (144 : ℝ)^(p+2))
    · have ha₂ : 1 ≤ a := le_of_not_ge ha₁
      have hb₁ : b ≤ 1 := (div_le_one hL).mpr ((one_le_div hR).mp ha₂)
      rw [min_eq_right (hb₁.trans ha₂)]
      have hWeight : a * (1+a)^p ≤ (1+6*a)^(p+2)*b := calc
        _ = (1+a)^p * a^2 * b := by calc
          _ = (a*(1+a)^p)*(a*b) := by rw [hab, mul_one]
          _ = _ := by ring
        _ ≤ (1+6*a)^p * (1+6*a)^2 * b := by
          apply mul_le_mul_of_nonneg_right _ hb.le
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ p)
            (pow_le_pow_left₀ ha.le ?_ 2) (by positivity) (by positivity)
          all_goals linarith only [ha]
        _ = _ := by rw [pow_add]
      calc
        _ = (u^122 / L) * ((a * (1+a)^p) * x) := by
          dsimp only [a]
          field_simp
        _ ≤ (u^122 / L) * (((1+6*a)^(p+2)*b)*x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWeight hx) (by positivity)
        _ = (u^122 / L) * (b * ((1+6*a)^(p+2)*x)) := by ring
        _ ≤ (u^122 / L) * (b * (L*(144*u)^(p+2)*F)) := by gcongr
        _ = (144 : ℝ)^(p+2) * F * (u^(122+(p+2))*b) := by
          rw [mul_pow, pow_add]; field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hF) (by positivity)
  have hTiny : C*D*δ ≤ ε := calc
    _ ≤ (1+C*D)*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
    _ = _ := by dsimp only [δ]; rw [mul_div_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∑ i ∈ I, C*F*price i := Finset.sum_le_sum fun i _ => hEach i
    _ = C*F*(∑ i ∈ I, price i) := (Finset.mul_sum ..).symm
    _ ≤ C*F*(δ*S) := mul_le_mul_of_nonneg_left (hSum I) (mul_nonneg hC hF)
    _ ≤ C*(D*openingRadius W 1 L)*(δ*S) := by gcongr
    _ = C*D*δ := by
      change C*(D*(1/S))*(δ*S) = _
      field_simp
    _ ≤ _ := hTiny

end QG.Scalar.Dynamics.Einstein
