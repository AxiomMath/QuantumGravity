import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveJet
import QG.Scalar.Dynamics.Einstein.Response.ResponseLabelAlgebra
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel

/-! Smallness of the cut labels and particle energy in the shrinking strength interval. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)
open private response_label_weight_congr from QG.Scalar.Dynamics.Einstein.Response.ResponseLabelAlgebra
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

variable {W : Windows} {L : ℕ → ℝ} {x : ℕ → ℝ → Amp}

private theorem response_curve_cut_small (h : ResponseCurve (responseRoot W ∘ L) x)
    (hL : Tendsto L atTop atTop) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (responseRoot W (L n))) (j : ℕ) :
    Tendsto (fun n => normAmp (weightAmp (labelWeight j) (x n (b n)))) atTop (𝓝 0) := by
  have hb₀ : Tendsto (fun n => |b n|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => abs_nonneg _) (hb.mono fun _ hn => hn.le)
      (response_width_small (response_root_large W hL))
  obtain ⟨D, _, hPrice⟩ := h.size j
  refine squeeze_zero' (g := fun n => D * |b n|) (.of_forall fun _ => Real.sqrt_nonneg _) ?_ ?_
  · filter_upwards [hb, hPrice] with n hn hPrice
    exact hPrice (b n) hn
  · simpa only [mul_zero] using hb₀.const_mul D

/-- Take the moving cut label in its canonical energy representative. -/
theorem ResponseCurve.cut_labels (h : ResponseCurve (responseRoot W ∘ L) x) (c : Constants)
    (hL : Tendsto L atTop atTop) {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (responseRoot W (L n))) :
    let g := fun n t => toAmp c (toEnergy c (x n (b n+t)))
    ScaleLabelJet L g ∧
      ∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (g n 0))) atTop (𝓝 0) := by
  intro g
  have hJet := h.jet (fun n => response_root_one W (L n)) hL (response_root_slow W hL) hb
  refine ⟨hJet.energy_repr c, fun j => ?_⟩
  apply (response_curve_cut_small h hL hb j).congr'
  refine .of_forall fun n => ?_
  dsimp only [g]
  rw [add_zero]
  exact (normAmp_congr (response_label_weight_congr (labelWeight j) (toAmp_toEnergy c (x n (b n))))).symm

/-- The particle cut tends to zero in every energy order. Its order-two
price is uniform over strengths in the shrinking interval. -/
theorem ResponseCurve.particle (h : ResponseCurve (responseRoot W ∘ L) x) (c : Constants)
    (hL : Tendsto L atTop atTop) :
    ∃ K ≥ (0 : ℝ), ∀ {b : ℕ → ℝ}, (∀ᶠ n in atTop, |b n| < responseWidth (responseRoot W (L n))) →
      (∀ j, Tendsto (fun n => xNorm j (toEnergy c (x n (b n + 0)))) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, xNorm 2 (toEnergy c (x n (b n + 0))) ≤ K * |b n|) := by
  obtain ⟨D, hD, hSize⟩ := h.size 3
  refine ⟨Real.sqrt c.hbar * D, mul_nonneg (Real.sqrt_nonneg _) hD, ?_⟩
  intro b hb
  have hValid : ∀ᶠ n in atTop, Amplitude (x n (b n)) ∧
      ∀ j, Amplitude (weightAmp (labelWeight j) (x n (b n))) :=
    (h.regular.and hb).mono fun n hn => ⟨(hn.1 (b n) hn.2).1, fun j => ((hn.1 (b n) hn.2).2 j).1⟩
  have hBound (j : ℕ) : ∀ᶠ n in atTop,
      xNorm j (toEnergy c (x n (b n + 0))) ≤
        Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (j+1)) (x n (b n))) := by
    filter_upwards [hValid] with n hn
    simpa only [add_zero] using (newton_energy_label c j hn.1 (hn.2 (j+1))).2
  constructor
  · intro j
    refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) (hBound j) ?_
    simpa only [mul_zero] using (response_curve_cut_small h hL hb (j+1)).const_mul (Real.sqrt c.hbar)
  · filter_upwards [hb, hSize, hBound 2] with n hn hSize hBound
    rw [mul_assoc]
    exact hBound.trans (mul_le_mul_of_nonneg_left (hSize (b n) hn) (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Einstein
