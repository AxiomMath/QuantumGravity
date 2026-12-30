import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalClock
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalLabels

/-! Centred physical charge of an individual fitted column. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Fields QG.Scalar.Laboratory Radiation
open private rms_raw_coordinate_graph from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalRMS

set_option autoImplicit false

/-- At normalization one, the linear charge insertion is priced by the
fitted label strengths and the diagonal by the inverse physical scale. -/
theorem fitted_charge_column {c : Constants} {x : Realized c} (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (y grad : Amp) (fitted : ℝ),
      SmoothEnergy y → Amplitude (toAmp c y) → X 2 grad →
      ∀ (u : x.H.E) {Z H : ℝ}, 0 ≤ H →
      let v := (fittedFrame F S L 1 y).symm u
      (S.fock c.hbar).energy.graphBound 1 v Z →
      ClockRawTimeComparison F S L 1 y grad fitted v 0 H →
      CenteredChargeBound x (L • (fitted, flux y)) u
        ((K * (xNorm 2 grad + normAmp (toAmp c y) + xNorm 2 y) + L⁻¹) * Z + H) := by
  obtain ⟨K₀, hK₀, hVertical⟩ := fittedClock_vertical_price (c := c) S 0
  let A : ℝ := 2 ^ (1+1 : ℕ) * c.hbar
  let B := A * (Real.sqrt c.hbar)⁻¹
  let D := max 1 (max A B)
  let K := max 1 (K₀ * D)
  have hD : 1 ≤ D := le_max_left _ _
  have hA : A ≤ D := (le_max_left A B).trans (le_max_right _ _)
  have hB : B ≤ D := (le_max_right A B).trans (le_max_right _ _)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, ?_⟩
  intro L hL y grad fitted hy hAmp hGrad u Z H hH v hV hCompare
  let E := (S.fock c.hbar).energy
  let J := fittedFrame F S L 1 y
  let C : Four := L • (fitted, flux y)
  let N := xNorm 2 grad + normAmp (toAmp c y) + xNorm 2 y
  let M := D * N
  have hN : 0 ≤ N := by
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hLabel (i : Index) :
      Amplitude (weightAmp (labelWeight 1) (freeChargeLabel c 1 y i)) ∧
      normAmp (weightAmp (labelWeight 1) (freeChargeLabel c 1 y i)) ≤ M := by
    let g := weightAmp (labelWeight 1) (weightedAmp (toAmp c y) fun k => at4 (quantum c k) i)
    have hWeighted := weighted_charge_of_energy_remainder c 1 i hAmp (hy 2)
    change Amplitude g ∧ normAmp g ≤ A * normAmp (toAmp c y) + B * xNorm 2 y at hWeighted
    have hg : normAmp g ≤ M := by
      calc
        _ ≤ A * normAmp (toAmp c y) + B * xNorm 2 y := hWeighted.2
        _ ≤ D * normAmp (toAmp c y) + D * xNorm 2 y := add_le_add
          (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hB (Real.sqrt_nonneg _))
        _ ≤ M := by
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ hD₀
          exact add_le_add (le_add_of_nonneg_left (Real.sqrt_nonneg _)) le_rfl
    simpa only [freeChargeLabel, one_pow, inv_one, one_smul, g] using
      And.intro hWeighted.1 hg
  have hAmp₀ : Amplitude (toAmp c (((1 : ℝ)^2)⁻¹ • y)) := by
    simpa only [one_pow, inv_one, one_smul] using hAmp
  have hGrad₀ : X (0+2) (((1 : ℝ)^2)⁻¹ • grad) := by
    simpa only [Nat.zero_add, one_pow, inv_one, one_smul] using hGrad
  have hGradN : xNorm (0+2) (((1 : ℝ)^2)⁻¹ • grad) ≤ M := by
    simp only [Nat.zero_add, one_pow, inv_one, one_smul]
    calc
      _ ≤ N := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      _ ≤ M := le_mul_of_one_le_left hN hD
  obtain ⟨z, hz, hzN⟩ := hV
  have hz₁ : Graph (E.power ((0+1 : ℕ) : ℝ)) v z := by
    simpa only [Nat.zero_add, Nat.cast_one] using hz
  have hOut : J v = u := J.apply_symm_apply u
  have hKM : K₀ * M ≤ K * N := by
    change K₀ * (D * N) ≤ K * N
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hN
  intro i
  obtain ⟨a, f, ha, hf, e, he, heN⟩ := fittedClock_pointwise_step F S hF 0 hL
    (b := 1) one_ne_zero y grad fitted hy hAmp₀ hGrad₀ (fun j => (hLabel j).1)
    (fun j => (hLabel j).1) hH hz₁ hCompare i
  obtain ⟨g, w, hg, hw, hwN⟩ := hVertical 1 y grad hGrad₀ hGradN
    (fun j => (hLabel j).1) hLabel i hz₁
  have hfw : f = w := (graphUnique hf hg).trans
    ((powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hw))
  have hfN : ‖f‖ ≤ (K * N) * ‖z‖ := by
    rw [hfw]
    exact hwN.trans (mul_le_mul_of_nonneg_right hKM (norm_nonneg _))
  have heq : a - f = e := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using he)
  have hDiffN : ‖a - f‖ ≤ L⁻¹ * ‖z‖ + H := by
    rw [heq]
    simpa only [one_pow, mul_one, inv_one, one_mul] using heN
  have hCharge := rms_raw_coordinate_graph (b := 1) one_ne_zero C i ha
  change Graph (chargeComponent x i) (J v) ((1 : ℝ)^2 • J a + at4 C i • J v) at hCharge
  rw [hOut, one_pow, one_smul] at hCharge
  refine ⟨J a + at4 C i • u, hCharge, ?_⟩
  rw [add_sub_cancel_right, J.norm_map]
  change ‖a‖ ≤ (K * N + L⁻¹) * Z + H
  calc
    ‖a‖ = ‖(a - f) + f‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - f‖ + ‖f‖ := norm_add_le _ _
    _ ≤ (L⁻¹ * ‖z‖ + H) + (K * N) * ‖z‖ := add_le_add hDiffN hfN
    _ = (K * N + L⁻¹) * ‖z‖ + H := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hzN
      (add_nonneg (mul_nonneg (zero_le_one.trans hK) hN) (inv_nonneg.mpr hL.le))) le_rfl

end QG.Scalar.Dynamics.Einstein
