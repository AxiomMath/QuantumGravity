import QG.Scalar.Dynamics.Einstein.MarkedWords.SharpMoment
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives

/-! The sharp half-energy and clipped-moment prices for both literal kick signs. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private mid_removal_label from QG.Scalar.Dynamics.Einstein.Rotations.MiddleDerivatives
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The order-half graph pays the linear label price and the clipped
moment pays the homogeneous contracted label price on a signed kick. -/
theorem response_sharp_kick (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (z : Label) :
    ∃ C ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| = L → ∀ {v z₁ z₂ : x.H.E},
      Graph ((S.fock c.hbar).energy.power (1/2)) (x.J.symm v) z₁ →
      ResponseMomentGraph S 2 (x.J.symm v) z₂ →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator v d ∧
        ‖d‖ ≤ C * (L^(3/2 : ℝ) * ‖z₁‖ + L^(23/15 : ℝ) * ‖z₂‖) := by
  obtain ⟨A, hA, D, hD, hStone⟩ := response_sharp_physical_moment w a S B hx
  let f := amplitude c.hbar z
  let R := normAmp (weightAmp (probeRemovalWeight 0) f)
  let Q := normAmp (weightAmp responseContractedWeight f)
  let C := max 1 (max (A * R) (D * Q))
  have hAC : A * R ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D * Q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hfQ : Amplitude (weightAmp responseContractedWeight f) :=
    response_contracted_amplitude_valid hf (weighted_amplitude_valid 0 c.quantum z)
  refine ⟨C, le_max_left _ _, fun {L} hL t ht {v z₁ z₂} hz₁ hz₂ => ?_⟩
  have hLp := zero_lt_one.trans_le hL
  let g := t • dilate L f
  have hLabel (m : ℕ) := response_scaled_label_weight (c := c) z hLp t m
  have hWeight (p : Space3 → ℝ) (r : ℝ) (u : Amp) :
      weightAmp p (r • u) = r • weightAmp p u := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  obtain ⟨hRemoval, hRemovalN⟩ := probeRemoval_dilated_bound hL 0 hf
    (mid_removal_label (c := c) z 0)
  have hLinear : Amplitude (weightAmp (probeRemovalWeight 0) g) ∧
      normAmp (weightAmp (probeRemovalWeight 0) g) ≤ L^(3/2 : ℝ) * R := by
    rw [show g = t • dilate L f from rfl, hWeight]
    refine ⟨line_valid hRemoval t, ?_⟩
    have hPower : L * Real.sqrt L = L^(3/2 : ℝ) := calc
      _ = L^(1 : ℝ) * L^(1/2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = _ := by rw [← Real.rpow_add hLp]; norm_num
    rw [normAmp_real_smul _ hRemoval, ht, ← hPower, mul_assoc]
    exact mul_le_mul_of_nonneg_left hRemovalN hLp.le
  obtain ⟨hContracted, hContractedN⟩ := response_contracted_dilate hLp hfQ
  have hContractedSigned : Amplitude (weightAmp responseContractedWeight g) ∧
      normAmp (weightAmp responseContractedWeight g) = L^(23/15 : ℝ) * Q := by
    have hg : g = (t/L) • (L • dilate L f) := by
      rw [smul_smul, div_mul_cancel₀ _ hLp.ne']
    rw [hg, hWeight]
    refine ⟨line_valid hContracted _, ?_⟩
    rw [normAmp_real_smul _ hContracted, abs_div, ht, abs_of_nonneg hLp.le,
      div_self hLp.ne', one_mul, hContractedN]
  obtain ⟨d, hd, hdN⟩ := hStone (hLabel 0).1 (hLabel 1).2.1 (hLabel 0).2.1
    hLinear.1 hContractedSigned.1 hz₁ hz₂
  refine ⟨d, hd, hdN.trans ?_⟩
  change A * normAmp (weightAmp (probeRemovalWeight 0) g) * ‖z₁‖ +
    D * normAmp (weightAmp responseContractedWeight g) * ‖z₂‖ ≤ _
  rw [hContractedSigned.2]
  calc
    _ ≤ A * (L^(3/2 : ℝ) * R) * ‖z₁‖ + D * (L^(23/15 : ℝ) * Q) * ‖z₂‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLinear.2 hA.le)
        (norm_nonneg _)) le_rfl
    _ = (A * R) * (L^(3/2 : ℝ) * ‖z₁‖) + (D * Q) * (L^(23/15 : ℝ) * ‖z₂‖) := by ring
    _ ≤ C * (L^(3/2 : ℝ) * ‖z₁‖) + C * (L^(23/15 : ℝ) * ‖z₂‖) := by gcongr
    _ = _ := (mul_add ..).symm

end QG.Scalar.Fields
