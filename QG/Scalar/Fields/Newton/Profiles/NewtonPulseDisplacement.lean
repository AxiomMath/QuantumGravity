import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower

/-! A free-energy graph bound for the scaled displacement before the pulse. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open private newtonOpening_scaling_power from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- With quarter-power growth of the weighted label, the scaled displacement
costs at most a cubic power of the scale in the second free-energy graph. -/
theorem newton_pulse_displacement {H : Hilbert} (c : Constants) (S : Sectors H) :
    ∃ C ≥ (0 : ℝ), ∀ L ≥ (1 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 4) f) →
      normAmp (weightAmp (labelWeight 4) f) ≤ L^(1/4 : ℝ) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 2) v z →
      (S.fock c.hbar).energy.graphBound 2 (S.scaling L (S.displacement (L • f) v))
        (C * L^3 * ‖z‖) := by
  obtain ⟨D, hD, hOrdinary⟩ := QG.Scalar.Integration.ordinaryDisplacement_powerPolynomial c.quantum S 2
  let A := 1 + D + c.hbar
  have hA : 0 ≤ A := by dsimp [A]; positivity [c.quantum]
  refine ⟨4 * (1 + A^2), by positivity, ?_⟩
  intro L hL f hf hfW hfN v z hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let u := S.displacement (L • f) v
  let r := L * L^(1/4 : ℝ)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hL (by norm_num))
  have hr4 : r^4 = L^5 := by
    have hQuarter : (L^(1/4 : ℝ))^4 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
      norm_num
    simp only [r, mul_pow, hQuarter]
    ring
  have hWeight : Amplitude (weightAmp (labelWeight 4) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfW L
  let N := normAmp (weightAmp (labelWeight 4) (L • f))
  have hN₀ : 0 ≤ N := Real.sqrt_nonneg _
  have hN : N ≤ r := by
    dsimp only [N, r]
    rw [weightAmp_real_smul, normAmp_real_smul _ hfW, abs_of_nonneg hL₀.le]
    exact mul_le_mul_of_nonneg_left hfN hL₀.le
  obtain ⟨y, hy, hyN⟩ := hOrdinary (line_valid hf L) hWeight hz
  have hBase : 1 + D * N + c.hbar * N^2 ≤ A * r^2 := by
    have hr₂ : r ≤ r^2 := le_self_pow₀ hr (by decide)
    calc
      _ ≤ r^2 + D * r^2 + c.hbar * r^2 :=
        add_le_add (add_le_add (hr.trans hr₂)
          (mul_le_mul_of_nonneg_left (hN.trans hr₂) hD.le))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN₀ hN 2) c.quantum.le)
      _ = _ := by dsimp only [A]; ring
  have hyN' : ‖y‖ ≤ A^2 * L^5 * ‖z‖ := by
    calc
      _ ≤ (1 + D * N + c.hbar * N^2)^2 * ‖z‖ := hyN
      _ ≤ (A * r^2)^2 * ‖z‖ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity [c.quantum]) hBase 2) (norm_nonneg _)
      _ = _ := by rw [mul_pow, ← pow_mul r 2 2, hr4]
  have hScale : L⁻¹ ^ (2 : ℕ) * L^5 = L^3 := by
    rw [show L^5 = L^2 * L^3 by ring, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hL₀.ne',
      one_pow, one_mul]
  have hyScaled : L⁻¹ ^ (2 : ℕ) * ‖y‖ ≤ A^2 * (L^3 * ‖z‖) := by
    calc
      _ ≤ L⁻¹ ^ (2 : ℕ) * (A^2 * L^5 * ‖z‖) :=
        mul_le_mul_of_nonneg_left hyN' (by positivity)
      _ = A^2 * ((L⁻¹ ^ (2 : ℕ) * L^5) * ‖z‖) := by ring
      _ = _ := by rw [hScale]
  obtain ⟨v₀, hv₀, hv₀N⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (show (0 : ℝ) ≤ 2 by norm_num) hz
  have hu : ‖u‖ ≤ ‖z‖ := by
    change ‖S.displacement (L • f) v‖ ≤ ‖z‖
    rw [LinearIsometryEquiv.norm_map, (powerZero _ v v₀).mp hv₀]
    exact hv₀N
  obtain ⟨t, ht, htN⟩ := newtonOpening_scaling_power c S hL₀ 2 hy
  refine ⟨t, ht, ?_⟩
  calc
    ‖t‖ ≤ 4 * (‖u‖ + L⁻¹ ^ (2 : ℕ) * ‖y‖) := by
      simpa only [show (2 : ℝ)^ (2 : ℕ) = 4 by norm_num] using htN
    _ ≤ 4 * (L^3 * ‖z‖ + A^2 * (L^3 * ‖z‖)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hu.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hL))) hyScaled)
        (by norm_num)
    _ = _ := by ring

end QG.Scalar.Fields
