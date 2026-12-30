import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration

/-! The uniform inverse-dilation lower-energy exclusion. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields

variable {H : Hilbert} {c : Constants}

/-- The strict lower projection of the ordinary displaced comoving
column decays at every inverse dilation order. The threshold is half
the exact scale `1 + Re ⟨g,hg⟩`, uniformly over labels with the
specified positive weighted energy bounds and over inputs under the
incident cap. -/
theorem softConcentration_lowerEnergy (S : Sectors H) {η : ℝ} (hη : 0 < η)
    (A : ℕ → ℝ → ℝ) (hA : ∀ m, subpower atTop id (A m) 0) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {g : Amp}, Amplitude g →
        let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
        L^η < d →
        (∀ m : ℕ, Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
          normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) →
        ∀ {v : H.E}, (S.fock c.hbar).energy.P (Iic (d*L^(-η))) v = v →
          ‖(S.fock c.hbar).energy.P (Iio (d/2)) (S.displacement g v)‖ ≤
            L^(-(j : ℝ)) * ‖v‖ := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((j : ℝ)/(η/8))
  have hOrder : (j : ℝ) ≤ (η/8)*(N : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < η/8)).mp hN
  obtain ⟨C, hC, hEstimate⟩ := softConcentration_lowerEnergy_of_weight (c := c) S N
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hη).eventually_ge_atTop 8,
    (tendsto_rpow_atTop (show 0 < η/8 by positivity)).eventually_ge_atTop (16+8*C),
    hA (N+2) (η/4) (by positivity)] with L hL hBig hAbsorb hWeight
  intro g hg d hd hWeights v hCap
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd₈ : 8 ≤ d := hBig.trans hd.le
  have hd₀ : 0 < d := by linarith
  let s := d*L^(-η)
  let r := 1+s
  let W := normAmp (weightAmp (softConcentrationWeight c (N+2)) g)
  have hW₀ : 0 ≤ W := Real.sqrt_nonneg _
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hScale : 1 ≤ s := by
    calc
      1 = L^η * L^(-η) := by rw [← Real.rpow_add hL₀, add_neg_cancel, Real.rpow_zero]
      _ ≤ s := mul_le_mul_of_nonneg_right hd.le (Real.rpow_nonneg hL₀.le _)
  have hR : r ≤ 2*s := by dsimp only [r]; linarith
  have hSqrt : Real.sqrt r ≤ 2*Real.sqrt d*L^(-η/2) := by
    calc
      _ ≤ Real.sqrt (4*s) := Real.sqrt_le_sqrt (hR.trans (by linarith))
      _ = _ := by
        dsimp only [s]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hd₀.le,
          Real.sqrt_eq_rpow (L^(-η)), ← Real.rpow_mul hL₀.le]
        rw [show Real.sqrt (4 : ℝ) = 2 by norm_num, show -η*(1/2) = -η/2 by ring]
        ring
  have hW : W ≤ Real.sqrt d*L^(η/4) := by
    apply (hWeights (N+2)).2.trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (le_abs_self _).trans (by simpa only [id_eq, zero_add] using hWeight)
  have hDiagonal : (4/d)*(2*r) ≤ 16*L^(-η/4) := by
    calc
      _ ≤ (4/d)*(2*(2*s)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hR (by norm_num)) (by positivity)
      _ = 16*L^(-η) := by
        dsimp only [s]
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by norm_num)
  have hLinear : (4/d)*(C*W*Real.sqrt r) ≤ 8*C*L^(-η/4) := by
    calc
      _ ≤ (4/d)*(C*(Real.sqrt d*L^(η/4))*(2*Real.sqrt d*L^(-η/2))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left hW hC.le) hSqrt (Real.sqrt_nonneg _)
          (by positivity)) (by positivity)
      _ = (8*C/d)*(Real.sqrt d*Real.sqrt d)*(L^(η/4)*L^(-η/2)) := by ring
      _ = _ := by
        rw [Real.mul_self_sqrt hd₀.le, div_mul_cancel₀ _ hd₀.ne', ← Real.rpow_add hL₀]
        congr 1
        ring
  have hPrice : (4/d)*(2*r+C*W*r^(1/2 : ℝ)) ≤ L^(-η/8) := by
    rw [← Real.sqrt_eq_rpow, mul_add]
    calc
      _ ≤ 16*L^(-η/4) + 8*C*L^(-η/4) := add_le_add hDiagonal hLinear
      _ = (16+8*C)*L^(-η/4) := by ring
      _ ≤ L^(η/8)*L^(-η/4) := mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hL₀.le _)
      _ = _ := by rw [← Real.rpow_add hL₀]; congr 1; ring
  refine (hEstimate hg (hWeights (N+2)).1 hs hCap hd₈).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change ((4/d)*(2*r+C*W*r^(1/2 : ℝ)))^N ≤ L^(-(j : ℝ))
  calc
    _ ≤ (L^(-η/8))^N := pow_le_pow_left₀ (by positivity) hPrice N
    _ = L^((-η/8)*(N : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)

end QG.Scalar.Dynamics.Radiation
