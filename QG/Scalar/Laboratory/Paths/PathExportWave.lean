import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial
import QG.Spectral.Interpolate

/-! Physical Fourier modes of the inverse-scale path meters on the cut form domain. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem waveWeight {L : ℝ} (hL : 1 ≤ L) (z : Label) (t : ℝ) :
    let g := (2 * Real.pi * t) • (L⁻¹ • dilate L (amplitude c.hbar z))
    Amplitude g ∧ Amplitude (weightAmp (labelWeight 3) g) ∧
      normAmp (weightAmp (labelWeight 3) g) ≤
        2 * Real.pi * normAmp (weightAmp (labelWeight 3) (amplitude c.hbar z)) * |t| := by
  have hL₀ := zero_lt_one.trans_le hL
  have hpow : L ^ (3 / 4 : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3 / 4 : ℝ) ≤ 1)
  intro g
  dsimp only [g]
  rw [smul_smul]
  obtain ⟨hg, hgW, hn⟩ :=
    Fields.response_scaled_label_weight (c := c) z hL₀ (2 * Real.pi * t * L⁻¹) 3
  refine ⟨hg, hgW, hn.trans ?_⟩
  rw [max_eq_left ((inv_le_one₀ hL₀).mpr hL), max_eq_right hL, one_pow, one_mul,
    abs_mul, abs_of_pos (inv_pos.mpr hL₀), abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  calc
    _ ≤ (2 * Real.pi * |t| * L⁻¹ * L) *
        normAmp (weightAmp (labelWeight 3) (amplitude c.hbar z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc _ L⁻¹ L, inv_mul_cancel₀ hL₀.ne']; ring

private theorem wavePolynomial {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (t : ℝ) (h : M ≤ N * |t|) :
    (1 + M) ^ 7 ≤ (1 + N) ^ 7 * (1 + |t| ^ 7) := by
  rcases le_total |t| 1 with ht | ht
  · have h' : M ≤ N := h.trans (mul_le_of_le_one_right hN ht)
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right h' 1) _).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have h' : 1 + M ≤ (1 + N) * |t| := by rw [add_mul, one_mul]; exact add_le_add ht h
  refine (pow_le_pow_left₀ (by positivity) h' _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

set_option maxHeartbeats 600000 in
/-- The literal physical probe at the Fourier frequency of the divided
meter acts on the shifted half-energy domain with one degree-seven price.
The price is independent of scale, including all real scales at least one. -/
theorem pathExport_wave_half (w : Field x) (S : Sectors x.H) (A : Shear c)
    (e : WhiteBasis) (hc : x.θ.boundary = A.boundary S e) (hs : x.F = S.fock c.hbar)
    (z : Label) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (t : ℝ) {v y : x.H.E},
      Graph (x.F.energy.power (1/2)) (x.J.symm v) y →
      let g := (2 * Real.pi * t) • (L⁻¹ • dilate L (amplitude c.hbar z))
      x.F.energy.graphBound (1/2) (x.J.symm (w.W g v)) (C * (1 + |t| ^ 7) * ‖y‖) := by
  obtain ⟨K, hK, hW⟩ := QG.Scalar.Integration.cutWeyl_powerPolynomial A S e 1
  let N := 2 * Real.pi * normAmp (weightAmp (labelWeight 3) (amplitude c.hbar z))
  have hN : 0 ≤ N := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  let C := 1 + K * (1 + N) ^ 7
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro L hL t v y hy g
  obtain ⟨hg, hgW, hn⟩ := waveWeight (c := c) hL z t
  let U := (A.W S e g).toLinearIsometry.toContinuousLinearMap
  let D := C * (1 + |t| ^ 7)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (by positivity))
  have hE := (S.energyScale c.quantum).nonnegative
  let E := (S.fock c.hbar).energy
  have hEnd (u p : x.H.E) (hp : Graph (E.power 1) u p) : E.graphBound 1 (U u) (D * ‖p‖) := by
    obtain ⟨q, hq, hqN⟩ := hW hg hgW (v := u) (w := p) (by simpa only [Nat.cast_one] using hp)
    rw [Nat.cast_one] at hq
    refine ⟨q, hq, hqN.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change K * (1 + normAmp (weightAmp (labelWeight 3) g)) ^ 7 ≤ D
    refine (mul_le_mul_of_nonneg_left (wavePolynomial (Real.sqrt_nonneg _) hN t hn) hK).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hAct : x.J.symm (w.W g v) = U (x.J.symm v) := by
    have h := Fields.field_action x A S e hc w hg (x.J.symm v)
    rw [x.J.apply_symm_apply] at h
    rw [h, x.J.symm_apply_apply]
    rfl
  rw [hs, hAct]
  rw [hs] at hy
  simpa only [one_mul] using powerGraphBoundInterpolate E E hE hE zero_le_one zero_le_one U
    (zero_le_one.trans hD) ((A.W S e g).toLinearIsometry.norm_toContinuousLinearMap_le.trans hD)
    hEnd (1/2) (by constructor <;> norm_num) (x.J.symm v) y (by simpa only [one_mul] using hy)

end QG.Scalar.Laboratory
