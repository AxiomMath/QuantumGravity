import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerCentre

/-! Uniform laboratory balls for the dilated centres of the moving orbit. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields
open private softLabel_unscaled softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem movingOrbit_lab_weight (c : Constants) (M : ℕ → ℝ) (n : ℕ)
    {L : ℝ} (hL : 1 ≤ L) {y : Amp} (hy : PulseCentre c L M y) :
    let g := dilate L (L • toAmp c y)
    Amplitude (weightAmp (softConcentrationWeight c n) g) ∧
      normAmp (weightAmp (softConcentrationWeight c n) g) ≤ (2 : ℝ)^n * Real.sqrt (|M n|) := by
  intro g
  let w := softConcentrationWeight c n
  let w' (k : Space3) := w (L • k)
  let f := toAmp c y
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 hL₀
  have hg : Amplitude g := dilate_valid hL₀ (line_valid hy.amplitude L)
  obtain ⟨hw, hN⟩ := softLabel_unscaled c hy.smooth n
  have hEq : weightAmp w' g = L • dilate L (weightAmp w f) := by
    funext k i
    simp only [w', g, f, weightAmp, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hw' : Amplitude (weightAmp w' g) := by
    rw [hEq]
    exact line_valid (dilate_valid hL₀ hw) L
  have hm : Measurable w := by
    change Measurable (fun k : Space3 => (1 + ‖k‖)^n * Real.sqrt (c.hbar * ‖k‖))
    fun_prop
  have hRatio (k : Space3) : |w k| ≤ (Real.sqrt L)⁻¹ * |w' k| := by
    have hk : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL₀.le]
    have hS : Real.sqrt (c.hbar * (L * ‖k‖)) =
        Real.sqrt L * Real.sqrt (c.hbar * ‖k‖) := by
      rw [mul_left_comm c.hbar L, Real.sqrt_mul hL₀.le]
    have hPow : (1 + ‖k‖)^n ≤ (1 + L * ‖k‖)^n :=
      pow_le_pow_left₀ (by positivity)
        (by linarith [le_mul_of_one_le_left (norm_nonneg k) hL]) _
    rw [abs_of_nonneg (by dsimp only [w, softConcentrationWeight]; positivity),
      abs_of_nonneg (by dsimp only [w', w, softConcentrationWeight]; positivity)]
    dsimp only [w, w', softConcentrationWeight]
    rw [hk, hS, show (Real.sqrt L)⁻¹ * ((1+L*‖k‖)^n *
        (Real.sqrt L * Real.sqrt (c.hbar*‖k‖))) =
        (1+L*‖k‖)^n * Real.sqrt (c.hbar*‖k‖) by field_simp]
    exact mul_le_mul_of_nonneg_right hPow (Real.sqrt_nonneg _)
  obtain ⟨hgW, hgN⟩ := weightAmp_budget hg hm hw' (inv_nonneg.mpr hs.le) hRatio
  have hN' : normAmp (weightAmp w' g) = L * normAmp (weightAmp w f) := by
    rw [hEq, normAmp_real_smul _ (dilate_valid hL₀ hw), abs_of_pos hL₀]
    simp only [normAmp, dilate_pair hL₀, w, f]
  have hSmall : Real.sqrt L * xNorm n y ≤ Real.sqrt (|M n|) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hL₀.le]
    exact (hy.small n).trans (le_abs_self _)
  refine ⟨hgW, hgN.trans ?_⟩
  rw [hN', ← mul_assoc, show (Real.sqrt L)⁻¹ * L = Real.sqrt L by
    calc
      _ = (Real.sqrt L)⁻¹ * (Real.sqrt L * Real.sqrt L) :=
        congrArg _ (Real.mul_self_sqrt hL₀.le).symm
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]]
  calc
    _ ≤ Real.sqrt L * ((2 : ℝ)^n * xNorm n y) := mul_le_mul_of_nonneg_left hN hs.le
    _ = (2 : ℝ)^n * (Real.sqrt L * xNorm n y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSmall (by positivity)

private theorem movingOrbit_lab_energy (c : Constants) (M : ℕ → ℝ)
    {L : ℝ} (hL : 1 ≤ L) {y : Amp} (hy : PulseCentre c L M y) :
    let g := dilate L (L • toAmp c y)
    (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ |M 0| := by
  intro g
  let f := toAmp c y
  let w (k : Space3) := c.hbar * ‖k‖
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hScale (k : Space3) : w (L • k) = L * w k := by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg hL₀.le]
    ring
  have hW : weightAmp w g = dilate L (weightAmp w f) := by
    funext k i
    simp only [weightAmp, g, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul, hScale,
      Complex.ofReal_mul, f]
    ring
  have hPair : (pairAmp f (weightAmp w f)).re = normAmp y^2 := by
    have h := softLabel_size c hy.smooth (L := 1) zero_le_one
    simp only [one_smul, one_pow, one_mul] at h
    exact add_left_cancel h
  change (pairAmp g (weightAmp w g)).re ≤ _
  have hg : g = (L : ℂ) • dilate L f := by
    change dilate L (L • f) = _
    rw [← Complex.coe_smul, dilate_smul_amp]
  rw [hW, hg,
    pair_smul_left, Complex.conj_ofReal, dilate_pair hL₀, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hPair]
  have h := hy.small 0
  rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at h
  exact h.trans (le_abs_self _)

/-- Both laboratory displacement orientations preserve a graph ball of
fixed size for each family of pulse centres. -/
private theorem movingOrbit_pulse_displacement (S : Sectors H) (c : Constants)
    (M : ℕ → ℝ) (N : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {y : Amp}, PulseCentre c L M y →
      ∀ {v : H.E} {B : ℝ}, ‖v‖ ≤ B → (S.fock c.hbar).energy.graphBound N v B →
        let D := S.displacement (dilate L (L • toAmp c y))
        (S.fock c.hbar).energy.graphBound N (D v) (K*B) ∧
        (S.fock c.hbar).energy.graphBound N (D.symm v) (K*B) := by
  let n := N+2
  let R := 1 + |M 0| + ((2 : ℝ)^n)^2 * |M n|
  have hR : 1 ≤ R :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨K, hK, hBall⟩ := softBall_displacement (c := c) S N
  refine ⟨K * R^N, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hR), ?_⟩
  intro L hL y hy v B hv hTop D
  have hL₀ := zero_lt_one.trans_le hL
  let g := dilate L (L • toAmp c y)
  have hg : Amplitude g := dilate_valid hL₀ (line_valid hy.amplitude L)
  have hEnergy : 1 + (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re ≤ R :=
    (add_le_add (le_refl 1) (movingOrbit_lab_energy c M hL hy)).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨hgW, hgN⟩ := movingOrbit_lab_weight c M n hL hy
  have hWeight : normAmp (weightAmp (softConcentrationWeight c n) g) ≤ Real.sqrt R := by
    apply hgN.trans
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨z, hz, hzN⟩ := hTop
  have hB : 0 ≤ B := (norm_nonneg v).trans hv
  have hOut := hBall hR hg hEnergy hgW hWeight hv
    ⟨z, hz, hzN.trans (le_mul_of_one_le_right hB (one_le_pow₀ hR))⟩
  rw [show K * R^N * B = K * B * R^N by ring]
  exact hOut

end QG.Scalar.Dynamics.Radiation
