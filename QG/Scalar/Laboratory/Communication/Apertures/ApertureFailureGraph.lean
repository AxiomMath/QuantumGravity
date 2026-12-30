import QG.Scalar.Laboratory.Communication.Apertures.ApertureFailure
import QG.Scalar.Laboratory.Communication.Apertures.NumberField

/-! The radius tail of the aperture failure operator is controlled by the shifted number graph. -/

noncomputable section

open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Recognition Spectral
open private ApertureTransfer.weighted_radius_le from QG.Scalar.Laboratory.Communication.Apertures.ApertureTransfer
open private number_nonneg from QG.Scalar.Measurements.Area.Focusing.AreaSourceNumberForms

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}

private theorem aperture_label_norm_smul {f : Amp} (hf : Amplitude f) (s : ℂ) :
    normAmp (s • f) = ‖s‖ * normAmp f := by
  rw [← ampLp_norm (amplitude_smul s hf), ampLp_smul s hf, norm_smul, ampLp_norm hf]

private theorem aperture_axis_price {j d : ℕ} (Z : Aperture w j d) (i : Fin d) :
    (Amplitude (Z.modes.q i) ∧ normAmp (Z.modes.q i) ≤ 1) ∧
      (Amplitude (Z.modes.p i) ∧ normAmp (Z.modes.p i) ≤ 1) := by
  have hf : Amplitude (Z.f i) := (Z.finite.2 i).1.1
  have hSq : normAmp (Z.f i) ^ 2 = 1 := by
    have h := Z.basis i i
    rw [ite_eq_left rfl, pair_norm_sq hf] at h
    simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h
  have hNorm : normAmp (Z.f i) = 1 := by
    have h0 : 0 ≤ normAmp (Z.f i) := Real.sqrt_nonneg _
    exact le_antisymm (le_of_sq_le_sq (by simpa only [one_pow] using hSq.le) zero_le_one)
      (le_of_sq_le_sq (by simpa only [one_pow] using hSq.ge) h0)
  have hTwo : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  rw [(Z.axes i).1, (Z.axes i).2]
  refine ⟨⟨amplitude_smul _ hf, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [aperture_label_norm_smul hf, hNorm, mul_one, norm_div, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hNonneg]
    exact div_le_one_of_le₀ hTwo (zero_lt_one.trans_le hTwo).le
  · rw [← Complex.coe_smul]
    exact amplitude_smul _ hf
  · rw [← Complex.coe_smul, aperture_label_norm_smul hf, hNorm, mul_one,
      Complex.norm_real, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_nonneg hNonneg]
    exact inv_le_one_of_one_le₀ hTwo

/-- A uniform number-graph estimate for any factor of the physical aperture failure operator. -/
theorem aperture_failure_number_graph_price
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (w : Field x) :
    ∃ C > (0 : ℝ), ∀ (j d : ℕ) (Z : Aperture w j d) (K : Hilbert) (V : x.H.E →L[ℂ] K.E),
      (∀ u, ev u (apertureFailure Z) = ((‖V u‖ ^ 2 : ℝ) : ℂ)) →
      ∀ {v z : x.H.E}, Graph (x.F.number.power 1) v z →
        ‖V (x.J v)‖ ^ 2 ≤ ‖((1 : Op x.H) - Z.P) v‖ ^ 2 + C * d * ‖z‖ ^ 2 / Z.R ^ 2 := by
  obtain ⟨C, hC, hPrice⟩ := physical_field_number_graph_price a S b hx w
  refine ⟨1 + 2 * C ^ 2, by positivity, ?_⟩
  intro j d Z K V hV v z hz
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  rw [hF] at hz
  have hv : ‖v‖ ≤ ‖z‖ := by
    obtain ⟨v', hv', h⟩ := powerMono (number_nonneg (c := c) S) (zero_le_one : (0 : ℝ) ≤ 1) hz
    rw [powerZero] at hv'
    rwa [hv']
  have hAxis (f : Amp) (hf : Amplitude f) (hNorm : normAmp f ≤ 1) :
      ∃ y, Graph (w.Φ f).operator (x.J v) y ∧ ‖y‖ ≤ C * ‖z‖ := by
    obtain ⟨y, hy, h⟩ := hPrice hf hz
    refine ⟨y, hy, h.trans ?_⟩
    have hPriceNorm : C * normAmp f ≤ C := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hNorm hC.le
    exact mul_le_mul_of_nonneg_right hPriceNorm (norm_nonneg z)
  choose q hq hqNorm using fun i => hAxis (Z.modes.q i) (aperture_axis_price Z i).1.1
    (aperture_axis_price Z i).1.2
  choose p hp hpNorm using fun i => hAxis (Z.modes.p i) (aperture_axis_price Z i).2.1
    (aperture_axis_price Z i).2.2
  have hR : 0 < Z.R := zero_lt_one.trans_le Z.finite.1
  let M := Z.POVM.event () {z | Z.R ^ 2 < radiusSq z}
  have hTail : (ev (x.J v) (M.pull 1)).re ≤
      ((d : ℝ) * ‖v‖ ^ 2 + ∑ i, (‖q i‖ ^ 2 + ‖p i‖ ^ 2)) / Z.R ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← x.J.norm_map v]
    exact ApertureTransfer.weighted_radius_le Z (x.J v) q p hq hp
  have hSum : (∑ i, (‖q i‖ ^ 2 + ‖p i‖ ^ 2)) ≤ (d : ℝ) * (2 * (C * ‖z‖) ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin d, 2 * (C * ‖z‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [two_mul] using add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) (hqNorm i) 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hpNorm i) 2)
      _ = _ := by simp
  have hQuad := congrArg Complex.re ((hV (x.J v)).symm.trans (aperture_failure_ev Z v))
  rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at hQuad
  rw [hQuad]
  apply add_le_add_right
  refine hTail.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  calc
    _ ≤ (d : ℝ) * ‖z‖ ^ 2 + (d : ℝ) * (2 * (C * ‖z‖) ^ 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (Nat.cast_nonneg d)) hSum
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
