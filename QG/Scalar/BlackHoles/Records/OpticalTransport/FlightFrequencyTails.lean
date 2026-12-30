import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalWeightedLeakage

/-! Rapid rejected-frequency tails on the actual driven guide packet. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open Canonical.BH.Driven (Refinement)

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

/-- Exact spectral (L^1) scaling of the original outgoing packet.
Its launch date and the phase at the current date cost no norm. -/
theorem packet_integral_norm (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    (∫ p, ‖packet L u q p‖) = Real.sqrt (gap d R) * ∫ y, |L.packet y| := by
  let G := gap d R
  let p := price t u
  let g := fun y => |L.packet y|
  have hG : 0 < G := div_pos d.positive.2.1 hR
  have he (k : ℝ) : ‖packet L u q k‖ = g ((k - p) / G) / Real.sqrt G := by
    simp only [packet, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, cis,
      Complex.norm_exp_I_mul_ofReal, mul_one, abs_of_nonneg (Real.sqrt_nonneg _), g, p, G]
  simp_rw [he]
  rw [integral_div, integral_sub_right_eq_self (fun k => g (k / G)) p, Measure.integral_comp_div,
    abs_of_pos hG, smul_eq_mul]
  change G * (∫ y, g y) / Real.sqrt G = Real.sqrt G * ∫ y, g y
  have h := (Real.sqrt_pos.mpr hG).ne'
  calc
    _ = (Real.sqrt G * Real.sqrt G) * (∫ y, g y) / Real.sqrt G := by
      rw [Real.mul_self_sqrt hG.le]
    _ = _ := by field_simp [h]

private theorem packet_shape_integral_abs_le (L : Route t) : (∫ y, |L.packet y|) ≤ 1 := by
  let I := Icc (-(1 : ℝ) / 2) (1 / 2)
  have hI : MeasurableSet I := measurableSet_Icc
  have hz (y : ℝ) (hy : y ∉ I) : L.packet y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy (Ioo_subset_Icc_self (L.shape.2.1 h))
  have h₁ : IntegrableOn (fun y => |L.packet y|) I := ((L.shape.1.1 0).continuous.abs).integrableOn_Icc
  have h₂ : IntegrableOn (fun y => (L.packet y)^2) I := ((L.shape.1.1 0).continuous.pow 2).integrableOn_Icc
  have h₃ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := continuous_const.integrableOn_Icc
  have hd : (∫ y in I, (L.packet y)^2) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hz y hy]), L.shape.1.2.2.1]
  have hvol : (∫ _ : ℝ in I, (1 : ℝ)) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    change (volume (Icc (-(1 : ℝ) / 2) (1 / 2))).toReal = 1
    rw [Real.volume_Icc]
    norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hz y hy]) (s := I)]
  have h := integral_mono (h₁.const_mul (2 : ℝ)) (h₃.add h₂) (fun y => by
    change 2 * |L.packet y| ≤ 1 + (L.packet y)^2
    nlinarith [sq_nonneg (|L.packet y| - 1), sq_abs (L.packet y)])
  rw [integral_const_mul] at h
  have he : (∫ y in I, ((fun _ : ℝ => (1 : ℝ)) + fun y => (L.packet y)^2) y) = 1 + 1 := by
    change (∫ y in I, 1 + (L.packet y)^2) = _
    rw [integral_add h₃ h₂, hvol, hd]
  rw [he] at h
  linarith

/-- All frequency graphs of the rejected spectrum of the actual moving
guide packet have arbitrarily small squared norm. The coefficient is
uniform in the calendar, all ports, all dates, and the aperture rank. -/
theorem eventually_drivenFlight_frequency_tails_signed (d : Mesh) (U : Refinement) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q b : ℝ), |b| ≤ B * R →
          let g := opticalRejectedSpectrum L.slit b (packet L u q) s
          Integrable (fun p => ‖g p‖ ^ 2) ∧ (∫ p, ‖g p‖ ^ 2) ≤ C * R ^ (-M) := by
  obtain ⟨C, hC, h⟩ := eventually_opticalRejectedSpectrum_le d B M s
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop d.δ] with R h hRδ
  intro F s₀ t hR hgap optics hmass
  let L := drivenRoute t U hR optics
  dsimp only
  intro u q b hb
  obtain ⟨hi, hp⟩ := h hR hgap b hb (packet L u q) (packet_positiveBand L hR u q)
    (drivenPacket_frequency_support L hR u q)
  have hg : gap d R ≤ 1 := (div_le_one hR).mpr hRδ
  have hL1 : (∫ p, ‖packet L u q p‖) ≤ 1 := by
    rw [packet_integral_norm L hR u q]
    calc
      _ ≤ Real.sqrt (gap d R) * 1 :=
        mul_le_mul_of_nonneg_left (packet_shape_integral_abs_le L) (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [mul_one, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hg
  refine ⟨hi, hp.trans ?_⟩
  have hsq := pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hL1 2
  simpa only [one_pow, mul_one] using
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hC (Real.rpow_nonneg hR.le _))

/-- The signed estimate on the actual mean along the flight. -/
theorem eventually_drivenFlight_frequency_tails (d : Mesh) (U : Refinement) (B M : ℝ) (s : ℕ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀)
        (hR : 0 < R) (hgap : gap d R ≤ bandwidth R)
        (optics : Optics (drivenAperture d hR hgap)), massLevel d R s₀ ≤ B * R →
        let L := drivenRoute t U hR optics
        ∀ (u : t.Port) (q : ℝ),
          let g := opticalRejectedSpectrum L.slit (L.m q) (packet L u q) s
          Integrable (fun p => ‖g p‖ ^ 2) ∧ (∫ p, ‖g p‖ ^ 2) ≤ C * R ^ (-M) := by
  obtain ⟨C, hC, h⟩ := eventually_drivenFlight_frequency_tails_signed d U B M s
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with R h
  intro F s₀ t hR hgap optics hmass
  let L := drivenRoute t U hR optics
  dsimp only
  intro u q
  have hm := (delayedEnergy_law t U hR).2.2 q
  have hb : |L.m q| ≤ B * R := by
    change |delayedEnergy t U q| ≤ _
    rw [abs_of_nonneg hm.1]
    exact hm.2.trans hmass
  exact h t hR hgap optics hmass u q (L.m q) hb

end QG.Scalar.Records
