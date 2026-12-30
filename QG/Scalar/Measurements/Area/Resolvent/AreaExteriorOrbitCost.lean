import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

/-! Bare and half-energy prices of the literal exterior scalar orbit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open private areaOrbit_exterior_profile_envelope areaOrbit_band areaMonopoleLogitShift_support
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private LineData LineData.mk line_half_pairing from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-- Both Lebesgue momentum norms are bounded by the same exponential of
modular time. The undifferentiated reflected profile uses a single spatial
square-integrable envelope for all real times. -/
theorem areaExteriorMonopoleOrbit_cost (c : Constants) (H : Harmonics) (I : Band)
    {q : ℝ → ℝ} {R : ℝ} (hq : ContDiff ℝ 1 q) (hR : ∀ u, R < |u| → q u = 0) :
    ∃ C > 0, ∀ t, let f := areaExteriorMonopoleOrbit c H I q t
      normAmp f ≤ C * Real.exp (Real.pi * |t|) ∧
      normAmp (toEnergy c f) ≤ C * Real.exp (Real.pi * |t|) := by
  obtain ⟨E, hE, hBound⟩ := areaOrbit_exterior_profile_envelope (areaOrbit_band I) hq hR
  let A := Real.exp R / (I.B-I.A) * ∫ u, (deriv q u)^2
  let B := ∫ u, E u ^ 2
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (div_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (areaOrbit_band I).le))
      (integral_nonneg fun _ => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  let C := Real.sqrt A + Real.sqrt ((2*A+B)/c.hbar) + 1
  refine ⟨C, by dsimp [C]; positivity, fun t => ?_⟩
  let f := areaExteriorMonopoleOrbit c H I q t
  let g := areaReflectedLogitProfile I.A I.B (areaMonopoleLogitShift q t)
  let u := Real.exp (Real.pi * |t|)
  have hu : 1 ≤ u := Real.one_le_exp (by positivity [Real.pi_pos])
  have huEq : Real.exp (R+|2 * Real.pi * t|)/(I.B-I.A) * (∫ v, (deriv q v)^2) = A * u^2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), Real.exp_add]
    dsimp only [A, u]
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hg : ContDiff ℝ 1 g ∧ MemLp g 2 volume ∧ MemLp (deriv g) 2 volume ∧
      Integrable (deriv g) ∧ Tendsto g atTop (nhds 0) ∧ Tendsto g atBot (nhds 0) :=
    areaReflectedLogitProfile_lineData (areaOrbit_band I)
      (hq.comp (contDiff_id.add contDiff_const)) (areaMonopoleLogitShift_support hR t)
  have hLine : LineData g := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hg
    exact LineData.mk h₁ h₂ h₃ h₄ h₅ h₆
  have hEnergy : (pairAmp (toEnergy c f) (toEnergy c f)).re ≤ A * u^2 :=
    (areaExteriorMonopoleOrbit_domain c H I hq hR t).2.2.trans_eq huEq
  have hDeriv : (∫ r, (deriv g r)^2) ≤ 2 * A * u^2 := by
    change (pairAmp (toEnergy c (scalarMonopoleSignedAmp c H I g))
      (toEnergy c (scalarMonopoleSignedAmp c H I g))).re ≤ _ at hEnergy
    rw [scalarMonopoleSignedAmp_energy_eq c H I hg, Complex.ofReal_re] at hEnergy
    linarith only [hEnergy]
  have hL2 : (∫ r, (g r)^2) ≤ B := by
    apply integral_mono (memLp_two_iff_integrable_sq hg.2.1.aestronglyMeasurable |>.mp hg.2.1) hE
    intro r
    have hp := hBound t r
    change ‖g r‖ ≤ E r at hp
    rw [Real.norm_eq_abs] at hp
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hfBound : normAmp f ≤ Real.sqrt ((2*A+B)/c.hbar) * u := by
    unfold normAmp
    have hPrice₀ : 0 ≤ (2*A+B)/c.hbar := by positivity [c.quantum]
    rw [← Real.sqrt_sq (show 0 ≤ u by linarith), ← Real.sqrt_mul hPrice₀]
    apply Real.sqrt_le_sqrt
    change (pairAmp (scalarMonopoleSignedAmp c H I g) (scalarMonopoleSignedAmp c H I g)).re ≤ _
    rw [scalarMonopoleSignedAmp_gram c H I hg hg]
    simp only [modeFourierPair, scalarMonopole_at_mode, Complex.div_ofReal_re,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have hp := (Complex.re_le_norm _).trans (line_half_pairing hLine hLine).2
    change 2 * (∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * conj (transform1 g ξ) *
      transform1 g ξ).re / c.hbar ≤ _
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ c.quantum.le
    have hBu : B ≤ B * u^2 := le_mul_of_one_le_right hB (one_le_pow₀ hu)
    calc
      _ ≤ (∫ r, (deriv g r)^2) + ∫ r, (g r)^2 := by linarith only [hp]
      _ ≤ 2*A*u^2 + B := add_le_add hDeriv hL2
      _ ≤ (2*A+B)*u^2 := by linarith only [hBu]
  have heBound : normAmp (toEnergy c f) ≤ Real.sqrt A * u := by
    unfold normAmp
    rw [← Real.sqrt_sq (show 0 ≤ u by linarith), ← Real.sqrt_mul hA]
    exact Real.sqrt_le_sqrt hEnergy
  have hC₁ : Real.sqrt ((2*A+B)/c.hbar) ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg A]
  have hC₂ : Real.sqrt A ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg ((2*A+B)/c.hbar)]
  exact ⟨hfBound.trans (mul_le_mul_of_nonneg_right hC₁ (by linarith)),
    heBound.trans (mul_le_mul_of_nonneg_right hC₂ (by linarith))⟩

end QG.Scalar.Laboratory
