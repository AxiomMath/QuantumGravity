import QG.Scalar.Fields.Probes.Moments.ResponseLowBand

/-! The upper middle incident band of the physical response word. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem response_middleBand_norm {L : ℝ} (hL : 0 < L) {v z : x.H.E}
    (hLower : ∀ᵐ r ∂x.F.energy.law v, L ^ (9 / 10 : ℝ) ≤ r)
    (hz : Graph (x.F.energy.power (46 / 15)) v z) :
    ‖v‖ ≤ L ^ (-(69 / 25) : ℝ) * ‖z‖ := by
  have h := response_highBand_norm x.F.energy
    (Real.rpow_pos_of_pos hL (9 / 10 : ℝ)) (by norm_num : (0 : ℝ) ≤ 46 / 15) hLower hz
  rwa [← Real.rpow_mul hL.le, show (9 / 10 : ℝ) * -(46 / 15) = -(69 / 25) by norm_num] at h

/-- On `L^(9/10) ≤ E ≤ L`, an ordinary laboratory first-generator bound
gives the large-strength residual estimate at the endpoint graph order.
The zero-strength derivative in the subtraction is the same `D L`. -/
theorem response_middleBand_large_residual (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : ℝ → x.H.E → x.H.E) {L b q C : ℝ} (hL : 1 ≤ L) (hb : 1 / L ≤ |b|)
    (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hSlope : ∀ v y : x.H.E, v ∈ (x.F.energy.power (23 / 15)).domain →
      Graph (x.F.energy.power q) (x.F.scaling L v) y →
      ‖D L v‖ ≤ C * L ^ (3 / 2 : ℝ) * ‖y‖)
    {v z : x.H.E} (hBand : ∀ᵐ r ∂x.F.energy.law v, L ^ (9 / 10 : ℝ) ≤ r ∧ r ≤ L)
    (hz : Graph (x.F.energy.power (46 / 15)) v z) (a : x.H.E) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖⟪a, Canonical.residual w e s D L b v⟫_ℂ‖ ≤
      ‖a‖ * ((2 + C * 2 ^ q + ‖k‖) * L ^ (-(13 / 50) : ℝ) * ‖z‖) := by
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let O (t : ℝ) := quantumResponse w s L t v
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hAbs : 0 < |b| := (div_pos zero_lt_one hLp).trans_le hb
  have hb₀ := abs_pos.mp hAbs
  have hInv : |b|⁻¹ ≤ L := by
    simpa only [one_div, inv_inv] using inv_anti₀ (div_pos zero_lt_one hLp) hb
  have hInv₂ : (b ^ 2)⁻¹ ≤ L ^ (5 / 2 : ℝ) := by
    have hSq : (b ^ 2)⁻¹ ≤ L ^ 2 := by
      rw [← sq_abs b, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hAbs.le) hInv 2
    exact hSq.trans (by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hOne : (1 : ℝ) ≤ L ^ (5 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hvNorm := response_middleBand_norm hLp (hBand.mono fun _ h => h.1) hz
  have hvDom := powerDomainAnti (freeOrbit x.F c.quantum).positive
    (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15) hz.choose
  have hScale : x.F.energy.graphBound q (x.F.scaling L v) (2 ^ q * ‖v‖) := by
    have hUpper := hBand.mono fun _ h => h.2
    rw [hF] at hUpper ⊢
    exact response_lowBand_scaling c S hLp hq hUpper
  obtain ⟨y, hy, hyn⟩ := hScale
  have hD := (hSlope v y hvDom hy).trans (mul_le_mul_of_nonneg_left hyn (by positivity))
  have hVal : ‖O b - O 0‖ ≤ 2 * ‖v‖ := by
    simpa only [O, responseWord_norm, two_mul] using norm_sub_le (O b) (O 0)
  change ‖⟪a, (b ^ 2)⁻¹ • (O b - O 0 - b • D L v) - k • v⟫_ℂ‖ ≤ _
  rw [show (b ^ 2)⁻¹ • (O b - O 0 - b • D L v) =
      (b ^ 2)⁻¹ • (O b - O 0) - b⁻¹ • D L v by
    rw [smul_sub, smul_smul, show (b ^ 2)⁻¹ * b = b⁻¹ by field_simp]]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a))
  calc
    _ ≤ (‖(b ^ 2)⁻¹ • (O b - O 0)‖ + ‖b⁻¹ • D L v‖) + ‖k • v‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ L ^ (5 / 2 : ℝ) * (2 * ‖v‖) +
        L * (C * L ^ (3 / 2 : ℝ) * (2 ^ q * ‖v‖)) +
        L ^ (5 / 2 : ℝ) * (‖k‖ * ‖v‖) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (b ^ 2)⁻¹), abs_inv]
      exact add_le_add (add_le_add
        (mul_le_mul hInv₂ hVal (norm_nonneg _) (by positivity))
        (mul_le_mul hInv hD (norm_nonneg _) hLp.le))
        (le_mul_of_one_le_left (by positivity) hOne)
    _ = (2 + C * 2 ^ q + ‖k‖) * L ^ (5 / 2 : ℝ) * ‖v‖ := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hLp, Real.rpow_one]
      ring
    _ ≤ (2 + C * 2 ^ q + ‖k‖) * L ^ (5 / 2 : ℝ) * (L ^ (-(69 / 25) : ℝ) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hvNorm (by positivity)
    _ = _ := by
      rw [← mul_assoc, mul_assoc (2 + C * 2 ^ q + ‖k‖), ← Real.rpow_add hLp]
      norm_num [k, norm_div]

/-- At a strength below `1 / L`, use the centered second physical form
along the entire signed segment before dividing. The upper band cap is
needed when supplying the second form estimate. -/
theorem response_middleBand_small_residual (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b C : ℝ} (hL : 1 ≤ L) (hb : b ≠ 0)
    (hC : 0 ≤ C) (hD : SlopeAt w s L (D L)) (a : x.H.E) {v z : x.H.E}
    (hLower : ∀ᵐ r ∂x.F.energy.law v, L ^ (9 / 10 : ℝ) ≤ r)
    (hz : Graph (x.F.energy.power (46 / 15)) v z)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun r => ⟪a, quantumResponse w s L r v⟫_ℂ) (b * t))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y : ℂ,
      HasDerivAt (deriv (fun r => ⟪a, quantumResponse w s L r v⟫_ℂ)) y (b * t) ∧
      ‖y - (iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2) * (2 * ⟪a,v⟫_ℂ)‖ ≤
        C * L ^ (5 / 2 : ℝ) * ‖a‖ * ‖v‖) :
    ‖⟪a, Canonical.residual w e s D L b v⟫_ℂ‖ ≤
      C * L ^ (-(13 / 50) : ℝ) * ‖a‖ * ‖z‖ := by
  have hLp := zero_lt_one.trans_le hL
  have hvDom := powerDomainAnti (freeOrbit x.F c.quantum).positive
    (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15) hz.choose
  have hvNorm := response_middleBand_norm hLp hLower hz
  refine (response_residual_of_centered_second_form w e s D hb hD a v hvDom h₁ h₂).trans ?_
  calc
    _ ≤ C * L ^ (5 / 2 : ℝ) * ‖a‖ * (L ^ (-(69 / 25) : ℝ) * ‖z‖) :=
      mul_le_mul_of_nonneg_left hvNorm (by positivity)
    _ = _ := by
      rw [show C * L ^ (5 / 2 : ℝ) * ‖a‖ * (L ^ (-(69 / 25) : ℝ) * ‖z‖) =
          C * (L ^ (5 / 2 : ℝ) * L ^ (-(69 / 25) : ℝ)) * ‖a‖ * ‖z‖ by ring,
        ← Real.rpow_add hLp]
      norm_num

end QG.Scalar.Fields
