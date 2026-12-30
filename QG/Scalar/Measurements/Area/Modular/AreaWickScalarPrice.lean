import QG.Scalar.Measurements.Area.Modular.AreaWickScaledAffine

/-! The scalar phase left by the exact Wick half shift. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private areaWick_label_thirdMoment from QG.Scalar.Measurements.Area.Modular.AreaWickScaledContraction

private theorem areaWick_thirdMoment_le {f : Amp} (hf : Amplitude f) (h₂ : X 2 f)
    (a : Component) :
    (∫ k : Space3, (1 + ‖k‖)^3 * ‖f k a‖^2) ≤ (2 * normAmp (xWeight 2 f))^2 := by
  calc
    _ ≤ ∫ k : Space3, 4 * ‖xWeight 2 f k a‖^2 := by
      refine integral_mono (areaWick_label_thirdMoment hf h₂ a)
        (((h₂.1 a).integrable_norm_pow (by decide)).const_mul 4) fun k => ?_
      have hb : 1 + ‖k‖^2 = bracket k ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have h₁ : (1 + ‖k‖)^3 ≤ (1 + ‖k‖)^4 :=
        pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by decide)
      have h₂' : (1 + ‖k‖)^2 ≤ 2 * (1 + ‖k‖^2) := by nlinarith [sq_nonneg (‖k‖ - 1)]
      have h₄ : (1 + ‖k‖)^4 ≤ 4 * (bracket k ^ 2)^2 := by
        simpa only [← pow_mul, mul_pow, hb, show (2 : ℝ)^2 = 4 by norm_num] using
          pow_le_pow_left₀ (sq_nonneg (1 + ‖k‖)) h₂' 2
      change _ ≤ 4 * ‖(bracket k ^ 2 : ℝ) • f k a‖^2
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₁.trans h₄) (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, mul_pow, show (2 : ℝ)^2 = 4 by norm_num]
      exact mul_le_mul_of_nonneg_left (component_sq_le a h₂) (by norm_num : (0 : ℝ) ≤ 4)

private theorem areaWick_weighted_pairing {g e : Space3 → ℂ}
    (hg : MemLp (fun k => Real.sqrt (1 + ‖k‖) • g k) 2 volume)
    (he : MemLp e 2 volume) :
    |(∫ k, g k * e k).re| ≤
      Real.sqrt (∫ k, ‖Real.sqrt (1 + ‖k‖) • g k‖^2) * Real.sqrt (∫ k, ‖e k‖^2) := by
  let w (k : Space3) := Real.sqrt (1 + ‖k‖)
  let E (k : Space3) := (w k)⁻¹ • e k
  have hw (k : Space3) : 1 ≤ w k := by
    dsimp only [w]
    exact (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg _))))
  have hwpos (k : Space3) : 0 < w k := zero_lt_one.trans_le (hw k)
  have hwm : Measurable w := by dsimp only [w]; fun_prop
  have hEm : AEStronglyMeasurable E volume := hwm.inv.aestronglyMeasurable.smul he.aestronglyMeasurable
  have hE (k : Space3) : ‖E k‖ ≤ ‖e k‖ := by
    rw [show E k = (w k)⁻¹ • e k from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hwpos k).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hw k))
  have hEI : MemLp E 2 volume := he.norm.mono' hEm (ae_of_all _ hE)
  have hEq (k : Space3) : g k * e k = (w k • g k) * E k := by
    simp only [E, Complex.real_smul, Complex.ofReal_inv]
    have hne : (w k : ℂ) ≠ 0 := by exact_mod_cast (hwpos k).ne'
    field_simp
  simp_rw [hEq]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  simp only [norm_mul]
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hg' : MemLp (fun k => ‖w k • g k‖) (ENNReal.ofReal (2 : ℝ)) volume := by
    rw [htwo]
    exact hg.norm
  have hE' : MemLp (fun k => ‖E k‖) (ENNReal.ofReal (2 : ℝ)) volume := by
    rw [htwo]
    exact hEI.norm
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun k => norm_nonneg (w k • g k))) (ae_of_all _ (fun k => norm_nonneg (E k)))
    hg' hE'
  refine (by simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using hHolder :
    (∫ k, ‖w k • g k‖ * ‖E k‖) ≤
      Real.sqrt (∫ k, ‖w k • g k‖^2) * Real.sqrt (∫ k, ‖E k‖^2)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact integral_mono (hEI.integrable_norm_pow (by decide))
    (he.integrable_norm_pow (by decide)) fun k => pow_le_pow_left₀ (norm_nonneg _) (hE k) 2

/-- The exact residual scalar after the half shift is bounded on the same
comoving label and two copies of the same physical shift. -/
theorem areaWick_scalar_half_shift_bound {c : Constants} (A : Shear c) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (d : realFrameSpace),
      let f := dilate L⁻¹ (frameRep d)
      X 2 f → |(A.form d).r / 4| ≤
        C * Real.sqrt ((1 + Real.log L)^5) / L * normAmp (xWeight 2 f) * ‖d‖^2 := by
  obtain ⟨D, hD, hAff⟩ := areaWick_actual_scaled_affine A
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨n * Real.sqrt D / 2, by positivity, ?_⟩
  intro L hL d
  dsimp only
  intro h₂
  let f := dilate L⁻¹ (frameRep d)
  have hLpos := zero_lt_one.trans_le hL
  let e := (dilationFrame hLpos).symm d
  let P := (A.form d).pullback (dilationFrame hLpos)
  obtain ⟨G, hLin, hScalar, hG⟩ := hAff hL d h₂
  have hE : normAmp (frameRep e) = ‖d‖ := (frame_normAmp e).trans ((dilationFrame hLpos).symm.norm_map d)
  let R := Real.sqrt D * Real.sqrt ((1 + Real.log L)^5) / L
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hR₂ : R^2 = D * (1 + Real.log L)^5 / L^2 := by
    dsimp only [R]
    rw [div_pow, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt (by positivity [Real.log_nonneg hL])]
  let M := normAmp (xWeight 2 f)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let z (a : Spins 3) := (∫ k, G a k * frameRep e k (a 1)).re
  have hz (a : Spins 3) : |z a| ≤ (R * (2 * M)) * ‖d‖^2 := by
    obtain ⟨hGm, hGn⟩ := hG a
    have he (b : Component) : (∫ l : Space3, ‖frameRep e l b‖^2) ≤ ‖d‖^2 := by
      rw [← hE]
      exact component_sq_le b (frameRep_real e).1
    have hW := areaWick_thirdMoment_le (dilate_valid (inv_pos.mpr hLpos) (frameRep_real d).1) h₂ (a 0)
    have hGn' : (∫ k, ‖Real.sqrt (1 + ‖k‖) • G a k‖^2) ≤ (R * (2 * M) * ‖d‖)^2 := by
      refine hGn.trans ?_
      rw [← hR₂, mul_pow, mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hW (sq_nonneg R)) (he (a 2))
        (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    calc
      _ ≤ _ := areaWick_weighted_pairing hGm ((frameRep_real e).1.1 (a 1))
      _ ≤ (R * (2 * M) * ‖d‖) * ‖d‖ := by
        gcongr
        · exact (Real.sqrt_le_sqrt hGn').trans_eq (Real.sqrt_sq (by positivity))
        · exact (Real.sqrt_le_sqrt (he (a 1))).trans_eq (Real.sqrt_sq (norm_nonneg _))
      _ = _ := by ring
  change |P.r / 4| ≤ _
  rw [hScalar, hLin e, show (3 * (∑ a : Spins 3, z a)) / 3 / 4 = (∑ a, z a) / 4 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hz i)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [n, R, M]
  ring

end QG.Scalar.Laboratory
