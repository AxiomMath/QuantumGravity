import QG.Scalar.Measurements.Area.Modular.AreaWickColumnRows

/-! The bare literal vacuum-column price used by the first-order graph estimate. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private areaWick_thirdMoment_le areaWick_weighted_pairing from QG.Scalar.Measurements.Area.Modular.AreaWickScalarPrice
open private areaWick_bare_pair from QG.Scalar.Measurements.Area.Modular.AreaWickScaledAffine
open private frame_normAmp from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost

/-- The bare column has the same outgoing-kernel rate times the weighted
incident norm. The other two incident factors use only the ordinary norm
of the literal physical shift. -/
theorem areaWick_comoving_column_bare_bound {H : Hilbert} {c : Constants}
    (A : Shear c) (S : Sectors H) (B : WhiteBasis) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      X 2 f → normAmp (xWeight 2 f) ≤ M → normAmp f ≤ M →
      ‖areaComovingWeylDefect A S B L f‖ ≤ C * (Real.sqrt ((1 + Real.log L)^5) / L) := by
  obtain ⟨K, hK, hKernel⟩ := areaWick_actual_outgoing_halfEnergy A
  obtain ⟨J, hJ, hAffine⟩ := areaWick_actual_scaled_affine A
  obtain ⟨R, hR, hScalar⟩ := areaWick_scalar_half_shift_bound A
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let A₀ := 9 * n^2 * K * (4*M)^2
  let A₁ := 3 * n * (Real.sqrt J * (4*M) * (2*M))
  let A₂ := 4 * R * (2*M) * (2*M)^2
  let t := -1 / c.hbar
  refine ⟨1 + Real.sqrt (2 * A₀ + A₁^2 + A₂^2) * |t|, by positivity, ?_⟩
  intro L hL f hf hx hxN hfN
  have hL₀ := zero_lt_one.trans_le hL
  let d := shift (dilate L f)
  let u := dilate L⁻¹ (frameRep d)
  let U := dilationFrame hL₀
  let P := (A.form d).pullback U
  let e := U.symm d
  let Δ := Real.sqrt ((1 + Real.log L)^5) / L
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hΔ₂ : Δ^2 = (1 + Real.log L)^5 / L^2 := by
    dsimp only [Δ]
    rw [div_pow, Real.sq_sqrt (by positivity [Real.log_nonneg hL])]
  obtain ⟨hu, huN⟩ := areaWick_comoving_shift_weight hL₀ hf 2 hx
  have huN' : normAmp (xWeight 2 u) ≤ 2*M := huN.trans (by gcongr)
  have hdN : ‖d‖ ≤ 2*M := by
    have hd := shift_bound (dilate_valid hL₀ hf)
    have heq : normAmp (dilate L f) = normAmp f := by unfold normAmp; rw [dilate_pair hL₀]
    rw [heq] at hd
    exact hd.trans (by gcongr)
  have heN : normAmp (frameRep e) ≤ 2*M := by
    rw [frame_normAmp, show ‖e‖ = ‖d‖ from U.symm.norm_map d]
    exact hdN
  have huValid := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  have hIncident (a : Component) : (∫ k : Space3, (1 + ‖k‖)^3 * ‖u k a‖^2) ≤ (4*M)^2 := by
    refine (areaWick_thirdMoment_le huValid hu a).trans ?_
    apply pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg _))
    change 2 * normAmp (xWeight 2 u) ≤ 4*M
    exact (mul_le_mul_of_nonneg_left huN' (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  obtain ⟨F, hB, hF⟩ := hKernel hL d hu
  have hFm (a : Spins 3) : MemLp (F a) 2 volume := areaWick_bare_pair (hF a false).1
  have hFmass (a : Spins 3) : (∫ q : Space3 × Space3, ‖F a q‖^2) ≤ (K * Δ^2) * (4*M)^2 := by
    calc
      _ ≤ ∫ q : Space3 × Space3, ‖Real.sqrt (1 + ‖q.1‖) • F a q‖^2 := by
        refine integral_mono ((hFm a).integrable_norm_pow (by decide))
          ((hF a false).1.integrable_norm_pow (by decide)) fun q => ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity)]
        exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
      _ ≤ (K * (1 + Real.log L)^5 / L^2) * (∫ k : Space3,
          (1 + ‖k‖)^3 * ‖u k (a 0)‖^2) := (hF a false).2
      _ ≤ _ := by
        rw [hΔ₂, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hIncident _) (by positivity [Real.log_nonneg hL])
  have hBprice : (∑' ij : ℕ × ℕ, P.matrix B ij.1 ij.2^2) ≤ A₀ * Δ^2 := by
    have hRep (i j : ℕ) : P.matrix B i j = 3 * ∑ a : Spins 3,
        (∫ q, F a q * frameRep (B i) q.1 (a 1) * frameRep (B j) q.2 (a 2)).re :=
      hB (B i) (B j)
    calc
      _ ≤ 9 * n * ∑ a : Spins 3, ∫ q : Space3 × Space3, ‖F a q‖^2 :=
        (areaWick_pair_matrix_sq_sum B (P.matrix B) hFm hRep).2
      _ ≤ 9 * n * ∑ _ : Spins 3, (K * Δ^2) * (4*M)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hFmass a) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A₀, n]; ring
  obtain ⟨G, hLin, _, hG⟩ := hAffine hL d hu
  have hLprice : ‖P.L‖ ≤ A₁ * Δ := by
    apply ContinuousLinearMap.opNorm_le_bound _
    · positivity
    intro z
    have hGmass (a : Spins 3) :
        (∫ k : Space3, ‖Real.sqrt (1 + ‖k‖) • G a k‖^2) ≤
          (Real.sqrt J * Δ * (4*M) * (2*M))^2 := by
      calc
        _ ≤ J * (1 + Real.log L)^5 / L^2 * (∫ k : Space3, (1 + ‖k‖)^3 * ‖u k (a 0)‖^2) *
            (∫ k : Space3, ‖frameRep e k (a 2)‖^2) := (hG a).2
        _ ≤ J * (1 + Real.log L)^5 / L^2 * (4*M)^2 * (2*M)^2 := by
          have he := (component_sq_le (a 2) (frameRep_real e).1).trans
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) heN 2)
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hIncident _)
            (by positivity [Real.log_nonneg hL])) he (integral_nonneg fun _ => sq_nonneg _) (by positivity [Real.log_nonneg hL])
        _ = _ := by simp only [mul_pow, Real.sq_sqrt hJ.le, hΔ₂]; ring
    have hZ (a : Spins 3) : |(∫ k, G a k * frameRep z k (a 1)).re| ≤
        (Real.sqrt J * Δ * (4*M) * (2*M)) * ‖z‖ := by
      calc
        _ ≤ _ := areaWick_weighted_pairing (hG a).1 ((frameRep_real z).1.1 (a 1))
        _ ≤ _ := by
          gcongr
          · exact (Real.sqrt_le_sqrt (hGmass a)).trans_eq (Real.sqrt_sq (by positivity))
          · rw [← frame_normAmp z]
            exact (Real.sqrt_le_sqrt (component_sq_le _ (frameRep_real z).1)).trans_eq
              (Real.sqrt_sq (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs]
    have hP : P.L z = 3 * ∑ a : Spins 3, (∫ k, G a k * frameRep z k (a 1)).re := hLin z
    rw [hP, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    calc
      _ ≤ 3 * ∑ a : Spins 3, |(∫ k, G a k * frameRep z k (a 1)).re| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 3 * ∑ _ : Spins 3, (Real.sqrt J * Δ * (4*M) * (2*M)) * ‖z‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hZ a) (by norm_num)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A₁, n]; ring
  have hr : |P.r| ≤ A₂ * Δ := by
    have hb := hScalar hL d hu
    change |(A.form d).r / 4| ≤ R * _ / L * normAmp (xWeight 2 u) * ‖d‖^2 at hb
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hb
    have hh : R * Real.sqrt ((1 + Real.log L)^5) / L * normAmp (xWeight 2 u) * ‖d‖^2 ≤
        R * Δ * (2*M) * (2*M)^2 := by
      rw [mul_div_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left huN' (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hdN 2) (sq_nonneg _) (by positivity)
    change |(A.form d).r| ≤ _
    dsimp only [A₂]
    linarith [hb.trans hh]
  have hMom : P.moment B ≤ (2 * A₀ + A₁^2 + A₂^2) * Δ^2 := by
    have h₁ := pow_le_pow_left₀ P.L.opNorm_nonneg hLprice 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs, mul_pow] at h₂
    rw [mul_pow] at h₁
    unfold WickForm.moment
    linarith
  have hBare : ‖areaComovingWeylDefect A S B L f‖ =
      ‖P.action S B t S.vac - S.vac‖ := by
    have hVac : (S.scaling L).symm S.vac = S.vac := by
      simpa only [S.scaling_vac hL₀] using (S.scaling L).symm_apply_apply S.vac
    have hAct : (S.scaling L).symm ((A.form d).action S B t S.vac) = P.action S B t S.vac := by
      simpa only [S.scaling_vac hL₀, P, U] using
        WickForm.action_pullback_dilation S B hL₀ (A.form d) t S.vac
    unfold areaComovingWeylDefect
    rw [LinearIsometryEquiv.norm_map, Shear.W_apply, Shear.twist, ← map_sub,
      LinearIsometryEquiv.norm_map]
    change ‖(A.form d).action S B t S.vac - S.vac‖ = _
    calc
      _ = ‖(S.scaling L).symm ((A.form d).action S B t S.vac - S.vac)‖ :=
        ((S.scaling L).symm.norm_map _).symm
      _ = _ := by rw [map_sub, hAct, hVac]
  rw [hBare]
  calc
    _ ≤ Real.sqrt (P.moment B) * |t| := P.vac_bound S B t
    _ ≤ Real.sqrt ((2 * A₀ + A₁^2 + A₂^2) * Δ^2) * |t| :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMom) (abs_nonneg _)
    _ = (Real.sqrt (2 * A₀ + A₁^2 + A₂^2) * |t|) * Δ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hΔ

end QG.Scalar.Laboratory
