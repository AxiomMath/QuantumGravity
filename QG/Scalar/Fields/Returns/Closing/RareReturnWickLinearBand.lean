import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinear
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDrift

/-! Weighted graph estimates for a displacement localized to a momentum annulus. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private affinePart affine_action riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

private theorem configuration_support {r R : ℝ} {u : realFrameSpace}
    (hu : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep u k = 0) :
    ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → configuration u k = 0 := by
  filter_upwards [hu] with k hk h
  funext i
  simp [configuration, undoScalar, hk h]

private theorem normAmp_configuration (u : realFrameSpace) : normAmp (configuration u) = ‖u‖ := by
  rw [normAmp, config_pair, Complex.ofReal_re, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

private theorem weighted_configuration_band (m : ℕ) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    {u : realFrameSpace} (hu : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep u k = 0) :
    let D := (1+R)^m * (1 + r ^ (-3/4 : ℝ))
    Amplitude (weightAmp (labelWeight m) (configuration u)) ∧
      normAmp (weightAmp (labelWeight m) (configuration u)) ≤ D * ‖u‖ := by
  let D := (1+R)^m * (1 + r ^ (-3/4 : ℝ))
  let f := configuration u
  let g := weightAmp (labelWeight m) f
  let F := (D : ℂ) • f
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hf : Amplitude f := config_valid u
  have hF : Amplitude F := amplitude_smul _ hf
  have hW (k : Space3) (hk : r ≤ ‖k‖ ∧ ‖k‖ ≤ R) : labelWeight m k ≤ D := by
    dsimp only [labelWeight, D]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) m)
      (add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hk.1 (by norm_num)) 1)
      (by positivity) (by positivity)
  have hBound : ∀ᵐ k ∂volume, ∀ i, ‖g k i‖ ≤ ‖F k i‖ := by
    filter_upwards [configuration_support hu] with k hk i
    by_cases h : r ≤ ‖k‖ ∧ ‖k‖ ≤ R
    · change ‖(labelWeight m k : ℂ) • f k i‖ ≤ ‖(D : ℂ) • f k i‖
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by dsimp [labelWeight]; positivity), Real.norm_of_nonneg hD]
      exact mul_le_mul_of_nonneg_right (hW k h) (norm_nonneg _)
    · have hh : f k = 0 := hk h
      simp [g, F, weightAmp, hh]
  have hg : Amplitude g := by
    refine ⟨fun i => (hF.1 i).mono ?_ (hBound.mono fun k hk => hk i), ?_⟩
    · exact (LabelBounds.measurable_labelWeight m).complex_ofReal.aestronglyMeasurable.smul
        (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (labelWeight m k : ℂ) hk
  refine ⟨hg, ?_⟩
  have hMono : normAmp g ≤ normAmp F := by
    unfold normAmp pairAmp
    rw [← RCLike.re_eq_complex_re,
      ← integral_re (amplitude_integrable hg hg), ← integral_re (amplitude_integrable hF hF)]
    apply Real.sqrt_le_sqrt
    apply integral_mono_ae (amplitude_integrable hg hg).re (amplitude_integrable hF hF).re
    filter_upwards [hBound] with k hk
    simp only [RCLike.re_eq_complex_re, Complex.re_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_comm (conj _) _, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using pow_le_pow_left₀ (norm_nonneg _) (hk i) 2
  refine hMono.trans_eq ?_
  rw [← ampLp_norm hF, ampLp_smul _ hf, norm_smul, Complex.norm_real, Real.norm_of_nonneg hD,
    ampLp_norm hf, normAmp_configuration]

private theorem undilated_configuration_support {L r R : ℝ} (hL : 0 < L) {u : realFrameSpace}
    (hu : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep u k = 0) :
    ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → frameRep ((dilationFrame hL).symm u) k = 0 := by
  let U := dilationFrame hL
  let v := U.symm u
  have hRep := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_rep hL v)
  rw [show dilationFrame hL v = u from U.apply_symm_apply u,
    show dilate L⁻¹ (dilate L (frameRep v)) = frameRep v by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (frameRep v)] at hRep
  filter_upwards [hRep, (Measure.quasiMeasurePreserving_smul
    (volume : Measure Space3) (inv_ne_zero hL.ne')).ae hu] with k hk hz h
  rw [← hk]
  have hn : ‖L⁻¹ • k‖ = ‖k‖ / L := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), div_eq_mul_inv, mul_comm]
  rw [hn, div_le_div_iff_of_pos_right hL, div_le_div_iff_of_pos_right hL] at hz
  funext i
  simp [dilate, hz h]

/-- The displacement of a white label in a physical annulus costs the
size of that label times the signed strength in the comoving energy graph.
The input may be any vector on the specified maximal graph. -/
theorem rareReturn_annular_comoving_displacement {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (_B : WhiteBasis) {L r R : ℝ}
      (_hL : 0 < L) (_hr : 0 < r) (_hR : 0 ≤ R) (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0) →
      ∀ (m : ℕ) (t : ℝ) {v u : H.E},
        Graph ((S.fock h).energy.power ((m+1 : ℕ) : ℝ)) v u →
        let K := C m * ((1+R)^(m+1) * (1 + r ^ (-3/4 : ℝ))) * ‖d‖
        (S.fock h).energy.graphBound m
          ((S.scaling L).symm (S.M (t • d) (S.scaling L v)) - v)
          (|t| * Real.exp (K * |t|) * K * ‖u‖) := by
  obtain ⟨C, hC, hControl⟩ := WickForm.linear_graphControl S hh
  refine ⟨C, hC, ?_⟩
  intro B L r R hL hr hR d hd m t v u hv
  let U := dilationFrame hL
  let z := U.symm d
  let P := affinePart ((InnerProductSpace.toDual ℝ realFrameSpace) (-z)) 0
  have hP : P.drift 1 = z := by
    have hz : (riesz P.L : realFrameSpace) = -z := by
      apply ext_inner_right ℝ
      intro x
      exact riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) x
    calc
      P.drift 1 = (-1 : ℝ) • (-z) :=
        congrArg ((-1 : ℝ) • ·) hz
      _ = z := (neg_one_smul ℝ (-z)).trans (neg_neg z)
  have hSupport := undilated_configuration_support hL hd
  have hCosts (n : ℕ) := weighted_configuration_band (n+1) hr hR hSupport
  have hG := hControl B P rfl rfl (fun n => by rw [hP]; exact (hCosts n).1)
  have hAct : P.action S B t v = S.M (t • z) v := by
    have ha : P.action S B t v = Recognition.wave t 0 • S.M (P.drift t) v :=
      affine_action S B _ 0 t v
    have hD : P.drift t = t • P.drift 1 := by
      simp only [WickForm.drift, smul_smul, mul_neg, mul_one]
    rw [ha, hD, hP]
    simp only [Recognition.wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hCov : (S.scaling L).symm (S.M (t • d) (S.scaling L v)) = S.M (t • z) v := by
    have hz : U (t • z) = t • d := by rw [map_smul, U.apply_symm_apply]
    rw [← hz, ← S.scaling_M hL (t • z) v, LinearIsometryEquiv.symm_apply_apply]
  let K := C m * ((1+R)^(m+1) * (1 + r ^ (-3/4 : ℝ))) * ‖d‖
  let A := C m * normAmp (weightAmp (labelWeight (m+1)) (configuration (P.drift 1)))
  have hAK : A ≤ K := by
    have h := (hCosts m).2
    rw [show ‖(dilationFrame hL).symm d‖ = ‖d‖ from U.symm.norm_map d] at h
    dsimp only [A, K]
    rw [hP]
    exact (mul_le_mul_of_nonneg_left h (hC m).le).trans_eq (by ring)
  obtain ⟨w, hw, hn⟩ := hG.action_sub_bound (S.energyScale hh).nonnegative m t hv
  refine ⟨w, ?_, ?_⟩
  · simpa only [hAct, hCov] using hw
  · have hexp : Real.exp (A * |t|) ≤ Real.exp (K * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hAK (abs_nonneg t))
    have hA : 0 ≤ A := hG.nonneg m
    exact hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg _)) hAK hA
        (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))) (norm_nonneg _))

end QG.Scalar.Fields
