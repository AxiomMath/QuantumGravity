import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

/-! Weighted bounds for the linear contraction in the actual quadratic
    Weyl conjugation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private response_annular_budget_bounds from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private shift_support normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private undilated_configuration_support weighted_configuration_band
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

variable {c : Constants}

private theorem pullback_translated_drift (P : WickForm)
    (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (u : realFrameSpace) (t : ℝ) :
    ((P.pullback U).translated u).drift t = U.symm ((P.translated (U u)).drift t) := by
  let d : realFrameSpace := riesz ((P.pullback U).translated u).L
  let e : realFrameSpace := riesz (P.translated (U u)).L
  have hr : d = U.symm e := by
    apply ext_inner_right ℝ
    intro v
    calc
      _ = ((P.pullback U).translated u).L v := riesz_apply _ v
      _ = (P.translated (U u)).L (U v) := rfl
      _ = ⟪e, U v⟫_ℝ := (riesz_apply _ _).symm
      _ = ⟪U (U.symm e), U v⟫_ℝ :=
        congrArg (fun x : realFrameSpace => ⟪x, U v⟫_ℝ) (U.apply_symm_apply e).symm
      _ = _ := U.inner_map_map (U.symm e) v
  change (-t) • d = U.symm ((-t) • e)
  exact (congrArg ((-t) • ·) hr).trans (U.symm.map_smul (-t) e).symm

/-- The actual quadratic Weyl correction has uniform weighted Lebesgue L²
    cost for any white translation input, with a fixed logarithmic power
    and no restriction on the input's own support. -/
theorem response_large_annular_quadratic_weyl_correction
    (a : Shear c) (B : WhiteBasis) {f : Amp} (hf : Annular f) (m : ℕ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) (u : realFrameSpace) (t : ℝ),
      let Q := responseLargeKickQuadratic a hL f
      let w := weightAmp (labelWeight m) (configuration ((Q.translated u).drift t))
      Amplitude w ∧ normAmp w ≤ C * rareReturn_annularLog δ L ^ (m+6) * |t| * ‖u‖ := by
  obtain ⟨δ, M, hδ, hδM, hSupp⟩ := hf.2.2
  have hM : 0 ≤ M := (hδ.trans hδM).le
  obtain ⟨C, hC, hDrift⟩ := rareReturn_annular_drift a hδ hM
  let A := 2 + 2/δ + (4*Real.pi/3) + 2*(1+M)
  let K := 1 + 2 * normAmp f
  have hA : 0 < A := by dsimp [A]; positivity [Real.pi_pos]
  have hK : 0 < K := by dsimp [K, normAmp]; positivity
  refine ⟨δ, hδ, 6*C*K*(2*A)^(m+6), by positivity, ?_⟩
  intro L hL u t
  let U := dilationFrame hL
  let P := (a.form (shift (dilate L (L • f)))).quadraticPart
  let d := (P.translated (U u)).drift t
  let hlog := rareReturn_annularLog δ L
  let r := δ/(2*hlog)
  let R := 2*(1+M)*hlog
  have hH : 1 ≤ hlog := le_max_left _ _
  have hr : 0 < r := by dsimp [r]; positivity [zero_lt_one.trans_le hH]
  have hR : 0 ≤ R := by dsimp [R]; positivity [zero_lt_one.trans_le hH]
  let g := dilate L (L • f)
  have hg : Amplitude g := dilate_valid hL (line_valid hf.1 L)
  have hs := shift_support hg (by
    intro k hk
    have hz : f (L • k) = 0 := by
      apply hSupp
      rw [Set.mem_Icc, norm_smul, Real.norm_of_nonneg hL.le]
      intro hn
      exact hk ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hn.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using hn.2)⟩
    funext i
    simp [g, dilate, hz])
  have hNorm : ‖shift g‖ ≤ L*K := by
    have h := shift_bound hg
    have he : g = L • dilate L f := dilate_smul_amp L L f
    have hn : normAmp (L • dilate L f) = L * normAmp f := by
      simpa only [mul_one, abs_of_pos hL] using normAmp_strength hL hf.1 1
    rw [he, hn] at h
    rw [he]
    exact h.trans (by dsimp [K]; nlinarith)
  obtain ⟨hd, hdn⟩ := (hDrift hL (shift g) B hs t (U u)).2
  have he : r/L = δ/(2*L*hlog) := by dsimp [r]; rw [div_div]; ring_nf
  have hd' : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → frameRep d k = 0 := by
    simpa only [he, d, P, R, hlog] using hd
  obtain ⟨hW, hWn⟩ := weighted_configuration_band m hr hR (undilated_configuration_support hL hd')
  have hdEq : ((responseLargeKickQuadratic a hL f).translated u).drift t = U.symm d :=
    pullback_translated_drift P U u t
  have hU : ‖U u‖ = ‖u‖ := U.norm_map u
  have hD : ‖d‖ ≤ (6*C*K) * hlog^4 * |t| * ‖u‖ := by
    calc
      _ ≤ 6 * (C * hlog^4 / L) * |t| * ‖shift g‖ * ‖U u‖ := hdn
      _ ≤ 6 * (C * hlog^4 / L) * |t| * (L*K) * ‖U u‖ := by gcongr
      _ = _ := by rw [hU]; field_simp
  have hProd : (1+R)^m * (1+r^(-3/4 : ℝ)) * hlog^4 ≤ (2*A*hlog)^(m+6) := by
    refine le_trans ?_ (response_annular_budget_bounds hδ hM hH m).2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right hR) (Nat.le_succ m)) (by positivity))
      (by positivity)
  dsimp only
  rw [hdEq]
  refine ⟨hW, ?_⟩
  refine hWn.trans ?_
  rw [U.symm.norm_map]
  calc
    _ ≤ (1+R)^m * (1+r^(-3/4 : ℝ)) * ((6*C*K) * hlog^4 * |t| * ‖u‖) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ((1+R)^m * (1+r^(-3/4 : ℝ)) * hlog^4) * (6*C*K * |t| * ‖u‖) := by ring
    _ ≤ (2*A*hlog)^(m+6) * (6*C*K * |t| * ‖u‖) :=
      mul_le_mul_of_nonneg_right hProd (by positivity)
    _ = _ := by rw [mul_pow]; ring

end QG.Scalar.Fields
