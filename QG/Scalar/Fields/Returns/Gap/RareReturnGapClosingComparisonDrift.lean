import QG.Scalar.Fields.Returns.Closing.RareReturnWickCubic

/-! Support and size of the bare closing displacement before identifying the physical centre. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private configuration_support normAmp_configuration from
  QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private normAmp_flight normAmp_strength from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-- Both transported quadratic drift labels lie in the enlarged annulus.
After the unitary inverse dilation and division by `L` the norm of their
sum grows at most as the fourth power of the annular logarithm. This is
the normalized label for the restored displacement at strength `L*b²`. -/
theorem rareReturn_closing_normalized_drift {c : Constants} (A : Shear c)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ (_B : WhiteBasis) (g q : Amp) (t τ N : ℝ), 0 ≤ N →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift g) k = 0) →
      (∀ᵐ k ∂volume, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → frameRep (shift q) k = 0) →
      ‖shift g‖ ≤ L*N → ‖shift q‖ ≤ L*N →
      let H := rareReturn_annularLog δ L
      let r := δ / (2*H)
      let R := 2*(1+M)*H
      let X := configuration ((A.form (shift q)).drift (-τ)) +
        freeFlight t (configuration ((A.form (shift g)).drift τ))
      let f := L⁻¹ • dilate L⁻¹ X
      Amplitude X ∧ Amplitude f ∧
        (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) ∧
        normAmp f ≤ C * H^4 * |τ| * N^2 := by
  obtain ⟨C, hC, hDrift⟩ := rareReturn_annular_drift A hδ hM
  refine ⟨6*C, by positivity, ?_⟩
  intro L hL B g q t τ N hN hg hq hNg hNq H r R X f
  let P := A.form (shift g)
  let Q := A.form (shift q)
  let a := configuration (Q.drift (-τ))
  let d := configuration (P.drift τ)
  let J := C * H^4 / L
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have ha : Amplitude a := config_valid _
  have hd : Amplitude d := config_valid _
  have hX : Amplitude X := amplitude_add ha (freeFlight_valid t hd)
  have hf : Amplitude f := line_valid (dilate_valid (inv_pos.mpr hL) hX) _
  obtain ⟨hgs, hgn⟩ := (hDrift hL (shift g) B hg τ 0).1
  obtain ⟨hqs, hqn⟩ := (hDrift hL (shift q) B hq (-τ) 0).1
  have hSupport : ∀ᵐ k ∂volume, ¬(r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → X k = 0 := by
    have hr : r/L = δ / (2*L*H) := by dsimp only [r]; ring
    filter_upwards [configuration_support (u := P.drift τ) hgs,
      configuration_support (u := Q.drift (-τ)) hqs] with k hD hA hk
    have hD' := hD (by simpa only [hr, R, H] using hk)
    have hA' := hA (by simpa only [hr, R, H] using hk)
    funext i
    change (configuration (Q.drift (-τ)) + freeFlight t (configuration (P.drift τ))) k i = 0
    simp [freeFlight, hD', hA']
  refine ⟨hX, hf, ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_smul
      (volume : Measure Space3) (inv_ne_zero hL.ne')).ae hSupport] with k hk hout
    have hn : ‖L⁻¹ • k‖ = ‖k‖ / L := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), div_eq_mul_inv, mul_comm]
    rw [hn, div_le_div_iff_of_pos_right hL, div_le_div_iff_of_pos_right hL] at hk
    have hzero := hk hout
    funext i
    simp [f, dilate, hzero]
  · have hnX : normAmp X ≤ 6 * J * |τ| * (L*N)^2 := by
      have hF := freeFlight_valid t hd
      have hAdd : normAmp X ≤ normAmp a + normAmp (freeFlight t d) := by
        change normAmp (a + freeFlight t d) ≤ _
        rw [← ampLp_norm hX, ampLp_add ha hF, ← ampLp_norm ha, ← ampLp_norm hF]
        exact norm_add_le _ _
      rw [normAmp_flight, show normAmp a = ‖Q.drift (-τ)‖ from normAmp_configuration _,
        show normAmp d = ‖P.drift τ‖ from normAmp_configuration _] at hAdd
      have hQg : ‖Q.drift (-τ)‖ ≤ 3 * J * |τ| * (L*N)^2 :=
        (by simpa only [Q, H, J, abs_neg] using hqn :
          ‖Q.drift (-τ)‖ ≤ 3 * J * |τ| * ‖shift q‖^2).trans (by gcongr)
      have hPg : ‖P.drift τ‖ ≤ 3 * J * |τ| * (L*N)^2 :=
        (by simpa only [P, H, J] using hgn :
          ‖P.drift τ‖ ≤ 3 * J * |τ| * ‖shift g‖^2).trans (by gcongr)
      exact hAdd.trans ((add_le_add hQg hPg).trans_eq (by ring))
    have hNorm : normAmp f = L⁻¹ * normAmp X := by
      simpa only [f, mul_one, abs_of_nonneg (inv_nonneg.mpr hL.le)] using
        normAmp_strength (inv_pos.mpr hL) hX 1
    rw [hNorm]
    refine (mul_le_mul_of_nonneg_left hnX (inv_nonneg.mpr hL.le)).trans_eq ?_
    dsimp only [J]
    field_simp [hL.ne']

end QG.Scalar.Fields
