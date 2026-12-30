import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedParsevalGraph

/-! The first count tested against the square sum of the annihilation columns. -/

noncomputable section

open Filter QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Laboratory
open private cap_form_core lp_hasSum_norm_sq from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedParsevalGraph
open private ladder_iterated_core from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedParsevalCore

theorem stationCountDual {H : Hilbert} (S : Sectors H) {ι : Type}
    (B : HilbertBasis ι ℂ QG.Scalar.Laboratory.dialScreen)
    (L₀ : ∀ i, QG.Scalar.Laboratory.OneDateLadder S (QG.Scalar.Laboratory.oneDateCappedScreenProbe 0 1 (B i)))
    {v : H.E} {a : lp (fun _ : ι => H.E) 2} {b : ι → H.E}
    (hv : ∀ i, (L₀ i).graph v (a i) (b i)) {z y : H.E}
    (hz : Graph ((QG.Scalar.Laboratory.oneDateCappedJointSpectrum S 0 1).power 1) z y)
    (he : ⟪z,y-z⟫_ℂ = ⟪v,y-z⟫_ℂ) :
    (⟪v,y-z⟫_ℂ).re ≤ ‖a‖^2 := by
  have hh : (0:ℝ) ≤ 0 := le_rfl
  have hD : (1:ℝ) ≤ 1 := le_rfl
  obtain ⟨u,w,huw,hu,hw⟩ := (oneDateCapped_isGraphCore S hh hD).approximate hz
  choose l m ll ml lm mm hGraph using fun (n : ℕ) (i : ι) =>
    ladder_iterated_core S (oneDateCappedScreenProbe_valid 0 1 (B i)) (L₀ i) (huw n).1
  have hDiag (n : ℕ) : HasSum (fun i => ‖l n i‖^2) (⟪u n,w n-u n⟫_ℂ).re := by
    have hL (i : ι) := (hGraph n i).1
    have hSum := cap_form_core S B hh hD L₀ hL (huw n).1 (huw n).2 hL
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using Complex.hasSum_re hSum
  let C (n : ℕ) : lp (fun _ : ι => H.E) 2 :=
    ⟨l n, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (hDiag n).summable)⟩
  have hSquare (n : ℕ) : ‖C n‖^2 = (⟪u n,w n-u n⟫_ℂ).re :=
    (lp_hasSum_norm_sq (C n)).unique (hDiag n)
  have hCross (n : ℕ) : ⟪a,C n⟫_ℂ = ⟪v,w n-u n⟫_ℂ :=
    (lp.hasSum_inner a (C n)).unique
      (cap_form_core S B hh hD L₀ hv (huw n).1 (huw n).2 (fun i => (hGraph n i).1))
  have hBound (n : ℕ) : 2*(⟪v,w n-u n⟫_ℂ).re ≤ ‖a‖^2 + (⟪u n,w n-u n⟫_ℂ).re := by
    rw [← hCross n, ← hSquare n]
    have hInner := (Complex.re_le_norm ⟪a,C n⟫_ℂ).trans (norm_inner_le_norm a (C n))
    nlinarith only [hInner, sq_nonneg (‖a‖ - ‖C n‖)]
  have hCrossLim := (Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (hw.sub hu))
  have hDiagLim := (Complex.continuous_re.tendsto _).comp (hu.inner (𝕜 := ℂ) (hw.sub hu))
  have hLimit := le_of_tendsto_of_tendsto (hCrossLim.const_mul 2)
    ((tendsto_const_nhds (x := ‖a‖^2)).add hDiagLim) (Eventually.of_forall hBound)
  rw [he] at hLimit
  linarith only [hLimit]

end QG.Scalar.Measurements.Stations
