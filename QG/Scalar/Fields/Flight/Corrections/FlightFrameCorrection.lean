import QG.Scalar.Geometry.Normalization.EpochProjection

/-! The symmetric antilinear correction on the weighted incident frame. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection

set_option autoImplicit false
set_option maxHeartbeats 2500000

private theorem frame_average_bound {K E : Type*} [NormedField K] [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace K E] (r : K) (hr : ‖r‖ = 1/4)
    {a b x y : E} {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖r • ((a + b) + Complex.I • (x + y))‖ ≤ R := by
  have hab := (norm_add_le a b).trans (add_le_add ha hb)
  have hxy := (norm_add_le x y).trans (add_le_add hx hy)
  have h := norm_add_le (a + b) (Complex.I • (x + y))
  rw [norm_smul, Complex.norm_I, one_mul] at h
  rw [norm_smul, hr]
  linarith [h.trans (add_le_add hab hxy)]

private theorem frame_point_smul (z : ℂ) {f : Amp} (hf : Amplitude f) :
    amplitudePoint (amplitude_smul z hf) = z • amplitudePoint hf :=
  Subtype.ext (ampLp_smul z hf)

private theorem frame_point_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    amplitudePoint (amplitude_add hf hg) = amplitudePoint hf + amplitudePoint hg :=
  Subtype.ext (ampLp_add hf hg)

/-- Symmetrizing a frame factor and taking its antilinear part preserves
the operator norm bound and every common weighted graph bound. -/
theorem flight_frame_correction (U V : amplitudeSpace →L[ℝ] amplitudeSpace)
    (hV : ∀ u v, (⟪U u,v⟫_ℂ).re = (⟪u,V v⟫_ℂ).re)
    {M : ℝ} (hU₀ : ‖U‖ ≤ M) (hV₀ : ‖V‖ ≤ M) :
    ∃ B : amplitudeSpace →L[ℝ] amplitudeSpace,
      (∀ u, B u = (1/4 : ℝ) • ((U u + V u) +
        Complex.I • (U (Complex.I • u) + V (Complex.I • u)))) ∧
      (∀ u v, (⟪u,B v⟫_ℂ).im = (⟪v,B u⟫_ℂ).im) ∧
      (∀ u, B (Complex.I • u) = -Complex.I • B u) ∧ ‖B‖ ≤ M ∧
      ∀ w : Space3 → ℝ,
        let bounded := fun (T : amplitudeSpace →L[ℝ] amplitudeSpace) =>
          ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
            amplitudePoint hg = T (amplitudePoint hf) → Amplitude (weightedAmp f w) →
            Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp (weightedAmp f w)
        bounded U → bounded V → bounded B := by
  let J := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
  let S := U + V
  let B : amplitudeSpace →L[ℝ] amplitudeSpace :=
    (1/4 : ℝ) • (S + J.comp (S.comp J))
  have hS (u : amplitudeSpace) : S u = U u + V u := rfl
  have hB (u : amplitudeSpace) : B u = (1/4 : ℝ) • (S u + Complex.I • S (Complex.I • u)) :=
    rfl
  have hre (u v : amplitudeSpace) : (⟪u,v⟫_ℂ).re = (⟪v,u⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ) u v
  have hU (u v : amplitudeSpace) : (⟪V u,v⟫_ℂ).re = (⟪u,U v⟫_ℂ).re :=
    (hre _ _).trans ((hV v u).symm.trans (hre _ _))
  have hSadj (u v : amplitudeSpace) : (⟪S u,v⟫_ℂ).re = (⟪u,S v⟫_ℂ).re := by
    simp only [hS, inner_add_left, inner_add_right, Complex.add_re, hV, hU]
    exact add_comm _ _
  have hcross (u v : amplitudeSpace) :
      (⟪u,S v⟫_ℂ).im = (⟪v,S (Complex.I • u)⟫_ℂ).re := by
    calc
      _ = (⟪Complex.I • u,S v⟫_ℂ).re := by
        rw [inner_smul_left (𝕜 := ℂ) u (S v) Complex.I, Complex.conj_I, neg_mul,
          Complex.neg_re, Complex.I_mul_re, neg_neg]
      _ = (⟪S (Complex.I • u),v⟫_ℂ).re := (hSadj _ _).symm
      _ = _ := hre _ _
  have hscaled (u v : amplitudeSpace) (r : ℝ) :
      (⟪u,r • v⟫_ℂ).im = r * (⟪u,v⟫_ℂ).im := by
    rw [inner_smul_right_eq_smul (𝕜 := ℂ) u v r, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hrot (u v : amplitudeSpace) :
      (⟪u,Complex.I • v⟫_ℂ).im = (⟪u,v⟫_ℂ).re := by
    rw [inner_smul_right (𝕜 := ℂ) u v Complex.I, Complex.I_mul_im]
  have hI (u : amplitudeSpace) : Complex.I • (Complex.I • u) = -u := by
    rw [smul_smul, ← pow_two, Complex.I_sq, neg_one_smul]
  have hr : ‖(1/4 : ℝ)‖ = 1/4 := by norm_num [Real.norm_eq_abs]
  refine ⟨B, fun u => hB u, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [hB, hscaled, inner_add_right, Complex.add_im, hrot]
    rw [hcross u v, hcross v u, add_comm]
  · intro u
    have ha : S (Complex.I • u) + Complex.I • S (Complex.I • (Complex.I • u)) =
        (-Complex.I) • (S u + Complex.I • S (Complex.I • u)) := by
      rw [hI, map_neg, smul_neg]
      calc
        _ = -(Complex.I • (S u + Complex.I • S (Complex.I • u))) := by
          rw [smul_add Complex.I (S u) (Complex.I • S (Complex.I • u)), hI, neg_add_rev, neg_neg]
        _ = _ := (neg_smul Complex.I (S u + Complex.I • S (Complex.I • u))).symm
    rw [hB (Complex.I • u), hB u, ha]
    exact smul_comm (1/4 : ℝ) (-Complex.I) _
  · apply B.opNorm_le_bound ((norm_nonneg U).trans hU₀)
    intro u
    have hUb (v : amplitudeSpace) : ‖U v‖ ≤ M * ‖v‖ :=
      (U.le_opNorm v).trans (mul_le_mul_of_nonneg_right hU₀ (norm_nonneg v))
    have hVb (v : amplitudeSpace) : ‖V v‖ ≤ M * ‖v‖ :=
      (V.le_opNorm v).trans (mul_le_mul_of_nonneg_right hV₀ (norm_nonneg v))
    have hIn : ‖Complex.I • u‖ = ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have huI := hUb (Complex.I • u)
    have hvI := hVb (Complex.I • u)
    rw [hIn] at huI hvI
    rw [hB, hS, hS]
    exact frame_average_bound (E := amplitudeSpace) (1/4 : ℝ) hr (hUb u) (hVb u) huI hvI
  · intro w
    dsimp only
    intro hUW hVW f g hf hg hgf hwf
    have hwsmul (z : ℂ) (a : Amp) : weightedAmp (z • a) w = z • weightedAmp a w := by
      funext k
      exact smul_comm (w k) z (a k)
    have hwadd (a b : Amp) : weightedAmp (a + b) w = weightedAmp a w + weightedAmp b w := by
      funext k
      exact smul_add (w k) (a k) (b k)
    have hfI := amplitude_smul Complex.I hf
    have hwfI : Amplitude (weightedAmp (Complex.I • f) w) := by
      rw [hwsmul]
      exact amplitude_smul _ hwf
    have hnfI : normAmp (weightedAmp (Complex.I • f) w) = normAmp (weightedAmp f w) := by
      rw [hwsmul, ← ampLp_norm (amplitude_smul _ hwf), ampLp_smul _ hwf,
        norm_smul, Complex.norm_I, one_mul, ampLp_norm hwf]
    obtain ⟨a, ha, hap⟩ := point_repr (U (amplitudePoint hf))
    obtain ⟨b, hb, hbp⟩ := point_repr (V (amplitudePoint hf))
    obtain ⟨x, hx, hxp⟩ := point_repr (U (amplitudePoint hfI))
    obtain ⟨y, hy, hyp⟩ := point_repr (V (amplitudePoint hfI))
    obtain ⟨hwa, hna⟩ := hUW hf ha hap hwf
    obtain ⟨hwb, hnb⟩ := hVW hf hb hbp hwf
    obtain ⟨hwx, hnx⟩ := hUW hfI hx hxp hwfI
    obtain ⟨hwy, hny⟩ := hVW hfI hy hyp hwfI
    rw [hnfI] at hnx hny
    let r : ℂ := ((1/4 : ℝ) : ℂ)
    let output : Amp := r • ((a + b) + Complex.I • (x + y))
    have hab := amplitude_add ha hb
    have hxy := amplitude_add hx hy
    have hout : Amplitude output :=
      amplitude_smul r (amplitude_add hab (amplitude_smul Complex.I hxy))
    have houtp : amplitudePoint hout = B (amplitudePoint hf) := by
      rw [frame_point_smul r (amplitude_add hab (amplitude_smul Complex.I hxy)),
        frame_point_add hab (amplitude_smul Complex.I hxy), frame_point_add ha hb,
        frame_point_smul Complex.I hxy, frame_point_add hx hy, hap, hbp, hxp, hyp,
        frame_point_smul Complex.I hf, hB, hS, hS]
      exact algebraMap_smul ℂ (1/4 : ℝ)
        ((U (amplitudePoint hf) + V (amplitudePoint hf)) +
          Complex.I • (U (Complex.I • amplitudePoint hf) + V (Complex.I • amplitudePoint hf)))
    have hLp : ampLp output = ampLp g :=
      congrArg Subtype.val (houtp.trans hgf.symm)
    have hae : output =ᵐ[volume] g := (frameRep_ampLp hout).symm.trans (by
      rw [hLp]
      exact frameRep_ampLp hg)
    have hwae : weightedAmp output w =ᵐ[volume] weightedAmp g w := by
      filter_upwards [hae] with k hk
      simp only [weightedAmp, hk]
    have hweighted : weightedAmp output w =
        r • ((weightedAmp a w + weightedAmp b w) +
          Complex.I • (weightedAmp x w + weightedAmp y w)) := by
      simp only [output, hwsmul, hwadd]
    have hwab := amplitude_add hwa hwb
    have hwxy := amplitude_add hwx hwy
    have hwsum := amplitude_add hwab (amplitude_smul Complex.I hwxy)
    have hwout : Amplitude (weightedAmp output w) := by
      rw [hweighted]
      exact amplitude_smul r hwsum
    have hwg : Amplitude (weightedAmp g w) := by
      refine ⟨fun i => (hwout.1 i).ae_eq (hwae.fun_comp fun z => z i), ?_⟩
      filter_upwards [hwout.2, hwae] with k hk he using he ▸ hk
    refine ⟨hwg, ?_⟩
    rw [← ampLp_norm hwg, ← ampLp_congr hwout hwg hwae, hweighted, ampLp_smul r hwsum,
      ampLp_add hwab (amplitude_smul Complex.I hwxy), ampLp_add hwa hwb,
      ampLp_smul Complex.I hwxy, ampLp_add hwx hwy]
    have hrc : ‖r‖ = 1/4 := (Complex.norm_real (1/4 : ℝ)).trans hr
    exact frame_average_bound (E := RealFrameAmbient) r hrc
      ((ampLp_norm hwa).trans_le hna) ((ampLp_norm hwb).trans_le hnb)
      ((ampLp_norm hwx).trans_le hnx) ((ampLp_norm hwy).trans_le hny)

end QG.Scalar.Fields
