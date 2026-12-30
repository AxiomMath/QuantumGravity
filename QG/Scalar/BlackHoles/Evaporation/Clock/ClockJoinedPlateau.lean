import QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedJoin

/-! Passage from the dated-merge convolution estimate to the spectral
deficit measured by the original finite packed radial read. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Microscopic (openingWaveCombine scaledPackingTaper scaledPackingTaper_band)
open private scale from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperConvolution
open private lifted_action op_le_apply from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private norm_sq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private radialWindow from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPackedVectorRetention

namespace QG.Scalar.Evaporation.ClockJoinedPlateau

open ClockTaperConvolution ClockAngularFourierLp

variable {c : Constants} (x : Realized c) (H : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x H s

private abbrev Age (K : Hilbert) := Lp K.E 2 (volume : Measure ℝ)

/-- The actual age-dependent merge, before the final Fourier transform. -/
def joined (u : ℝ → (J).total.E) (t : ℝ) : x.H.E :=
  (J).mix (t - opens s) (u t)

private theorem joined_bound (u : ℝ → (J).total.E) (t : ℝ) :
    ‖joined x H s u t‖ ≤ ‖u t‖ :=
  op_le_apply _ ((J).Γ _).1 _

private theorem joined_measurable {u : ℝ → (J).total.E} (h : AEStronglyMeasurable u volume) :
    AEStronglyMeasurable (joined x H s u) volume := by
  exact lifted_action (T := fun v b => (J).mix b v)
    (fun _ => ContinuousLinearMap.continuous _)
    (fun v => (QG.Scalar.Microscopic.PhysicalOpeningContinuation.join_continuous x H s v).stronglyMeasurable)
    (measurable_id.sub measurable_const) h

private theorem joined_memLp (u : Age (J).total) : MemLp (joined x H s u) 2 volume :=
  (Lp.memLp u).norm.mono' (joined_measurable x H s (Lp.memLp u).aestronglyMeasurable)
    (ae_of_all _ (joined_bound x H s u))

def joinedLp (u : Age (J).total) : Age x.H :=
  (joined_memLp x H s u).toLp _

private theorem joinedLp_ae (u : Age (J).total) :
    joinedLp x H s u =ᵐ[volume] joined x H s u :=
  (joined_memLp x H s u).coeFn_toLp

private theorem joinedLp_integrable {u : Age (J).total} (hu : Integrable (⇑u)) :
    Integrable (⇑(joinedLp x H s u)) :=
  (hu.norm.mono' (joined_measurable x H s hu.aestronglyMeasurable)
    (ae_of_all _ (joined_bound x H s u))).congr (joinedLp_ae x H s u).symm

private theorem abs_smul_bound {K : Hilbert} (hs : 0 < reserve s) (v : Age K) (k : ℝ) :
    ‖(1 - scaledPackingTaper s k) • v k‖ ≤ ‖v k‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
    ((scaledPackingTaper_band s hs).2 k).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [((scaledPackingTaper_band s hs).2 k).1])

/-- The spectral power discarded by the actual smooth packing taper
is bounded by twice the product of the output norm and the linear
taper error. It is computed on the full Hilbert-valued section. -/
theorem spectral_deficit_le {K : Hilbert} (hs : 0 < reserve s) (v : Age K) :
    (∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖v k‖ ^ 2) ≤
      2 * Real.sqrt (∫ k, ‖(1 - scaledPackingTaper s k) • v k‖ ^ 2) *
        Real.sqrt (∫ k, ‖v k‖ ^ 2) := by
  have ht : Continuous (scaledPackingTaper s) := by
    have e : (Complex.re ∘ fun k => (scaledPackingTaper s k : ℂ)) = scaledPackingTaper s := by
      funext k
      simp
    rw [← e]
    exact Complex.continuous_re.comp ((scaledPackingTaper_band s hs).1.1 0).continuous
  have hm : AEStronglyMeasurable (fun k => (1 - scaledPackingTaper s k) • v k) volume :=
    (continuous_const.sub ht).aestronglyMeasurable.smul
      (Lp.memLp v).aestronglyMeasurable
  have hv := Lp.memLp v
  have hd := hv.norm.mono' hm (ae_of_all _ (abs_smul_bound s hs v))
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun k => (1 - scaledPackingTaper s k) • v k) (ENNReal.ofReal 2) volume by
      simpa using hd) (show MemLp (⇑v) (ENNReal.ofReal 2) volume by simpa using hv)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hc
  simp only [Real.rpow_two] at hc
  have hh : Integrable (fun k => ‖(1 - scaledPackingTaper s k) • v k‖ * ‖v k‖) := by
    refine (hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mono'
      (hd.aestronglyMeasurable.norm.mul hv.aestronglyMeasurable.norm) ?_
    exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), pow_two]
      exact mul_le_mul_of_nonneg_right (abs_smul_bound s hs v k) (norm_nonneg _)
  calc
    _ ≤ ∫ k, 2 * (‖(1 - scaledPackingTaper s k) • v k‖ * ‖v k‖) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun k => ?_) (hh.const_mul 2)
        (ae_of_all _ fun k => ?_)
      · exact mul_nonneg (sub_nonneg.mpr
          (pow_le_one₀ ((scaledPackingTaper_band s hs).2 k).1
            ((scaledPackingTaper_band s hs).2 k).2)) (sq_nonneg _)
      · let a := scaledPackingTaper s k
        have ha := (scaledPackingTaper_band s hs).2 k
        change (1 - a ^ 2) * ‖v k‖ ^ 2 ≤ 2 * (‖(1 - a) • v k‖ * ‖v k‖)
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha.2)]
        change (1 - a ^ 2) * ‖v k‖ ^ 2 ≤ 2 * ((1 - a) * ‖v k‖ * ‖v k‖)
        have h := mul_nonneg (sq_nonneg (1 - a)) (sq_nonneg ‖v k‖)
        nlinarith only [h]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by norm_num)


private theorem norm_taper_residual {K : Hilbert}
    {v C : Age K} (hC : ∀ᵐ k ∂volume, angular C k = scaledPackingTaper s k • angular v k) :
    ‖v - C‖ ^ 2 = ∫ k, ‖(1 - scaledPackingTaper s k) • angular v k‖ ^ 2 := by
  rw [← angular.norm_map (v - C), map_sub, norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (angular v) (angular C), hC] with k hk hm
  rw [hk, Pi.sub_apply, hm, sub_smul, one_smul]

/-- The literal pre-merge taper error and dated join commutator
control the post-merge linear taper error on the same age line.
The term with the pre-merge error allows approximate plateau support. -/
theorem output_taper_sq_le (hs : 0 < reserve s) {u : Age (J).total} (hu : Integrable (⇑u))
    {d : ℝ} (hd : 0 < d) (n : ℕ) {ε : ℝ}
    (hShort : ∀ᵐ δ ∂(volume.restrict {δ : ℝ | |δ| ≤ d}),
      (∫ t, ‖ClockTaperedJoin.shiftDifference x H s u (t,δ)‖ ^ 2) ≤ ε) :
    let A := (Real.sqrt scale)⁻¹ * ∫ t, ‖Driven.Bplus
      (fun ξ => (QG.Scalar.Microscopic.packingTaper ξ : ℂ)) t‖
    let B := (Real.sqrt scale)⁻¹ * ((d * reserve s)⁻¹ ^ n *
      ∫ t, |t| ^ n * ‖Driven.Bplus (fun ξ => (QG.Scalar.Microscopic.packingTaper ξ : ℂ)) t‖)
    let v := angular (joinedLp x H s u)
    (∫ k, ‖(1 - scaledPackingTaper s k) • v k‖ ^ 2) ≤ 2 *
      ((∫ k, ‖(1 - scaledPackingTaper s k) • angular u k‖ ^ 2) +
        A * (A * max 0 ε + B * (4 * ∫ t, ‖u t‖ ^ 2))) := by
  let w := joinedLp x H s u
  obtain ⟨C, hC, hCf⟩ := angular_convolution_ae hs u hu
  obtain ⟨D, hD, hDf⟩ := angular_convolution_ae hs w (joinedLp_integrable x H s hu)
  have hConv (t : ℝ) :
      (∫ δ, kernel s δ • w (t - δ)) =
        ∫ δ, kernel s δ • joined x H s u (t - δ) := by
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae
      (joinedLp_ae x H s u)] with δ hδ
    exact congrArg (kernel s δ • ·) hδ
  let shifted := joinedLp x H s C
  let e := D - shifted
  let b := u - C
  have hb : ∀ᵐ t ∂volume, b t = u t - C t := Lp.coeFn_sub u C
  have he : ∀ᵐ t ∂volume, e t =
      (∫ δ, kernel s δ • joined x H s u (t - δ)) -
        (J).mix (t - opens s) (∫ δ, kernel s δ • u (t - δ)) := by
    filter_upwards [Lp.coeFn_sub D shifted, hC, hD, joinedLp_ae x H s C] with t h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₃, hConv, h₄, joined, h₂]
  have hPoint : ∀ᵐ t ∂volume, ‖(w - D) t‖ ^ 2 ≤ 2 * (‖b t‖ ^ 2 + ‖e t‖ ^ 2) := by
    filter_upwards [Lp.coeFn_sub w D, joinedLp_ae x H s u, joinedLp_ae x H s C, hb,
      Lp.coeFn_sub D shifted] with t h₁ h₂ h₃ h₄ h₅
    have hsum : (w - D) t = joined x H s b t - e t := by
      rw [h₁, Pi.sub_apply, h₂, show e t = D t - shifted t from h₅]
      change _ = (J).mix (t - opens s) (b t) - _
      rw [h₄, map_sub, show shifted t = joined x H s C t from h₃]
      unfold joined
      abel
    rw [hsum]
    have hbound := (norm_sub_le (joined x H s b t) (e t)).trans
      (add_le_add (joined_bound x H s b t) (le_refl ‖e t‖))
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans (by
      nlinarith only [sq_nonneg (‖b t‖ - ‖e t‖)])
  have hI (v : Age x.H) : Integrable (fun t => ‖v t‖ ^ 2) :=
    (Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hIb := (Lp.memLp b).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hE := ClockTaperedJoin.taper_join_sq_le x H s hs (Lp.stronglyMeasurable u) hu
    (Lp.memLp u) hd n hShort
  have heBound : (∫ t, ‖e t‖ ^ 2) ≤ _ :=
    (integral_congr_ae (he.mono fun _ h => congrArg (fun v : x.H.E => ‖v‖ ^ 2) h)).trans_le hE
  have hDefect := integral_mono_ae (hI (w - D)) ((hIb.add (hI e)).const_mul 2) hPoint
  change (∫ t, ‖(w - D) t‖ ^ 2) ≤ (∫ t, 2 * (‖b t‖ ^ 2 + ‖e t‖ ^ 2)) at hDefect
  rw [integral_const_mul, integral_add hIb (hI e), ← norm_sq, ← norm_sq,
    norm_taper_residual s hDf, norm_taper_residual s hCf] at hDefect
  exact hDefect.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl heBound) (by norm_num))


private theorem joined_dist_sq_le (u ref : Age (J).total) :
    ‖joinedLp x H s u - joinedLp x H s ref‖ ^ 2 ≤ ‖u - ref‖ ^ 2 := by
  rw [norm_sq, norm_sq]
  refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    ((Lp.memLp _).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) ?_
  filter_upwards [Lp.coeFn_sub (joinedLp x H s u) (joinedLp x H s ref),
    joinedLp_ae x H s u, joinedLp_ae x H s ref, Lp.coeFn_sub u ref] with t h₁ h₂ h₃ h₄
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄, Pi.sub_apply, joined, joined, ← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (op_le_apply _ ((J).Γ _).1 _) 2

private theorem joinedLp_norm_le (u : Age (J).total) :
    ‖joinedLp x H s u‖ ≤ ‖u‖ := by
  have h : ‖joinedLp x H s u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq, norm_sq]
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((Lp.memLp _).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) ?_
    filter_upwards [joinedLp_ae x H s u] with t ht
    rw [ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (joined_bound x H s u t) 2
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (norm_nonneg _) h

/-- The original finite radial reconstruction of the merged section
pays the linear taper error and the distance to an age-supported
unmerged reference. This gives a read bound before any time prefix. -/
theorem finite_read_error
    (K : QG.Scalar.Microscopic.PackedRadialKeys s) (hs : 0 < reserve s)
    (u ref : Age (J).total)
    (hAge : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, ref t = 0) :
    let v := angular (joinedLp x H s u)
    (∫ k, ‖v k - ClockPackedVectorRetention.projected K v k‖ ^ 2) ≤
      12 * Real.sqrt (∫ k, ‖(1 - scaledPackingTaper s k) • v k‖ ^ 2) * ‖u‖ +
        4 * ‖u - ref‖ ^ 2 := by
  let v := angular (joinedLp x H s u)
  let z := angular (joinedLp x H s ref)
  have hz : ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ, angular.symm z t = 0 := by
    change ∀ᵐ t ∂volume.restrict (radialWindow s)ᶜ,
      angular.symm (angular (joinedLp x H s ref)) t = 0
    rw [LinearIsometryEquiv.symm_apply_apply]
    filter_upwards [ae_mono Measure.restrict_le_self (joinedLp_ae x H s ref), hAge] with t ht ht'
    rw [ht, joined, ht', map_zero]
  have ha := ClockAgeRetentionLp.age_tail_le hs (Lp.memLp v) z hz
  have hb := ClockTaperedRetention.read_error K hs (Lp.memLp v) EventuallyEq.rfl
  have hc := spectral_deficit_le s hs v
  have hNorm : Real.sqrt (∫ k, ‖v k‖ ^ 2) ≤ ‖u‖ := by
    rw [← norm_sq, Real.sqrt_sq (norm_nonneg _), show v = angular (joinedLp x H s u) from rfl,
      LinearIsometryEquiv.norm_map]
    exact joinedLp_norm_le x H s u
  have hd : (∫ k, (1 - scaledPackingTaper s k ^ 2) * ‖v k‖ ^ 2) ≤
      2 * Real.sqrt (∫ k, ‖(1 - scaledPackingTaper s k) • v k‖ ^ 2) * ‖u‖ :=
    hc.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))
  have he : (∫ k, ‖v k - z k‖ ^ 2) ≤ ‖u - ref‖ ^ 2 := by
    have e : (∫ k, ‖v k - z k‖ ^ 2) = ‖v - z‖ ^ 2 := by
      rw [norm_sq]
      exact integral_congr_ae ((Lp.coeFn_sub v z).mono fun k hk => by
        simpa only [Pi.sub_apply] using congrArg (fun v : x.H.E => ‖v‖ ^ 2) hk.symm)
    rw [e, show v - z = angular (joinedLp x H s u) - angular (joinedLp x H s ref) from rfl,
      ← map_sub, LinearIsometryEquiv.norm_map]
    exact joined_dist_sq_le x H s u ref
  dsimp only
  linarith only [ha, hb, hd, he]

end QG.Scalar.Evaporation.ClockJoinedPlateau
