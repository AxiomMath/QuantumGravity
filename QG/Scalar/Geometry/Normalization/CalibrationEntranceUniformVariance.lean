import QG.Scalar.Geometry.Normalization.CalibrationWickFluctuation
import QG.Scalar.Geometry.Normalization.CalibrationPhysicalBlank
import QG.Scalar.Geometry.Normalization.CalibrationPreparedVariance
import QG.Spectral.Comparison
import QG.Spectral.Translations

/-! The prepared zero-wait control has uniform entrance variance at any
chosen depth, with the original Gaussian and the physical shear. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Recognition Canonical.BH.Calibration PriorGaussian
open QG.Spectral (addSpectrum unitaryPhase)
open DifferenceProof

set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 768

open private part_pythagorean from QG.Scalar.Geometry.Normalization.RecenterBlank
open private blankDifference blankDifference_covariance
  from QG.Scalar.Geometry.Normalization.CalibrationPhysicalBlank

/-- The ordinary Gaussian quadratic form is bounded by the tangent
norms and the orthogonality of the original prior projection. -/
theorem prior_gaussian_quadratic_le (p : Prior) (n : ℕ) (S : Tangent) {B : ℝ}
    (hd : ∀ f, Amplitude f → normAmp (S.direct f) ≤ B * normAmp f)
    (hi : ∀ f, Amplitude f → normAmp (S.inverse f) ≤ B * normAmp f)
    {f : Amp} (hf : Amplitude f) :
    gaussian p n S f ≤ ((1 + B ^ 2) * B ^ 2) * normAmp f ^ 2 := by
  let z := S.direct f
  let q := z - part p n z
  have hz : Amplitude z := mapValid S.continuous.1 hf
  have hq : Amplitude q := amplitude_sub hz (part_amplitude p n)
  have hsplit : normAmp (part p n z) ^ 2 + normAmp q ^ 2 = normAmp z ^ 2 :=
    part_pythagorean p n hz
  have hd₂ : normAmp z ^ 2 ≤ B ^ 2 * normAmp f ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hd f hf) 2
  have hi₂ : normAmp (S.inverse q) ^ 2 ≤ B ^ 2 * normAmp q ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hi q hq) 2
  change normAmp (part p n z) ^ 2 + normAmp (S.inverse q) ^ 2 ≤ _
  nlinarith only [hd₂, hi₂, hsplit, sq_nonneg (normAmp (part p n z)), sq_nonneg (normAmp q),
    mul_le_mul_of_nonneg_left hd₂ (sq_nonneg B),
    mul_le_mul_of_nonneg_left
      (show normAmp q ^ 2 ≤ normAmp z ^ 2 by linarith only [hsplit, sq_nonneg (normAmp (part p n z))])
      (sq_nonneg B)]

private theorem whiteCovariance_le_of_gaussian {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) {L C : ℝ} (hL : 0 < L) (b : WhiteBasis)
    (hG : ∀ f, Amplitude f → gaussian p n S f ≤ C * normAmp f ^ 2)
    (k : ℕ) (z : Fin k → ℝ) :
    z ⬝ᵥ whiteCovariance D L b k *ᵥ z ≤ C * ∑ i, z i ^ 2 := by
  rw [← whiteCovariance_value D hL b z]
  refine (hG _ (dilate_valid (inv_pos.mpr hL) (config_valid _))).trans_eq ?_
  congr 1
  simp only [normAmp, dilate_pair (inv_pos.mpr hL), config_pair, Complex.ofReal_re,
    real_inner_self_eq_norm_sq, Real.sq_sqrt (sq_nonneg _)]
  rw [← real_inner_self_eq_norm_sq, assemble_square]

private theorem stateLaw_addSpectrum {H : Hilbert} (ρ : State H) (C : Spectrum H) (s : ℝ) :
    QG.Witness.stateLaw ρ (addSpectrum C s) =
      (QG.Witness.stateLaw ρ C).map (fun z => z + s) := by
  unfold QG.Witness.stateLaw
  have hq : Measurable (fun z : ℝ => z + s) := measurable_id.add_const s
  rw [Measure.map_sum hq.aemeasurable]
  rfl

private def scalarShiftStone {H : Hilbert} (C : Spectrum H) (s t : ℝ) : Unitary H H :=
  unitaryPhase (addSpectrum C s) (waveBB t) (by
    rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])

private theorem scalarShiftStone_apply {H : Hilbert} {C : Spectrum H} {W : ℝ → Unitary H H}
    (hW : Stone C W) (s t : ℝ) (v : H.E) :
    scalarShiftStone C s t v = wave t s • W t v := by
  have hq : Measurable (fun z : ℝ => z + s) := measurable_id.add_const _
  change (addSpectrum C s).bounded (wave t) v = _
  have h := DFunLike.congr_fun (marginalBounded C hq (waveBB t)) v
  change (addSpectrum C s).bounded (wave t) v = _ at h
  rw [h, hW.1]
  have he : wave t ∘ (fun z : ℝ => z + s) = wave t s • wave t := by
    funext z
    change wave t (z + s) = wave t s * wave t z
    rw [add_comm, calibration_wave_add]
  rw [he, bounded_smul C (waveBB t)]
  rfl

/-- The root variance of the physical law differs from the ordinary
one by the centered Wick column cost. Its scalar trace drift is removed
exactly on the same normal columns. -/
theorem calibration_centeredPhysical_fluctuation {c : Constants} {x : Realized c}
    {p : Prior} {n : ℕ} {S : Tangent}
    (w : Field x) (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b) (D : Difference p n S)
    (ρ : State x.H) {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C)
    (hG : ∀ f, Amplitude f → gaussian p n S f ≤ C * normAmp f ^ 2)
    (hρ : ∀ f, Amplitude f → ρ.read (unitaryOp (x.F.D (dilate L f))) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) :
    let μ := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
    |Real.sqrt (variance id μ) - Real.sqrt (gaussian p n S f)| ≤
      Real.sqrt (((-1 / c.hbar : ℝ) ^ 2) * wickFluctuationBudget (E.form (shift (dilate L f))) b C) := by
  intro μ
  let g := dilate L f
  let σ := calibrationTransport x.J ρ
  let d := shift g
  let r := -1 / c.hbar
  let m := r * wickTraceDrift D L (E.form d)
  let A := w.Φ g
  let W (t : ℝ) := w.W (t • g)
  let U (t : ℝ) := F.displacement (t • g)
  let V (t : ℝ) := (E.form (t • d)).action F b r
  let ν := QG.Witness.stateLaw ρ (w.freeΦ g)
  have hg := dilate_valid hL hf
  have hd : x.F.D = F.displacement := by unfold Realized.F; rw [hx]; rfl
  have hU : Stone (w.freeΦ g) U := by simpa only [U, ← hd] using w.ordinary g hg
  have hW : Stone A W := w.physical g hg
  have hW' : Stone (addSpectrum A (-m)) (scalarShiftStone A (-m)) :=
    stoneOfGroup _ (fun _ _ => rfl)
  have hρF (u : Amp) (hu : Amplitude u) :
      ρ.read (unitaryOp (F.displacement (dilate L u))) =
        Complex.exp (-(gaussian p n S u / 2 : ℝ) : ℂ) := by rw [← hd]; exact hρ u hu
  have hWU (t : ℝ) (z : x.H.E) : W t (x.J z) = x.J (U t (V t z)) := by
    have ht : Amplitude (t • g) := amplitude_smul (t : ℂ) hg
    dsimp only [W, U, V]
    have hshift : shift (t • g) = t • d := shift_smul t hg
    rw [Fields.field_action x E F b hx w ht, Shear.W_apply, hshift]
    rfl
  have hn : ν = gaussianReal 0 (gaussian p n S f).toNNReal :=
    ordinary_law_of_prior_characteristic w D ρ hL hρ hf
  have hG₀ : 0 ≤ gaussian p n S f := by unfold gaussian; positivity
  have hOrdLp : MemLp id 2 ν := by rw [hn]; exact memLp_id_gaussianReal 2
  have hOrd : ∫ z, z ^ 2 ∂ν = gaussian p n S f := by
    rw [hn]
    have he := variance_fun_id_gaussianReal (μ := 0) (v := (gaussian p n S f).toNNReal)
    have hm : AEMeasurable (fun u : ℝ => u) (gaussianReal 0 (gaussian p n S f).toNNReal) :=
      measurable_id.aemeasurable
    rw [variance_eq_integral hm, integral_id_gaussianReal, Real.coe_toNNReal _ hG₀] at he
    simpa only [sub_zero] using he
  obtain ⟨hPhysLp, hMean⟩ := calibration_centeredPhysicalMean w E F b hx D ρ hL hρ hf
  have hm : (∫ z, z ∂μ) = m := by
    refine hMean.trans ?_
    simp only [m, r, wickTraceDrift, d, g]
    ring
  have hShiftLp : MemLp id 2 (QG.Witness.stateLaw σ (addSpectrum A (-m))) := by
    rw [stateLaw_addSpectrum]
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
      (measurable_id.add_const (-m)).aemeasurable).mpr (hPhysLp.add (memLp_const _))
  have hShift : (∫ z, z ^ 2 ∂QG.Witness.stateLaw σ (addSpectrum A (-m))) = variance id μ := by
    have hs : Measurable (fun z : ℝ => z + -m) := measurable_id.add_const (-m)
    have hz : Measurable (fun z : ℝ => z ^ 2) := measurable_id.pow_const 2
    rw [stateLaw_addSpectrum, integral_map hs.aemeasurable hz.aestronglyMeasurable,
      variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hm, sub_eq_add_neg]
    rfl
  rw [← hOrd, ← hShift]
  refine state_stone_increment_compare ρ σ x.J (fun _ => rfl) (w.freeΦ g) (addSpectrum A (-m))
    U (scalarShiftStone A (-m)) hU hW' hOrdLp hShiftLp ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [continuous_abs.continuousAt (x := (0 : ℝ)).tendsto.eventually
      (gt_mem_nhds (show |(0 : ℝ)| < 1 from by norm_num))] with t ht
    exact ht.le
  filter_upwards [hsmall] with t ht
  simp_rw [scalarShiftStone_apply hW, hWU, ← map_smul x.J,
    x.J.symm_apply_apply, ← map_smul (U t), ← map_sub (U t), (U t).norm_map]
  exact white_prior_shear_fluctuation E F D ρ hL b hρF hC
    (whiteCovariance_le_of_gaussian D hL b hG) d r ht

private theorem wickFluctuationBudget_soft {c : Constants} (E : Shear c)
    (b : WhiteBasis) (p : Prior) {C : ℝ} (hC : 0 ≤ C) {f : Amp} (hf : Annular f) :
    Tendsto (fun L : ℝ => wickFluctuationBudget (E.form (shift (dilate L f))) b C)
      atTop (𝓝 0) := by
  let M := 1 + C + C ^ 2
  have hM : 0 ≤ M := by positivity
  have hlim := white_prior_soft_wickBudget E b (blankDifference p) hf
  simp_rw [blankDifference_covariance] at hlim
  apply squeeze_zero' (Eventually.of_forall fun L => ?_) (Eventually.of_forall fun L => ?_)
    (by simpa only [mul_zero] using hlim.const_mul M)
  · apply add_nonneg (add_nonneg _ (by positivity)) (sq_nonneg _)
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)
  · let P := E.form (shift (dilate L f))
    have hMat : 0 ≤ ∑' ij : ℕ × ℕ, P.matrix b ij.1 ij.2 ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    have h1 : 1 ≤ M := by dsimp only [M]; nlinarith only [hC, sq_nonneg C]
    have h2 : C ≤ M := by dsimp only [M]; nlinarith only [sq_nonneg C]
    have h3 : C ^ 2 ≤ M := by dsimp only [M]; linarith only [hC]
    change wickFluctuationBudget P b C ≤ M * wickSecondBudget P b 1
    simp only [wickFluctuationBudget, wickSecondBudget, one_pow, one_mul, sub_self,
      mul_zero, add_zero, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hMat),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖P.L‖), mul_le_mul_of_nonneg_right h1 (sq_nonneg P.r)]

/-- The prepared control at zero wait has a uniform variance estimate
on compact dates at every eventual depth chosen by the existing ladder.
It applies whenever the actual preparation is already certified there. -/
theorem calibration_entranceVariance_on_ladder {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} (p : Prior) (l : Ladder)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = E.boundary F b)
    (T : ∀ a n, Control p w A a n) {K : Set ℝ} (hK : IsCompact K)
    (hy : ∀ a ∈ K, Amplitude (toAmp units (A.y a)))
    (hv : ∀ a ∈ K, ∀ n, Amplitude (T a n).velocity)
    (hT : ∀ᶠ R in atTop, ∀ a ∈ K,
      let U := T a (l.index R)
      physical U R)
    {f : Amp} (hf : Annular f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ a ∈ K,
      |centred (controlLaw (T a (l.index R)) R a) f -
        gaussian p (l.index R) (A.tangent a p.date) f| ≤ ε := by
  obtain ⟨_, _, _, _, B, _, _, _, _, _, _, _, _, _, _, hMove⟩ :=
    A.moves (insert p.date K) (hK.insert _)
  let C := (1 + B ^ 2) * B ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let M := Real.sqrt (C * normAmp f ^ 2)
  let e := fun R => Real.sqrt (((-1 / c.hbar : ℝ) ^ 2) *
    wickFluctuationBudget (E.form (shift (dilate (length c R) f))) b C)
  have hℓ : Tendsto (length c) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have he₀ : Tendsto e atTop (𝓝 0) := by
    have h := ((wickFluctuationBudget_soft E b p hC hf).comp hℓ).const_mul ((-1 / c.hbar : ℝ) ^ 2)
    simp only [mul_zero] at h
    simpa only [e, Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp h
  have he : Tendsto (fun R => e R * (2 * M + e R)) atTop (𝓝 0) := by
    simpa only [zero_mul] using he₀.mul (he₀.const_add (2 * M))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT, he.eventually_lt_const hε] with R hR hTR heR a ha
  let n := l.index R
  let D := T a n
  let L := length c R
  let S := A.tangent a p.date
  let G := gaussian p n S f
  have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have hprep : prepared D D.diff D.mass D.velocity R := (hTR a ha).1
  obtain ⟨s, _, ρ, hρ, hlaw⟩ := calibration_prepared_unloadedLaw E F b hx D hR hprep hf.1
  let μ := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
  have hVar : centred (controlLaw D R a) f = variance id μ := by
    have h : centred (controlLaw D R a) f = variance id (controlLaw D R a f) := by
      rw [variance_eq_integral measurable_id.aemeasurable]
      rfl
    rw [h]
    unfold controlLaw
    rw [calibration_entranceLaw E F b hx D hR (hy a ha) (hv a ha n) hf.1,
      calibration_variance_translate, hlaw, calibration_variance_translate]
  have hTangent := ((hMove a (mem_insert_of_mem _ ha)).2.1 p.date (mem_insert _ _)).1
  have hGauss (u : Amp) (hu : Amplitude u) : gaussian p n S u ≤ C * normAmp u ^ 2 :=
    prior_gaussian_quadratic_le p n S
      (fun v hv => (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hTangent v hv))
      (fun v hv => (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (hTangent v hv)) hu
  have hStd := calibration_centeredPhysical_fluctuation w E F b hx D.diff ρ hL hC hGauss hρ hf.1
  change |Real.sqrt (variance id μ) - Real.sqrt G| ≤ e R at hStd
  have hRoot : Real.sqrt G ≤ M := Real.sqrt_le_sqrt (hGauss f hf.1)
  have hUpper : Real.sqrt (variance id μ) + Real.sqrt G ≤ 2 * M + e R := by
    have h := (le_abs_self _).trans hStd
    linarith only [h, hRoot]
  change |centred (controlLaw D R a) f - G| ≤ ε
  rw [hVar, ← Real.sq_sqrt (variance_nonneg _ _), ← Real.sq_sqrt (show 0 ≤ G by
      unfold G gaussian; positivity), sq_sub_sq, abs_mul, abs_of_nonneg
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact ((mul_le_mul hUpper hStd (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)).trans heR.le

end QG.Scalar.Geometry
