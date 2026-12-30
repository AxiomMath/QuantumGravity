import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickGradient
import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation
import QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand

/-! Cartesian pair costs and Riesz labels for the literal receipt packets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.ReceiptWickModeCosts

open ScalarModel ScalarModel.BH ScalarModel.BH.Body ScalarModel.Null Boson Boson.Removal QG.Scalar.Fields
open private physicalLength_pos from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFrame
open private packet_quadrature_shift_mem from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining
open private hitsAnnulus measurable_hitsAnnulus ratio_bound frame_normAmp
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private weighted_configuration_band undilated_configuration_support
  from QG.Scalar.Fields.Returns.Closing.RareReturnWickLinearBand
open private riesz riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

set_option maxHeartbeats 900000

variable {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}

/-- The two literal quadratures used for the receipt white span. -/
def quadrature (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (j : Fin L.count × Bool) : Amp :=
  if j.2 then Complex.I • L.packet c H j.1 else L.packet c H j.1

theorem quadrature_valid (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) : Amplitude (quadrature L c H j) := by
  unfold quadrature
  split
  · exact amplitude_smul _ (ReceiptFrame.packet_valid L c H hR j.1)
  · exact ReceiptFrame.packet_valid L c H hR j.1

theorem quadrature_shift_mem (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    shift (quadrature L c H j) ∈ ReceiptWhiteProjection.whiteSpan L c H hR :=
  packet_quadrature_shift_mem L H hR j

private theorem quadrature_zero_outside (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) (k : Space3)
    (hk : ¬((s.edges (L.address j.1).1).A / length c R ≤ ‖k‖ ∧
      ‖k‖ ≤ (s.edges (L.address j.1).1).B / length c R)) : quadrature L c H j k = 0 := by
  let scale := length c R
  let I := s.edges (L.address j.1).1
  let G := s.g (L.address j.1).1
  have hScale : 0 < scale := physicalLength_pos c hR
  have hnorm : ‖scale • k‖ = scale * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hScale.le]
  have hAB : I.A ≠ I.B := by
    have hw := I.inside.1
    unfold Band.A Band.B
    linarith
  have hnot : ‖scale • k‖ ∉ tsupport G.g := by
    intro h
    have hI : ‖scale • k‖ ∈ Set.Icc I.A I.B := by
      have he := (s.supports (L.address j.1).1).1 h
      rwa [Band.range, closure_Ioo hAB] at he
    rw [hnorm, mul_comm scale] at hI
    exact hk ⟨(div_le_iff₀ hScale).mpr hI.1, (le_div_iff₀ hScale).mpr hI.2⟩
  have hg : G.g ‖scale • k‖ = 0 := image_eq_zero_of_notMem_tsupport hnot
  have hp : L.packet c H j.1 k = 0 := by
    funext i
    change (scale ^ (3/2 : ℝ) : ℝ) * mode H (s.tags (L.address j.1).1)
      (bandWave G (L.address j.1).2) (scale • k) i = 0
    simp [mode, bandWave, hg]
  unfold quadrature
  split <;> simp [hp]

/-- Both white shifts vanish outside the closed physical momentum annulus
given by the registered band edges divided by `length c R`. -/
theorem packet_shift_support (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) :
    ∀ᵐ k ∂volume, ¬((s.edges (L.address j.1).1).A / length c R ≤ ‖k‖ ∧
      ‖k‖ ≤ (s.edges (L.address j.1).1).B / length c R) →
      frameRep (shift (quadrature L c H j)) k = 0 := by
  filter_upwards [shift_rep (quadrature_valid L c H hR j)] with k hk hOutside
  have hp := quadrature_zero_outside L c H hR j k hOutside
  have hn := quadrature_zero_outside L c H hR j (-k) (by simpa only [norm_neg] using hOutside)
  rw [hk]
  funext i
  by_cases hi : i = sc <;> simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hp, hn, hi]

/-- Literal packet white shifts obey the same norm bound for either quadrature. -/
theorem packet_shift_norm (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) : ‖shift (quadrature L c H j)‖ ≤ 2 := by
  let p := L.packet c H j.1
  have hp : pairAmp p p = 1 := by
    simpa only [p, ite_true] using ReceiptFrame.packet_pair L c H hR j.1 j.1
  have hq : pairAmp (quadrature L c H j) (quadrature L c H j) = 1 := by
    unfold quadrature
    change pairAmp (if j.2 then Complex.I • p else p) (if j.2 then Complex.I • p else p) = 1
    split
    · rw [pair_smul_left, pair_smul_right, hp]
      simp
    · exact hp
  have h := shift_bound (quadrature_valid L c H hR j)
  simpa only [normAmp, hq, Complex.one_re, Real.sqrt_one, mul_one] using h

theorem packet_shift_support_of_band (L : Catch s R T a₀ a₁) (c : Constants) (H : Harmonics)
    (hR : 0 < R) (j : Fin L.count × Bool) {δ M : ℝ}
    (hδ : δ ≤ (s.edges (L.address j.1).1).A) (hM : (s.edges (L.address j.1).1).B ≤ M) :
    ∀ᵐ k ∂volume, ¬(δ / length c R ≤ ‖k‖ ∧ ‖k‖ ≤ M / length c R) →
      frameRep (shift (quadrature L c H j)) k = 0 := by
  filter_upwards [packet_shift_support L c H hR j] with k hk hOutside
  exact hk (fun h => hOutside ⟨(div_le_div_of_nonneg_right hδ (physicalLength_pos c hR).le).trans h.1,
    h.2.trans (div_le_div_of_nonneg_right hM (physicalLength_pos c hR).le)⟩)

private theorem drift_pullback (P : WickForm) (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) (t : ℝ) :
    (P.pullback U).drift t = U.symm (P.drift t) := by
  have hRiesz : riesz (P.pullback U).L = U.symm (riesz P.L) := by
    apply ext_inner_right ℝ
    intro v
    calc
      _ = (P.pullback U).L v := riesz_apply ((P.pullback U).L : realFrameSpace →L[ℝ] ℝ) v
      _ = P.L (U v) := rfl
      _ = ⟪riesz P.L, U v⟫_ℝ := (riesz_apply (P.L : realFrameSpace →L[ℝ] ℝ) (U v)).symm
      _ = ⟪U (U.symm (riesz P.L)), U v⟫_ℝ := by rw [U.apply_symm_apply]
      _ = _ := U.inner_map_map _ _
  unfold WickForm.drift
  rw [hRiesz, map_smul]

/-- With the physical white leg supported in one compact comoving annulus,
the actual Riesz drift of the increment has all polynomial energy weights
in comoving coordinates. The bound is uniform in positive dilation. -/
theorem comoving_riesz_cost {c : Constants} (A : Shear c) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {scale : ℝ} (hScale : 0 < scale) (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(δ / scale ≤ ‖k‖ ∧ ‖k‖ ≤ M / scale) → frameRep d k = 0) →
      ∀ m : ℕ, let hlog := rareReturn_annularLog δ scale
        let r := δ / (2 * hlog)
        let ρ := 2 * (1 + M) * hlog
        let P := (A.form d).pullback (dilationFrame hScale)
        Amplitude (weightAmp (labelWeight m) (configuration (P.drift 1))) ∧
          normAmp (weightAmp (labelWeight m) (configuration (P.drift 1))) ≤
            ((1 + ρ)^m * (1 + r ^ (-3/4 : ℝ))) * (3 * (C * hlog ^ 4 / scale) * ‖d‖ ^ 2) := by
  obtain ⟨C, hC, hDrift⟩ := rareReturn_annular_drift A hδ hM
  refine ⟨C, hC, fun {scale} hScale d hd m => ?_⟩
  let hlog := rareReturn_annularLog δ scale
  let r := δ / (2 * hlog)
  let ρ := 2 * (1 + M) * hlog
  have hlogPos : 0 < hlog := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  let z := (A.form d).drift 1
  obtain ⟨⟨hs, hn⟩, _⟩ := hDrift hScale d whiteBasis hd 1 0
  have hs' : ∀ᵐ k ∂volume, ¬(r / scale ≤ ‖k‖ ∧ ‖k‖ ≤ ρ / scale) → frameRep z k = 0 := by
    simpa only [r, ρ, hlog, z, div_div, mul_assoc, mul_comm scale] using hs
  have hComov := undilated_configuration_support hScale hs'
  obtain ⟨hValid, hBound⟩ := weighted_configuration_band m hr hρ hComov
  dsimp only
  rw [drift_pullback]
  refine ⟨hValid, hBound.trans ?_⟩
  rw [(dilationFrame hScale).symm.norm_map]
  simp only [abs_one, mul_one] at hn
  exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- The actual comoving contraction of the cut-supported shear has weighted
Cartesian kernels in Lebesgue `L²` at every graph order. One shear constant
works for all positive dilations, shifts, and incident band endpoints. -/
theorem comoving_cartesian_cost {c : Constants} (A : Shear c) :
    ∃ C > 0, ∀ {scale δ M : ℝ} (hScale : 0 < scale) (_hδ : 0 < δ) (_hM : 0 ≤ M)
      (d : realFrameSpace),
      (∀ᵐ k ∂volume, ¬(δ / scale ≤ ‖k‖ ∧ ‖k‖ ≤ M / scale) → frameRep d k = 0) →
      let hlog := rareReturn_annularLog δ scale
      let r := δ / (2 * hlog)
      let ρ := 2 * (1 + M) * hlog
      let J := 3 * C * ρ / (scale * Real.sqrt (r^3))
      ∃ K : Spins 3 → MomentumPair → ℂ,
        (∀ u v : realFrameSpace, A.A d (dilationFrame hScale u) (dilationFrame hScale v) =
          ∑ i : Spins 3, (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
        ∀ m i, let W := (1 + ρ)^m * (1 + r ^ (-1/2 : ℝ))
          MemLp (K i) 2 volume ∧ MemLp (costPlane m (K i)) 2 volume ∧
          (∫ p, ‖costPlane m (K i) p‖ ^ 2) ≤
            (J * W^2)^2 * ((4 * Real.pi / 3) * (ρ + 1)^3) * ‖d‖^2 := by
  classical
  obtain ⟨C, K, hC, hK, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear A
  refine ⟨C, hC, fun {scale δ M} hScale hδ hM d hd => ?_⟩
  let hlog := rareReturn_annularLog δ scale
  let r := δ / (2 * hlog)
  let ρ := 2 * (1 + M) * hlog
  have hlogPos : 0 < hlog := zero_lt_one.trans_le (le_max_left _ _)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  let J := 3 * C * ρ / (scale * Real.sqrt (r^3))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let K₀ (i : Spins 3) (k : Shell 3) := if k ∈ hitsAnnulus (δ / scale) (M / scale) then K k i else 0
  let K₁ (i : Spins 3) := rareReturn_dilatedShell scale (K₀ i)
  let g := dilate scale⁻¹ (frameRep d)
  have hg : Amplitude g := dilate_valid (inv_pos.mpr hScale) (frameRep_real d).1
  let G (i : Spins 3) := firstLeg (i 0) (K₁ i) g
  have hK₀ (i : Spins 3) : Measurable (K₀ i) :=
    Measurable.ite (measurable_hitsAnnulus _ _) (hK i) measurable_const
  have hShell (i : Spins 3) (k : Shell 3) (hk : K₀ i k ≠ 0) :
      ∀ j, r / scale ≤ ‖k j‖ ∧ ‖k j‖ ≤ ρ / scale := by
    have hHit : k ∈ hitsAnnulus (δ / scale) (M / scale) := by
      by_contra hn
      exact hk (by simp [K₀, hn])
    obtain ⟨j, hj⟩ := hHit
    have hCut : A.cut.weight k ≠ 0 := by
      intro hz
      exact hk (by simp [K₀, hZero k i hz])
    intro l
    have h := rareReturn_cutoff_annular_scale A.cut hδ hM hScale k hCut j hj l
    have he : r / scale = δ / (2 * scale * hlog) := by dsimp only [r]; rw [div_div]; ring_nf
    rw [he]
    exact h
  have hSupport (i : Spins 3) (k : Shell 3) (hk : K₁ i k ≠ 0) :
      (r ≤ ‖k 1‖ ∧ ‖k 1‖ ≤ ρ) ∧ (r ≤ ‖k 2‖ ∧ ‖k 2‖ ≤ ρ) := by
    let q (a : Fin 3) := scale⁻¹ • k a
    have hq : K₀ i q ≠ 0 := by
      intro hz
      exact hk (by simp [K₁, rareReturn_dilatedShell, q, hz])
    have hn (a : Fin 3) : ‖q a‖ = ‖k a‖ / scale := by
      rw [show q a = scale⁻¹ • k a from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hScale.le), div_eq_mul_inv, mul_comm]
    have h (a : Fin 3) : r ≤ ‖k a‖ ∧ ‖k a‖ ≤ ρ := by
      simpa only [hn, div_le_div_iff_of_pos_right hScale] using hShell i q hq a
    exact ⟨h 1, h 2⟩
  have hBound (i : Spins 3) (k : Shell 3) : ‖K₁ i k‖ ≤ J := by
    let q (a : Fin 3) := scale⁻¹ • k a
    by_cases hz : K₀ i q = 0
    · simpa [K₁, rareReturn_dilatedShell, q, hz] using hJ
    have hHit : q ∈ hitsAnnulus (δ / scale) (M / scale) := by
      by_contra hn
      exact hz (by simp [K₀, hn])
    have h := (hRatio q i).trans (ratio_bound (div_pos hr hScale) hC.le q (hShell i q hz))
    have hPow : Real.sqrt (scale^3) = scale^(3/2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hScale.le]
      norm_num
    change ‖(scale ^ (-3/2 : ℝ) : ℝ) * K₀ i q‖ ≤ J
    simp only [K₀, ite_eq_left hHit, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hScale.le _)]
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hScale.le _)).trans_eq ?_
    rw [show (-3/2 : ℝ) = -(3/2) by ring, Real.rpow_neg hScale.le, div_pow,
      Real.sqrt_div (by positivity), hPow]
    dsimp only [J]
    field_simp [hScale.ne', (Real.rpow_pos_of_pos hScale (3/2 : ℝ)).ne',
      (Real.sqrt_pos.2 (pow_pos hr 3)).ne']
  refine ⟨G, fun u v => ?_, fun m i => ?_⟩
  · rw [hEval, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg Complex.re
    rw [← rareReturn_dilated_pair_symbol hScale (K₀ i) (i 0) (i 1) (i 2) (frameRep d) u v]
    apply integral_congr_ae
    filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hd] with p hp
    by_cases hk : planeTriple p ∈ hitsAnnulus (δ / scale) (M / scale)
    · simp only [spinTriple, K₀, ite_eq_left hk]
    · have hz : frameRep d p.1 = 0 := hp (fun ha => hk ⟨0, ha⟩)
      simp [spinTriple, K₀, hk, hz]
  · have h := rareReturn_weighted_firstLeg_bound m (i 0) hr hρ.le hJ
      (rareReturn_dilatedShell_measurable scale (hK₀ i)) (hBound i) (hSupport i) hg
    have hNorm : normAmp g = ‖d‖ := by
      change Real.sqrt (pairAmp g g).re = ‖d‖
      rw [show pairAmp g g = pairAmp (frameRep d) (frameRep d) from
        dilate_pair (inv_pos.mpr hScale) _ _]
      exact frame_normAmp d
    simpa only [hNorm] using h

/-- The literal receipt quadratures have both comoving costs at the physical
length. The Cartesian constant is fixed by the shear. The Riesz constant
can also depend on the enclosing incident band, uniformly over the catches
and packet addresses in that band. -/
theorem packet_comoving_costs {c : Constants} (A : Shear c) :
    ∃ C > 0, ∀ {δ M : ℝ}, 0 < δ → 0 ≤ M →
      ∃ D > 0, ∀ {F : Barrier} {s : Span F} {R T a₀ a₁ : ℝ}
        (L : Catch s R T a₀ a₁) (H : Harmonics) (hR : 0 < R)
        (j : Fin L.count × Bool),
        δ ≤ (s.edges (L.address j.1).1).A → (s.edges (L.address j.1).1).B ≤ M →
        let scale := length c R
        let U := dilationFrame (physicalLength_pos c hR)
        let d := shift (quadrature L c H j)
        let hlog := rareReturn_annularLog δ scale
        let r := δ / (2 * hlog)
        let ρ := 2 * (1 + M) * hlog
        let J := 3 * C * ρ / (scale * Real.sqrt (r^3))
        (∃ K : Spins 3 → MomentumPair → ℂ,
          (∀ u v : realFrameSpace, A.A d (U u) (U v) =
            ∑ i : Spins 3, (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) ∧
          ∀ m i, let W := (1 + ρ)^m * (1 + r ^ (-1/2 : ℝ))
            MemLp (K i) 2 volume ∧ MemLp (costPlane m (K i)) 2 volume ∧
            (∫ p, ‖costPlane m (K i) p‖ ^ 2) ≤
              (J * W^2)^2 * ((4 * Real.pi / 3) * (ρ + 1)^3) * 4) ∧
        (∀ m : ℕ, let P := (A.form d).pullback U
          Amplitude (weightAmp (labelWeight m) (configuration (P.drift 1))) ∧
          normAmp (weightAmp (labelWeight m) (configuration (P.drift 1))) ≤
            ((1 + ρ)^m * (1 + r ^ (-3/4 : ℝ))) * (3 * (D * hlog ^ 4 / scale) * 4)) := by
  obtain ⟨C, hC, hPair⟩ := comoving_cartesian_cost A
  refine ⟨C, hC, fun {δ M} hδ hM => ?_⟩
  obtain ⟨D, hD, hRiesz⟩ := comoving_riesz_cost A hδ hM
  refine ⟨D, hD, fun {_ _ R _ _ _} L H hR j ha hb => ?_⟩
  let d := shift (quadrature L c H j)
  have hd := packet_shift_support_of_band L c H hR j ha hb
  have hScale := physicalLength_pos c hR
  have hLog : 0 < rareReturn_annularLog δ (length c R) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hdSq : ‖d‖ ^ 2 ≤ 4 := by
    calc
      ‖d‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (packet_shift_norm L c H hR j) 2
      _ = 4 := by norm_num
  obtain ⟨K, hEval, hBound⟩ := hPair hScale hδ hM d hd
  refine ⟨⟨K, hEval, fun m i => ?_⟩, fun m => ?_⟩
  · obtain ⟨hK, hWeighted, hSq⟩ := hBound m i
    exact ⟨hK, hWeighted, hSq.trans (mul_le_mul_of_nonneg_left hdSq (by positivity [Real.pi_pos]))⟩
  · obtain ⟨hValid, hNorm⟩ := hRiesz hScale d hd m
    exact ⟨hValid, hNorm.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdSq (by positivity)) (by positivity))⟩

end QG.Scalar.Binding.ReceiptWickModeCosts
