import QG.Scalar.Geometry.Normalization.RecenterFirstLeg
import QG.Scalar.Geometry.Normalization.CalibrationRecenterConfiguration

/-! Weighted regularity of the actual signed recentering representative. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration Recognition

private theorem restrict_realSection {f : Amp} (hf : RealSection f) {E : Set Space3}
    (hE : MeasurableSet E) (he : ∀ k, -k ∈ E ↔ k ∈ E) :
    RealSection (E.indicator f) := by
  refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
  · convert (hf.1.1 a).indicator hE.nullMeasurableSet using 1
    funext k
    by_cases hk : k ∈ E <;> simp [hk]
  · filter_upwards [hf.1.2] with k hk
    by_cases hk' : k ∈ E
    · simpa only [Set.indicator_of_mem hk'] using hk
    · simpa only [Set.indicator_of_notMem hk'] using screen_zero k
  · filter_upwards [hf.2] with k hk
    funext i
    by_cases hk' : k ∈ E
    · simpa only [realMate, Set.indicator_of_mem hk', Set.indicator_of_mem ((he k).mpr hk')]
        using congrFun hk i
    · simp only [realMate, Set.indicator_of_notMem hk', Set.indicator_of_notMem (mt (he k).mp hk'),
        Pi.zero_apply, map_zero]

private theorem norm_frame_even (w : realFrameSpace) :
    ∀ᵐ k ∂volume, ∀ a : Component, ‖frameRep w (-k) a‖ = ‖frameRep w k a‖ := by
  filter_upwards [(frameRep_real w).2] with k hk a
  have he := congrArg norm (congrFun hk a)
  simpa only [realMate, Complex.norm_conj] using he

private theorem majorant_even (n : ℕ) (k : Space3) :
    whiteLegMajorant n (-k) = whiteLegMajorant n k := by
  simp only [whiteLegMajorant, norm_neg]

set_option maxHeartbeats 1000000 in
private theorem riesz_rep_pointwise {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (w : realFrameSpace)
    (hw : ∀ d : realFrameSpace, |⟪w, d⟫_ℝ| ≤ C *
      ∑ a : Component, ∫ k, whiteLegMajorant n k * ‖frameRep d k a‖) :
    ∀ᵐ k ∂volume, ∀ a : Component,
      ‖frameRep w k a‖ ≤ C * (Fintype.card Component : ℝ) * whiteLegMajorant n k := by
  let f := frameRep w
  let M := whiteLegMajorant n
  let L (k : Space3) := ScalarModel.sq f k
  let B (k : Space3) := C * (∑ a : Component, M k * ‖f k a‖)
  have hL : Integrable L := integrable_finsetSum _ (fun a _ => sqInt ((frameRep_real w).1.1 a))
  have hM : MemLp M 2 volume := whiteLegMajorant_memLp n
  have hB : Integrable B :=
    (integrable_finsetSum _ (fun a _ => hM.integrable_mul ((frameRep_real w).1.1 a).norm)).const_mul C
  have hsym : ∀ᵐ k ∂volume, (L - B) (-k) = (L - B) k := by
    filter_upwards [norm_frame_even w] with k hk
    simp only [L, B, M, ScalarModel.sq, Pi.sub_apply, f, majorant_even, hk]
  have hd := (hL.sub hB).aemeasurable
  let d₀ := hd.mk (L - B)
  let E : Set Space3 := {k | 0 < max (d₀ k) (d₀ (-k))}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (hd.measurable_mk.max (hd.measurable_mk.comp measurable_neg))
  have hEeven (k : Space3) : -k ∈ E ↔ k ∈ E := by
    change 0 < max (d₀ (-k)) (d₀ (- -k)) ↔ 0 < max (d₀ k) (d₀ (-k))
    rw [neg_neg, max_comm]
  have hEeq : ∀ᵐ k ∂volume, k ∈ E ↔ B k < L k := by
    have hnegEq : ∀ᵐ k ∂volume, (L - B) (-k) = d₀ (-k) :=
      (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hd.ae_eq_mk
    filter_upwards [hd.ae_eq_mk, hnegEq, hsym] with k hk hneg hEven
    change (L - B) k = d₀ k at hk
    change 0 < max (d₀ k) (d₀ (-k)) ↔ B k < L k
    rw [← hk, ← hneg, hEven, max_self]
    exact sub_pos
  let g := E.indicator f
  let d := realFrameOfAmp g (restrict_realSection (frameRep_real w) hE hEeven)
  have hrep : frameRep d =ᵐ[volume] g := realFrameOfAmp_rep _ _
  have hInner : ⟪w, d⟫_ℝ = ∫ k, E.indicator L k := by
    rw [realFrame_inner_rep, realFrame_pair_congr EventuallyEq.rfl hrep]
    have hpair : pairAmp f g = ∫ k, (↑(E.indicator L k) : ℂ) := by
      apply integral_congr_ae
      refine Eventually.of_forall fun k => ?_
      by_cases hk : k ∈ E
      · simp only [g, L, ScalarModel.sq, Set.indicator_of_mem hk, Complex.ofReal_sum, Complex.ofReal_pow,
          Complex.conj_mul']
      · simp [g, Set.indicator_of_notMem hk]
    rw [hpair, integral_complex_ofReal, Complex.ofReal_re]
  have hRhs : C * (∑ a : Component, ∫ k, M k * ‖frameRep d k a‖) =
      ∫ k, E.indicator B k := by
    have hEq (a : Component) : (fun k => M k * ‖frameRep d k a‖) =ᵐ[volume]
        E.indicator (fun k => M k * ‖f k a‖) := by
      filter_upwards [hrep] with k hk
      rw [hk]
      by_cases he : k ∈ E <;> simp [g, he, Set.indicator]
    simp_rw [integral_congr_ae (hEq _)]
    have hIn (a : Component) : Integrable (E.indicator (fun k => M k * ‖f k a‖)) :=
      (hM.integrable_mul ((frameRep_real w).1.1 a).norm).indicator hE
    rw [← integral_finsetSum _ (fun a _ => hIn a), ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun k => ?_
    by_cases he : k ∈ E <;> simp [B, he, Set.indicator]
  have hLE : (∫ k, E.indicator L k) ≤ ∫ k, E.indicator B k := by
    rw [← hInner]
    exact (le_abs_self _).trans ((hw d).trans_eq hRhs)
  let D := E.indicator L - E.indicator B
  have hD : Integrable D := (hL.indicator hE).sub (hB.indicator hE)
  have hD₀ : 0 ≤ᵐ[volume] D := by
    filter_upwards [hEeq] with k hk
    change 0 ≤ D k
    by_cases he : k ∈ E
    · simp only [D, Pi.sub_apply, Set.indicator_of_mem he]
      exact sub_nonneg.mpr (hk.mp he).le
    · simp [D, Set.indicator_of_notMem he]
  have hDzero : ∫ k, D k = 0 := le_antisymm
    (by
      change (∫ k, E.indicator L k - E.indicator B k) ≤ 0
      rw [integral_sub (hL.indicator hE) (hB.indicator hE)]
      exact sub_nonpos.mpr hLE)
    (integral_nonneg_of_ae hD₀)
  have hsub := (integral_eq_zero_iff_of_nonneg_ae hD₀ hD).mp hDzero
  filter_upwards [hsub, hEeq] with k hk hkE a
  have hle : L k ≤ B k := by
    apply le_of_not_gt
    intro hx
    have he := hkE.mpr hx
    change D k = 0 at hk
    simp only [D, Pi.sub_apply, Set.indicator_of_mem he] at hk
    linarith
  have hL₀ : 0 ≤ L k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (b : Component) : ‖f k b‖ ≤ Real.sqrt (L k) :=
    (Real.le_sqrt (norm_nonneg _) hL₀).mpr (Finset.single_le_sum (fun b _ => sq_nonneg ‖f k b‖)
      (Finset.mem_univ b))
  have haux : L k ≤ (C * (Fintype.card Component : ℝ) * M k) * Real.sqrt (L k) := by
    refine hle.trans ?_
    dsimp only [B]
    calc
      _ ≤ C * ∑ _ : Component, M k * Real.sqrt (L k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hrow b) (whiteLegMajorant_nonneg _ _)) hC
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine (hrow a).trans ?_
  change Real.sqrt (L k) ≤ C * (Fintype.card Component : ℝ) * M k
  by_cases hzero : Real.sqrt (L k) = 0
  · rw [hzero]
    exact mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (whiteLegMajorant_nonneg _ _)
  · have hsqrt : 0 < Real.sqrt (L k) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    have hm : Real.sqrt (L k) * Real.sqrt (L k) ≤
        (C * (Fintype.card Component : ℝ) * M k) * Real.sqrt (L k) := by
      rw [← pow_two, Real.sq_sqrt hL₀]
      exact haux
    exact le_of_not_gt fun h => (not_lt_of_ge hm) (mul_lt_mul_of_pos_right h hsqrt)

private theorem configuration_norm (w : realFrameSpace) (k : Space3) (a : Component) :
    ‖configuration w k a‖ = ‖frameRep w k a‖ := by
  by_cases ha : a = sc <;> simp [configuration, undoScalar, ha]

set_option maxHeartbeats 1000000 in
private theorem shearRiesz_pointwise {c : Constants} (E : Shear c) :
    ∃ C > 0, ∀ {ι : Type u} [Fintype ι], ∀ (a : ι → ℝ) (u : ι → realFrameSpace) (w : realFrameSpace),
      (∀ d : realFrameSpace, ⟪w, d⟫_ℝ = ∑ i, a i * E.A (u i) (u i) d) →
      ∀ᵐ k ∂volume, ∀ b : Component, ‖configuration w k b‖ ≤
        C * (∑ i, |a i| * ‖u i‖ ^ 2) * whiteLegMajorant E.cut.first k := by
  obtain ⟨C, hC, hA⟩ := shear_firstLeg_bound E
  let M := whiteLegMajorant E.cut.first
  refine ⟨C * (Fintype.card Component : ℝ), by positivity, fun {ι} _ a u w hw => ?_⟩
  let Q := ∑ i, |a i| * ‖u i‖ ^ 2
  have hA₁ (i : ι) (d : realFrameSpace) : E.A (u i) (u i) d = E.A d (u i) (u i) :=
    (E.swap₂ (u i) (u i) d).trans (E.swap₁ (u i) d (u i))
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
  have hB (d : realFrameSpace) : |⟪w, d⟫_ℝ| ≤ (C * Q) *
      ∑ b : Component, ∫ k, M k * ‖frameRep d k b‖ := by
    rw [hw, mul_assoc]
    dsimp only [Q]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, hA₁ i]
    refine (mul_le_mul_of_nonneg_left (hA d (u i) (u i)) (abs_nonneg _)).trans_eq ?_
    simp only [pow_two]
    ac_rfl
  filter_upwards [riesz_rep_pointwise (mul_nonneg hC.le hQ) w hB] with k hk b
  rw [configuration_norm]
  exact (hk b).trans_eq (by dsimp only [Q, M]; ring)

/-- Every polynomial label weight, including its infrared factor, is
square-integrable on the Riesz contraction of the signed covariance directions. -/
theorem weighted_shearRiesz_configuration {c : Constants} (E : Shear c)
    {ι : Type u} [Fintype ι] (a : ι → ℝ) (u : ι → realFrameSpace)
    (w : realFrameSpace) (hw : ∀ d : realFrameSpace, ⟪w, d⟫_ℝ = ∑ i, a i * E.A (u i) (u i) d)
    (m : ℕ) : Amplitude (weightAmp (labelWeight m) (configuration w)) := by
  obtain ⟨C, _, hC⟩ := shearRiesz_pointwise.{u} E
  let P := C * (∑ i, |a i| * ‖u i‖ ^ 2)
  have hpt := hC a u w hw
  have hM := whiteLegMajorant_weight_memLp E.cut.first m
  have hn (k : Space3) : 0 ≤ labelWeight m k := by
    unfold labelWeight
    positivity
  refine ⟨fun b => ?_, ?_⟩
  · apply (hM.const_mul P).mono'
    · exact (LabelBounds.measurable_labelWeight m).complex_ofReal.aestronglyMeasurable.mul
        ((config_valid w).1 b).aestronglyMeasurable
    · filter_upwards [hpt] with k hk
      simp only [weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hn k)]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hk b) (hn k)
  · filter_upwards [(config_valid w).2] with k hk
    exact screen_smul _ hk

private theorem equal_of_annular_signal {p : Prior} {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v)
    (h : ∀ f, Annular f → signal u f = signal v f) : u =ᵐ[volume] v := by
  let z := u + (-1 : ℂ) • v
  have hz : Amplitude z := amplitude_add hu (amplitude_smul _ hv)
  have hI {f : Amp} (hf : Annular f) : Annular (Complex.I • f) := by
    obtain ⟨l, t, hl, ht, hcut⟩ := hf.2.2
    refine ⟨amplitude_smul _ hf.1, fun i j => contDiff_const.mul (hf.2.1 i j), l, t, hl, ht, ?_⟩
    intro k hk
    funext i
    simp [hcut k hk]
  have him {f : Amp} (hf : Annular f) : (pairAmp u f).im = (pairAmp v f).im := by
    have he := h f hf
    unfold signal at he
    linarith
  have heq {f : Amp} (hf : Annular f) : pairAmp u f = pairAmp v f := by
    apply Complex.ext
    · simpa only [pair_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add] using him (hI hf)
    · exact him hf
  have hzero (i : ℕ) : pairAmp (p.e i) z = 0 := by
    have hf := p.modes.2 i
    have he : pairAmp z (p.e i) = 0 := by
      dsimp only [z]
      rw [pair_add_left hu (amplitude_smul _ hv) hf.1, pair_smul_left, heq hf]
      simp
    rw [← pair_conj z, he, map_zero]
  filter_upwards [real_frame_complex_total p.modes.1 hz hzero] with k hk
  change u k + (-1 : ℂ) • v k = 0 at hk
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] using hk

private def representWeighted {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm F

private theorem representWeighted_inner {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E →L[ℝ] ℝ) (d : E) :
    ⟪representWeighted F, d⟫_ℝ = F d := InnerProductSpace.toDual_symm_apply

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxSynthPendingDepth 4 in
private theorem recentered_represents {c : Constants} {x : Realized c} {p : Prior} {n : ℕ}
    {S : Tangent} (D : Difference p n S) (E : Shear c) (hecut : E.cut = x.θ.boundary.cut.cut)
    {R : ℝ} (hL : 0 < length c R) {s : Amp} (hs : recentered D x R s) :
    ∃ w : realFrameSpace, (∀ d : realFrameSpace, ⟪w, d⟫_ℝ =
      ∑ i, (D.weight i * 3 / c.hbar) * E.A
        (shift (dilate (length c R) (D.dir i))) (shift (dilate (length c R) (D.dir i))) d) ∧
      dilate (length c R) s =ᵐ[volume] configuration w := by
  let L := length c R
  let U (i : Fin D.size) := shift (dilate L (D.dir i))
  let a (i : Fin D.size) := D.weight i * 3 / c.hbar
  let F : WhiteLinear := ∑ i, a i • E.A (U i) (U i)
  let w : realFrameSpace := representWeighted (E := ↥realFrameSpace) F
  have hw (d : realFrameSpace) : ⟪w, d⟫_ℝ = ∑ i, a i * E.A (U i) (U i) d := by
    rw [show ⟪w, d⟫_ℝ = F d from representWeighted_inner (E := ↥realFrameSpace) F d]
    simp [F, sum_apply]
  let t := dilate L⁻¹ (configuration w)
  have ht : Amplitude t := dilate_valid (inv_pos.mpr hL) (config_valid w)
  have hdt : dilate L t = configuration w := dilate_inverse hL _
  have hu : s =ᵐ[volume] t := equal_of_annular_signal (p := p) hs.1 ht fun f hf => by
    rw [hs.2.2 f hf]
    have hpair : pairAmp t f = pairAmp (configuration w) (dilate L f) := by
      rw [← dilate_pair hL t f, hdt]
    unfold signal Difference.contract
    rw [hpair, ← shift_inner w (dilate_valid hL hf.1), hw, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [shearPair_eq_trilinear x E hecut hL (D.regular i).1 hf.1]
    change D.weight i * (3 * E.A (U i) (U i) (shift (dilate L f))) / c.hbar =
      D.weight i * 3 / c.hbar * E.A (U i) (U i) (shift (dilate L f))
    ring
  refine ⟨w, hw, ?_⟩
  change dilate L s =ᵐ[volume] configuration w
  rw [← hdt]
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae hu]
    with k hk
  change s (L • k) = t (L • k) at hk
  funext i
  simp only [dilate, hk]

/-- The exact recentering displacement in the physical load has every
positive label weight, including the required infrared factor. -/
theorem recentered_weighted {c : Constants} {x : Realized c} {p : Prior} {n : ℕ} {S : Tangent}
    (D : Difference p n S) {R : ℝ} (hL : 0 < length c R) {s : Amp}
    (hs : recentered D x R s) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) (dilate (length c R) s)) := by
  obtain ⟨_, _, hE⟩ := shear_exists c
  obtain ⟨E, hecut, _⟩ := hE x.θ.boundary.cut.cut
  obtain ⟨w, hw, hEq⟩ := recentered_represents D E hecut hL hs
  have hW := weighted_shearRiesz_configuration E _ _ w hw m
  have he : weightAmp (labelWeight m) (dilate (length c R) s) =ᵐ[volume]
      weightAmp (labelWeight m) (configuration w) := by
    filter_upwards [hEq] with k hk
    simp only [weightAmp, hk]
  refine ⟨fun i => (hW.1 i).ae_eq (he.symm.mono fun _ hk => congrFun hk i), ?_⟩
  filter_upwards [hW.2, he] with k hk h
  rwa [h]

/-- A pointwise estimate for the exact configuration, uniform in every
positive dilation and finite signed difference for this installed cut. -/
theorem recentered_pointwise_budget {c : Constants} (x : Realized c) :
    ∃ C > 0, ∀ {p : Prior} {n : ℕ} {S : Tangent} (D : Difference p n S) {R : ℝ},
      0 < length c R → ∀ {s : Amp}, recentered D x R s →
        ∀ᵐ k ∂volume, ∀ b : Component, ‖dilate (length c R) s k b‖ ≤
          C * (∑ i, |D.weight i| * normAmp (D.dir i) ^ 2) *
            whiteLegMajorant x.θ.boundary.cut.cut.first k := by
  obtain ⟨_, _, hE⟩ := shear_exists c
  obtain ⟨E, hecut, _⟩ := hE x.θ.boundary.cut.cut
  obtain ⟨C, hC, hBound⟩ := shearRiesz_pointwise.{0} E
  refine ⟨C * (12 / c.hbar), mul_pos hC (div_pos (by norm_num) c.quantum), ?_⟩
  intro p n S D R hL s hs
  obtain ⟨w, hw, hEq⟩ := recentered_represents D E hecut hL hs
  let a (i : Fin D.size) := D.weight i * 3 / c.hbar
  let U (i : Fin D.size) := shift (dilate (length c R) (D.dir i))
  have hU (i : Fin D.size) : ‖U i‖ ≤ 2 * normAmp (D.dir i) := by
    have hd : normAmp (dilate (length c R) (D.dir i)) = normAmp (D.dir i) := by
      unfold normAmp
      rw [dilate_pair hL]
    exact (shift_bound (dilate_valid hL (D.regular i).1)).trans_eq (congrArg (2 * ·) hd)
  have hSum : (∑ i, |a i| * ‖U i‖ ^ 2) ≤
      (12 / c.hbar) * ∑ i, |D.weight i| * normAmp (D.dir i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hU i) 2)
      (abs_nonneg (a i))).trans_eq ?_
    dsimp only [a]
    rw [abs_div, abs_mul, abs_of_pos c.quantum, abs_of_nonneg (show 0 ≤ (3 : ℝ) by norm_num)]
    ring
  filter_upwards [hBound a U w hw, hEq] with k hk he b
  rw [he, ← hecut, mul_assoc C]
  exact (hk b).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hC.le)
    (whiteLegMajorant_nonneg _ _))

set_option maxHeartbeats 1000000 in
/-- The weighted physical recentering norm is bounded by the signed
covariance price with one constant for each fixed cut and label order. -/
theorem recentered_weighted_norm_budget {c : Constants} (x : Realized c) (m : ℕ) :
    ∃ C > 0, ∀ {p : Prior} {n : ℕ} {S : Tangent} (D : Difference p n S) {R : ℝ},
      0 < length c R → ∀ {s : Amp}, recentered D x R s →
        normAmp (weightAmp (labelWeight m) (dilate (length c R) s)) ≤
          C * ∑ i, |D.weight i| * normAmp (D.dir i) ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := recentered_pointwise_budget x
  let g (k : Space3) := labelWeight m k * whiteLegMajorant x.θ.boundary.cut.cut.first k
  let G := (Fintype.card Component : ℝ) * ∫ k, g k ^ 2
  have hg (k : Space3) : 0 ≤ g k := by
    unfold g labelWeight
    exact mul_nonneg (by positivity) (whiteLegMajorant_nonneg _ _)
  have hMem : MemLp g 2 volume := whiteLegMajorant_weight_memLp x.θ.boundary.cut.cut.first m
  have hG : Integrable (fun k => g k ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hMem.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hG₀ : 0 ≤ G := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨1 + C * Real.sqrt G, by positivity, ?_⟩
  intro p n S D R hL s hs
  let f := weightAmp (labelWeight m) (dilate (length c R) s)
  let P := ∑ i, |D.weight i| * normAmp (D.dir i) ^ 2
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have hf := recentered_weighted D hL hs m
  have ht (a : Component) : ∫ k, ‖f k a‖ ^ 2 ≤ (C * P) ^ 2 * ∫ k, g k ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (sqInt (hf.1 a)) (hG.const_mul _) ?_
    filter_upwards [hBound D hL hs] with k hk
    have hw : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
    have he : ‖f k a‖ ≤ (C * P) * g k := by
      simp only [f, weightAmp, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
      exact (mul_le_mul_of_nonneg_left (hk a) hw).trans_eq (by dsimp only [g, P]; ring)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  have he : (pairAmp f f).re = ∑ a : Component, ∫ k, ‖f k a‖ ^ 2 := by
    change RCLike.re (∫ k, ∑ a, conj (f k a) * f k a) = _
    rw [← integral_re (amplitude_integrable hf hf)]
    simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re]
    exact integral_finsetSum _ fun a _ => sqInt (hf.1 a)
  change normAmp f ≤ _
  rw [normAmp, he]
  calc
    _ ≤ Real.sqrt (∑ _ : Component, (C * P) ^ 2 * ∫ k, g k ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ht a)
    _ = Real.sqrt ((C * P) ^ 2 * G) := by
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G]
      ring
    _ = C * Real.sqrt G * P := by
      rw [Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq (mul_nonneg hC.le hP)]
      ring
    _ ≤ (1 + C * Real.sqrt G) * P :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP

end QG.Scalar.Geometry
