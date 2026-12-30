import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientSpatial
import Mathlib.Analysis.Calculus.MeanValue

/-! Weighted value and physical gradient bounds for the coefficients of
the reached cylindrical evolution. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private axisTranslate axisTranslate_zero norm_axisTranslate axisTranslate_density
  axisTranslate_hasDerivAt_zero phaseModeDerivative_finite_of_axisMoment
  normalizedCylinderCoefficient_derivative_eq from
    QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientSpatial
open private modeTaylorSeries_congr_ae_for_sources from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceUpdate

private theorem eLpNorm_rescaled_normalizedCylinderCoefficient_le {ε : ℝ} (hε : |ε| ≤ 1)
    {s m : ℕ} (hsm : 2 * m ≤ s) (a : HarmonicLp 1) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => normalizedCylinderCoefficient s a (l,k)))
      1 phaseFrequencyMeasure ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * ‖a‖ₑ := by
  let f := sourceDensity s a
  let F (p : PhaseFrequency) := weightedMode s f p.1 p.2
  have hF : Measurable F := measurable_from_prod_countable_right fun l =>
    (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.mul
      (sourceDensity_measurable s a l)
  have he : eLpNorm F 1 phaseFrequencyMeasure = ‖a‖ₑ := by
    rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable, phaseFrequencyMeasure,
      lintegral_prod _ hF.enorm.aemeasurable, lintegral_count, ← modeSourceNorm_sourceDensity s a]
    exact tsum_congr fun l => (eLpNorm_one_eq_lintegral_enorm
      (weightedMode_measurable (sourceDensity_measurable s a l).aestronglyMeasurable)).symm
  have hC := (Lp.stronglyMeasurable (normalizedCylinderCoefficient s a)).measurable
  have hC' := cylinderRescaledMode_measurable ε m (f := fun l k => normalizedCylinderCoefficient s a (l,k))
    (fun l => hC.comp (measurable_const.prodMk measurable_id))
  rw [← he, ← eLpNorm_const_smul (auxFourierNormalization : ℂ)]
  apply eLpNorm_mono_ae hC'.aestronglyMeasurable
  filter_upwards [normalizedCylinderCoefficient_ae s a] with p hp
  let B := Real.sqrt (1 + (p.1 : ℝ)^2) * bracket p.2
  let W := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hB₂ : B^2 = (1 + (p.1 : ℝ)^2) * (1 + ‖p.2‖^2) := by
    unfold B bracket
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hB : 1 ≤ B := by
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (QG.Geometry.bracket_pos _).le)).mp
    change (1 : ℝ)^2 ≤ B^2
    rw [hB₂]
    nlinarith only [sq_nonneg (p.1 : ℝ), sq_nonneg ‖p.2‖,
      mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg ‖p.2‖)]
  have hW : W ≤ B^2 := by
    have hε₂ : ε^2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ (abs_nonneg ε) hε 2, sq_abs ε]
    rw [hB₂]
    unfold W
    nlinarith only [mul_nonneg (sub_nonneg.mpr hε₂) (sq_nonneg ‖p.2‖),
      mul_nonneg (sq_nonneg (p.1 : ℝ)) (sq_nonneg ‖p.2‖)]
  have hweight : W^m ≤ B^s :=
    (pow_le_pow_left₀ (by unfold W; positivity) hW m).trans
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hB hsm)
  change ‖(↑(W^m) : ℂ) * normalizedCylinderCoefficient s a p‖ ≤
    ‖(auxFourierNormalization : ℂ) • F p‖
  rw [hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold W; positivity),
    norm_mul, norm_smul, norm_weightedMode]
  change W^m * (‖(auxFourierNormalization : ℂ)‖ * ‖f p.1 p.2‖) ≤
    ‖(auxFourierNormalization : ℂ)‖ * (B^s * ‖f p.1 p.2‖)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)) (norm_nonneg _)

private abbrev TaylorSource (s : ℕ) (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ)
    (A : ReducedComponent → HarmonicLp 1) : HarmonicLp 1 :=
  (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum A

private theorem taylorSource_zero (s : ℕ) (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) :
    TaylorSource s P 0 = 0 := by
  have h (n : ℕ) : (sourceTaylorExpansion s (coordinateTaylorCoefficient P)) n (fun _ => 0) = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      exact (sourceTaylorExpansion s (coordinateTaylorCoefficient P) (n + 1)).map_coord_zero
        (0 : Fin (n + 1)) rfl
  simp only [TaylorSource, FormalMultilinearSeries.sum, h, tsum_zero]

private theorem taylorSource_axisTranslate (s : ℕ)
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) (Q : ℝ) (i : Axis)
    (A : ReducedComponent → HarmonicLp 1)
    (hA : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖A‖ₑ) < r)
    (x : ℝ) :
    TaylorSource s P (fun j => axisTranslate s Q i (A j) x) = axisTranslate s Q i (TaylorSource s P A) x := by
  let B (j : ReducedComponent) := axisTranslate s Q i (A j) x
  have hnn (j : ReducedComponent) : ‖B j‖₊ = ‖A j‖₊ :=
    NNReal.eq (norm_axisTranslate s Q i (A j) x)
  have hnorm : ‖B‖ = ‖A‖ := by simp [Pi.norm_def, hnn]
  have hB : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖B‖ₑ) < r := by
    rw [← ofReal_norm, hnorm, ofReal_norm]
    exact hA
  let C := coordinateTaylorCoefficient P
  have hF (Z : ReducedComponent → HarmonicLp 1)
      (hZ : normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖Z‖ₑ) < r)
      (l : ℤ) : sourceDensity s (TaylorSource s P Z) l =ᵐ[volume]
        modeTaylorSeries C (fun j => sourceDensity s (Z j)) l :=
    (sourceTaylorSum_smooth_and_density s P Z hr hP hZ).2 l
  apply source_eq_of_density_ae (s := s)
  intro l
  refine (hF B hB l).trans ?_
  refine (modeTaylorSeries_congr_ae_for_sources C
    (fun j m => axisTranslate_density s Q i (A j) x m) l).trans ?_
  rw [← physicalTranslateModes_modeTaylorSeries]
  refine EventuallyEq.trans ?_ (axisTranslate_density s Q i (TaylorSource s P A) x l).symm
  filter_upwards [hF A hA l] with p hp
  simp only [physicalTranslateModes, hp]

private theorem exists_taylorSource_norm_bound (s : ℕ)
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ (A : ReducedComponent → HarmonicLp 1), ‖A‖ < δ →
      normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖A‖ₑ) < r ∧
      DifferentiableAt ℝ (TaylorSource s P) A ∧ ‖fderiv ℝ (TaylorSource s P) A‖ ≤ K ∧
      ‖TaylorSource s P A‖ ≤ K * ‖A‖ := by
  let F := TaylorSource s P
  let cost (A : ReducedComponent → HarmonicLp 1) :=
    normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖A‖ₑ)
  have hcost : Continuous cost := by
    apply (ENNReal.continuous_const_mul _).comp ((ENNReal.continuous_const_mul (by simp)).comp continuous_enorm)
    unfold normalizedProductConstant
    exact ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
  have hzero : cost 0 < (r : ℝ≥0∞) := by simpa [cost] using hr
  have hsmooth (A : ReducedComponent → HarmonicLp 1) (hA : cost A < (r : ℝ≥0∞)) :
      ContDiffAt ℝ 1 F A :=
    (sourceTaylorSum_smooth_and_density s P A hr hP hA).1.of_le
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let K := ‖fderiv ℝ F 0‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hD := ((hsmooth 0 hzero).continuousAt_fderiv one_ne_zero).norm
  have hK₀ : ‖fderiv ℝ F 0‖ < K := by simp [K]
  have hnear : ∀ᶠ A : ReducedComponent → HarmonicLp 1 in 𝓝 0,
      cost A < (r : ℝ≥0∞) ∧ ‖fderiv ℝ F A‖ < K :=
    (hcost.continuousAt.eventually (gt_mem_nhds hzero)).and (hD.eventually (gt_mem_nhds hK₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hdiff (A : ReducedComponent → HarmonicLp 1) (hA : A ∈ ball 0 δ) : DifferentiableAt ℝ F A :=
    (hsmooth A (hball hA).1).differentiableAt one_ne_zero
  refine ⟨δ, K, hδ, hK, fun A hA => ?_⟩
  have hA' : A ∈ ball 0 δ := by simpa [mem_ball, dist_zero_right] using hA
  have h := (convex_ball (0 : ReducedComponent → HarmonicLp 1) δ)
    |>.norm_image_sub_le_of_norm_fderiv_le hdiff (fun X hX => (hball hX).2.le) (mem_ball_self hδ) hA'
  exact ⟨(hball hA').1, hdiff A hA', (hball hA').2.le, by simpa [F, taylorSource_zero] using h⟩

set_option maxHeartbeats 1000000 in
/-- The actual Taylor value and its compatible physical derivative in
weighted Fourier L¹. The constants are independent of the carrier and
the spatial rescaling. The stated generator moments justify differentiating
the source density. They do not enter the prices. -/
theorem exists_carrierTaylorCoefficient_rescaled_source_prices {s m : ℕ} (hs : 0 < s) (hsm : 2 * m ≤ s)
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (A : ReducedComponent → HarmonicLp 1), ‖A‖ < δ → ∀ {ε : ℝ}, |ε| ≤ 1 →
      let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum A
      let L := normalizedCylinderCoefficient s B
      let R (f : PhaseFrequency → ℂ) :=
        eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 1 phaseFrequencyMeasure
      R L ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (K * ‖A‖) ∧
      ∀ (Q : ℝ) (i : Axis) (V : ReducedComponent → HarmonicLp 1),
        (∀ j l, sourceDensity s (V j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (A j)) l) →
        (∀ j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 1 < (∞ : ℝ≥0∞)) →
        (∀ j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 2 < (∞ : ℝ≥0∞)) →
        sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s B) 1 < (∞ : ℝ≥0∞) →
        sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s B) 2 < (∞ : ℝ≥0∞) →
        R (cylinderDerivativeDensity Q i L) ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (K * ‖V‖) := by
  obtain ⟨δ,K,hδ,hK,hbounds⟩ := exists_taylorSource_norm_bound s P hr hP
  refine ⟨δ,K,hδ,hK,fun A hA ε hε => ?_⟩
  obtain ⟨hfit, hdiff, hder, hsize⟩ := hbounds A hA
  let B := TaylorSource s P A
  let L := normalizedCylinderCoefficient s B
  let R (f : PhaseFrequency → ℂ) :=
    eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 1 phaseFrequencyMeasure
  change R L ≤ _ ∧ _
  refine ⟨(eLpNorm_rescaled_normalizedCylinderCoefficient_le hε hsm B).trans
    (mul_le_mul' le_rfl (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hsize)), ?_⟩
  intro Q i V hV hA₁ hA₂ hB₁ hB₂
  let A' (x : ℝ) (j : ReducedComponent) := axisTranslate s Q i (A j) x
  have hA₀ : A' 0 = A := funext fun j => axisTranslate_zero s Q i (A j)
  have hA' : HasDerivAt A' V 0 := hasDerivAt_pi.mpr fun j =>
    axisTranslate_hasDerivAt_zero s Q i (A j) (V j) (hA₁ j) (hA₂ j) (hV j)
  have hF := hdiff.hasFDerivAt
  rw [← hA₀] at hF
  have hF' := hF.comp_hasDerivAt 0 hA'
  have hB' : TaylorSource s P ∘ A' = axisTranslate s Q i B :=
    funext (taylorSource_axisTranslate s P hr hP Q i A hfit)
  rw [hB'] at hF'
  let dB : HarmonicLp 1 := sourceOfMode (phaseModeDerivative_finite_of_axisMoment s Q i B hB₁)
  have hdB (l : ℤ) : sourceDensity s dB l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s B) l :=
    sourceDensity_sourceOfMode _ l
  have hDB := axisTranslate_hasDerivAt_zero s Q i B dB hB₁ hB₂ hdB
  have hDB' : ‖dB‖ ≤ K * ‖V‖ := by
    rw [hDB.unique hF', hA₀]
    exact ((fderiv ℝ (TaylorSource s P) A).le_opNorm V).trans
      (mul_le_mul_of_nonneg_right hder (norm_nonneg _))
  have hd := normalizedCylinderCoefficient_derivative_eq s hs Q i B dB hdB
  have hEq : cylinderDerivativeDensity Q i L =ᵐ[phaseFrequencyMeasure] normalizedCylinderCoefficient s dB := by
    rw [hd]
    exact (normalizedCylinderCoefficientDerivative_ae s hs Q i B).symm
  change R (cylinderDerivativeDensity Q i L) ≤ _
  calc
    R (cylinderDerivativeDensity Q i L) = R (normalizedCylinderCoefficient s dB) :=
      eLpNorm_congr_ae (hEq.mono fun p hp => by simp [cylinderRescaledMode, hp])
    _ ≤ _ := (eLpNorm_rescaled_normalizedCylinderCoefficient_le hε hsm dB).trans
      (mul_le_mul' le_rfl (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hDB'))

set_option maxHeartbeats 1000000 in
/-- For the mass coefficient actually compressed by the evolution, a
weighted configuration bound and its three compatible physical rates pay
the divided multiplier. In particular, shrinking their common weighted
source ball makes the inverse hypotheses hold uniformly in the cutoff. -/
theorem exists_carrierMassSource_divided_rescaled_le {s m : ℕ} (hs : 0 < s) (hsm : 2 * m ≤ s)
    (M : ReducedMassTaylor) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
        ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ (Q : ℝ) (V : Axis → ReducedComponent → HarmonicLp 1),
        let A := configurationSources s n a u
        let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum A
        ‖A‖ < δ →
        (∀ i j l, sourceDensity s (V i j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (A j)) l) →
        (∀ i j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 1 < (∞ : ℝ≥0∞)) →
        (∀ i j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 2 < (∞ : ℝ≥0∞)) →
        (∀ i, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s B) 1 < (∞ : ℝ≥0∞)) →
        (∀ i, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s B) 2 < (∞ : ℝ≥0∞)) →
        carrierDividedCoefficientPrice ε Q m (cylinderMassSource M s A) ≤
          ENNReal.ofReal (K * (‖A‖ + ∑ i : Axis, ‖V i‖)) := by
  obtain ⟨δ,K,hδ,hK,hbounds⟩ := exists_carrierTaylorCoefficient_rescaled_source_prices hs hsm M.series
    M.inner_pos (M.inner_lt.trans_le M.hasSeries.r_le)
  let P : ℝ := 3 * (2 : ℝ)^m * ‖(auxFourierNormalization : ℂ)‖
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨δ,P * K + 1,hδ,by positivity, ?_⟩
  intro n a u ε hε Q V A B hA hV hA₁ hA₂ hB₁ hB₂
  let L := cylinderMassSource M s A
  let R (f : PhaseFrequency → ℂ) :=
    eLpNorm (cylinderRescaledMode ε m (fun l k => f (l,k))) 1 phaseFrequencyMeasure
  obtain ⟨hL, hD⟩ := hbounds A hA hε
  have hsum : (∑ i : Axis, R (cylinderDerivativeDensity Q i L)) ≤
      ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (K * ∑ i : Axis, ‖V i‖) := by
    calc
      _ ≤ ∑ i : Axis, ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (K * ‖V i‖) :=
        Finset.sum_le_sum fun i _ => hD Q i (V i) (hV i) (hA₁ i) (hA₂ i) (hB₁ i) (hB₂ i)
      _ = _ := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hK.le (norm_nonneg _)),
          Finset.mul_sum]
  refine (carrierDividedCoefficientPrice_le_gradient ε Q m L).trans ?_
  calc
    _ ≤ ENNReal.ofReal (3 * (2 : ℝ)^m) *
        (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (K * ‖A‖) +
          ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal (K * ∑ i : Axis, ‖V i‖)) :=
      mul_le_mul' le_rfl (add_le_add hL hsum)
    _ = ENNReal.ofReal ((P * K) * (‖A‖ + ∑ i : Axis, ‖V i‖)) := by
      rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold P
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

set_option maxHeartbeats 1000000 in
/-- The compatible gradient of the reached configuration is the reached
projected rate plus the original entrance gradient outside the cutoff.
The same Fourier identity holds in every weighted source space. -/
theorem sourceDensity_configurationSources_physicalGradient (s n : ℕ) (Q : ℝ)
    (a aGrad : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (u : CylinderReducedState) (i : Axis) (j : ReducedComponent)
    (ha : ∀ l, sourceDensity s (aGrad j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hu : cylinderCut n (u (.inl j)) = u (.inl j))
    (hgrad : u (.inr (i.succ,j)) = cylinderCut n (v₀ (i.succ,j)) +
      cylinderCutDerivative Q n i (u (.inl j))) (l : ℤ) :
    let V := aGrad j + (cylinderCutToSource s n (Or.inl rfl) (u (.inr (i.succ,j))) -
      cylinderCutToSource s n (Or.inl rfl) (v₀ (i.succ,j)))
    sourceDensity s V l =ᵐ[volume] phaseModeDerivative Q i
      (sourceDensity s (configurationSources s n a u j)) l := by
  let D := cylinderCutDerivative Q n i
  let P := cylinderCut n
  let C := cylinderCutToSource s n (p := 1) (Or.inl rfl)
  have hcut (v : CylinderL2) : C (P v) = C v := by
    apply source_eq_of_density_ae (s := s)
    intro k
    refine (cylinderCutToSource_density s n (Or.inl rfl) (P v) k).trans ?_
    rw [show cylinderCut n (P v) = P v from cylinderCut_idem n v]
    exact (cylinderCutToSource_density s n (Or.inl rfl) v k).symm
  have he : C (u (.inr (i.succ,j))) - C (v₀ (i.succ,j)) = C (D (u (.inl j))) := by
    rw [hgrad, map_add, hcut, add_sub_cancel_left]
  have hd : sourceDensity s (C (D (u (.inl j)))) l =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (C (u (.inl j)))) l := by
    have hD := cylinderCutDerivative_ae_uncut Q n i (u (.inl j))
    rw [hu] at hD
    filter_upwards [cylinderCutToSource_density s n (Or.inl rfl) (D (u (.inl j))) l,
      cylinder_ae_section hD l, cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l]
      with k h₁ h₂ h₃
    change sourceDensity s (C (u (.inl j))) l k = cylinderCut n (u (.inl j)) (l,k) at h₃
    rw [hu] at h₃
    rw [h₁, cylinderCut_cutDerivative, h₂]
    simp only [cylinderDerivativeDensity, phaseModeDerivative, h₃]
  change sourceDensity s (aGrad j + (C (u (.inr (i.succ,j))) - C (v₀ (i.succ,j)))) l =ᵐ[volume] _
  rw [he]
  filter_upwards [sourceDensity_add s (aGrad j) (C (D (u (.inl j)))) l,
    ha l, hd, sourceDensity_add s (a j) (C (u (.inl j))) l] with k h₁ h₂ h₃ h₄
  change sourceDensity s (aGrad j + C (D (u (.inl j)))) l k =
    phaseModeDerivative Q i (sourceDensity s (a j + C (u (.inl j)))) l k
  simp only [h₁, Pi.add_apply, h₂, h₃, phaseModeDerivative, h₄, mul_add]

end QG.Scalar.Geometry.AuxiliaryPrice
