import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison

/-! The actual acceleration and flat source have an ordinary weighted
price at fixed envelope scale, sufficient for the cutoff error bounds. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

open private accelerationToCylinder_cutToRate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

open private mixed_bound mixed_bound_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceMixedProduct
open private exists_taylorSource_norm_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierTaylorSourcePrices

private local instance carrierAccelerationLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Both harmonic norms of the exact projected rate are bounded by the
same fixed-scale Sobolev price, with no dependence on the cutoff. -/
theorem exists_cylinderCutToRate_rescaled_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ s n (v : CylinderL2),
      ‖cylinderCutToRate s n v‖ₑ ≤ K * ENNReal.ofReal ((ε ^ (2*(s+2)))⁻¹) *
        eLpNorm (cylinderRescaledMode ε (s+2) (fun l k => v (l,k))) 2 phaseFrequencyMeasure := by
  obtain ⟨K,hK,hK'⟩ := exists_cylinderCutToSource_rescaled_bound
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ s n v
  let C := (K * ENNReal.ofReal ((ε ^ (2*(s+2)))⁻¹)) *
    eLpNorm (cylinderRescaledMode ε (s+2) (fun l k => v (l,k))) 2 phaseFrequencyMeasure
  have h₁ : ‖cylinderCutToSource s n (Or.inl rfl) v‖ₑ ≤ C := hK' hε hε₁ s n v (Or.inl rfl)
  have h₂ : ‖cylinderCutToSource s n (Or.inr rfl) v‖ₑ ≤ C := hK' hε hε₁ s n v (Or.inr rfl)
  change ‖((cylinderCutToSource s n (Or.inl rfl) v), (cylinderCutToSource s n (Or.inr rfl) v))‖ₑ ≤ C
  simpa only [← ofReal_norm, Prod.norm_def, ENNReal.ofReal_max] using max_le h₁ h₂

/-- Acceleration conversion preserves the comparison of the order-`2*m`
cylindrical Fourier norm with the weighted harmonic rate space. -/
theorem carrierOrdinaryWeightedNorm_acceleration_le {s m : ℕ} (hms : 2*m ≤ s) (v : RateSource) :
    eLpNorm (cylinderWeightedMode m (fun l k => accelerationToCylinder s v (l,k))) 2 phaseFrequencyMeasure ≤
      ‖v‖ₑ := by
  let g := sourceDensity s v.val.2
  have hD : ⇑(accelerationToCylinder s v) =ᵐ[phaseFrequencyMeasure] fun p => g p.1 p.2 :=
    sourceToCylinder_ae s v.val.2
  have he : cylinderWeightedMode m (fun l k => accelerationToCylinder s v (l,k))
      =ᵐ[phaseFrequencyMeasure] cylinderWeightedMode m g := hD.mono fun p hp => by
    simp only [cylinderWeightedMode, hp]
  rw [eLpNorm_congr_ae he]
  exact (cylinderL2_le_modeSourceNorm_two m (sourceDensity_measurable s v.val.2)).trans
    ((modeSourceNorm_order_mono hms 2 g).trans
      ((modeSourceNorm_sourceDensity s v.val.2).le.trans (by
        change ‖v.val.2‖ₑ ≤ ‖v.val‖ₑ
        exact enorm_le_iff_norm_le.mpr (norm_snd_le v.val))))

private theorem norm_multiplyCoefficient_le (s : ℕ) (a : HarmonicLp 1) (w : RateSource) :
    ‖multiplyCoefficient s a w‖ ≤ (normalizedProductConstant s).toReal * (‖a‖ * ‖w‖) := by
  let f := diagonalSourceCLM a
  have h : ‖multiplyCoefficient s a w‖ₑ ≤ normalizedProductConstant s * (‖f‖ₑ * ‖w‖ₑ) :=
    (enorm_sourceIntersectionOfMode _ _).trans_le (mixed_bound s (normalizedModeYoung_L2 s) f w)
  have hw := ENNReal.toReal_mono (mixed_bound_finite s f w).ne h
  have hf : ‖f‖ = ‖a‖ := by
    change ‖(a,a)‖ = _
    rw [Prod.norm_def, max_self]
  simpa only [ENNReal.toReal_mul, toReal_enorm, hf] using hw

private theorem norm_rateProductL2_le (s : ℕ) (v w : RateSource) :
    ‖rateProductL2 s v w‖ ≤ (normalizedProductConstant s).toReal * (‖v‖ * ‖w‖) := by
  change ‖multiplyCoefficient s (firstSourceCLM 2 v) w‖ ≤ _
  exact (norm_multiplyCoefficient_le s _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (norm_fst_le v.val) (norm_nonneg w)) ENNReal.toReal_nonneg)

private theorem norm_applyCoefficient_le {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (A : ReducedComponent → HarmonicLp 1) (i : ReducedCoefficient) (v : RateSource) :
    ‖applyCoefficient P s A i v‖ ≤
      (|reducedCoefficient c i 0| + (normalizedProductConstant s).toReal * ‖coefficientTail P s A i‖) * ‖v‖ := by
  let α : ℂ := reducedCoefficient c i 0
  let a := coefficientTail P s A i
  let κ := (normalizedProductConstant s).toReal
  change ‖α • v + multiplyCoefficient s a v‖ ≤ (|reducedCoefficient c i 0| + κ * ‖a‖) * ‖v‖
  have hα : ‖α • v‖ ≤ |reducedCoefficient c i 0| * ‖v‖ := by
    simpa only [α, Complex.norm_real, Real.norm_eq_abs] using norm_smul_le α v
  calc
    _ ≤ ‖α • v‖ + ‖multiplyCoefficient s a v‖ := norm_add_le _ _
    _ ≤ |reducedCoefficient c i 0| * ‖v‖ + κ * (‖a‖ * ‖v‖) :=
      add_le_add hα (norm_multiplyCoefficient_le s a v)
    _ = _ := by ring

private theorem exists_applyCoefficient_local_norm_bound {c : Constants} (P : ReducedTaylorData c) (s : ℕ) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ (A : ReducedComponent → HarmonicLp 1), ‖A‖ < δ →
      ∀ i v, ‖applyCoefficient P s A i v‖ ≤ L * ‖v‖ := by
  choose δ K hδ hK hbound using fun i => exists_taylorSource_norm_bound s (P.series i) (P.inner_pos i)
    ((P.inner_lt i).trans_le (P.hasSeries i).r_le)
  let d := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset ReducedCoefficient).Nonempty) δ
  let B (i : ReducedCoefficient) := |reducedCoefficient c i 0| + (normalizedProductConstant s).toReal * (K i * δ i)
  let L := ∑ i, B i
  have hB (i : ReducedCoefficient) : 0 ≤ B i := by
    unfold B
    exact add_nonneg (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hK i).le (hδ i).le))
  refine ⟨d,L,(Finset.lt_inf'_iff _).2 (fun i _ => hδ i),Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro A hA i v
  have hsmall : ‖A‖ < δ i := hA.trans_le
    (Finset.inf'_le _ (Finset.mem_univ i))
  have hT := (hbound i A hsmall).2.2.2
  apply (norm_applyCoefficient_le P s A i v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans (b := B i)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hT.trans (mul_le_mul_of_nonneg_left hsmall.le (hK i).le)) ENNReal.toReal_nonneg)
  · exact Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)

set_option maxHeartbeats 1000000 in
/-- At fixed harmonic weight, uniform bounds on the reached rate sources
give an ordinary Fourier bound for the actual acceleration and flat
forcing before time compression. All constants are independent of `n`. -/
theorem exists_carrierOrdinaryWeightedNorm_flatForcing_le {c : Constants}
    (P : ReducedTaylorData c) {s m : ℕ} (hms : 2*m ≤ s) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
      ∀ (n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (j : ReducedComponent) (E D : ℝ), 0 ≤ E → 0 ≤ D →
      ‖configurationSources s n a u‖ < δ →
      (∀ k, ‖sourceRate s n u k‖ ≤ E) →
      (∀ i k, ‖sourceRateDerivative s n Q u i k‖ ≤ D) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode m (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (L * (D + E^2)) ∧
      eLpNorm (cylinderWeightedMode m (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (L * (D + E^2)) := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := exists_applyCoefficient_local_norm_bound P s
  let K := (normalizedProductConstant s).toReal
  let L := 3 * (Fintype.card Index : ℝ) * C + (Fintype.card ReducedRate : ℝ)^2 * C * K + 3
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨δ,L,hδ,by unfold L; positivity,?_⟩
  intro n Q a u j E D hE hD hA hV hW f U
  let V := cylinderReducedAcceleration P s n Q a u j
  let W := ∑ i : Axis, sourceRateDerivative s n Q u i (i.succ,j)
  have hP i k :
      ‖rateProductL2 s (sourceRate s n u i) (sourceRate s n u k)‖ ≤ K * E^2 := by
    rw [pow_two]
    exact (norm_rateProductL2_le s _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hV i) (hV k) (norm_nonneg _) hE) hK)
  have hV' : ‖V‖ ≤ 3 * (Fintype.card Index : ℝ) * C * D +
      (Fintype.card ReducedRate : ℝ)^2 * C * K * E^2 := by
    unfold V cylinderReducedAcceleration
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Axis, ∑ _b : Index, C * D := by
          apply Finset.sum_le_sum
          intro i _
          apply (norm_sum_le _ _).trans
          exact Finset.sum_le_sum fun b _ => (hbound _ hA _ _).trans
            (mul_le_mul_of_nonneg_left (hW i (b,j)) hC)
        _ = _ := by simp [Finset.sum_const, Axis, nsmul_eq_mul]; ring
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : ReducedRate, ∑ _k : ReducedRate, C * (K * E^2) := by
          apply Finset.sum_le_sum
          intro i _
          apply (norm_sum_le _ _).trans
          exact Finset.sum_le_sum fun k _ => (hbound _ hA _ _).trans
            (mul_le_mul_of_nonneg_left (hP i k) hC)
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hW' : ‖W‖ ≤ 3*D := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Axis, D := Finset.sum_le_sum (fun i _ => hW i (i.succ,j))
      _ = _ := by simp [Finset.sum_const, Axis, nsmul_eq_mul]
  have hU : U = accelerationToCylinder s (V-W) := by
    change accelerationToCylinder s V - _ = _
    rw [map_sub]
    congr 1
    symm
    simp only [W, map_sum, sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
  have hVW : ‖V-W‖ ≤ L * (D + E^2) := by
    refine (norm_sub_le _ _).trans ((add_le_add hV' hW').trans ?_)
    dsimp [L]
    nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * (Fintype.card Index : ℝ)) hC) (sq_nonneg E),
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (Fintype.card ReducedRate : ℝ)) hC) hK) hD,
      sq_nonneg E]
  have hVBound : ‖V‖ ≤ L * (D + E^2) := by
    apply hV'.trans
    dsimp [L]
    nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 3 * (Fintype.card Index : ℝ)) hC) (sq_nonneg E),
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (Fintype.card ReducedRate : ℝ)) hC) hK) hD,
      hD, sq_nonneg E]
  constructor
  · exact (carrierOrdinaryWeightedNorm_acceleration_le hms _).trans
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hVBound)
  · rw [hU]
    exact (carrierOrdinaryWeightedNorm_acceleration_le hms _).trans
      (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hVW)

/-- At fixed spatial rescaling and carrier, one additional Sobolev
weight controls each actual projected shifted derivative. The bound is
independent of the cutoff. -/
theorem eLpNorm_cylinderRescaledMode_cutDerivative_le {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) (m n : ℕ) (i : Axis) (v : CylinderL2) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => cylinderCutDerivative Q n i v (l,k)))
      2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (ε⁻¹ + |Q|) *
        eLpNorm (cylinderRescaledMode ε (m+1) (fun l k => v (l,k))) 2 phaseFrequencyMeasure := by
  let g := cylinderCutDerivative Q n i v
  let B : ℝ := ε⁻¹ + |Q|
  have hB := add_nonneg (inv_nonneg.mpr hε.le) (abs_nonneg Q)
  have hC : ‖(B : ℂ)‖ₑ = ENNReal.ofReal B := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hB]
  rw [← hC, ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae ((cylinderRescaledMode_measurable ε m
    (f := fun l k => g (l,k)) (fun l =>
      (Lp.stronglyMeasurable g).measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable) ?_
  filter_upwards [cylinderCutDerivative_ae Q n i v] with p hp
  let X : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hX : 0 ≤ X := by unfold X; positivity
  change ‖(↑(X^m) : ℂ) * g p‖ ≤ ‖(B : ℂ) • ((↑(X^(m+1)) : ℂ) * v p)‖
  change g p = _ at hp
  rw [hp, norm_mul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hB, Real.norm_of_nonneg (pow_nonneg hX _), Real.norm_of_nonneg (pow_nonneg hX _)]
  by_cases hc : p ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hc, norm_mul, pow_succ, ← mul_assoc, ← mul_assoc]
    have hl : |(p.1 : ℝ)| ≤ X := by
      unfold X
      nlinarith only [sq_abs (p.1 : ℝ), sq_nonneg (|(p.1 : ℝ)| - 1/2),
        mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
    have hk : ‖p.2‖ ≤ ε⁻¹ * X := by
      apply (le_inv_mul_iff₀ hε).mpr
      unfold X
      nlinarith only [sq_nonneg (ε * ‖p.2‖ - 1/2), sq_nonneg (p.1 : ℝ)]
    have hmult : ‖auxModeMultiplier Q i p.1 p.2‖ ≤ B * X := by
      refine (norm_auxModeMultiplier_le Q i p.1 p.2).trans ?_
      unfold shiftedFrequency
      refine (norm_add_le _ _).trans ?_
      have ha : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, ha, mul_one]
      exact (add_le_add hk (mul_le_mul_of_nonneg_left hl (abs_nonneg Q))).trans_eq
        (by unfold B; ring)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hmult (pow_nonneg hX _)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hc, norm_zero, mul_zero]
    positivity

private theorem carrierRescaledNorm_order_mono (ε : ℝ) {m m' : ℕ} (h : m ≤ m') (v : CylinderL2) :
    eLpNorm (cylinderRescaledMode ε m (fun l k => v (l,k))) 2 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε m' (fun l k => v (l,k))) 2 phaseFrequencyMeasure := by
  have hm (l : ℤ) : Measurable (fun k => v (l,k)) :=
    (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)
  refine eLpNorm_mono (cylinderRescaledMode_measurable ε m hm).aestronglyMeasurable fun p => ?_
  let X : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  change ‖(↑(X^m) : ℂ) * v p‖ ≤ ‖(↑(X^m') : ℂ) * v p‖
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hX) _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX h) (norm_nonneg _)

set_option maxHeartbeats 1300000 in
/-- A single cutoff-independent bound on the reached rescaled rates
supplies both ordinary forcing prices needed for the compressed mean.
The powers of the inverse spatial scale and the shifted derivative
cost are displayed. -/
theorem exists_carrierOrdinaryWeightedNorm_flatForcing_rescaled_le {c : Constants}
    (P : ReducedTaylorData c) {s m : ℕ} (hms : 2*m ≤ s) :
    ∃ δ L K : ℝ, 0 < δ ∧ 0 ≤ L ∧ 0 ≤ K ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q B : ℝ), 0 ≤ B →
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      ‖configurationSources s n a u‖ < δ →
      (∀ k, eLpNorm (cylinderRescaledMode ε (s+3) (fun l ξ => u (.inr k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal B) →
      let E := K * (ε ^ (2*(s+2)))⁻¹ * B
      let G := ENNReal.ofReal (L * ((ε⁻¹ + |Q|)*E + E^2))
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode m (fun l k => f (l,k))) 2 phaseFrequencyMeasure ≤ G ∧
      eLpNorm (cylinderWeightedMode m (fun l k => U (l,k))) 2 phaseFrequencyMeasure ≤ G := by
  obtain ⟨δ,L,hδ,hL,hbound⟩ := exists_carrierOrdinaryWeightedNorm_flatForcing_le P hms
  obtain ⟨K,hK,hPrice⟩ := exists_cylinderCutToRate_rescaled_bound
  refine ⟨δ,L,K.toReal,hδ,hL,ENNReal.toReal_nonneg,?_⟩
  intro ε hε hε₁ Q B hB n a u j hFit hRate E G f U
  let S := (ε ^ (2*(s+2)))⁻¹
  let M := ε⁻¹ + |Q|
  have hS : 0 ≤ S := by unfold S; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hS) hB
  have hb (v : CylinderL2) {B' : ℝ} (hB' : 0 ≤ B')
      (hv : eLpNorm (cylinderRescaledMode ε (s+2) (fun l k => v (l,k))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal B') :
      ‖cylinderCutToRate s n v‖ ≤ K.toReal * S * B' := by
    have h := (hPrice hε hε₁ s n v).trans (mul_le_mul' le_rfl hv)
    have hP : K * ENNReal.ofReal S * ENNReal.ofReal B' ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    have hR := ENNReal.toReal_mono hP h
    simpa only [S, ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal hS,
      ENNReal.toReal_ofReal hB'] using hR
  have hR k : ‖sourceRate s n u k‖ ≤ E :=
    hb (u (.inr k)) hB ((carrierRescaledNorm_order_mono ε (by omega) _).trans (hRate k))
  have hD (i : Axis) k : ‖sourceRateDerivative s n Q u i k‖ ≤ M * E := by
    have hE' := (eLpNorm_cylinderRescaledMode_cutDerivative_le hε Q (s+2) n i (u (.inr k))).trans
      (mul_le_mul' le_rfl (hRate k))
    rw [← ENNReal.ofReal_mul hM] at hE'
    refine (hb _ (mul_nonneg hM hB) hE').trans_eq ?_
    dsimp [E, M, S]
    ring
  exact hbound n Q a u j E (M*E) hE (mul_nonneg hM hE) hFit hR hD

end QG.Scalar.Geometry.AuxiliaryPrice
