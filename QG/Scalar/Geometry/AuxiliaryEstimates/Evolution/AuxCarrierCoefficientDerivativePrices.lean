import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRowBounds

/-! Fourier L¹ prices for the actual derivatives of the undivided
coefficient matrices in the ordinary cylinder energy. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private contDiffAt_cylinderUndividedCoefficient from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives
open private contDiffAt_apply_complex_bilinear from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
open private sourceDerivative_finite from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2200000 in
/-- The analytic coefficient substitution on a fixed small harmonic
ball has a uniformly bounded ordinary Fourier L¹ time derivative. -/
theorem exists_cylinderUndividedCoefficient_time_derivative_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Z : ℝ → ReducedComponent → HarmonicLp 1) (t : ℝ)
        (V : ReducedComponent → HarmonicLp 1),
        ‖Z t‖ < δ → HasDerivAt Z V t →
        ∀ q, ∃ d : CylinderL1,
          HasDerivAt (fun τ => cylinderUndividedCoefficient P M s (Z τ) q) d t ∧ ‖d‖ ≤ K * ‖V‖ := by
  let F (q : Option ReducedCoefficient) (z : ReducedComponent → HarmonicLp 1) :=
    cylinderUndividedCoefficient P M s z q
  have hNear := eventually_cylinderCompressed_nearFlat P M s
  obtain ⟨hP,hM,_⟩ := hNear.self_of_nhds
  let K := (∑ q, ‖fderiv ℝ (F q) 0‖) + 1
  have hK : 0 < K := by
    dsimp only [K]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_lt_one
  have hBound : ∀ᶠ z : ReducedComponent → HarmonicLp 1 in 𝓝 0,
      ∀ q, ‖fderiv ℝ (F q) z‖ < K := by
    apply eventually_all.mpr
    intro q
    have h := ((contDiffAt_cylinderUndividedCoefficient P M s 0 hP hM q
      : ContDiffAt ℝ 1 (F q) 0).continuousAt_fderiv one_ne_zero).norm
    refine h.eventually (gt_mem_nhds ?_)
    have hq := Finset.single_le_sum (f := fun q => ‖fderiv ℝ (F q) 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
    exact hq.trans_lt (lt_add_one _)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hNear.and hBound)
  refine ⟨δ,K,hδ,hK,fun Z t V hZ hV q => ?_⟩
  obtain ⟨⟨hPt,hMt,_⟩,hD⟩ := hBall (show Z t ∈ ball 0 δ by
    simpa only [mem_ball, dist_zero_right] using hZ)
  have hd := ((contDiffAt_cylinderUndividedCoefficient P M s (Z t) hPt hMt q
    : ContDiffAt ℝ 1 (F q) (Z t)).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨fderiv ℝ (F q) (Z t) V, hd.comp_hasDerivAt t hV,
    ((fderiv ℝ (F q) (Z t)).le_opNorm V).trans
      (mul_le_mul_of_nonneg_right (hD q).le (norm_nonneg V))⟩

/-- One spatial derivative of a normalized coefficient spends one of
its harmonic source weights, at the exact shifted multiplier price. -/
theorem enorm_normalizedCylinderCoefficientDerivative_le
    (s : ℕ) (hs : 0 < s) (Q : ℝ) (i : Axis) (a : HarmonicLp 1) :
    ‖normalizedCylinderCoefficientDerivative s hs Q i a‖ₑ ≤
      ENNReal.ofReal |auxFourierNormalization| * (ENNReal.ofReal (1 + |Q|) * ‖a‖ₑ) := by
  let f := sourceOfMode (sourceDerivative_finite s hs Q i a)
  have hNorm : ‖f‖ₑ ≤ ENNReal.ofReal (1 + |Q|) * ‖a‖ₑ := by
    rw [← modeSourceNorm_sourceDensity 0, modeSourceNorm_congr_ae
      (sourceDensity_sourceOfMode (sourceDerivative_finite s hs Q i a))]
    refine (modeSourceNorm_phaseModeDerivative_le Q i 0 (sourceDensity_measurable s a)).trans ?_
    rw [show ‖((1 + |Q| : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (1 + |Q|) by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    exact mul_le_mul' le_rfl
      ((modeSourceNorm_order_mono hs 1 _).trans_eq (modeSourceNorm_sourceDensity s a))
  have hNorm' : ‖normalizedCylinderCoefficient 0 f‖ₑ ≤
      ENNReal.ofReal |auxFourierNormalization| * ‖f‖ₑ := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _)] using
      ENNReal.ofReal_le_ofReal (normalizedCylinderCoefficient_norm_le 0 f)
  exact hNorm'.trans (mul_le_mul' le_rfl hNorm)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2200000 in
/-- All spatial rows of the actual undivided system admit a common
ordinary L¹ bound for their physical divergence on a fixed small ball. -/
theorem exists_cylinderUndividedSpaceTail_derivative_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) (hs : 0 < s) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Z : ReducedComponent → HarmonicLp 1), ‖Z‖ < δ →
      ∀ (Q : ℝ) (i : Axis) (b k : Index), ∃ d : CylinderL1,
        ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i
          (cylinderUndividedSpaceTail P M s Z i b k) ∧
        ‖d‖ ≤ K * (1 + |Q|) := by
  let F (q : ReducedCoefficient) (Z : ReducedComponent → HarmonicLp 1) :=
    undividedCoefficientTail P M s Z q
  obtain ⟨hP,hM,_⟩ := (eventually_cylinderCompressed_nearFlat P M s).self_of_nhds
  let B := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum
  have hB : ContDiffAt ℝ 1 B 0 :=
    (sourceTaylorSum_smooth_and_density s M.series 0 M.inner_pos
      (M.inner_lt.trans_le M.hasSeries.r_le) hM).1.of_le (by decide)
  have hF (q : ReducedCoefficient) : ContinuousAt (F q) 0 := by
    let A := (sourceTaylorExpansion s (coordinateTaylorCoefficient (P.series q))).sum
    have hA : ContDiffAt ℝ 1 A 0 :=
      (sourceTaylorSum_smooth_and_density s (P.series q) 0 (P.inner_pos q)
        ((P.inner_lt q).trans_le (P.hasSeries q).r_le) (hP q)).1.of_le (by decide)
    have h := (hA.add (hB.const_smul (reducedCoefficient c q 0 : ℂ))).add
      (contDiffAt_apply_complex_bilinear (sourceProductCLM s) hB hA)
    exact h.continuousAt
  let J := (∑ q, ‖F q 0‖) + 1
  have hJ : 0 < J := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) zero_lt_one
  have hNear : ∀ᶠ Z : ReducedComponent → HarmonicLp 1 in 𝓝 0, ∀ q, ‖F q Z‖ < J := by
    apply eventually_all.mpr
    intro q
    refine (hF q).norm.eventually (gt_mem_nhds ?_)
    have hq := Finset.single_le_sum (f := fun q => ‖F q 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
    exact hq.trans_lt (lt_add_one _)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let K := (1 + |auxFourierNormalization|) * J
  have hK : 0 < K := mul_pos (by positivity) hJ
  refine ⟨δ,K,hδ,hK,fun Z hZ Q i b k => ?_⟩
  have hNonzero (j : Index) : ∃ d : CylinderL1,
      ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i
        (normalizedCylinderCoefficient s (F (.inl (i,j)) Z)) ∧
      ‖d‖ ≤ K * (1 + |Q|) := by
    let f := F (.inl (i,j)) Z
    refine ⟨normalizedCylinderCoefficientDerivative s hs Q i f,
      normalizedCylinderCoefficientDerivative_ae s hs Q i f, ?_⟩
    have hf : ‖f‖ ≤ J := (hBall (show Z ∈ ball 0 δ by
      simpa only [mem_ball, dist_zero_right] using hZ) _).le
    have h := enorm_normalizedCylinderCoefficientDerivative_le s hs Q i f
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + |Q|),
      ← ENNReal.ofReal_mul (abs_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h |>.trans (by
      dsimp only [K]
      rw [mul_assoc, mul_comm J]
      gcongr
      linarith)
  induction b using Fin.cases <;> induction k using Fin.cases
  · exact hNonzero 0
  · exact hNonzero _
  · exact hNonzero _
  · refine ⟨0, ?_, by simpa using mul_nonneg hK.le (show 0 ≤ 1 + |Q| by positivity)⟩
    filter_upwards [Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure] with p hp
    change (0 : CylinderL1) p = 0 at hp
    change (0 : CylinderL1) p = auxModeMultiplier Q i p.1 p.2 * (0 : CylinderL1) p
    rw [hp, mul_zero]

end QG.Scalar.Geometry.AuxiliaryPrice
