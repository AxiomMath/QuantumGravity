import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDividedCoefficients

/-! Pointwise prices in the fitted divided chart, independent of the high Fourier norm. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private exists_nearZero_differential_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
open private hasDerivAt_evalMode_lifted_axis from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
theorem exists_carrierDividedCoefficient_pointwise_prices {c : Constants}
    (P : ReducedTaylorData c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {s : ℕ} (hs : 0 < s) (Q : ℝ) (A : ReducedComponent → HarmonicLp 1)
        {Z W : ℝ}, 0 ≤ Z → 0 ≤ W → P.Fits s A →
      let f (j : ReducedComponent) := sourceDensity s (A j)
      let d i (j : ReducedComponent) := phaseModeDerivative Q i (f j)
      let v i (θ : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (d i j) θ x).re
      let z (θ : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (f j) θ x).re
      let L k := normalizedCylinderCoefficient s (coefficientTail P s A k)
      let dL i k := normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s A k)
      (∀ θ x, (∀ k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        (∀ j, evalMode Q (f j) θ x = (z θ x j : ℂ)) ∧ ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ Z ∧
        (∀ i, ‖v i θ x‖ ≤ W)) →
      (∀ k, ModeConjugateSymmetric (fun l ξ => L k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => L k (l,ξ)) θ x).re‖ ≤ K*Z)) ∧
      (∀ i k θ x, ‖(evalMode 0 (fun l ξ => dL i k (l,ξ)) θ x).re‖ ≤ K*W) := by
  classical
  choose d₀ K₀ hd hK₀ hDiff using fun k : ReducedCoefficient =>
    exists_nearZero_differential_bound (reducedCoefficient c k) ((P.hasSeries k).hasFPowerSeriesAt.analyticAt)
  let δ := Finset.univ.inf' Finset.univ_nonempty d₀
  let K := ∑ k, K₀ k
  let N := ‖auxFourierNormalization‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => hK₀ k
  refine ⟨δ,N*K,(Finset.lt_inf'_iff _).2 fun k _ => hd k,mul_nonneg (norm_nonneg _) hK,?_⟩
  intro s hs Q A Z W hZ hW hFit f d v z L₀ dL₀ hRead₀
  have hAll (i : Axis) (k : ReducedCoefficient) :
      (ModeConjugateSymmetric (fun l ξ => L₀ k (l,ξ)) ∧
        ∀ θ x, ‖(evalMode 0 (fun l ξ => L₀ k (l,ξ)) θ x).re‖ ≤ N*K*Z) ∧
      (∀ θ x, ‖(evalMode 0 (fun l ξ => dL₀ i k (l,ξ)) θ x).re‖ ≤ N*K*W) := by
    let L := L₀ k
    let dL := dL₀ i k
    have hf j := sourceDensity_measurable s (A j)
    have hNear : δ ≤ d₀ k := Finset.inf'_le _ (Finset.mem_univ k)
    have hSmall : K₀ k ≤ K := Finset.single_le_sum (f := K₀) (fun q _ => hK₀ q) (Finset.mem_univ k)
    have hRead (θ : ℝ) (x : Space3) :
        z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k) ∧
          (∀ j, evalMode Q (f j) θ x = (z θ x j : ℂ)) ∧ ‖z θ x‖ < d₀ k ∧
          ‖z θ x‖ ≤ Z ∧ ‖v i θ x‖ ≤ W :=
      ⟨(hRead₀ θ x).1 k,(hRead₀ θ x).2.1,((hRead₀ θ x).2.2.1.trans_le hNear),
        (hRead₀ θ x).2.2.2.1, (hRead₀ θ x).2.2.2.2 i⟩
    have hEval (θ : ℝ) (x : Space3) : evalMode Q (fun l ξ => L (l,ξ)) θ x =
        ((auxFourierNormalization * (reducedCoefficient c k (z θ x) - reducedCoefficient c k 0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul]
      exact evalMode_normalizedCylinderCoefficient_reachedTail P s Q θ x A hFit (z θ x)
        (hRead θ x).2.1 k (hRead θ x).1
    have hLr : ModeConjugateSymmetric (fun l ξ => L (l,ξ)) := by
      apply modeConjugateSymmetric_of_real_evalMode Q (cylinderL1_readout_measurable L)
        ((cylinderL1_readout_modeNorm L).trans_lt enorm_lt_top)
      intro θ x
      rw [hEval,Complex.star_def,Complex.conj_ofReal]
    have hSup (θ : ℝ) (x : Space3) : ‖(evalMode 0 (fun l ξ => L (l,ξ)) θ x).re‖ ≤ N*K₀ k*Z := by
      rw [← evalMode_change_carrier Q 0 θ x (fun l ξ => L (l,ξ)), hEval,Complex.ofReal_re,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (((hDiff k _ (hRead _ x).2.2.1).2.2).trans
        (mul_le_mul_of_nonneg_left (hRead _ x).2.2.2.1 (hK₀ k))) (norm_nonneg _)
    have hGradSup (φ : ℝ) (x : Space3) :
        ‖(evalMode 0 (fun l ξ => dL (l,ξ)) φ x).re‖ ≤ N*K₀ k*W := by
      let θ := φ + 0*x 2 - Q*x 2
      let line (t : ℝ) := x + t • axis i
      have hline : line 0 = x := by simp [line]
      have hZ : HasDerivAt (fun t => z θ (line t)) (v i θ x) 0 := by
        apply hasDerivAt_pi.mpr
        intro j
        have hMoment : modeSourceNorm 1 1 (f j) < ∞ :=
          (modeSourceNorm_order_mono hs 1 _).trans_lt ((modeSourceNorm_sourceDensity s (A j)).trans_lt enorm_lt_top)
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
          (hasDerivAt_evalMode_lifted_axis Q θ x i (hf j) hMoment)
      obtain ⟨hd,hDb,_⟩ := hDiff k (z θ x) (hRead θ x).2.2.1
      have hd' : HasFDerivAt (reducedCoefficient c k) (fderiv ℝ (reducedCoefficient c k) (z θ x))
          (z θ (line 0)) := by rw [hline]; exact hd
      have hh := (((hd'.comp_hasDerivAt 0 hZ).sub_const (reducedCoefficient c k 0)).const_mul auxFourierNormalization)
      have hReadGrad := hasLineDerivAt_normalizedCylinderCoefficient s hs Q θ x i (coefficientTail P s A k)
      change HasDerivAt (fun t => (evalMode Q (fun l ξ => L (l,ξ)) θ (line t)).re)
        (evalMode Q (fun l ξ => dL (l,ξ)) θ x).re 0 at hReadGrad
      simp_rw [hEval,Complex.ofReal_re] at hReadGrad
      have hEq := hReadGrad.unique hh
      rw [← evalMode_change_carrier Q 0 φ x (fun l ξ => dL (l,ξ))]
      change ‖(evalMode Q (fun l ξ => dL (l,ξ)) θ x).re‖ ≤ _
      rw [hEq,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ (reducedCoefficient c k) (z θ x)).le_opNorm _).trans
        (mul_le_mul hDb (hRead θ x).2.2.2.2 (norm_nonneg _) (hK₀ k))) (norm_nonneg _)
    have h' : N*K₀ k ≤ N*K := mul_le_mul_of_nonneg_left hSmall (norm_nonneg _)
    exact ⟨⟨hLr,fun θ x => (hSup θ x).trans (mul_le_mul_of_nonneg_right h' hZ)⟩,
      fun θ x => (hGradSup θ x).trans (mul_le_mul_of_nonneg_right h' hW)⟩
  exact ⟨fun k => (hAll 0 k).1,fun i k => (hAll i k).2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
