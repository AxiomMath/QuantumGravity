import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCoefficientGradientHigh
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedGradientReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierPhysicalCoefficientDerivatives

/-! Tame prices on the normalized coefficients and the exact lifted
principal derivatives in the divided wave equation. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 8000

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private exists_rescaled_normalizedTaylorTail_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient
open private exists_nearZero_differential_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
open private hasDerivAt_evalMode_lifted_axis from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing

set_option maxHeartbeats 2400000 in
/-- Actual Taylor-tail multiplier and lifted derivative prices. Both high
bounds use the ordinary order of the reached configuration and its full
lifted derivative. The low bounds use their physical pointwise norms. -/
theorem exists_carrierDividedCoefficient_tame_prices {c : Constants}
    (P : ReducedTaylorData c) (k : ReducedCoefficient) {s m : ℕ} (hs : 0 < s) (hm : 2 ≤ m) :
    ∃ δ₀ δ₁ K : ℝ, ∃ δ J F : ℝ≥0∞,
      0 < δ₀ ∧ 0 < δ₁ ∧ 0 ≤ K ∧ 0 < δ ∧ J < ∞ ∧ F < ∞ ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ (Q : ℝ) (A : ReducedComponent → HarmonicLp 1)
        (i : Axis) {U : ℝ≥0∞} {Z W : ℝ},
      P.Fits s A → ‖A‖ < δ₀ → U < ∞ → J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * U ≤ δ →
      let f (j : ReducedComponent) := sourceDensity s (A j)
      let d (j : ReducedComponent) := phaseModeDerivative Q i (f j)
      let v (θ : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (d j) θ x).re
      let z (θ : ℝ) (x : Space3) (j : ReducedComponent) := (evalMode Q (f j) θ x).re
      let L := normalizedCylinderCoefficient s (coefficientTail P s A k)
      let dL := normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s A k)
      (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k) ∧
        (∀ j, evalMode Q (f j) θ x = (z θ x j : ℂ)) ∧ ‖z θ x‖ < δ₁ ∧ ‖z θ x‖ ≤ Z ∧ ‖v θ x‖ ≤ W) →
      (∀ j, carrierRescaledNorm ε m (f j) ≤ U ∧ carrierRescaledNorm ε m (d j) ≤ U) →
      (ModeConjugateSymmetric (fun l ξ => L (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => L (l,ξ)) θ x).re‖ ≤ K*Z) ∧
        carrierRescaledNorm ε m (fun l ξ => L (l,ξ)) ≤ F*U) ∧
      (ModeConjugateSymmetric (fun l ξ => dL (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => dL (l,ξ)) θ x).re‖ ≤ K*W) ∧
        carrierRescaledNorm ε m (fun l ξ => dL (l,ξ)) ≤ F*U) := by
  obtain ⟨δ₀,hδ₀,F,hF,hHigh⟩ := exists_rescaled_normalizedTaylorTail_le s m (P.series k)
    (P.inner_pos k) ((P.inner_lt k).trans_le (P.hasSeries k).r_le)
  obtain ⟨δ₁,K,hδ₁,hK,hDiff⟩ := exists_nearZero_differential_bound (reducedCoefficient c k)
    ((P.hasSeries k).hasFPowerSeriesAt.analyticAt)
  obtain ⟨δ,G,hδ,hG,hGrad⟩ := exists_carrierPrincipalCoefficient_liftedGradient_high hs P k m
  obtain ⟨J,hJ,hL1⟩ := exists_cylinderRescaledL1_bound
  let N := ‖auxFourierNormalization‖
  refine ⟨δ₀,δ₁,N*K,δ,J,max F G,hδ₀,hδ₁,mul_nonneg (norm_nonneg _) hK,hδ,hJ,max_lt hF hG,?_⟩
  intro ε hε Q A i U Z W hFit hA hU hSmall f d v z L dL hRead hHighIn
  have hf j := sourceDensity_measurable s (A j)
  have hLow {b : ModeDensity} (hb : ∀ l, Measurable (b l))
      (hbh : carrierRescaledNorm ε m b ≤ U) :
      modeSourceNorm 0 1 b ≤ J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * U :=
    (hL1 hε hb).trans (mul_le_mul' le_rfl ((carrierRescaledNorm_order_mono_density ε hm hb).trans hbh))
  obtain ⟨hGr,hGh⟩ := hGrad ε Q i A hFit hSmall hU
    (fun θ x => ⟨z θ x,(hRead θ x).1,(hRead θ x).2.1⟩)
    (fun j => ⟨hLow (hf j) (hHighIn j).1,hLow (phaseModeDerivative_measurable Q i (hf j)) (hHighIn j).2⟩)
    hHighIn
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
  have hSup (θ : ℝ) (x : Space3) : ‖(evalMode 0 (fun l ξ => L (l,ξ)) θ x).re‖ ≤ N*K*Z := by
    rw [← evalMode_change_carrier Q 0 θ x (fun l ξ => L (l,ξ)), hEval,Complex.ofReal_re,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((hDiff _ (hRead _ x).2.2.1).2.2).trans
      (mul_le_mul_of_nonneg_left (hRead _ x).2.2.2.1 hK)) (norm_nonneg _)
  have hGradSup (φ : ℝ) (x : Space3) :
      ‖(evalMode 0 (fun l ξ => dL (l,ξ)) φ x).re‖ ≤ N*K*W := by
    let θ := φ + 0*x 2 - Q*x 2
    let line (t : ℝ) := x + t • axis i
    have hline : line 0 = x := by simp [line]
    have hZ : HasDerivAt (fun t => z θ (line t)) (v θ x) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      have hMoment : modeSourceNorm 1 1 (f j) < ∞ :=
        (modeSourceNorm_order_mono hs 1 _).trans_lt ((modeSourceNorm_sourceDensity s (A j)).trans_lt enorm_lt_top)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_evalMode_lifted_axis Q θ x i (hf j) hMoment)
    obtain ⟨hd,hDb,_⟩ := hDiff (z θ x) (hRead θ x).2.2.1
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
      (mul_le_mul hDb (hRead θ x).2.2.2.2 (norm_nonneg _) hK)) (norm_nonneg _)
  exact ⟨⟨hLr,hSup,(hHigh A hA ε hU (fun j => (hHighIn j).1)).2.trans
    (mul_le_mul' (le_max_left _ _) le_rfl)⟩,hGr,hGradSup,hGh.trans (mul_le_mul' (le_max_right _ _) le_rfl)⟩

open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace

set_option maxHeartbeats 3500000 in
/-- The actual divided principal and quadratic multipliers on a real reached
state share one pair of high and physical prices. The gradient high price
is supplied by the attained spatial rate and the discarded entrance. -/
theorem exists_reached_carrierDividedCoefficient_tame_prices {c : Constants}
    (P : ReducedTaylorData c) {s m : ℕ} (hs : 2 ≤ s) (hm : 2 ≤ m) :
    ∃ δ₀ δ₁ K Jtail : ℝ, ∃ δ J : ℝ≥0∞,
      0 < δ₀ ∧ 0 < δ₁ ∧ 0 ≤ K ∧ 0 ≤ Jtail ∧ 0 < δ ∧ J < ∞ ∧
      ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (g : Axis → ReducedComponent → CylinderL2)
        {H E G Z W B : ℝ}, 0 ≤ H → 0 ≤ E → 0 ≤ G → 0 ≤ B → 0 ≤ W →
      let A := configurationSources s n a u
      let z (θ : ℝ) (x : Space3) (j : ReducedComponent) :=
        (evalMode Q (sourceDensity s (A j)) θ x).re
      let U := H+E+G
      let C k := normalizedCylinderCoefficient s (coefficientTail P s A k)
      let dC (i : Axis) (k : ReducedCoefficient) := normalizedCylinderCoefficientDerivative s
        (by omega : 0 < s) Q i (coefficientTail P s A k)
      u.FourierReal → (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      P.Fits s A → ‖A‖ < δ₀ →
      J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal U ≤ δ →
      (∀ θ x, (∀ k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
        ‖z θ x‖ < δ₁ ∧ ‖z θ x‖ ≤ Z) →
      (∀ i j l, (fun ξ => g i j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ (i : Axis) j, u (.inr (i.succ,j)) = cylinderCut n (g i j) + cylinderCutDerivative Q n i (u (.inl j))) →
      (∀ j, carrierRescaledNorm ε m (sourceDensity s (A j)) ≤ ENNReal.ofReal H) →
      (∀ (i : Axis) j, carrierRescaledNorm ε m (fun l ξ => u (.inr (i.succ,j)) (l,ξ)) ≤ ENNReal.ofReal E) →
      (∀ i j, carrierRescaledNorm ε m (fun l ξ => g i j (l,ξ)) ≤ ENNReal.ofReal G) →
      (∀ i j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g i j (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal B) →
      (∀ (i : Axis) j θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr (i.succ,j)))).re‖ ≤ W) →
      (∀ k, ModeConjugateSymmetric (fun l ξ => C k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => C k (l,ξ)) θ x).re‖ ≤ K*Z) ∧
        carrierRescaledNorm ε m (fun l ξ => C k (l,ξ)) ≤ ENNReal.ofReal (K*U)) ∧
      (∀ i k, ModeConjugateSymmetric (fun l ξ => dC i k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => dC i k (l,ξ)) θ x).re‖ ≤ K*(W+Jtail*(1+(n : ℝ)^2)⁻¹*B)) ∧
        carrierRescaledNorm ε m (fun l ξ => dC i k (l,ξ)) ≤ ENNReal.ofReal (K*U)) := by
  classical
  choose δ₀ δ₁ K δ J F hδ₀ hδ₁ hK hδ hJ hF hPrice using
    fun k => exists_carrierDividedCoefficient_tame_prices P k (by omega : 0 < s) hm
  obtain ⟨Jtail,hJtail,hGrad⟩ := exists_reached_liftedConfigurationGradient_readout_le
  let r₀ := Finset.univ.inf' Finset.univ_nonempty δ₀
  let r₁ := Finset.univ.inf' Finset.univ_nonempty δ₁
  let r := Finset.univ.inf' Finset.univ_nonempty δ
  let L := ∑ k, J k
  let C := ∑ k, (K k + (F k).toReal)
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ => add_nonneg (hK k) ENNReal.toReal_nonneg
  have hC₁ (k : ReducedCoefficient) : K k ≤ C :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
      (Finset.single_le_sum (f := fun k => K k + (F k).toReal)
        (fun i _ => add_nonneg (hK i) ENNReal.toReal_nonneg) (Finset.mem_univ k))
  have hCF (k : ReducedCoefficient) : (F k).toReal ≤ C :=
    (le_add_of_nonneg_left (hK k)).trans
      (Finset.single_le_sum (f := fun k => K k + (F k).toReal)
        (fun i _ => add_nonneg (hK i) ENNReal.toReal_nonneg) (Finset.mem_univ k))
  refine ⟨r₀,r₁,C,Jtail,r,L,?_,?_,hC,hJtail,?_,ENNReal.sum_lt_top.mpr (fun k _ => hJ k),?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun k _ => hδ₀ k
  · exact (Finset.lt_inf'_iff _).2 fun k _ => hδ₁ k
  · exact (Finset.lt_inf'_iff _).2 fun k _ => hδ k
  intro ε hε n Q a u g H E G Z W B hH hE hG hB hW
    A z U M dM hu ha hFit hNear hSmall hRead hg hComp hHigh hvHigh hgHigh hgEight hLow
  have hAll (i : Axis) (k : ReducedCoefficient) :
      (ModeConjugateSymmetric (fun l ξ => M k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => M k (l,ξ)) θ x).re‖ ≤ C*Z) ∧
        carrierRescaledNorm ε m (fun l ξ => M k (l,ξ)) ≤ ENNReal.ofReal (C*U)) ∧
      (ModeConjugateSymmetric (fun l ξ => dM i k (l,ξ)) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => dM i k (l,ξ)) θ x).re‖ ≤ C*(W+Jtail*(1+(n : ℝ)^2)⁻¹*B)) ∧
        carrierRescaledNorm ε m (fun l ξ => dM i k (l,ξ)) ≤ ENNReal.ofReal (C*U)) := by
    have hU : 0 ≤ U := add_nonneg (add_nonneg hH hE) hG
    have hJk : J k ≤ L := Finset.single_le_sum (f := J) (fun _ _ => zero_le) (Finset.mem_univ k)
    have hdk : r ≤ δ k := Finset.inf'_le _ (Finset.mem_univ k)
    have hD : J k * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal U ≤ δ k :=
      (mul_le_mul' (mul_le_mul' hJk le_rfl) le_rfl).trans (hSmall.trans hdk)
    have hZ : 0 ≤ Z := (norm_nonneg _).trans (hRead 0 0).2.2
    have hW' : 0 ≤ W+Jtail*(1+(n : ℝ)^2)⁻¹*B :=
      add_nonneg hW (mul_nonneg (mul_nonneg hJtail (inv_nonneg.mpr
        (add_nonneg zero_le_one (sq_nonneg _)))) hB)
    have hδ₀k : r₀ ≤ δ₀ k := Finset.inf'_le _ (Finset.mem_univ k)
    have hδ₁k : r₁ ≤ δ₁ k := Finset.inf'_le _ (Finset.mem_univ k)
    have hh := hPrice k hε Q A i hFit (hNear.trans_le hδ₀k)
      ENNReal.ofReal_lt_top hD
      (fun θ x => ⟨(hRead θ x).1 k,fun j => evalMode_eq_ofReal_re
        (modeConjugateSymmetric_configurationSources s n a ha u hu j) θ x,
        (hRead θ x).2.1.trans_le hδ₁k,
        (hRead θ x).2.2,hGrad hs n Q a u i (g i) hB hW (hg i) (hComp i) (hgEight i) (hLow i) θ x⟩)
      (fun j => by
        refine ⟨(hHigh j).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
        · dsimp [U]; linarith
        · exact (carrierRescaledNorm_reachedConfiguration_liftedGradient_le ε m s n Q a u i j (g i j)
            (hg i j) (hComp i j)).trans ((add_le_add (hvHigh i j) (hgHigh i j)).trans
              (by rw [← ENNReal.ofReal_add hE hG]; exact ENNReal.ofReal_le_ofReal (by dsimp [U]; linarith))))
    have hFF : F k * ENNReal.ofReal U ≤ ENNReal.ofReal (C*U) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal (hF k).ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCF k) hU)
    exact ⟨⟨hh.1.1,fun θ x => (hh.1.2.1 θ x).trans (mul_le_mul_of_nonneg_right (hC₁ k) hZ),
      hh.1.2.2.trans hFF⟩,hh.2.1,
      fun θ x => (hh.2.2.1 θ x).trans (mul_le_mul_of_nonneg_right (hC₁ k) hW'),hh.2.2.2.trans hFF⟩
  exact ⟨fun k => (hAll 0 k).1,fun i k => (hAll i k).2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
