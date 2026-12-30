import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitGradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUniformEntrancePrices

/-! Compatibility prices the lifted derivative in the higher-order mean forcing. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeNorm_sub_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 6000
set_option maxHeartbeats 6500000

/-- The full reached configuration and its lifted derivative have
ordinary Fourier L¹ prices at any available order. The lifted
derivative is paid by the actual reached spatial rate and the discarded
entrance tail, with constants independent of the carrier. -/
theorem liftedCoefficientInputs_weighted_L1_le_of_compatible
    (m s n : ℕ) (Q : ℝ) (i : Axis) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (v₀ : ReducedRate → CylinderL2)
    (G : ReducedRate → ModeDensity) {H₀ H₁ E₀ E : ℝ≥0∞}
    (hA : ∀ j, modeSourceNorm m 1 (sourceDensity s (a j)) ≤ H₀)
    (hU : ∀ j, modeSourceNorm m 1 (fun l k => u (.inl j) (l,k)) ≤ H₁)
    (hV : ∀ j, modeSourceNorm m 1 (fun l k => u (.inr (i.succ,j)) (l,k)) ≤ E)
    (hG : ∀ j, modeSourceNorm m 1 (G (i.succ,j)) ≤ E₀)
    (hRep : ∀ j, ⇑(v₀ (i.succ,j)) =ᵐ[phaseFrequencyMeasure] fun p => G (i.succ,j) p.1 p.2)
    (hGrad : ∀ j l, (fun k => v₀ (i.succ,j) (l,k)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity s (a j)) l)
    (hCompat : ∀ j, u (.inr (i.succ,j)) =
      cylinderCut n (v₀ (i.succ,j)) + cylinderCutDerivative Q n i (u (.inl j))) :
    ∀ k, modeSourceNorm m 1 (liftedCoefficientInputs s Q i (configurationSources s n a u) k) ≤
      max (H₀+H₁) (E+(E₀+E₀)) := by
  rintro ⟨b,j⟩
  cases b
  · have ha l : sourceDensity s (configurationSources s n a u j) l =ᵐ[volume]
        (sourceDensity s (a j) + fun l k => cylinderCut n (u (.inl j)) (l,k)) l :=
      (sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l).trans
        ((EventuallyEq.rfl : sourceDensity s (a j) l =ᵐ[volume] sourceDensity s (a j) l).add
          (cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l))
    change modeSourceNorm m 1 (sourceDensity s (configurationSources s n a u j)) ≤ _
    rw [modeSourceNorm_congr_ae ha]
    have hCut := (modeSourceNorm_cylinderCut_le_of_ae m n (u (.inl j))
      (fun l k => u (.inl j) (l,k)) (EventuallyEq.rfl)).trans (hU j)
    exact (modeSourceNorm_add_le m le_rfl _ _).trans
      ((add_le_add (hA j) hCut).trans (le_max_left _ _))
  · let g := v₀ (i.succ,j)
    let v := u (.inr (i.succ,j))
    let f (w : CylinderL2) : ModeDensity := fun l k => w (l,k)
    have hh := phaseModeDerivative_reachedConfiguration_ae s n Q a u i j g (hGrad j) (hCompat j)
    have he l : phaseModeDerivative Q i (sourceDensity s (configurationSources s n a u j)) l
        =ᵐ[volume] (f v + (f g-f (cylinderCut n g))) l := by
      refine (cylinder_ae_section hh l).trans ?_
      filter_upwards [cylinder_ae_section (Lp.coeFn_add v (g-cylinderCut n g)) l,
        cylinder_ae_section (Lp.coeFn_sub g (cylinderCut n g)) l] with k hv hg
      simp only [f,Pi.add_apply,Pi.sub_apply]
      change (v+(g-cylinderCut n g)) (l,k) = _
      rw [hv,Pi.add_apply,hg,Pi.sub_apply]
    have hOrig : modeSourceNorm m 1 (f g) ≤ E₀ :=
      (modeSourceNorm_congr_ae (cylinder_ae_section (hRep j))).trans_le (hG j)
    have hProj := (modeSourceNorm_cylinderCut_le_of_ae m n g
      (G (i.succ,j)) (hRep j)).trans (hG j)
    change modeSourceNorm m 1 (phaseModeDerivative Q i (sourceDensity s (configurationSources s n a u j))) ≤ _
    rw [modeSourceNorm_congr_ae he]
    exact (modeSourceNorm_add_le m le_rfl _ _).trans
      ((add_le_add (hV j) ((modeNorm_sub_le m le_rfl _ _).trans (add_le_add hOrig hProj))).trans
        (le_max_right _ _))

/-- A weighted ordinary L¹ bound on the actual configuration and its
compatible lifted gradient controls the normalized coefficient
derivative in the same ordinary cylindrical order. -/
theorem exists_normalizedCoefficientDerivative_weighted_L1
    {c : Constants} (P : ReducedTaylorData c) (q : ReducedCoefficient) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
      ∀ {s : ℕ} (hs : 0 < s) (Q : ℝ) (i : Axis)
        (Z : ReducedComponent → HarmonicLp 1) {h : ℝ≥0∞}, h ≤ δ →
      P.Fits s Z → (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
      (∀ t x, (fun j => (evalMode Q (sourceDensity s (Z j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) (P.radius q)) →
      (∀ k, modeSourceNorm (2*m) 1 (liftedCoefficientInputs s Q i Z k) ≤ h) →
      eLpNorm (cylinderWeightedMode m (fun l k => normalizedCylinderCoefficientDerivative
        s hs Q i (coefficientTail P s Z q) (l,k))) 1 phaseFrequencyMeasure ≤ K*h := by
  obtain ⟨δ,K,hδ,hK,hBound⟩ := exists_normalizedCoefficientDerivative_frozen_split P q m
  refine ⟨δ,K,hδ,hK,?_⟩
  intro s hs Q i Z h hh hFit hReal hBall hk
  have hzero j : carrierRescaledNorm 1 m
      (liftedCoefficientInputs s Q i Z j - liftedCoefficientInputs s Q i Z j) ≤ 0 := by
    rw [sub_self]
    change eLpNorm (cylinderRescaledMode 1 m 0) 2 phaseFrequencyMeasure ≤ 0
    rw [show cylinderRescaledMode 1 m 0 = 0 from funext fun p => by simp [cylinderRescaledMode],
      eLpNorm_zero]
  have hLow j :=
    (modeSourceNorm_order_mono (Nat.zero_le (2*m)) 1 _).trans (hk j)
  have he := (hBound (by norm_num : |(1 : ℝ)| ≤ 1) hs Q i Z Z hh le_rfl
    (by simp : (0 : ℝ≥0∞) < ∞) hFit hFit hReal hReal hBall hBall hLow hk hzero).2.2.1
  have hWeight (f : ModeDensity) : cylinderRescaledMode 1 m f = cylinderWeightedMode m f := by
    funext p
    simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul]
  simpa only [hWeight] using he

open private coefficientDirectional analyticAt_coefficientDirectional coefficientDirectional_zero from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCoefficientGradientHigh
open private evalMode_coefficientDirectional from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenCoefficientGradient
open private cylinderL1_readout_measurable cylinderL1_readout_modeNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout

/-- Apply the analytic directional coefficient at the actual configuration and
lifted rate. The input and output have the same mode weight. -/
theorem exists_normalizedCoefficientDerivative_mode_L1
    {c : Constants} (P : ReducedTaylorData c) (q : ReducedCoefficient) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
      ∀ {s : ℕ} (hs : 0 < s) (Q : ℝ) (i : Axis)
        (Z : ReducedComponent → HarmonicLp 1) {h : ℝ≥0∞}, h ≤ δ →
      P.Fits s Z → (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
      (∀ t x, (fun j => (evalMode Q (sourceDensity s (Z j)) t x).re) ∈
        eball (0 : ReducedComponent → ℝ) (P.radius q)) →
      (∀ k, modeSourceNorm m 1 (liftedCoefficientInputs s Q i Z k) ≤ h) →
      modeSourceNorm m 1 (fun l ξ => normalizedCylinderCoefficientDerivative
        s hs Q i (coefficientTail P s Z q) (l,ξ)) ≤ K*h := by
  let g := coefficientDirectional (reducedCoefficient c q)
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  obtain ⟨r,hr,K,hK,b,hSub⟩ := analyticMode_substitution m
    (analyticAt_coefficientDirectional (P.hasSeries q).hasFPowerSeriesAt.analyticAt)
  let C := N * ENNReal.ofReal ((2 : ℝ)^m) * (Fintype.card (Bool × ReducedComponent) : ℝ≥0∞)
  let D := max 1 (max N C)
  have hD : D < ∞ := max_lt ENNReal.one_lt_top (max_lt enorm_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (ENNReal.natCast_lt_top _)))
  have hD₀ : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hr₀ : 0 < (r : ℝ≥0∞) := by exact_mod_cast hr
  let δ := (r : ℝ≥0∞) / D
  have hδ : δ < ∞ := ENNReal.div_lt_top ENNReal.coe_ne_top hD₀.ne'
  refine ⟨δ,N*K, ENNReal.div_pos hr₀.ne' hD.ne, ENNReal.mul_lt_top enorm_lt_top hK, ?_⟩
  intro s hs Q i Z h hh hFit hReal hBall hNorm
  let f := liftedCoefficientInputs s Q i Z
  let B := modeTaylorSeries b f
  let d := normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s Z q)
  let z := fun l k => d (l,k)
  have hf (k : Bool × ReducedComponent) (l : ℤ) : Measurable (f k l) := by
    obtain ⟨u,j⟩ := k
    cases u
    · exact sourceDensity_measurable s (Z j) l
    · exact phaseModeDerivative_measurable Q i (sourceDensity_measurable s (Z j)) l
  have hSmall : D*h ≤ (r : ℝ≥0∞) := by
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hD₀.ne') (Or.inl hD.ne)).mp hh
  have h₁ : N*h ≤ (r : ℝ≥0∞) :=
    (mul_le_mul_left ((le_max_left N C).trans (le_max_right 1 _)) h).trans hSmall
  have h₂ : (N * ENNReal.ofReal ((2 : ℝ)^m)) *
      ((Fintype.card (Bool × ReducedComponent) : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul_left ((le_max_right N C).trans (le_max_right 1 _)) h).trans hSmall
  obtain ⟨hBm,hBP,hRead⟩ := hSub.1 f h hf hNorm (hh.trans_lt hδ) h₁ h₂
  have hBf := hBP.trans_lt (ENNReal.mul_lt_top hK (hh.trans_lt hδ))
  have hC : modeSourceNorm 0 1 (fun l k => (auxFourierNormalization : ℂ)*B l k) < ∞ := by
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top ((modeSourceNorm_order_mono (Nat.zero_le m) 1 _).trans_lt hBf)
  have he : ∀ l, z l =ᵐ[volume] (fun k => (auxFourierNormalization : ℂ)*B l k) :=
    evalMode_injective_ae Q (cylinderL1_readout_measurable d) (fun l => measurable_const.mul (hBm l))
      ((cylinderL1_readout_modeNorm d).trans_lt enorm_lt_top) hC (fun t x => by
        have hR := evalMode_coefficientDirectional P hs Q i q Z hFit hReal hBall t x
        have h := hRead Q t x _ hR.1
        rw [coefficientDirectional_zero, Complex.ofReal_zero, zero_add] at h
        rw [evalMode_const_mul, h]
        exact hR.2)
  change modeSourceNorm m 1 z ≤ _
  rw [modeSourceNorm_congr_ae he,modeSourceNorm_const_mul,mul_assoc]
  exact mul_le_mul_right hBP _

end QG.Scalar.Geometry.AuxiliaryPrice
