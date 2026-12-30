import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedFrozenTaylor
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock

/-! A signed Duhamel product with an entrance multiplier in weighted L¹
and a developed coefficient difference in weighted L². -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private exists_eLpNorm_cutConvolution_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedDuhamelRows
open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

theorem exists_reached_convolution_le_of_split_coefficient (m : ℕ) (hm : 3 ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (n : ℕ)
      (C C₀ : CylinderL1) (v : CylinderL2) {F B E H : ℝ},
      0 ≤ F → 0 ≤ B → 0 ≤ E → 0 ≤ H →
      let D := C - C₀
      let N (w : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => w (l,ξ))
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => C₀ (l,ξ))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal F →
      ModeConjugateSymmetric (fun l ξ => D (l,ξ)) →
      ModeConjugateSymmetric (carrierCutJetDensity n v) →
      (∀ θ x, ‖(evalMode 0 (fun l ξ => D (l,ξ)) θ x).re‖ ≤ B) →
      (∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) θ x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l ξ => D (l,ξ)) ≤ ENNReal.ofReal H →
      N (cylinderCut n v) ≤ ENNReal.ofReal E →
      N (cylinderConvolution C (cylinderCut n v)) ≤ ENNReal.ofReal ((2:ℝ)^m * F * E + K*B*(E+H)) := by
  obtain ⟨K, hK, hTame⟩ := exists_eLpNorm_cutConvolution_le m hm
  refine ⟨K, hK, ?_⟩
  intro ε hε hε₁ n C C₀ v F B E H hF hB hE hH D N h₀ hD hvr hDsup hvs hDH hVE
  let w := cylinderCut n v
  have hSplit : cylinderConvolution C w = cylinderConvolution C₀ w + cylinderConvolution D w := by
    conv_lhs => rw [show C = C₀ + D by dsimp only [D]; abel]
    rw [map_add, add_apply]
  have hFrozen : N (cylinderConvolution C₀ w) ≤ ENNReal.ofReal ((2 : ℝ)^m * F * E) := by
    have h := (eLpNorm_cylinderRescaledMode_convolution_le ε m C₀ w).trans
      (mul_le_mul' le_rfl (mul_le_mul' h₀ hVE))
    rwa [← ENNReal.ofReal_mul hF, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^m), ← mul_assoc] at h
  calc
    N (cylinderConvolution C w) = N (cylinderConvolution C₀ w + cylinderConvolution D w) := congrArg N hSplit
    _ ≤ N (cylinderConvolution C₀ w) + N (cylinderConvolution D w) := carrierRescaledNorm_add_le ε m _ _
    _ ≤ _ := (add_le_add hFrozen (hTame hε hε₁ n D v hB hE hH hD hvr hDsup hvs hDH hVE)).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm

theorem carrierRescaledNorm_sub_coefficient_eq (ε : ℝ) (m : ℕ) (C C₀ : CylinderL1) :
    carrierRescaledNorm ε m (fun l ξ => (C-C₀) (l,ξ)) =
      carrierRescaledNorm ε m (fun l ξ => C (l,ξ) - C₀ (l,ξ)) :=
  eLpNorm_congr_ae ((Lp.coeFn_sub C C₀).mono fun p hp => by
    simp only [cylinderRescaledMode, hp, Pi.sub_apply])

private theorem split_coefficient_reality {C C₀ : CylinderL1}
    (hC : ModeConjugateSymmetric (fun l k => C (l,k)))
    (hC₀ : ModeConjugateSymmetric (fun l k => C₀ (l,k))) :
    ModeConjugateSymmetric (fun l k => (C-C₀) (l,k)) := by
  intro l
  have he := cylinder_ae_section (Lp.coeFn_sub C C₀)
  have hn := (volume : Measure Space3).measurePreserving_neg
  filter_upwards [he l, hn.quasiMeasurePreserving.ae (he (-l)), hC l, hC₀ l] with k hk hk' hr hr'
  change (C-C₀) (-l,-k) = C (-l,-k) - C₀ (-l,-k) at hk'
  change (C-C₀) (l,k) = C (l,k) - C₀ (l,k) at hk
  rw [hk', hk, hr, hr', star_sub]

set_option maxHeartbeats 2200000 in
/-- The principal Duhamel flux on the actual projected orbit. The
coefficient evaluated on the uncut entrance spends order `2*m` Fourier
L¹ and only its developed difference spends rescaled order `2*m` L². -/
theorem exists_reached_configurationFlux_le_of_split_coefficient {c : Constants}
    (P : ReducedTaylorData c) (i : Axis) (b : Index) (m : ℕ) (hm : 3 ≤ m) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s n : ℕ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
      {B E F F₀ : ℝ}, 0 ≤ B → 0 ≤ E → 0 ≤ F₀ → F₀ ≤ F →
      let q : ReducedCoefficient := .inl (i,b)
      let Z := configurationSources s n a u
      let C := normalizedCylinderCoefficient s (coefficientTail P s Z q)
      let C₀ := normalizedCylinderCoefficient s (coefficientTail P s a q)
      let v := u (.inr (b,j))
      let H := carrierReachedConfigurationHigh ε m n u
      P.Fits s Z → P.Fits s a →
      (∀ k, modeSourceNorm (2*m) 1 (sourceDensity s (a k)) ≤ ENNReal.ofReal F₀) →
      (∀ k, modeSourceNorm 0 1 (sourceDensity s (Z k)) ≤ ENNReal.ofReal F) →
      (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m))) *
        ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal F) ≤ (P.inner q : ℝ≥0∞) →
      ModeConjugateSymmetric (fun l ξ => C (l,ξ)) →
      ModeConjugateSymmetric (fun l ξ => C₀ (l,ξ)) →
      ModeConjugateSymmetric (carrierCutJetDensity n v) →
      (∀ θ x, ‖(evalMode 0 (fun l ξ => C (l,ξ)) θ x).re‖ ≤ B) →
      (∀ θ x, ‖(evalMode 0 (fun l ξ => C₀ (l,ξ)) θ x).re‖ ≤ B) →
      (∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) θ x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l ξ => cylinderCut n v (l,ξ)) ≤ ENNReal.ofReal E →
      carrierRescaledNorm ε m (fun l ξ => cylinderConfigurationFlux P s n a u j i b (l,ξ)) ≤
        ENNReal.ofReal (L * F₀ * E + K * (2*B) * (E+L*H)) := by
  let q : ReducedCoefficient := .inl (i,b)
  let r := P.inner q
  have hr := P.inner_pos q
  have hP := (P.inner_lt q).trans_le (P.hasSeries q).r_le
  let W := ‖(auxFourierNormalization : ℂ)‖ₑ * ((Fintype.card ReducedComponent : ℝ≥0∞) *
    ∑' n : ℕ, ‖P.series q (n+1)‖ₑ * (r : ℝ≥0∞)^n)
  have hW : W < ∞ := ENNReal.mul_lt_top enorm_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (formalTaylorTail_lt_top (P.series q) hr hP))
  let L := (2:ℝ)^m * W.toReal
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hWL : W.toReal ≤ L := le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ (by norm_num))
  obtain ⟨K,hK,hConv⟩ := exists_reached_convolution_le_of_split_coefficient m hm
  refine ⟨K,L,hK,hL,?_⟩
  intro ε hε hε₁ s n a u j B E F F₀ hB hE hF₀ hF q' Z C C₀ v H hZ ha h₀ h₁ hfit hCr hC₀r hvr hCs hC₀s hvs hVE
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hFit₀ : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^(2*m))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal F₀) ≤ (r : ℝ≥0∞) := by
    rw [pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hF))).trans ?_
    exact (le_mul_of_one_le_left bot_le (by norm_num : 1 ≤ (6 : ℝ≥0∞))).trans
      (by simpa only [mul_assoc] using hfit)
  have hFixed : eLpNorm (cylinderRescaledMode ε m (fun l ξ => C₀ (l,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal (W.toReal * F₀) := by
    exact (eLpNorm_entrance_normalizedTaylor_weighted_one_le (P.series q) hr hP hε' m s a h₀ hFit₀ (ha q)).trans_eq
      (by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hW.ne])
  have hIncr : carrierRescaledNorm ε m (fun l ξ => (C-C₀) (l,ξ)) ≤ ENNReal.ofReal (L*H) := by
    rw [carrierRescaledNorm_sub_coefficient_eq]
    refine (carrierRescaledNorm_reached_normalizedTaylor_difference_le (P.series q) hr hP hε' m s n a u
      ENNReal.ofReal_lt_top h₁ (fun k => (h₀ k).trans (ENNReal.ofReal_le_ofReal hF)) hfit (hZ q) (ha q)).trans ?_
    change W * ENNReal.ofReal H ≤ _
    rw [← show ENNReal.ofReal W.toReal = W from ENNReal.ofReal_toReal hW.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hWL (norm_nonneg _))
  have hSup (θ x) : ‖(evalMode 0 (fun l ξ => (C-C₀) (l,ξ)) θ x).re‖ ≤ 2*B := by
    simp only [← cylinderL1Readout_apply, map_sub, Complex.sub_re]
    have h := (norm_sub_le _ _).trans (add_le_add (hCs θ x) (hC₀s θ x))
    simpa only [two_mul, cylinderL1Readout_apply] using h
  have hBound := hConv hε hε₁ n C C₀ v (mul_nonneg ENNReal.toReal_nonneg hF₀) (by positivity)
    hE (mul_nonneg hL (norm_nonneg _)) hFixed (split_coefficient_reality hCr hC₀r) hvr hSup
    (fun θ x => (hvs θ x).trans (by linarith)) hIncr hVE
  change carrierRescaledNorm ε m (fun l ξ => cylinderConvolution C (cylinderCut n v) (l,ξ)) ≤ _
  refine hBound.trans_eq ?_
  change ENNReal.ofReal ((2:ℝ)^m * (W.toReal*F₀) * E + K*(2*B)*(E+L*H)) = _
  congr 1
  dsimp only [L]
  ring

set_option maxHeartbeats 2200000 in
/-- Common principal row price in the signed configuration estimate. The
constant precedes the Galerkin cutoff, carrier input and weak scale. -/
theorem exists_reached_configurationFlux_split_rows {c : Constants}
    (P : ReducedTaylorData c) (m : ℕ) (hm : 3 ≤ m) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s n : ℕ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) {μ E : ℝ},
      0 ≤ μ → μ ≤ 1 → 0 ≤ E →
      let Z := configurationSources s n a u
      let C (i : Axis) (b : Index) := normalizedCylinderCoefficient s (coefficientTail P s Z (.inl (i,b)))
      let C₀ (i : Axis) (b : Index) := normalizedCylinderCoefficient s (coefficientTail P s a (.inl (i,b)))
      let H := carrierReachedConfigurationHigh ε m n u
      P.Fits s Z → P.Fits s a →
      (∀ k, modeSourceNorm (2*m) 1 (sourceDensity s (a k)) ≤ ENNReal.ofReal (A*μ^2)) →
      (∀ k, modeSourceNorm 0 1 (sourceDensity s (Z k)) ≤ ENNReal.ofReal (A*μ)) →
      (∀ (i : Axis) (b : Index),
        (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m))) *
          ((Fintype.card ReducedComponent : ℝ≥0∞) * ENNReal.ofReal (A*μ)) ≤
            (P.inner (.inl (i,b)) : ℝ≥0∞)) →
      (∀ i b, ModeConjugateSymmetric (fun l ξ => C i b (l,ξ)) ∧
        ModeConjugateSymmetric (fun l ξ => C₀ i b (l,ξ)) ∧
        ∀ θ x, ‖(evalMode 0 (fun l ξ => C i b (l,ξ)) θ x).re‖ ≤ A*μ ∧
          ‖(evalMode 0 (fun l ξ => C₀ i b (l,ξ)) θ x).re‖ ≤ A*μ) →
      (∀ k : ReducedRate, ModeConjugateSymmetric (carrierCutJetDensity n (u (.inr k))) ∧
        (∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) θ x).re‖ ≤ A*μ) ∧
        carrierRescaledNorm ε m (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ ENNReal.ofReal E) →
      ∀ j i b, carrierRescaledNorm ε m (fun l ξ => cylinderConfigurationFlux P s n a u j i b (l,ξ)) ≤
        ENNReal.ofReal (K * μ * (E+H)) := by
  choose K L hK hL hFlux using fun p : Axis × Index =>
    exists_reached_configurationFlux_le_of_split_coefficient P p.1 p.2 m hm
  let B (p : Axis × Index) := A * (L p+2*K p*(1+L p))
  have hB p : 0 ≤ B p :=
    mul_nonneg hA (add_nonneg (hL p) (mul_nonneg (mul_nonneg (by norm_num) (hK p)) (by linarith [hL p])))
  refine ⟨∑ p, B p, Finset.sum_nonneg fun p _ => hB p, ?_⟩
  intro ε hε hε₁ s n a u μ E hμ hμ₁ hE Z C C₀ H hZ ha h₀ h₁ hfit hCoeff hRates j i b
  let p : Axis × Index := (i,b)
  have hAμ := mul_nonneg hA hμ
  have hH : 0 ≤ H := norm_nonneg _
  have hsmall : A*μ^2 ≤ A*μ := mul_le_mul_of_nonneg_left
    (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hμ₁ hμ) hA
  have hP := hFlux p hε hε₁ s n a u j hAμ hE (mul_nonneg hA (sq_nonneg _)) hsmall hZ ha h₀ h₁ (hfit i b)
    (hCoeff i b).1 (hCoeff i b).2.1 (hRates (b,j)).1
    (fun θ x => ((hCoeff i b).2.2 θ x).1) (fun θ x => ((hCoeff i b).2.2 θ x).2)
    (hRates (b,j)).2.1 (hRates (b,j)).2.2
  refine hP.trans (ENNReal.ofReal_le_ofReal ?_)
  change L p * (A*μ^2) * E + K p * (2*(A*μ)) * (E+L p*H) ≤ (∑ p, B p) * μ * (E+H)
  have hp : B p ≤ ∑ p, B p := Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hμ) (add_nonneg hE hH))
  have he : E ≤ E+H := le_add_of_nonneg_right hH
  have hprod : E + L p * H ≤ (1+L p)*(E+H) := by
    nlinarith only [hH, mul_nonneg (hL p) hE]
  calc
    _ ≤ L p * (A*μ) * (E+H) + K p * (2*(A*μ)) * ((1+L p)*(E+H)) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hsmall (hL p)) he hE (mul_nonneg (hL p) hAμ))
        (mul_le_mul_of_nonneg_left hprod (mul_nonneg (hK p) (mul_nonneg (by norm_num) hAμ)))
    _ = _ := by dsimp only [B]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
