import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenFixedChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitFlux

/-! Uniform ordinary Fourier L² prices for the original acceleration and
flat forcing, with a frozen configuration measured in Fourier L¹. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 14000
set_option maxHeartbeats 22000000

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le carrierRescaledNorm_neg from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private carrierRescaledNorm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum
open private measurable_cylinderL2Density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private exists_rescaled_normalizedTaylorTail_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient
open private accelerationToCylinder_cutToRate from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence
open private bracket_shiftedFrequency_le_rescaled from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedRateJets


open private carrierRescaledNorm_order_mono_density carrierRescaledNorm_cutDerivative_four_le
  carrierRescaledNorm_smul_l2 carrierRescaledNorm_cutConvolution_tame_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private velocityDefect_weightedFour_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicDefect
open private norm_carrierCutMeanReadout_le_uniform from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanBudget
open private abs_realEnvelopeMode_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanJetPrices
open private fderiv_realEnvelopeMode_apply_space from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOrdinaryMeanJets

open private formalTaylorTail_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

theorem exists_cylinderReducedAcceleration_ordinaryEight_of_frozen_split {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (Q : ℝ) {H : ℝ}, 0 ≤ H → ∀ {E : ℝ≥0∞}, E < ∞ →
    ∃ G : ℝ≥0∞, G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      P.Fits s a → P.Fits s Z →
      (∀ k, modeSourceNorm 8 1 (sourceDensity s (a k)) ≤ δ) →
      (∀ k, modeSourceNorm 0 1 (sourceDensity s (Z k)) ≤ δ) →
      carrierReachedConfigurationHigh ε 4 n u ≤ H →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
  classical
  let d := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset ReducedCoefficient).Nonempty)
    (fun i => P.inner i)
  have hd : 0 < d := (Finset.lt_inf'_iff _).2 fun i _ => P.inner_pos i
  let A : ℝ≥0∞ := 6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^4)) *
    (Fintype.card ReducedComponent : ℝ≥0∞)
  have hA : A < ∞ := by
    dsimp only [A]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)) (ENNReal.natCast_lt_top _)
  let δ := (d : ℝ≥0∞) / (1+A)
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr
    ⟨by exact_mod_cast hd.ne', (ENNReal.add_lt_top.mpr ⟨by simp,hA⟩).ne⟩
  have hδ₁ : δ < ∞ := ENNReal.div_lt_top (by simp) (by positivity)
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro ε hε hε₁ Q H hH E hE
  let C (i : ReducedCoefficient) := ‖(auxFourierNormalization : ℂ)‖ₑ *
    ((Fintype.card ReducedComponent : ℝ≥0∞) *
      ∑' n : ℕ, ‖P.series i (n+1)‖ₑ * (P.inner i : ℝ≥0∞)^n)
  let C₀ := ∑ i, C i
  let M₀ : ℝ≥0∞ := ∑ i : ReducedCoefficient, ‖(reducedCoefficient c i 0 : ℂ)‖ₑ
  have hC₀ : C₀ < ∞ := ENNReal.sum_lt_top.mpr fun i _ =>
    ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (formalTaylorTail_lt_top (P.series i) (P.inner_pos i) ((P.inner_lt i).trans_le (P.hasSeries i).r_le)))
  have hM₀ : M₀ < ∞ := ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  obtain ⟨K,hK,hL₁⟩ := exists_cylinderRescaledL1_bound
  let K₀ := K * ENNReal.ofReal (ε ^ (-3/2 : ℝ))
  have hK₀ : K₀ < ∞ := ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top
  have hL (f : ModeDensity) (hf : ∀ l, Measurable (f l)) :
      modeSourceNorm 0 1 f ≤ K₀ * carrierRescaledNorm ε 4 f :=
    (hL₁ hε hf).trans (mul_le_mul_right (carrierRescaledNorm_order_mono_density ε (by decide) hf) _)
  let D := ENNReal.ofReal (1 + ε⁻¹ + |Q|) * E
  let J := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^4)
  let B := J * (K₀ * E * E + K₀ * E * E)
  let L := M₀ + ENNReal.ofReal ((2 : ℝ)^4) * (C₀ * δ) + ENNReal.ofReal ((4 : ℝ)^4) *
    (K₀ * (C₀ * ENNReal.ofReal H) + K₀ * (C₀ * ENNReal.ofReal H))
  let G₀ : ℝ≥0∞ :=
    (Fintype.card Axis : ℝ≥0∞) * (Fintype.card Index : ℝ≥0∞) * (L * D) +
      (Fintype.card ReducedRate : ℝ≥0∞) * (Fintype.card ReducedRate : ℝ≥0∞) * (L * B)
  have hD₀ : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hJ₀ : J < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hBE : K₀ * E * E < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hK₀ hE) hE
  have hB₀ : B < ∞ := ENNReal.mul_lt_top hJ₀ (ENNReal.add_lt_top.mpr ⟨hBE,hBE⟩)
  have hLH : K₀ * (C₀ * ENNReal.ofReal H) < ∞ :=
    ENNReal.mul_lt_top hK₀ (ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top)
  have hL₀ : L < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨hM₀,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hC₀ hδ₁)⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨hLH,hLH⟩)⟩
  have hG₀ : G₀ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.mul_lt_top hL₀ hD₀),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.mul_lt_top hL₀ hB₀)⟩
  refine ⟨ENNReal.ofReal ((ε ^ (2 * 4 : ℕ))⁻¹) * G₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG₀, ?_⟩
  intro n a u j Z ha hZ ha₁ hZ₁ hHigh hRate f
  let N (v : CylinderL2) := carrierRescaledNorm ε 4 (fun l ξ => v (l,ξ))
  let C₁ (i : ReducedCoefficient) := normalizedCylinderCoefficient s (coefficientTail P s Z i)
  let C₂ (i : ReducedCoefficient) := normalizedCylinderCoefficient s (coefficientTail P s a i)
  let Cdiff (i : ReducedCoefficient) := C₁ i - C₂ i
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hFit (i : ReducedCoefficient) : A * δ ≤ (P.inner i : ℝ≥0∞) := by
    have hD : A * δ ≤ (d : ℝ≥0∞) := by
      calc
        _ ≤ (1+A)*δ := mul_le_mul' (le_add_of_nonneg_left bot_le) le_rfl
        _ = _ := by rw [mul_comm,show δ = (d : ℝ≥0∞)/(1+A) from rfl,
          ENNReal.div_mul_cancel (by positivity) (ENNReal.add_lt_top.mpr ⟨by simp,hA⟩).ne]
    exact hD.trans (by exact_mod_cast Finset.inf'_le _ (Finset.mem_univ i))
  have hC₂ (i : ReducedCoefficient) :
      eLpNorm (cylinderRescaledMode ε 4 (fun l ξ => C₂ i (l,ξ))) 1 phaseFrequencyMeasure ≤ C₀ * δ := by
    have hh : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^8)) *
        ((Fintype.card ReducedComponent : ℝ≥0∞) * δ) ≤ (P.inner i : ℝ≥0∞) := by
      refine le_trans ?_ (hFit i)
      dsimp only [A]
      rw [mul_assoc (_ * _), pow_mul (a := (2 : ℝ)) (m := 2) (n := 4), show (2 : ℝ)^2 = 4 by norm_num]
      rw [mul_assoc 6]
      exact le_mul_of_one_le_left bot_le (by norm_num)
    have h₀ := eLpNorm_entrance_normalizedTaylor_weighted_one_le (P.series i) (P.inner_pos i)
      ((P.inner_lt i).trans_le (P.hasSeries i).r_le) hε' 4 s a ha₁ hh (ha i)
    change eLpNorm (cylinderRescaledMode ε 4 (fun l ξ => C₂ i (l,ξ))) 1 phaseFrequencyMeasure ≤
      C i * δ at h₀
    exact h₀.trans (mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ i)) le_rfl)
  have hCdiff (i : ReducedCoefficient) :
      carrierRescaledNorm ε 4 (fun l ξ => Cdiff i (l,ξ)) ≤ C₀ * ENNReal.ofReal H := by
    rw [show Cdiff i = C₁ i - C₂ i from rfl, carrierRescaledNorm_sub_coefficient_eq]
    have hh : (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^4))) *
        ((Fintype.card ReducedComponent : ℝ≥0∞) * δ) ≤ (P.inner i : ℝ≥0∞) := by
      simpa only [A,mul_assoc] using hFit i
    have h₀ := carrierRescaledNorm_reached_normalizedTaylor_difference_le (P.series i) (P.inner_pos i)
      ((P.inner_lt i).trans_le (P.hasSeries i).r_le) hε' 4 s n a u hδ₁ hZ₁ ha₁ hh (hZ i) (ha i)
    change carrierRescaledNorm ε 4 (fun l ξ => C₁ i (l,ξ) - C₂ i (l,ξ)) ≤
      C i * ENNReal.ofReal (carrierReachedConfigurationHigh ε 4 n u) at h₀
    exact h₀.trans (mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ i))
      (ENNReal.ofReal_le_ofReal hHigh))
  have hPrice (i : ReducedCoefficient) (v : RateSource) {V : ℝ≥0∞}
      (hV : N (accelerationToCylinder s v) ≤ V) :
      N (accelerationToCylinder s (applyCoefficient P s Z i v)) ≤ L * V := by
    let w := accelerationToCylinder s v
    have hCL (l : ℤ) : Measurable (fun ξ => Cdiff i (l,ξ)) :=
      (Lp.stronglyMeasurable (Cdiff i)).measurable.comp (measurable_const.prodMk measurable_id)
    have ha₁ : ‖Cdiff i‖ₑ ≤ K₀ * (C₀ * ENNReal.ofReal H) := by
      rw [Lp.enorm_def, eLpNorm_cylinderMode_L1_eq _ hCL]
      exact (hL _ hCL).trans (mul_le_mul_right (hCdiff i) _)
    have hw₁ : modeSourceNorm 0 1 (fun l ξ => w (l,ξ)) ≤ K₀ * V :=
      (hL _ (measurable_cylinderL2Density w)).trans (mul_le_mul_right hV _)
    have hF : ‖(reducedCoefficient c i 0 : ℂ)‖ₑ ≤ M₀ :=
      Finset.single_le_sum (f := fun k => ‖(reducedCoefficient c k 0 : ℂ)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    simp only [applyCoefficient,map_add,map_smul,accelerationToCylinder_multiplyCoefficient]
    change N ((reducedCoefficient c i 0 : ℂ) • w + cylinderConvolution (C₁ i) w) ≤ _
    have hSplit : cylinderConvolution (C₁ i) w =
        cylinderConvolution (C₂ i) w + cylinderConvolution (Cdiff i) w := by
      rw [← add_apply,← map_add,show C₂ i + Cdiff i = C₁ i by dsimp only [Cdiff]; abel]
    rw [hSplit,← add_assoc]
    have hConst : N ((reducedCoefficient c i 0 : ℂ) • w) ≤ M₀*V := by
      dsimp only [N]
      rw [carrierRescaledNorm_smul_l2]
      exact mul_le_mul' hF hV
    have hFixed : N (cylinderConvolution (C₂ i) w) ≤ ENNReal.ofReal ((2 : ℝ)^4) * (C₀*δ*V) :=
      (eLpNorm_cylinderRescaledMode_convolution_le ε 4 (C₂ i) w).trans
        (mul_le_mul' le_rfl (mul_le_mul' (hC₂ i) hV))
    have hIncr : N (cylinderConvolution (Cdiff i) w) ≤
        ENNReal.ofReal ((4 : ℝ)^4) *
          (K₀ * (C₀ * ENNReal.ofReal H) * V + K₀ * V * (C₀ * ENNReal.ofReal H)) :=
      (carrierRescaledNorm_cutConvolution_tame_le ε 4 (Cdiff i) w).trans
        (mul_le_mul' le_rfl (add_le_add (mul_le_mul' ha₁ hV) (mul_le_mul' hw₁ (hCdiff i))))
    exact ((carrierRescaledNorm_add_le ε 4 _ _).trans
      (add_le_add ((carrierRescaledNorm_add_le ε 4 _ _).trans (add_le_add hConst hFixed)) hIncr)).trans_eq
      (by dsimp only [L]; ring)
  have hP (k l : ReducedRate) :
      N (accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))) ≤ B := by
    let v := u (.inr k)
    let w := u (.inr l)
    let F := carrierCutJetDensity n v
    let W := carrierCutJetDensity n w
    have hm (t : CylinderL2) := carrierCutJetDensity_measurable n t
    have hN (t : CylinderL2) :
        carrierRescaledNorm ε 4 (carrierCutJetDensity n t) ≤
          carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n t (l,ξ)) := by
      have he : cylinderRescaledMode ε 4 (carrierCutJetDensity n t) =ᵐ[phaseFrequencyMeasure]
          cylinderRescaledMode ε 4 (fun l ξ => cylinderCut n t (l,ξ)) :=
        (carrierCutJetDensity_ae n t).mono fun p hp => by simp only [cylinderRescaledMode, hp]
      refine (eLpNorm_congr_ae he).le.trans ?_
      exact carrierRescaledNorm_order_mono_density ε (by decide)
        (measurable_cylinderL2Density (cylinderCut n t))
    have hv := (hN v).trans (hRate k)
    have hw := (hN w).trans (hRate l)
    have hf₁ := (hL F (hm v)).trans (mul_le_mul_right hv _)
    have hw₁ := (hL W (hm w)).trans (mul_le_mul_right hw _)
    have hEq : N (accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))) =
        carrierRescaledNorm ε 4 (normalizedModeProduct F W) := by
      apply eLpNorm_congr_ae
      filter_upwards [accelerationToCylinder_rateProductL2_cut_ae s n v w] with p hp
      exact congrArg (fun z : ℂ => (((1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2)^4 : ℝ) : ℂ) * z) hp
    rw [hEq]
    refine (carrierRescaledNorm_normalizedModeProduct_le ε 4 (hm v) (hm w)
      (hf₁.trans_lt (ENNReal.mul_lt_top hK₀ hE)) (hw.trans_lt hE)).trans ?_
    exact mul_le_mul_right (add_le_add (mul_le_mul' hf₁ hw) (mul_le_mul' hw₁ hv)) _
  have hD (i : Axis) (b : Index) : N (accelerationToCylinder s (sourceRateDerivative s n Q u i (b,j))) ≤ D := by
    simp only [sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
    exact (carrierRescaledNorm_cutDerivative_four_le hε Q n i _).trans
      (mul_le_mul_right (hRate (b,j)) _)
  have hf : N f ≤ G₀ := by
    simp only [f,cylinderReducedAcceleration,map_add,map_sum]
    refine (carrierRescaledNorm_add_le ε 4 _ _).trans (add_le_add ?_ ?_)
    · refine (carrierRescaledNorm_sum_le ε 4 _ _).trans ?_
      calc
        _ ≤ ∑ _i : Axis, ∑ _b : Index, L * D := Finset.sum_le_sum fun i _ =>
          (carrierRescaledNorm_sum_le ε 4 _ _).trans
            (Finset.sum_le_sum fun b _ => hPrice _ _ (hD i b))
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_assoc]
    · refine (carrierRescaledNorm_sum_le ε 4 _ _).trans ?_
      calc
        _ ≤ ∑ _k : ReducedRate, ∑ _l : ReducedRate, L * B := Finset.sum_le_sum fun k _ =>
          (carrierRescaledNorm_sum_le ε 4 _ _).trans
            (Finset.sum_le_sum fun l _ => hPrice _ _ (hP k l))
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, mul_assoc]
  exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 4 2 (measurable_cylinderL2Density f)).trans
    (mul_le_mul_right hf _)

theorem exists_cylinderFlatForcing_ordinaryEight_of_frozen_split {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ (Q : ℝ) {H : ℝ}, 0 ≤ H → ∀ {E : ℝ≥0∞}, E < ∞ →
    ∃ G : ℝ≥0∞, G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      P.Fits s a → P.Fits s Z →
      (∀ k, modeSourceNorm 8 1 (sourceDensity s (a k)) ≤ δ) →
      (∀ k, modeSourceNorm 0 1 (sourceDensity s (Z k)) ≤ δ) →
      carrierReachedConfigurationHigh ε 4 n u ≤ H →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => U (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
  obtain ⟨δ,hδ,hδ₁,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_frozen_split P s
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro ε hε hε₁ Q H hH E hE
  obtain ⟨G,hG,hAcc⟩ := hAcc hε hε₁ Q hH hE
  let D := ENNReal.ofReal (1 + ε⁻¹ + |Q|) * E
  let C := ENNReal.ofReal ((ε ^ (2*4 : ℕ))⁻¹)
  let B := C * ((Fintype.card Axis : ℝ≥0∞) * D)
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hD)
  refine ⟨G+B,ENNReal.add_lt_top.mpr ⟨hG,hB⟩,?_⟩
  intro n a u j Z ha hZ ha₁ hZ₁ hHigh hRate f U
  let w : CylinderL2 := ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
  let N (v : CylinderL2) := carrierRescaledNorm ε 4 (fun l ξ => v (l,ξ))
  have hw : N w ≤ (Fintype.card Axis : ℝ≥0∞) * D := by
    calc
      _ ≤ ∑ i : Axis, N (cylinderCutDerivative Q n i (u (.inr (i.succ,j)))) :=
        carrierRescaledNorm_sum_le ε 4 _ _
      _ ≤ ∑ _i : Axis, D := Finset.sum_le_sum fun i _ =>
        (carrierRescaledNorm_cutDerivative_four_le hε Q n i _).trans
          (mul_le_mul_right (hRate (i.succ,j)) _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hOrd (v : CylinderL2) :
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure ≤ C * N v :=
    eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 4 2 (measurable_cylinderL2Density v)
  have hN : eLpNorm (cylinderWeightedMode 4 (fun l ξ => (-w : CylinderL2) (l,ξ))) 2 phaseFrequencyMeasure ≤ B := by
    apply (hOrd (-w)).trans
    change C * carrierRescaledNorm ε 4 (fun l ξ => (-w : CylinderL2) (l,ξ)) ≤ _
    rw [carrierRescaledNorm_neg]
    exact mul_le_mul_right hw _
  have he : cylinderWeightedMode 4 (fun l ξ => U (l,ξ)) =ᵐ[phaseFrequencyMeasure]
      cylinderWeightedMode 4 (fun l ξ => f (l,ξ)) + cylinderWeightedMode 4 (fun l ξ => (-w : CylinderL2) (l,ξ)) := by
    rw [show U = f + -w by simp only [U, w, sub_eq_add_neg] ]
    filter_upwards [Lp.coeFn_add f (-w)] with p hp
    simp only [cylinderWeightedMode, hp, Pi.add_apply, mul_add]
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hAcc n a u j ha hZ ha₁ hZ₁ hHigh hRate) hN)

end QG.Scalar.Geometry.AuxiliaryPrice
