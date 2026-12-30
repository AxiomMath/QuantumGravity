import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierNormalizedCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCompressedMean

/-! The Taylor radii of the order-ten defect suppliers precede all scale choices. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500
set_option maxHeartbeats 12000000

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

theorem exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
    (Q : ℝ) {H E : ℝ≥0∞} (_hH : H < ∞) (_hE : E < ∞),
    ∃ G : ℝ≥0∞, G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
  classical
  choose δ hδ C hC hTail using fun i : ReducedCoefficient =>
    exists_rescaled_normalizedTaylorTail_le s 4 (P.series i) (P.inner_pos i)
      ((P.inner_lt i).trans_le (P.hasSeries i).r_le)
  let d := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset ReducedCoefficient).Nonempty) δ
  have hd : 0 < d := (Finset.lt_inf'_iff _).2 fun i _ => hδ i
  refine ⟨ENNReal.ofReal d,ENNReal.ofReal_pos.mpr hd,?_⟩
  intro ε hε hε₁ Q H E hH hE
  let C₀ := ∑ i, C i
  let M₀ : ℝ≥0∞ := ∑ i : ReducedCoefficient, ‖(reducedCoefficient c i 0 : ℂ)‖ₑ
  have hC₀ : C₀ < ∞ := ENNReal.sum_lt_top.mpr fun i _ => hC i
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
  let L := M₀ + ENNReal.ofReal ((4 : ℝ)^4) *
    (K₀ * (C₀ * H) + K₀ * (C₀ * H))
  let G₀ : ℝ≥0∞ :=
    (Fintype.card Axis : ℝ≥0∞) * (Fintype.card Index : ℝ≥0∞) * (L * D) +
      (Fintype.card ReducedRate : ℝ≥0∞) * (Fintype.card ReducedRate : ℝ≥0∞) * (L * B)
  have hD₀ : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hJ₀ : J < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hBE : K₀ * E * E < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hK₀ hE) hE
  have hB₀ : B < ∞ := ENNReal.mul_lt_top hJ₀ (ENNReal.add_lt_top.mpr ⟨hBE,hBE⟩)
  have hLH : K₀ * (C₀ * H) < ∞ := ENNReal.mul_lt_top hK₀ (ENNReal.mul_lt_top hC₀ hH)
  have hL₀ : L < ∞ := ENNReal.add_lt_top.mpr ⟨hM₀, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨hLH,hLH⟩)⟩
  have hG₀ : G₀ < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.mul_lt_top hL₀ hD₀),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _))
      (ENNReal.mul_lt_top hL₀ hB₀)⟩
  refine ⟨ENNReal.ofReal ((ε ^ (2 * 4 : ℕ))⁻¹) * G₀,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG₀, ?_⟩
  intro n a u j Z hZ hZH hRate f
  let N (v : CylinderL2) := carrierRescaledNorm ε 4 (fun l ξ => v (l,ξ))
  let C₁ (i : ReducedCoefficient) := normalizedCylinderCoefficient s (coefficientTail P s Z i)
  have hC₁ (i : ReducedCoefficient) :
      carrierRescaledNorm ε 4 (fun l ξ => C₁ i (l,ξ)) ≤ C₀ * H := by
    have hdδ : d ≤ δ i := Finset.inf'_le _ (Finset.mem_univ i)
    have hSmall : ‖Z‖ < δ i :=
      (ENNReal.ofReal_lt_ofReal_iff hd |>.mp (by simpa only [ofReal_norm] using hZ)).trans_le hdδ
    have hHigh (j : ReducedComponent) : carrierRescaledNorm ε 4 (sourceDensity s (Z j)) ≤ H :=
      (carrierRescaledNorm_order_mono_density ε (by decide) (sourceDensity_measurable s (Z j))).trans
        (hZH j)
    exact ((hTail i Z hSmall ε hH hHigh).2).trans
      (mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ i)) le_rfl)
  have hPrice (i : ReducedCoefficient) (v : RateSource) {V : ℝ≥0∞}
      (hV : N (accelerationToCylinder s v) ≤ V) :
      N (accelerationToCylinder s (applyCoefficient P s Z i v)) ≤ L * V := by
    let w := accelerationToCylinder s v
    have hCL (l : ℤ) : Measurable (fun ξ => C₁ i (l,ξ)) :=
      (Lp.stronglyMeasurable (C₁ i)).measurable.comp (measurable_const.prodMk measurable_id)
    have ha₁ : ‖C₁ i‖ₑ ≤ K₀ * (C₀ * H) := by
      rw [Lp.enorm_def, eLpNorm_cylinderMode_L1_eq _ hCL]
      exact (hL _ hCL).trans (mul_le_mul_right (hC₁ i) _)
    have hw₁ : modeSourceNorm 0 1 (fun l ξ => w (l,ξ)) ≤ K₀ * V :=
      (hL _ (measurable_cylinderL2Density w)).trans (mul_le_mul_right hV _)
    have hF : ‖(reducedCoefficient c i 0 : ℂ)‖ₑ ≤ M₀ :=
      Finset.single_le_sum (f := fun k => ‖(reducedCoefficient c k 0 : ℂ)‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i)
    simp only [applyCoefficient,map_add,map_smul,accelerationToCylinder_multiplyCoefficient]
    refine (carrierRescaledNorm_add_le ε 4 _ _).trans (add_le_add ?_ ?_)
      |>.trans_eq (show M₀ * V + ENNReal.ofReal ((4 : ℝ)^4) *
        (K₀ * (C₀ * H) * V + K₀ * V * (C₀ * H)) = L * V from by dsimp only [L]; ring)
    · rw [carrierRescaledNorm_smul_l2]
      exact mul_le_mul' hF hV
    · exact (carrierRescaledNorm_cutConvolution_tame_le ε 4 (C₁ i) w).trans
        (mul_le_mul_right (add_le_add (mul_le_mul' ha₁ hV) (mul_le_mul' hw₁ (hC₁ i))) _)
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

theorem exists_cylinderFlatForcing_ordinaryEight_of_orderTen_le_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1)
    (Q : ℝ) {H E : ℝ≥0∞} (_hH : H < ∞) (_hE : E < ∞),
    ∃ G : ℝ≥0∞, G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => U (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
  obtain ⟨δ,hδ,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le_fixed_chart P s
  refine ⟨δ,hδ,?_⟩
  intro ε hε hε₁ Q H E hH hE
  obtain ⟨G,hG,hAcc⟩ := hAcc hε hε₁ Q hH hE
  let D := ENNReal.ofReal (1 + ε⁻¹ + |Q|) * E
  let C := ENNReal.ofReal ((ε ^ (2*4 : ℕ))⁻¹)
  let B := C * ((Fintype.card Axis : ℝ≥0∞) * D)
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hD)
  refine ⟨G+B,ENNReal.add_lt_top.mpr ⟨hG,hB⟩,?_⟩
  intro n a u j Z hZ hZH hRate f U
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
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hAcc n a u j hZ hZH hRate) hN)

theorem eventually_cylinderCompressedField_normalizedCharacteristicDefect_of_orderTen_fixed_chart
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (Q : ℝ) (_hQ : 1 ≤ Q)
    {H E : ℝ≥0∞} (_hH : H < ⊤) (_hE : E < ⊤) {η : ℝ} (_hη : 0 < η),
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ → ‖cylinderMassSource M s Z‖ ≤ 1/2 →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) -
        accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let F : ModeDensity := fun l k => e (l,k)
      modeSourceNorm 1 1 F < ⊤ ∧ ∀ p : Space3 × ℝ, |realEnvelopeMode F p| ≤ η ∧
        |realEnvelopeMode (phaseModeDerivative Q 2 F) p| ≤ Q * η := by
  obtain ⟨δ,hδ,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le_fixed_chart P s
  refine ⟨δ,hδ,?_⟩
  intro ε hε hε₁ Q hQ H E hH hE η hη
  obtain ⟨G,hG,hAcc⟩ := hAcc hε hε₁ Q hH hE
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le (half_pos hη) hG] with n hn
  intro a u j Z hZ hMass hConf hRate e F
  let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
  let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
  have hf := hAcc n a u j hZ hConf hRate
  have hv : cylinderCut n v = v :=
    (cylinderTimeBlock_inverse_projected n (cylinderMassSource M s Z)
      (hMass.trans_lt (by norm_num)) (cylinderBeforeDivision P M s n Q a u j)).1
  have hm := measurable_cylinderL2Density e
  have he : MemLp (cylinderWeightedMode 4 F) 2 phaseFrequencyMeasure :=
    velocityDefect_weightedFour_lt_top n v f hv (hf.trans_lt hG)
  have hF₂ := (developedSource_prices_finite_of_cylinderL2 2 hm he).1
  have hF₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 F).trans_lt hF₂
  refine ⟨hF₁,?_⟩
  intro p
  have hjet (d : ℕ) (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ 2) :
      |realEnvelopeMode (fun l k => cylinderEnvelopeJet I S e (l,k)) p| ≤ η / 2 :=
    abs_realEnvelopeMode_le p (by positivity)
      (hn (cylinderMassSource M s Z) f hMass hf I S hS 0 p.2 p.1)
  have hValue := hjet 0 ![] ∅ (by decide)
  have hOrd := hjet 1 ![((2 : Axis).succ)] Finset.univ (by decide)
  have hAngle := hjet 1 ![(0 : Index)] Finset.univ (by decide)
  have hValue' : (fun l k => cylinderEnvelopeJet (![] : Fin 0 → Index) ∅ e (l,k)) = F := by
    funext l k
    simp [cylinderEnvelopeJet,F]
  have hOrd' (i : Axis) : (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ e (l,k)) =
      phaseModeDerivative 0 i F := by
    funext l k
    simp [cylinderEnvelopeJet,cylinderEnvelopeSymbol,F,phaseModeDerivative]
  have hAngle' : (fun l k => cylinderEnvelopeJet ![(0 : Index)] Finset.univ e (l,k)) =
      angularModeDerivative F := by
    funext l k
    simp [cylinderEnvelopeJet,cylinderEnvelopeSymbol,F,angularModeDerivative]
  rw [hValue'] at hValue
  rw [hOrd' 2] at hOrd
  rw [hAngle'] at hAngle
  refine ⟨hValue.trans (by linarith),?_⟩
  unfold realEnvelopeMode
  rw [evalMode_liftedDerivative_unshifted_eq (f := F) hm hF₁ Q p.2 p.1 2]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change |realEnvelopeMode (phaseModeDerivative 0 2 F) p +
    Q * realEnvelopeMode (angularModeDerivative F) p| ≤ Q * η
  calc
    _ ≤ |realEnvelopeMode (phaseModeDerivative 0 2 F) p| +
        Q * |realEnvelopeMode (angularModeDerivative F) p| := by
      simpa only [abs_mul,abs_of_nonneg (zero_le_one.trans hQ)] using
        abs_add_le (realEnvelopeMode (phaseModeDerivative 0 2 F) p)
          (Q * realEnvelopeMode (angularModeDerivative F) p)
    _ ≤ η / 2 + Q * (η / 2) := add_le_add hOrd (mul_le_mul_of_nonneg_left hAngle (zero_le_one.trans hQ))
    _ ≤ Q * (η / 2) + Q * (η / 2) :=
      add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ η / 2)) le_rfl
    _ = _ := by ring

theorem eventually_cylinderCompressedField_spatialDefect_of_orderTen_fixed_chart {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (Q : ℝ)
    {H E : ℝ≥0∞} (_hH : H < ⊤) (_hE : E < ⊤) {η : ℝ} (_hη : 0 < η),
      ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ → ‖cylinderMassSource M s Z‖ ≤ 1/2 →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) - f
      let R := realEnvelopeMode (fun l k => e (l,k))
      ContDiff ℝ 2 R ∧ ∀ p : Space3 × ℝ, ∀ i, |envelopeLineD R p i| ≤ η := by
  obtain ⟨δ,hδ,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le_fixed_chart P s
  refine ⟨δ,hδ,?_⟩
  intro ε hε hε₁ Q H E hH hE η hη
  obtain ⟨G,hG,hAcc⟩ := hAcc hε hε₁ Q hH hE
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le hη hG] with n hn
  intro a u j Z hZ hMass hConf hRate f e R
  let v := cylinderCompressedField P M s n Q a u (.inr (0,j))
  have hf := hAcc n a u j hZ hConf hRate
  have hv : cylinderCut n v = v :=
    (cylinderTimeBlock_inverse_projected n (cylinderMassSource M s Z)
      (hMass.trans_lt (by norm_num)) (cylinderBeforeDivision P M s n Q a u j)).1
  let F : ModeDensity := fun l k => e (l,k)
  have hm := measurable_cylinderL2Density e
  have heLp : MemLp (cylinderWeightedMode 4 F) 2 phaseFrequencyMeasure :=
    velocityDefect_weightedFour_lt_top n v f hv (hf.trans_lt hG)
  have hF₂ := (developedSource_prices_finite_of_cylinderL2 2 hm heLp).1
  have hF₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 F).trans_lt hF₂
  refine ⟨contDiff_realEnvelopeMode 2 hm hF₂, fun p i => ?_⟩
  change |envelopeLineD (realEnvelopeMode F) p i| ≤ η
  rw [fderiv_realEnvelopeMode_apply_space hm hF₁]
  apply abs_realEnvelopeMode_le p hη.le
  have hj := hn (cylinderMassSource M s Z) f hMass hf ![i.succ] Finset.univ
    (by decide) 0 p.2 p.1
  have he : (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ e (l,k)) =
      phaseModeDerivative 0 i F := by
    funext l k
    simp [cylinderEnvelopeJet, cylinderEnvelopeSymbol, F, phaseModeDerivative]
  change ‖evalMode 0 (fun l k => cylinderEnvelopeJet ![i.succ] Finset.univ e (l,k)) p.2 p.1‖ₑ ≤ _ at hj
  rwa [he] at hj

theorem eventually_carrierCompressed_phaseMean_rates_of_orderTen_le_fixed_chart
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) (Q : ℝ)
    {H E : ℝ≥0∞} (_hH : H < ∞) (_hE : E < ∞) {μ η : ℝ} (_hμ : 0 < μ) (_hη : 0 < η),
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (j : ReducedComponent) (z₀ v₀ : CylinderL2) (A V : ModeDensity)
      {C₀ C₁ : ℝ≥0∞}, C₀ < ∞ → C₁ < ∞ →
      (⇑z₀ =ᵐ[phaseFrequencyMeasure] fun p => A p.1 p.2) →
      (⇑v₀ =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2) →
      modeSourceNorm 45 1 A ≤ C₀ * ENNReal.ofReal (μ ^ 2) →
      CarrierSlowBound Q 1 V (C₁ * ENNReal.ofReal (μ ^ 2)) →
      ∀ {T C : ℝ}, 0 ≤ C → ∀ (W : ℝ → ℝ),
      ContinuousOn W (Ioo (-T) T) → (∀ r ∈ Ioo (-T) T, 0 ≤ W r) →
      ContinuousOn u (Ioo (-T) T) →
      u 0 (.inl j) = 0 → u 0 (.inr (0,j)) = cylinderCut n v₀ →
      let z (r : ℝ) := cylinderCut n z₀ + u r (.inl j)
      (∀ r ∈ Ioo (-T) T,
        P.Fits s (configurationSources s n a (u r)) ∧
        M.Fits s (configurationSources s n a (u r)) ∧
        (∀ k, cylinderCut n (u r k) = u r k) ∧
        HasDerivAt (fun y => u y (.inl j)) (u r (.inr (0,j))) r ∧
        (∀ i : Axis, u r (.inr (i.succ,j)) = cylinderCutDerivative Q n i (z r)) ∧
        HasDerivAt (fun y => u y (.inr (0,j)))
          (cylinderCompressedField P M s n Q a (u r) (.inr (0,j))) r) →
      (∀ r ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u r)
        let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u r) j)
        let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u r (.inr (i.succ,j)))
        ‖Z‖ₑ < δ ∧ ‖cylinderMassSource M s Z‖ ≤ 1 / 2 ∧
        (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) ∧
        (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u r (.inr k)) (l,ξ)) ≤ E) ∧
        ∀ x : Space3,
          |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W r) ∧
          ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
            C * (μ ^ 2 + μ * W r)) →
      ∀ (t : ℝ), |t| < T → ∀ (x : Space3) (b : Index),
        let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
        |carrierPhaseMean (2 * Real.pi)
          (fun θ => (evalMode Q (fun l k => u t (.inr (b,j)) (l,k)) θ x).re)| ≤
          CB * μ ^ 2 + ((1 + T) * C) * μ * ∫ r in Ι 0 t, W r := by
  obtain ⟨δ₁,hδ₁,hAcc⟩ := exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le_fixed_chart P s
  obtain ⟨δ₂,hδ₂,hFlat⟩ := exists_cylinderFlatForcing_ordinaryEight_of_orderTen_le_fixed_chart P s
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro ε hε hε₁ Q H E hH hE μ η hμ hη
  obtain ⟨G₁,hG₁,hAcc⟩ := hAcc hε hε₁ Q hH hE
  obtain ⟨G₂,hG₂,hFlat⟩ := hFlat hε hε₁ Q hH hE
  filter_upwards [eventually_carrierCompressed_phaseMean_rates_le hμ hη (max_lt hG₁ hG₂)] with n hmean
  intro a u j z₀ v₀ A V C₀ C₁ hC₀ hC₁ ha hv hA hV T C hC W hW hW₀ hu h₀ h₁ z htraj hb
  refine hmean P M s Q a u j z₀ v₀ A V hC₀ hC₁ ha hv hA hV hC W hW hW₀ hu h₀ h₁ htraj ?_
  intro r hr f U
  obtain ⟨hZ,hm,hZH,hRate,hPhys⟩ := hb r hr
  have h₁ := hAcc n a (u r) j (hZ.trans_le (min_le_left _ _)) hZH hRate
  have h₂ := hFlat n a (u r) j (hZ.trans_le (min_le_right _ _)) hZH hRate
  exact ⟨hm,h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _),hPhys⟩

theorem eventually_carrierReachedMeanRate_spatial_budget_of_orderTen_fixed_chart
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ {ε : ℝ} (_hε : 0 < ε) (_hε₁ : ε ≤ 1) {Q : ℝ} (_hQ : 0 ≤ Q)
    {H E : ℝ≥0∞} (_hH : H < ∞) (_hE : E < ∞) {μ η : ℝ} (_hμ : 0 < μ) (_hη : 0 < η),
    ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (z₀ v₀ : ReducedComponent → CylinderL2) (A V : ReducedComponent → ModeDensity)
      {C₀ C₁ : ℝ≥0∞}, C₀ < ∞ → C₁ < ∞ →
      (∀ j, ⇑(z₀ j) =ᵐ[phaseFrequencyMeasure] fun p => A j p.1 p.2) →
      (∀ j, ⇑(v₀ j) =ᵐ[phaseFrequencyMeasure] fun p => V j p.1 p.2) →
      (∀ j, modeSourceNorm 45 1 (A j) ≤ C₀ * ENNReal.ofReal (μ ^ 2)) →
      (∀ j, CarrierSlowBound Q 1 (V j) (C₁ * ENNReal.ofReal (μ ^ 2))) →
      ∀ {T C CD CW : ℝ}, 0 ≤ T → 0 ≤ C → 0 ≤ CD → 0 ≤ CW → ∀ (W : ℝ → ℝ),
      ContinuousOn W (Ioo (-T) T) → (∀ r ∈ Ioo (-T) T, 0 ≤ W r) →
      ContinuousOn u (Ioo (-T) T) →
      (∀ j, u 0 (.inl j) = 0 ∧ u 0 (.inr (0,j)) = cylinderCut n (v₀ j)) →
      let z (r : ℝ) (j : ReducedComponent) := cylinderCut n (z₀ j) + u r (.inl j)
      let B (r : ℝ) := carrierReachedMeanRate n (u r)
      (∀ r ∈ Ioo (-T) T,
        P.Fits s (configurationSources s n a (u r)) ∧ M.Fits s (configurationSources s n a (u r)) ∧
        (∀ k, cylinderCut n (u r k) = u r k) ∧
        ∀ j, HasDerivAt (fun y => u y (.inl j)) (u r (.inr (0,j))) r ∧
        (∀ i : Axis, u r (.inr (i.succ,j)) = cylinderCutDerivative Q n i (z r j)) ∧
        HasDerivAt (fun y => u y (.inr (0,j)))
          (cylinderCompressedField P M s n Q a (u r) (.inr (0,j))) r) →
      (∀ r ∈ Ioo (-T) T,
        let Z := configurationSources s n a (u r)
        ‖Z‖ₑ < δ ∧ ‖cylinderMassSource M s Z‖ ≤ 1 / 2 ∧
        (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) ∧
        (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u r (.inr k)) (l,ξ)) ≤ E) ∧
        ∀ j (x : Space3),
          let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u r) j)
          let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u r (.inr (i.succ,j)))
          |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ C * (μ ^ 2 + μ * W r) ∧
          ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
            C * (μ ^ 2 + μ * W r)) →
      (∀ r ∈ Ioo (-T) T, W r ≤ CW * μ + CD * Q * μ * ∫ y in Ι 0 r, B y) →
      ∀ t, |t| < T →
      let CB := ‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal) + (1 + T) * (C + η) * T
      let K := max CD ((1 + T) * C)
      W t / μ + B t / μ ^ 2 ≤ (CW + CB) * Real.exp (K * (1 + Q * μ ^ 2) * |t|) := by
  obtain ⟨δ,hδ,hMean⟩ := eventually_carrierCompressed_phaseMean_rates_of_orderTen_le_fixed_chart P M s
  refine ⟨δ,hδ,?_⟩
  intro ε hε hε₁ Q hQ H E hH hE μ η hμ hη
  have hMean := hMean hε hε₁ Q hH hE hμ hη
  filter_upwards [hMean] with n hn
  intro a u z₀ v₀ A V C₀ C₁ hC₀ hC₁ ha hv hA hV T C CD CW hT hC hCD hCW W hcW hW₀ hu h₀
    z B hTraj hCaps hW t ht CB K
  have hK : 0 ≤ K := hCD.trans (le_max_left _ _)
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  have hcB : ContinuousOn B (Ioo (-T) T) :=
    (continuous_carrierReachedMeanRate n).comp_continuousOn hu
  have hB₀ (r : ℝ) : 0 ≤ B r := carrierReachedMeanRate_nonneg n (u r)
  have hI {D : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (-T) T)
      (h : ∀ y ∈ Ioo (-T) T, 0 ≤ D y) : 0 ≤ ∫ y in Ι 0 r, D y :=
    setIntegral_nonneg measurableSet_uIoc fun y hy =>
      h y (ordConnected_Ioo.uIcc_subset ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ hr (uIoc_subset_uIcc hy))
  have hW' (r : ℝ) (hr : r ∈ Ioo (-T) T) :
      W r ≤ CW * μ + K * Q * μ * ∫ y in Ι 0 r, B y :=
    (hW r hr).trans (add_le_add le_rfl (by
      gcongr
      · exact hI hr (fun y _ => hB₀ y)
      · exact le_max_left _ _))
  have hB (r : ℝ) (hr : r ∈ Ioo (-T) T) :
      B r ≤ CB * μ ^ 2 + K * μ * ∫ y in Ι 0 r, W y := by
    apply carrierReachedMeanRate_le
    rintro ⟨b,j⟩ x
    have hFlow (y : ℝ) (hy : y ∈ Ioo (-T) T) :=
      And.intro (hTraj y hy).1
        (And.intro (hTraj y hy).2.1 (And.intro (hTraj y hy).2.2.1 ((hTraj y hy).2.2.2 j)))
    have hCap (y : ℝ) (hy : y ∈ Ioo (-T) T) :=
      And.intro (hCaps y hy).1
        (And.intro (hCaps y hy).2.1 (And.intro (hCaps y hy).2.2.1
          (And.intro (hCaps y hy).2.2.2.1 ((hCaps y hy).2.2.2.2 j))))
    have hm := hn a u j (z₀ j) (v₀ j) (A j) (V j) hC₀ hC₁ (ha j) (hv j) (hA j) (hV j)
      hC W hcW hW₀ hu (h₀ j).1 (h₀ j).2 hFlow hCap r (abs_lt.mpr hr) x b
    have he : carrierPhaseMean (2 * Real.pi)
        (fun θ => (evalMode Q (fun l k => u r (.inr (b,j)) (l,k)) θ x).re) =
      (carrierCutMeanReadout n x (u r (.inr (b,j)))).re := by
      simpa only [(hTraj r hr).2.2.1 (.inr (b,j))] using
        (carrierPhaseMean_evalMode_cylinderCut Q n (u r (.inr (b,j))) x)
    rw [he] at hm
    refine hm.trans (add_le_add le_rfl ?_)
    gcongr
    · exact hI hr hW₀
    · exact le_max_right _ _
  exact carrier_longitudinal_budget_bound hμ hQ hK hCW hCB W B hcW hcB
    (fun r hr => ⟨hW₀ r hr,hB₀ r⟩) hW' hB ht

end QG.Scalar.Geometry.AuxiliaryPrice
