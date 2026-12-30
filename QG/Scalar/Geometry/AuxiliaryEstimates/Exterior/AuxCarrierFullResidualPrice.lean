import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixResidualPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRateProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion

/-! The ordinary order-two reserve of the full unprojected carrier residual. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice
open private carrierRescaledNorm_order_mono_density carrierRescaledNorm_smul_l2 from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private carrierRescaledNorm_add_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock
open private carrierRescaledNorm_sum_le from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum
open private measurable_cylinderL2Density from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices
open private cylinderStateCut_apply cylinderCompressedField_cut_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

private theorem cylinderRescaledL1Price_zero (ε : ℝ) (r : ℕ) :
    cylinderRescaledL1Price ε r 0 = 0 := by
  have he : cylinderRescaledMode ε r (fun l ξ => (0 : CylinderL1) (l,ξ))
      =ᵐ[phaseFrequencyMeasure] 0 :=
    (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure).mono fun p hp => by
      simp only [cylinderRescaledMode, hp, Pi.zero_apply, mul_zero]
  rw [cylinderRescaledL1Price, eLpNorm_congr_ae he, eLpNorm_zero, mul_zero]

private theorem exists_cylinderRescaledL1Price_two_le :
    ∃ J : ℝ≥0∞, J < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ a : CylinderL1,
    cylinderRescaledL1Price ε 2 a ≤ J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
      carrierRescaledNorm ε 4 (fun l ξ => a (l,ξ)) := by
  obtain ⟨J,hJ,hBound⟩ := exists_cylinderRescaledL1_bound
  refine ⟨4*J,ENNReal.mul_lt_top (by norm_num) hJ,?_⟩
  intro ε hε a
  let F (l : ℤ) (ξ : Space3) := cylinderRescaledMode ε 2 (fun l ξ => a (l,ξ)) (l,ξ)
  have hF (l : ℤ) : Measurable (F l) :=
    (cylinderRescaledMode_measurable ε 2 (f := fun l ξ => a (l,ξ)) (fun j =>
      (Lp.stronglyMeasurable a).measurable.comp (measurable_const.prodMk measurable_id))).comp
      (measurable_const.prodMk measurable_id)
  have hW : cylinderRescaledMode ε 2 F = cylinderRescaledMode ε 4 (fun l ξ => a (l,ξ)) := by
    funext p
    simp only [F, cylinderRescaledMode, ← mul_assoc, ← Complex.ofReal_mul, ← pow_add, Nat.reduceAdd]
  have h := hBound hε hF
  rw [← eLpNorm_cylinderMode_L1_eq F hF, hW] at h
  have hFour : ENNReal.ofReal ((2 : ℝ)^2) = (4 : ℝ≥0∞) := by norm_num
  rw [cylinderRescaledL1Price, hFour]
  simpa only [mul_assoc] using mul_le_mul_right h (4 : ℝ≥0∞)

private theorem cylinderRescaledL1Price_carrierRateBlock_le (ε : ℝ)
    (A : Index → Index → CylinderL1) {L : ℝ≥0∞} (hA : ∀ b k, cylinderRescaledL1Price ε 2 (A b k) ≤ L)
    (b k : ReducedState) : cylinderRescaledL1Price ε 2 (carrierRateBlock A b k) ≤ L := by
  rcases b with j | ⟨b,j⟩ <;> rcases k with l | ⟨k,l⟩
  · simp only [carrierRateBlock, cylinderRescaledL1Price_zero, zero_le]
  · simp only [carrierRateBlock, cylinderRescaledL1Price_zero, zero_le]
  · simp only [carrierRateBlock, cylinderRescaledL1Price_zero, zero_le]
  · by_cases h : l = j
    · simpa only [carrierRateBlock, ite_eq_left h] using hA b k
    · simp only [carrierRateBlock, ite_eq_right h, cylinderRescaledL1Price_zero, zero_le]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 17000000 in
/-- On the order-ten bootstrap chart, bound the full unprojected residual in
ordinary order two, the actual compressed velocity in ordinary orders two
and four, and the time and shifted spatial rates in Fourier L¹. The bounds
are independent of the cutoff and state at fixed envelope scale and carrier. -/
theorem exists_eventually_carrierFullResidual_orderTwo_and_derivativeL1_and_velocityL2_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ H V Dt Dx : ℝ, 0 ≤ H ∧ 0 ≤ V ∧ 0 ≤ Dt ∧ 0 ≤ Dx ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      ‖Z‖ < δ → ‖cylinderMassSource M s Z‖ < 1 →
      (∀ b k, cylinderUndividedTimeTail P M s Z b k = cylinderUndividedTimeTail P M s Z k b) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal (cap*μ^2)) →
      (∀ b, carrierRescaledNorm ε 5 (fun l ξ => u b (l,ξ)) ≤ ENNReal.ofReal (2*cap*μ+cap*μ^2)) →
      (∀ b, cylinderCut n (u b) = u b) →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal H) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal V) ∧
      (∀ b, eLpNorm (⇑(v b)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dt) ∧
      (∀ i b, eLpNorm (⇑(cylinderCutDerivative Q n i (u b))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dx) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 2 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal V) := by
  obtain ⟨δ,hδ,KC,hKC,hCoeff⟩ := exists_rescaled_cylinderUndividedCoefficient_le_nearFlat P M s 4
  obtain ⟨J,hJ,hL1⟩ := exists_cylinderRescaledL1Price_two_le
  obtain ⟨K₁,hK₁,hNorm₁⟩ := exists_cylinderRescaledL1_bound
  let card : ℝ≥0∞ := Fintype.card ReducedState
  let C := card * card * (J*KC)
  have hC : C < ∞ := by
    have hCard : card < ∞ := ENNReal.natCast_lt_top _
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hCard hCard) (ENNReal.mul_lt_top hJ hKC)
  have hSmall := (((tendsto_weakScale_power (b := 43/4000) (by norm_num)).mul
    weakScale_tendsto_zero).const_mul C.toReal)
  simp only [mul_zero] at hSmall
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),hSmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)]
    with S hS hSmall
  intro Q
  let ε := S^(-1/2000 : ℝ)
  let μ := weakScale S
  let cap := S^(1/100 : ℝ)
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hε₁ : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num)
  have hμ : 0 ≤ μ := weakScale_nonneg hS.le
  have hcap : 0 ≤ cap := Real.rpow_nonneg hS₀.le _
  let Hcfg := ENNReal.ofReal (cap*μ^2)
  let U := ENNReal.ofReal (2*cap*μ+cap*μ^2)
  let L := J * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * (KC * Hcfg)
  let D := ENNReal.ofReal (ε⁻¹+|Q|) * U
  let L₁ := K₁ * ENNReal.ofReal (ε ^ (-3/2 : ℝ))
  let G := (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^2)) *
    (L₁ * U * U + L₁ * U * U)
  have hL₁ : L₁ < ∞ := ENNReal.mul_lt_top hK₁ ENNReal.ofReal_lt_top
  have hU : U < ∞ := ENNReal.ofReal_lt_top
  have hG : G < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top hL₁ hU) hU,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hL₁ hU) hU⟩)
  let K (i : Axis) := carrierRateBlock (cylinderUndividedSpaceFlat i)
  let R (b : ReducedState) := ∑ i : Axis, ∑ k : ReducedState, (‖(K i b k : ℂ)‖ₑ + L) * D
  let F := U + ∑ j : ReducedComponent, ∑ k : ReducedRate, ∑ l : ReducedRate,
    (‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ + L) * G
  let total := (∑ b, R b) + F
  let H₁ := total.toReal
  have hL : L < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hJ ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top hKC ENNReal.ofReal_lt_top)
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hFin : total < ∞ := by
    refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
    · exact ENNReal.sum_lt_top.mpr fun b _ => ENNReal.sum_lt_top.mpr fun i _ =>
        ENNReal.sum_lt_top.mpr fun k _ =>
          ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨enorm_lt_top,hL⟩) hD
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.sum_lt_top.mpr fun j _ =>
        ENNReal.sum_lt_top.mpr fun k _ => ENNReal.sum_lt_top.mpr fun l _ =>
          ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨enorm_lt_top,hL⟩) hG⟩
  have hTimeSmall : card * card * L ≤ 1/2 := by
    have hPow : ε ^ (-3/2 : ℝ) * cap = S^(43/4000 : ℝ) := by
      dsimp only [ε,cap]
      rw [← Real.rpow_mul hS₀.le, ← Real.rpow_add hS₀]
      norm_num
    have hEpsPow : 0 ≤ ε ^ (-3/2 : ℝ) := Real.rpow_nonneg hε.le _
    rw [show card * card * L = C * (ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * Hcfg) by dsimp only [L,C]; ac_rfl,
      ← ENNReal.ofReal_mul hEpsPow, ← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    rw [show C.toReal * (ε ^ (-3/2 : ℝ) * (cap * μ^2)) =
      C.toReal * (((ε ^ (-3/2 : ℝ) * cap) * μ) * μ) by ring,hPow]
    exact hSmall.le
  let scale : ℝ := (ε ^ 2)⁻¹
  have hScale : 0 ≤ scale := by dsimp only [scale]; positivity
  let scale₂ : ℝ := (ε ^ (2 * 2 : ℕ))⁻¹
  have hScale₂ : 0 ≤ scale₂ := by dsimp only [scale₂]; positivity
  have hH₁ : 0 ≤ H₁ := ENNReal.toReal_nonneg
  let V := 2 * (Fintype.card ReducedState : ℝ) * H₁
  let Dt := L₁ * ENNReal.ofReal V
  let Dx := L₁ * D
  have hDt : Dt < ∞ := ENNReal.mul_lt_top hL₁ ENNReal.ofReal_lt_top
  have hDx : Dx < ∞ := ENNReal.mul_lt_top hL₁ hD
  refine ⟨scale*((1+(Fintype.card ReducedState : ℝ))*H₁), max (scale*V) (scale₂*V), Dt.toReal, Dx.toReal,
    by positivity, (by positivity : 0 ≤ scale*V).trans (le_max_left _ _),
    ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_⟩
  intro _ε _μ _cap n a u Z B A K' v f hZ hMass hSymm hZHigh huHigh hCut
  let N (w : CylinderL2) := carrierRescaledNorm ε 2 (fun l ξ => w (l,ξ))
  have hCoe (k : Option ReducedCoefficient) :
      cylinderRescaledL1Price ε 2 (cylinderUndividedCoefficient P M s Z k) ≤ L :=
    (hL1 hε _).trans (mul_le_mul_right (hCoeff Z hZ ε ENNReal.ofReal_lt_top
      (fun j => (carrierRescaledNorm_order_mono_density ε (show 4 ≤ 5 by decide)
        (sourceDensity_measurable s (Z j))).trans (hZHigh j)) k) _)
  have hB' (b k : Index) : cylinderRescaledL1Price ε 2 (cylinderUndividedTimeTail P M s Z b k) ≤ L := by
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hCoe none
    · simp only [cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ, cylinderRescaledL1Price_zero, zero_le]
    · simp only [cylinderUndividedTimeTail, Fin.cases_zero, Fin.cases_succ, cylinderRescaledL1Price_zero, zero_le]
    · exact hCoe (some (.inl (_, _)))
  have hA' (i : Axis) (b k : Index) :
      cylinderRescaledL1Price ε 2 (cylinderUndividedSpaceTail P M s Z i b k) ≤ L := by
    induction b using Fin.cases with
    | zero => exact hCoe (some (.inl (i,k)))
    | succ j =>
      induction k using Fin.cases with
      | zero => exact hCoe (some (.inl (i,j.succ)))
      | succ k => simp only [cylinderUndividedSpaceTail, Fin.cases_succ,
          cylinderRescaledL1Price_zero, zero_le]
  have hBrow : (∑ b, ∑ k, cylinderRescaledL1Price ε 2 (B b k)) ≤ 1/2 := calc
    _ ≤ ∑ _ : ReducedState, ∑ _ : ReducedState, L :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ =>
        cylinderRescaledL1Price_carrierRateBlock_le ε _ hB' b k
    _ = card * card * L := by simp only [card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := hTimeSmall
  have hDeriv (i : Axis) (k : ReducedState) : N (cylinderCutDerivative Q n i (u k)) ≤ D :=
    (eLpNorm_cylinderRescaledMode_cutDerivative_le hε Q 2 n i (u k)).trans
      (mul_le_mul_right ((carrierRescaledNorm_order_mono ε (show 3 ≤ 5 by decide) (u k)).trans (huHigh k)) _)
  have hRow (b : ReducedState) : N (cylinderMatrixRow K' A (fun i k => cylinderCutDerivative Q n i (u k)) b) ≤ R b := by
    change N (∑ i, ∑ k, _) ≤ _
    refine (carrierRescaledNorm_sum_le ε 2 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (carrierRescaledNorm_sum_le ε 2 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    let w := cylinderCutDerivative Q n i (u k)
    have hAik : cylinderRescaledL1Price ε 2 (A i b k) ≤ L :=
      cylinderRescaledL1Price_carrierRateBlock_le ε _ (hA' i) b k
    refine (carrierRescaledNorm_add_le ε 2 _ _).trans ?_
    change N ((K' i b k : ℂ) • w) + N (cylinderConvolution (A i b k) w) ≤ _
    rw [show N ((K' i b k : ℂ) • w) = ‖(K' i b k : ℂ)‖ₑ * N w
      from carrierRescaledNorm_smul_l2 ε 2 _ w]
    rw [add_mul]
    exact add_le_add (mul_le_mul_right (hDeriv i k) _)
      ((carrierRescaledNorm_convolution_le_price ε 2 (A i b k) w).trans (mul_le_mul' hAik (hDeriv i k)))
  let W (k : ReducedRate) := carrierCutJetDensity n (u (.inr k))
  have hWm (k : ReducedRate) : ∀ l, Measurable (W k l) := carrierCutJetDensity_measurable n _
  have hW₂ (k : ReducedRate) : carrierRescaledNorm ε 2 (W k) ≤ U := by
    have he : cylinderRescaledMode ε 2 (W k) =ᵐ[phaseFrequencyMeasure]
        cylinderRescaledMode ε 2 (fun l ξ => u (.inr k) (l,ξ)) := by
      have h := carrierCutJetDensity_ae n (u (.inr k))
      rw [hCut (.inr k)] at h
      exact h.mono fun p hp => by
        change W k p.1 p.2 = u (.inr k) (p.1,p.2) at hp
        simp only [cylinderRescaledMode, hp]
    rw [show carrierRescaledNorm ε 2 (W k) = N (u (.inr k)) from eLpNorm_congr_ae he]
    exact (carrierRescaledNorm_order_mono ε (show 2 ≤ 5 by decide) _).trans (huHigh (.inr k))
  have hW₁ (k : ReducedRate) : modeSourceNorm 0 1 (W k) ≤ L₁ * U :=
    (hNorm₁ hε (hWm k)).trans (mul_le_mul_right (hW₂ k) _)
  have hQuad (k l : ReducedRate) :
      N (accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))) ≤ G := by
    have he : cylinderRescaledMode ε 2 (fun a ξ =>
        accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)) (a,ξ))
        =ᵐ[phaseFrequencyMeasure] cylinderRescaledMode ε 2 (normalizedModeProduct (W k) (W l)) :=
      (accelerationToCylinder_rateProductL2_cut_ae s n (u (.inr k)) (u (.inr l))).mono fun p hp => by
        change accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)) p = _ at hp
        simp only [cylinderRescaledMode, W, hp]
    refine (eLpNorm_congr_ae he).le.trans ((carrierRescaledNorm_normalizedModeProduct_le ε 2
      (hWm k) (hWm l) ((hW₁ k).trans_lt (ENNReal.mul_lt_top hL₁ hU))
      ((hW₂ l).trans_lt hU)).trans ?_)
    exact mul_le_mul_right (add_le_add (mul_le_mul' (hW₁ k) (hW₂ l)) (mul_le_mul' (hW₁ l) (hW₂ k))) _
  have hForce (b : ReducedState) : N (f b) ≤ F := by
    rcases b with j | ⟨b,j⟩
    · exact ((carrierRescaledNorm_order_mono ε (show 2 ≤ 5 by decide) _).trans
        (huHigh (.inr (0,j)))).trans le_self_add
    · by_cases hb : b = 0
      · simp only [f, cylinderCarrierFullForcing, ite_eq_left hb]
        refine (carrierRescaledNorm_sum_le ε 2 _ _).trans ?_
        have hAll := Finset.single_le_sum
          (f := fun j : ReducedComponent => ∑ k : ReducedRate, ∑ l : ReducedRate,
            (‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ + L) * G) (fun _ _ => zero_le) (Finset.mem_univ j)
        refine le_trans ?_ (hAll.trans (le_add_of_nonneg_left zero_le))
        refine Finset.sum_le_sum fun k _ => (carrierRescaledNorm_sum_le ε 2 _ _).trans ?_
        refine Finset.sum_le_sum fun l _ => (carrierRescaledNorm_add_le ε 2 _ _).trans ?_
        let w := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
        let a₁ := cylinderUndividedCoefficient P M s Z (some (.inr (j,k,l)))
        change N ((reducedQuadratic c 0 j k l : ℂ) • w) + N (cylinderConvolution a₁ w) ≤ _
        rw [show N ((reducedQuadratic c 0 j k l : ℂ) • w) =
          ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ * N w from carrierRescaledNorm_smul_l2 ε 2 _ w,
          add_mul]
        exact add_le_add (mul_le_mul_right (hQuad k l) _)
          ((carrierRescaledNorm_convolution_le_price ε 2 a₁ w).trans
            (mul_le_mul' (hCoe (some (.inr (j,k,l)))) (hQuad k l)))
      · have hzero : N (0 : CylinderL2) = 0 := by
          simpa only [Finset.sum_empty] using le_antisymm
            (carrierRescaledNorm_sum_le ε 2 (∅ : Finset Unit) (fun _ => 0)) zero_le
        rw [show f (.inr (b,j)) = 0 by simp only [f,cylinderCarrierFullForcing,ite_eq_right hb],hzero]
        exact zero_le
  have hRhs (b : ReducedState) :
      N (cylinderMatrixRow K' A (fun i k => cylinderCutDerivative Q n i (u k)) b + f b) ≤ ENNReal.ofReal H₁ := by
    rw [show ENNReal.ofReal H₁ = total from ENNReal.ofReal_toReal hFin.ne]
    have hSingle : R b ≤ ∑ k, R k :=
      Finset.single_le_sum (f := R) (fun _ _ => zero_le) (Finset.mem_univ b)
    exact (carrierRescaledNorm_add_le ε 2 _ _).trans (add_le_add ((hRow b).trans hSingle) (hForce b))
  have hv b : cylinderCut n (v b) = v b := by
    have h := congrFun (cylinderCompressedField_cut_eq P M s n Q a u (funext hCut) hMass) b
    rw [cylinderStateCut_apply] at h
    exact h
  obtain ⟨hRes,hV⟩ := carrierRescaledNorm_matrixCutoffResidual_le ε Q 2 n K' A B u v f hv hBrow
    (fun b => cylinderCompressedField_eq_fullMatrix P M s n Q a u hCut hMass hSymm b) hH₁ hRhs
  have hOrd (w : CylinderL2) {Y : ℝ} (hY : N w ≤ ENNReal.ofReal Y) :
      eLpNorm (cylinderWeightedMode 1 (fun l ξ => w (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal (scale * Y) := by
    rw [ENNReal.ofReal_mul hScale]
    exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 1 2
      (measurable_cylinderL2Density w)).trans (mul_le_mul_right
        ((carrierRescaledNorm_order_mono ε (show 1 ≤ 2 by decide) w).trans hY) _)
  have hOne (w : CylinderL2) : eLpNorm (⇑w) 1 phaseFrequencyMeasure ≤ L₁ * N w := by
    rw [eLpNorm_cylinderMode_L1_eq _ (measurable_cylinderL2Density w)]
    exact hNorm₁ hε (measurable_cylinderL2Density w)
  refine ⟨fun b => hOrd _ (hRes b),
    fun b => (hOrd _ (hV b)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), ?_, ?_, ?_⟩
  · intro b
    rw [ENNReal.ofReal_toReal hDt.ne]
    exact (hOne _).trans (mul_le_mul_right (hV b) _)
  · intro i b
    rw [ENNReal.ofReal_toReal hDx.ne]
    exact (hOne _).trans (mul_le_mul_right (hDeriv i b) _)
  · intro b
    apply le_trans _ (ENNReal.ofReal_le_ofReal (le_max_right (scale*V) (scale₂*V)))
    rw [ENNReal.ofReal_mul hScale₂]
    exact (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 2 2
      (measurable_cylinderL2Density (v b))).trans (mul_le_mul_right (hV b) _)

theorem exists_eventually_carrierFullResidual_orderTwo_and_derivativeL1_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ H V Dt Dx : ℝ, 0 ≤ H ∧ 0 ≤ V ∧ 0 ≤ Dt ∧ 0 ≤ Dx ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      ‖Z‖ < δ → ‖cylinderMassSource M s Z‖ < 1 →
      (∀ b k, cylinderUndividedTimeTail P M s Z b k = cylinderUndividedTimeTail P M s Z k b) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal (cap*μ^2)) →
      (∀ b, carrierRescaledNorm ε 5 (fun l ξ => u b (l,ξ)) ≤ ENNReal.ofReal (2*cap*μ+cap*μ^2)) →
      (∀ b, cylinderCut n (u b) = u b) →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal H) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal V) ∧
      (∀ b, eLpNorm (⇑(v b)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dt) ∧
      (∀ i b, eLpNorm (⇑(cylinderCutDerivative Q n i (u b))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal Dx) := by
  obtain ⟨δ,hδ,h⟩ := exists_eventually_carrierFullResidual_orderTwo_and_derivativeL1_and_velocityL2_le P M s
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with S h
  intro Q
  obtain ⟨H,V,Dt,Dx,hH,hV,hDt,hDx,h⟩ := h Q
  refine ⟨H,V,Dt,Dx,hH,hV,hDt,hDx,?_⟩
  intro _ε _μ _cap n a u Z B A K v f hZ hM hS hZH hU hCut
  obtain ⟨hRes,hVel,hTime,hSpace,_⟩ := h n a u hZ hM hS hZH hU hCut
  exact ⟨hRes,hVel,hTime,hSpace⟩

theorem exists_eventually_carrierFullResidual_orderTwo_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (_hs : 2 ≤ s) (_hs' : s ≤ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ, ∃ H V : ℝ, 0 ≤ H ∧ 0 ≤ V ∧
      let ε := S^(-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S^(1/100 : ℝ)
      ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      let Z := configurationSources s n a u
      let B := carrierRateBlock (cylinderUndividedTimeTail P M s Z)
      let A := fun i => carrierRateBlock (cylinderUndividedSpaceTail P M s Z i)
      let K := fun i => carrierRateBlock (cylinderUndividedSpaceFlat i)
      let v := cylinderCompressedField P M s n Q a u
      let f := cylinderCarrierFullForcing P M s n a u
      ‖Z‖ < δ → ‖cylinderMassSource M s Z‖ < 1 →
      (∀ b k, cylinderUndividedTimeTail P M s Z b k = cylinderUndividedTimeTail P M s Z k b) →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal (cap*μ^2)) →
      (∀ b, carrierRescaledNorm ε 5 (fun l ξ => u b (l,ξ)) ≤ ENNReal.ofReal (2*cap*μ+cap*μ^2)) →
      (∀ b, cylinderCut n (u b) = u b) →
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ =>
        cylinderMatrixCutoffResidual Q n K A B u v f b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal H) ∧
      (∀ b, eLpNorm (cylinderWeightedMode 1 (fun l ξ => v b (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal V) := by
  obtain ⟨δ,hδ,h⟩ := exists_eventually_carrierFullResidual_orderTwo_and_derivativeL1_le P M s
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with S h
  intro Q
  obtain ⟨H,V,_,_,hH,hV,_,_,h⟩ := h Q
  refine ⟨H,V,hH,hV,?_⟩
  intro _ε _μ _cap n a u Z B A K v f hZ hM hS hZH hU hCut
  have hp := h n a u hZ hM hS hZH hU hCut
  exact ⟨hp.1,hp.2.1⟩

end QG.Scalar.Geometry.AuxiliaryPrice
