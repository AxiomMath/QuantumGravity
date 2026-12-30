import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicDefect
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedAcceleration
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedRateProduct
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient

/-! The low characteristic cutoff defect uses a fixed-scale order-eight
bound on the original unprojected reduced acceleration. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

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

private theorem carrierRescaledNorm_order_mono_density (ε : ℝ) {s r : ℕ} (hs : s ≤ r)
    {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    carrierRescaledNorm ε s f ≤ carrierRescaledNorm ε r f := by
  refine eLpNorm_mono (cylinderRescaledMode_measurable ε s hf).aestronglyMeasurable fun p => ?_
  let A : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hA : 1 ≤ A := by
    dsimp [A]
    linarith only [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  change ‖(↑(A^s) : ℂ) * f p.1 p.2‖ ≤ ‖(↑(A^r) : ℂ) * f p.1 p.2‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) _),
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hs) (norm_nonneg _)

private theorem carrierRescaledNorm_cutDerivative_four_le {ε : ℝ} (hε : 0 < ε)
    (Q : ℝ) (n : ℕ) (i : Axis) (v : CylinderL2) :
    carrierRescaledNorm ε 4 (fun l ξ => cylinderCutDerivative Q n i v (l,ξ)) ≤
      ENNReal.ofReal (1 + ε⁻¹ + |Q|) *
        carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n v (l,ξ)) := by
  let C : ℝ := 1 + ε⁻¹ + |Q|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCN : ENNReal.ofReal C = ‖(C : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC]
  change _ ≤ ENNReal.ofReal C * _
  rw [hCN, ← eLpNorm_const_smul]
  refine eLpNorm_mono_ae (cylinderRescaledMode_measurable ε 4
    (measurable_cylinderL2Density (cylinderCutDerivative Q n i v))).aestronglyMeasurable ?_
  filter_upwards [cylinderCutDerivative_ae Q n i v, cylinderCut_ae n v] with p hp hP
  let A : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hA : 1 ≤ A := by
    dsimp [A]
    linarith only [sq_nonneg (p.1 : ℝ), mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  change ‖(↑(A^4) : ℂ) * cylinderCutDerivative Q n i v p‖ ≤
    ‖(C : ℂ) • ((↑(A^5) : ℂ) * cylinderCut n v p)‖
  rw [hp,hP]
  by_cases h : p ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    have hm : ‖auxModeMultiplier Q i p.1 p.2‖ ≤ C * A := by
      refine (norm_auxModeMultiplier_le Q i p.1 p.2).trans
        ((Real.le_sqrt_of_sq_le (by linarith)).trans ((bracket_shiftedFrequency_le_rescaled hε Q p).trans ?_))
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hA, by nlinarith only [hA, mul_nonneg (sub_nonneg.mpr hA) (zero_le_one.trans hA)]⟩
    simp only [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) _)]
    rw [pow_succ A 4]
    calc
      _ ≤ A^4 * ((C * A) * ‖v p‖) := by gcongr
      _ = _ := by ring
  · simp [Set.indicator_of_notMem h]

private theorem carrierRescaledNorm_cutConvolution_tame_le (ε : ℝ) (r : ℕ)
    (a : CylinderL1) (v : CylinderL2) :
    carrierRescaledNorm ε r (fun l ξ => cylinderConvolution a v (l,ξ)) ≤
      ENNReal.ofReal ((4 : ℝ)^r) *
        (‖a‖ₑ * carrierRescaledNorm ε r (fun l ξ => v (l,ξ)) +
          modeSourceNorm 0 1 (fun l ξ => v (l,ξ)) * carrierRescaledNorm ε r (fun l ξ => a (l,ξ))) := by
  have hm (l : ℤ) : Measurable (fun ξ => v (l,ξ)) := measurable_cylinderL2Density v l
  change eLpNorm _ 2 phaseFrequencyMeasure ≤ _
  have he : cylinderRescaledMode ε r (fun l ξ => cylinderConvolution a v (l,ξ)) =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε r (fun l ξ => cylinderConvolutionRaw a v (l,ξ)) :=
    (cylinderConvolution_ae a v).mono fun p hp => by simp only [cylinderRescaledMode, hp]
  rw [eLpNorm_congr_ae he]
  simpa only [Lp.enorm_def, eLpNorm_cylinderMode_L1_eq _ hm] using
    eLpNorm_cylinderRescaledMode_convolutionRaw_tame_le ε r
      (Lp.stronglyMeasurable a).measurable (Lp.stronglyMeasurable v).measurable

private theorem carrierRescaledNorm_smul_l2 (ε : ℝ) (r : ℕ) (a : ℂ) (v : CylinderL2) :
    carrierRescaledNorm ε r (fun l ξ => (a • v) (l,ξ)) =
      ‖a‖ₑ * carrierRescaledNorm ε r (fun l ξ => v (l,ξ)) := by
  refine (eLpNorm_congr_ae ((Lp.coeFn_smul a v).mono fun p hp => ?_)).trans
    (carrierRescaledNorm_const_mul ε r a _)
  simp only [cylinderRescaledMode, hp, Pi.smul_apply, smul_eq_mul]

/-- At fixed positive envelope scale and fixed carrier, the exact
precompression reduced acceleration has a cutoff-uniform ordinary H⁸
bound from the original tenth-order configuration and rate caps. -/
theorem exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Q : ℝ) {H E : ℝ≥0∞} (hH : H < ∞) (hE : E < ∞) :
    ∃ δ G : ℝ≥0∞, 0 < δ ∧ G < ∞ ∧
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
  refine ⟨ENNReal.ofReal d, ENNReal.ofReal ((ε ^ (2 * 4 : ℕ))⁻¹) * G₀,
    ENNReal.ofReal_pos.mpr hd, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG₀, ?_⟩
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

/-- The actual compressed velocity is uniformly close to the physical
uncompressed velocity in low envelope jets on the same fixed
order-ten bootstrap. The cutoff threshold is taken at fixed ε and Q. -/
theorem eventually_cylinderCompressedField_velocity_error_lowJets_of_orderTen {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Q : ℝ) {H E : ℝ≥0∞} (hH : H < ∞) (hE : E < ∞) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∀ (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ → ‖cylinderMassSource M s Z‖ ≤ 1/2 →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      ∀ {d : ℕ} (I : Fin d → Index) (S : Finset (Fin d)), S.card ≤ 2 →
      ∀ q θ x,
        let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
        let e := cylinderCompressedField P M s n Q a u (.inr (0,j)) - f
        ‖evalMode q (fun l k => cylinderEnvelopeJet I S e (l,k)) θ x‖ₑ ≤ ENNReal.ofReal η := by
  obtain ⟨δ,G,hδ,hG,hAcc⟩ :=
    exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le P s hε hε₁ Q hH hE
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_evalMode_compressedVelocity_error_lowJets_le hη hG] with n hn
  intro a u j Z hZ hM hZH hRate d I S hS q θ x f e
  exact hn (cylinderMassSource M s Z) f hM (hAcc n a u j hZ hZH hRate) I S hS q θ x

/-- Subtracting the exact flat lifted trace preserves the same kind of
uniform ordinary H⁸ bound needed for the mean forcing cutoff. -/
theorem exists_cylinderFlatForcing_ordinaryEight_of_orderTen_le {c : Constants}
    (P : ReducedTaylorData c) (s : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (Q : ℝ) {H E : ℝ≥0∞} (hH : H < ∞) (hE : E < ∞) :
    ∃ δ G : ℝ≥0∞, 0 < δ ∧ G < ∞ ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent),
      let Z := configurationSources s n a u
      ‖Z‖ₑ < δ →
      (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ H) →
      (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤ E) →
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
      eLpNorm (cylinderWeightedMode 4 (fun l ξ => U (l,ξ))) 2 phaseFrequencyMeasure ≤ G := by
  obtain ⟨δ,G,hδ,hG,hAcc⟩ :=
    exists_cylinderReducedAcceleration_ordinaryEight_of_orderTen_le P s hε hε₁ Q hH hE
  let D := ENNReal.ofReal (1 + ε⁻¹ + |Q|) * E
  let C := ENNReal.ofReal ((ε ^ (2*4 : ℕ))⁻¹)
  let B := C * ((Fintype.card Axis : ℝ≥0∞) * D)
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hD)
  refine ⟨δ,G+B,hδ,ENNReal.add_lt_top.mpr ⟨hG,hB⟩,?_⟩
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
    rw [show U = f + -w by simp only [U, w, sub_eq_add_neg]]
    filter_upwards [Lp.coeFn_add f (-w)] with p hp
    simp only [cylinderWeightedMode, hp, Pi.add_apply, mul_add]
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hAcc n a u j hZ hZH hRate) hN)

end QG.Scalar.Geometry.AuxiliaryPrice
