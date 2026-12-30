import QG.Scalar.Scattering.Collision.Angular.SubleadingGenerator
import QG.Scalar.Scattering.Collision.Angular.SubleadingElasticOperator

/-! Identify the elastic part of the scalar incident generator. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private subleadingPair_measurePreserving subleadingScalarSpin subleading_allScalar_iff
  from QG.Scalar.Scattering.Collision.Angular.SubleadingRest
open private appendSpins_zero from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
open private injectionAntipode injectionAntipode_measurePreserving integral_injectionAntipode
  subleadingEven_measurable symmetrizeAngularLp symmetrizeAngularLp_ae
  from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
open private subleadingPhysicalCore subleadingPhysical_pos from QG.Scalar.Scattering.Collision.Angular.SubleadingGenerator
open private elasticRow_angle_mem from QG.Scalar.Scattering.Collision.Angular.SubleadingElasticRow
open private BoundedFibreKernel.integrable_row from QG.Scalar.Scattering.Collision.Angular.AngularOperator

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem elasticPlaneDirection_norm {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖(1 - 2 * r) • axis 2 + Real.sqrt (4 * r * (1 - r)) • axis 0‖ = 1 := by
  have h20 : ⟪axis 2, axis 0⟫_ℝ = 0 := by
    norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h02 : ⟪axis 0, axis 2⟫_ℝ = 0 := (real_inner_comm _ _).trans h20
  have hs := Real.sq_sqrt (show 0 ≤ 4 * r * (1 - r) by
    exact mul_nonneg (mul_nonneg (by norm_num) hr.1) (sub_nonneg.mpr hr.2))
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h20, h02]
  have haxis (j : Axis) : ‖axis j‖ = 1 := by simp [axis]
  simp only [norm_smul, haxis, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [hs]

private theorem subleadingTrial_scalar (c : Constants) (A : CollisionData) (β : ℝ → ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) (b a : Angle) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    trialPrescribedBlock A c β 2 2 (boostedRestPair P a) (boostedRestPair P b)
      subleadingScalarSpin subleadingScalarSpin = subleadingElasticRow c A ξ b a := by
  intro P
  let r := subleadingAngle b a
  let m := c.mass * Real.sqrt ξ
  let n := (1-2*r) • axis 2 + Real.sqrt (4*r*(1-r)) • axis 0
  let a₀ : Angle := ⟨axis 2, by simp [axis]⟩
  let b₀ : Angle := ⟨n, mem_sphere_zero_iff_norm.mpr
    (elasticPlaneDirection_norm (elasticRow_angle_mem b a))⟩
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hP : P.val = (m,0) := rfl
  have hLead : lead subleadingScalarSpin = 0 := by simp [lead, subleadingScalarSpin]
  have hs : allScalar subleadingScalarSpin := fun _ => rfl
  have hn : ¬ mixedPair subleadingScalarSpin := by simp [mixedPair, subleadingScalarSpin]
  have hDot : ⟪a₀.val,b₀.val⟫_ℝ = ⟪a.val,b.val⟫_ℝ := by
    have h22 : ⟪axis 2, axis 2⟫_ℝ = 1 := by simp [axis]
    have h20 : ⟪axis 2, axis 0⟫_ℝ = 0 := by
      norm_num [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
    change ⟪axis 2,n⟫_ℝ = _
    simp only [n, inner_add_right, real_inner_smul_right, h22, h20, mul_one, mul_zero, add_zero]
    unfold r subleadingAngle
    rw [real_inner_comm a.val b.val]
    ring
  have hCos : pairCos (boostedRestPair P a₀) (boostedRestPair P b₀)
      subleadingScalarSpin subleadingScalarSpin =
        pairCos (boostedRestPair P a) (boostedRestPair P b)
          subleadingScalarSpin subleadingScalarSpin := by
    simp only [pairCos_boostedRestPair P P.property, hLead, ite_true, hDot]
  change pairKernel A c false (boostedRestPair P a) (boostedRestPair P b)
      subleadingScalarSpin subleadingScalarSpin +
      trialPairCorrection A c β (boostedRestPair P a) (boostedRestPair P b)
        subleadingScalarSpin subleadingScalarSpin =
      ((pairKernel A c true (opposite m a₀.val) (opposite m b₀.val)
        subleadingScalarSpin subleadingScalarSpin).re : ℂ)
  have hBoost (z : Angle) : boostedRestPair P z = opposite m z.val := by
    rw [hP, boostedRestPair_at_rest hm]
  rw [← hBoost a₀, ← hBoost b₀]
  simp only [trialPairCorrection, hn, ite_false, add_zero, pairKernel, hs,
    and_self, ite_true, total_boostedRestPair P P.property, hCos, Complex.ofReal_re]

set_option maxHeartbeats 800000 in
private theorem subleadingLifted_elastic (c : Constants) (A : CollisionData) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) {ξ : ℝ} (hξ : 0 < ξ) (u v : Lp ℂ 2 phaseTwo) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let e := fixedTotalOccupationSumUnitary P P.property
    fixedTotalLifted (trialPrescribedBlock A c β) P 0 0 0
      (fixedTotalOccupationSumWave (e (subleadingInjection u)))
      (fixedTotalOccupationSumWave (e (subleadingInjection v))) =
        ∫ z : Angle × Angle, conj (subleadingEven v z.2) * subleadingElasticRow c A ξ z.2 z.1 *
          subleadingEven u z.1 ∂phaseTwo.prod phaseTwo := by
  intro P e
  let M := trialPrescribedBlock A c β
  let U := fixedTotalOccupationWave (e (subleadingInjection u) 0)
  let V := fixedTotalOccupationWave (e (subleadingInjection v) 0)
  let F (i j : Spins 2) (z : Shell 2 × Shell 2) := conj (V z.2 j) * M 2 2 z.1 z.2 i j * U z.1 i
  let μ := (occupationFibreMeasure 0 P).prod (occupationFibreMeasure 0 P)
  let aPair := subleadingPair_measurePreserving P P.property
  have hPair := aPair.prod aPair
  have hMap : (phaseTwo.prod phaseTwo).map (Prod.map (boostedRestPair P) (boostedRestPair P)) = μ :=
    hPair.map_eq
  have hF (i j : Spins 2) : Measurable (F i j) := by
    have hUi : Measurable (fun q => U q i) :=
      measurable_fixedTotalOccupationWave (e (subleadingInjection u) 0) i
    have hVj : Measurable (fun q => V q j) :=
      measurable_fixedTotalOccupationWave (e (subleadingInjection v) 0) j
    have hM : Measurable (fun z : Shell 2 × Shell 2 => M 2 2 z.1 z.2 i j) :=
      measurable_trialPrescribedBlock A c β hβ i j
    exact ((Complex.continuous_conj.measurable.comp (hVj.comp measurable_snd)).mul hM).mul
      (hUi.comp measurable_fst)
  have hFac : (Real.sqrt ((2 + (0 + 0)).factorial * (2+(0+0)).factorial : ℝ) /
      ((0 : ℕ).factorial * Real.sqrt ((2+0).factorial * (2+0).factorial : ℝ))) = 1 := by
    norm_num
  unfold fixedTotalLifted
  rw [hFac, Complex.ofReal_one, one_mul]
  simp only [fixedTotalEntry, appendSpins_zero, fixedTotalOccupationSumWave,
    spectatorActiveShell, fixedTotalSpectatorMeasure, Nat.add_zero, Fintype.sum_unique]
  change (∑ i, ∑ j, ∫ z, F i j z ∂μ) = _
  have hU := (Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := phaseTwo)).ae
    (ae_subleadingInjection_physicalWave u P P.property)
  have hV := (Measure.quasiMeasurePreserving_snd (μ := phaseTwo) (ν := phaseTwo)).ae
    (ae_subleadingInjection_physicalWave v P P.property)
  have hEntry (i j : Spins 2) : (∫ z, F i j z ∂μ) =
      ∫ z : Angle × Angle,
        conj (if allScalar j then subleadingEven v z.2 else 0) *
          M 2 2 (boostedRestPair P z.1) (boostedRestPair P z.2) i j *
          (if allScalar i then subleadingEven u z.1 else 0) ∂phaseTwo.prod phaseTwo := by
    rw [← hMap, integral_map hPair.measurable.aemeasurable (hF i j).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hU, hV] with z hu hv
    exact congrArg₂ (fun y x => conj y * M 2 2 (boostedRestPair P z.1)
      (boostedRestPair P z.2) i j * x) (hv j) (hu i)
  simp only [hEntry, subleading_allScalar_iff]
  rw [Finset.sum_eq_single_of_mem subleadingScalarSpin (Finset.mem_univ _) (by
    intro i _ hi
    simp [hi]), Finset.sum_eq_single_of_mem subleadingScalarSpin (Finset.mem_univ _) (by
    intro j _ hj
    simp [hj])]
  simp only [ite_true]
  apply integral_congr_ae
  exact Eventually.of_forall fun z =>
    congrArg (fun w => conj (subleadingEven v z.2) * w * subleadingEven u z.1)
      (subleadingTrial_scalar c A β hξ z.2 z.1)

private theorem subleadingEven_integrable (u : Lp ℂ 2 phaseTwo) :
    Integrable (subleadingEven u) phaseTwo :=
  ((Lp.memLp (symmetrizeAngularLp u)).integrable (by norm_num)).congr (symmetrizeAngularLp_ae u)

private theorem subleadingEven_elastic_ae (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    let K := subleadingElasticFibre c A hξ
    subleadingEven (K.operator phaseTwo u) =ᵐ[phaseTwo] K.act phaseTwo (subleadingEven u) := by
  intro K
  have hu : Integrable u phaseTwo := (Lp.memLp u).integrable (by norm_num)
  have hLeft (b a : Angle) : K.value (injectionAntipode b) a = K.value b a :=
    subleadingElasticRow_antipode_left c A hξ b a
  have hRight (b a : Angle) : K.value b (injectionAntipode a) = K.value b a :=
    subleadingElasticRow_antipode_right c A hξ b a
  have hInput (b : Angle) : K.act phaseTwo (subleadingEven u) b = K.act phaseTwo u b := by
    let F (a : Angle) := K.value b a * u a
    let G (a : Angle) := K.value b a * u (injectionAntipode a)
    have hF : Integrable F phaseTwo := BoundedFibreKernel.integrable_row phaseTwo K hu b
    have hG : Integrable G phaseTwo := BoundedFibreKernel.integrable_row phaseTwo K
      (injectionAntipode_measurePreserving.integrable_comp_of_integrable hu) b
    have hI : (∫ a, G a ∂phaseTwo) = ∫ a, F a ∂phaseTwo := by
      calc
        _ = ∫ a, F (injectionAntipode a) ∂phaseTwo := by
          apply integral_congr_ae
          exact Eventually.of_forall fun a => by simp only [F, G, hRight]
        _ = _ := integral_injectionAntipode F hF.aestronglyMeasurable
    change (∫ a, K.value b a * subleadingEven u a ∂phaseTwo) = ∫ a, F a ∂phaseTwo
    calc
      _ = ∫ a, (F a + G a)/2 ∂phaseTwo := by
        apply integral_congr_ae
        exact Eventually.of_forall fun a => by
          change K.value b a * ((u a + u (injectionAntipode a))/2) = _
          dsimp only [F, G]
          ring
      _ = _ := by rw [integral_div, integral_add hF hG, hI]; ring
  have hh := K.operator_ae_eq phaseTwo u
  filter_upwards [hh, injectionAntipode_measurePreserving.quasiMeasurePreserving.ae_eq_comp hh]
    with b hb hb'
  change K.operator phaseTwo u (injectionAntipode b) =
    K.act phaseTwo u (injectionAntipode b) at hb'
  change (K.operator phaseTwo u b + K.operator phaseTwo u (injectionAntipode b))/2 = _
  rw [hb, hb', hInput, show K.act phaseTwo u (injectionAntipode b) = K.act phaseTwo u b by
    simp only [BoundedFibreKernel.act, hLeft]]
  ring

private theorem subleadingElastic_inner (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) (u v : Lp ℂ 2 phaseTwo) :
    ⟪subleadingInjection v, subleadingInjection ((subleadingElasticFibre c A hξ).operator phaseTwo u)⟫_ℂ =
      ∫ z : Angle × Angle, conj (subleadingEven v z.2) * subleadingElasticRow c A ξ z.2 z.1 *
        subleadingEven u z.1 ∂phaseTwo.prod phaseTwo := by
  let K := subleadingElasticFibre c A hξ
  let F (z : Angle × Angle) := conj (subleadingEven v z.2) * K.value z.2 z.1 * subleadingEven u z.1
  have hK := K.measurable.comp (measurable_snd.prodMk measurable_fst : Measurable (Prod.swap :
    Angle × Angle → Angle × Angle))
  have hM : Measurable F :=
    ((Complex.continuous_conj.measurable.comp ((subleadingEven_measurable v).comp
      measurable_snd)).mul hK).mul ((subleadingEven_measurable u).comp measurable_fst)
  have hBound := (subleadingEven_integrable u).norm.mul_prod
    ((subleadingEven_integrable v).norm.mul_const K.bound)
  have hF : Integrable F (phaseTwo.prod phaseTwo) := hBound.mono' hM.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [show ‖F z‖ = ‖subleadingEven v z.2‖ * ‖K.value z.2 z.1‖ * ‖subleadingEven u z.1‖ by
        simp only [F, norm_mul, RCLike.norm_conj]]
      calc
        _ ≤ ‖subleadingEven v z.2‖ * K.bound * ‖subleadingEven u z.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (K.entry_le z.2 z.1) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring)
  change _ = ∫ z, F z ∂phaseTwo.prod phaseTwo
  rw [inner_subleadingInjection_even, integral_prod_symm _ hF]
  apply integral_congr_ae
  filter_upwards [subleadingEven_elastic_ae c A hξ u] with b hb
  change subleadingEven (K.operator phaseTwo u) b = K.act phaseTwo (subleadingEven u) b at hb
  change conj (subleadingEven v b) * subleadingEven (K.operator phaseTwo u) b = _
  rw [hb]
  simp only [BoundedFibreKernel.act, F, integral_const_mul, mul_assoc]

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The actual incident generator minus the elastic scalar action has zero
pairing with every scalar angular incident vector. -/
theorem subleadingGenerator_sub_elastic_inner_eq_zero {ξ : ℝ} (hξ : 0 < ξ)
    (u v : Lp ℂ 2 phaseTwo) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let B := (subleadingElasticFibre c A hξ).operator phaseTwo
    ⟪D.subleadingGenerator P u - subleadingInjection (B u), subleadingInjection v⟫_ℂ = 0 := by
  intro P B
  let e := fixedTotalOccupationSumUnitary P P.property
  let V := subleadingPhysicalCore P v
  have hV (n : ℕ) (hn : n ≠ 0) : V.val n = 0 :=
    subleadingPhysical_pos P v n (Nat.pos_of_ne_zero hn)
  have hEntry := D.subleadingGenerator_entry P u V 0 hV
  change ⟪e (subleadingInjection v), e (D.subleadingGenerator P u)⟫_ℂ = _ at hEntry
  rw [e.inner_map_map] at hEntry
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero]
  exact hEntry.trans ((subleadingLifted_elastic c A _
    (continuousOn_mixedAdjustmentProfile _) hξ u v).trans (subleadingElastic_inner c A hξ u v).symm)

end SmoothMixedCollision

end QG.Scalar.Scattering
