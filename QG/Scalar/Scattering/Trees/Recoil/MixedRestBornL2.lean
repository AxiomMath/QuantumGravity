import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornSecant
import QG.Scalar.Scattering.Collision.Mixed.MixedTree
import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionLipschitz

/-! The Born direction and its difference remainder in the exact weighted
angular Hilbert space. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private weightedAngularColumn trialMixedExponentialFibre
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private measurable_trialMixedRestAngularKernel
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing

private abbrev WeightedAngularL2 := Lp ℂ 2 (angularPhase.prod angularPhase)

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private theorem measurable_bornWeightedValue {K : AngularKernel}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => K z.1 z.2 i j)) :
    Measurable (fun z : AngularIndex × AngularIndex =>
      physicalMixedDeflectionWeight z * (Complex.I * K z.1.1 z.2.1 z.1.2 z.2.2)) := by
  have hK : Measurable (fun z : AngularIndex × AngularIndex => K z.1.1 z.2.1 z.1.2 z.2.2) := by
    let a (z : (Angle × Angle) × (Hel × Hel)) := K z.1.1 z.1.2 z.2.1 z.2.2
    have ha : Measurable a := measurable_from_prod_countable_left (fun k => hm k.1 k.2)
    let e (z : AngularIndex × AngularIndex) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
    have he : Measurable e :=
      (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
    exact ha.comp he
  have hw : Measurable physicalMixedDeflectionWeight := by
    unfold physicalMixedDeflectionWeight
    fun_prop
  exact hw.mul (hK.const_mul Complex.I)

private theorem mixedRestBorn_bound (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ v u i j,
      (1 - ⟪v.val, u.val⟫_ℝ) * ‖mixedRestBornKernel c v u i j‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := ordered_tree_forward_weight_bound c
  refine ⟨c.mass ^ 2 * C, by positivity, ?_⟩
  intro v u i j
  simp only [mixedRestBornKernel, norm_smul, Real.norm_of_nonneg (sq_nonneg c.mass),
    mul_left_comm _ (c.mass ^ 2)]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_pow, one_mul] using hb 1 one_pos u v i j)
    (sq_nonneg c.mass)

private theorem measurable_mixedRestBornKernel (c : Constants) (i j : Hel) :
    Measurable (fun z : Angle × Angle => mixedRestBornKernel c z.1 z.2 i j) := by
  have ho : Measurable (fun u : Angle => opposite 1 u.val) := by
    have hm : Measurable (Subtype.val : Angle → Space3) := measurable_subtype_coe
    refine Measurable.of_eval fun k => ?_
    fin_cases k
    · change Measurable (fun u : Angle => ((1 : ℝ) / 2) • u.val)
      exact hm.const_smul ((1 : ℝ) / 2)
    · change Measurable (fun u : Angle => ((-1 : ℝ) / 2) • u.val)
      exact hm.const_smul ((-1 : ℝ) / 2)
  let e (z : Angle × Angle) : Shell 2 × Shell 2 := (opposite 1 z.2.val, opposite 1 z.1.val)
  have he : Measurable e := (ho.comp measurable_snd).prodMk (ho.comp measurable_fst)
  let f (z : Shell 2 × Shell 2) := treeEntry c z.1 z.2 ![sc, .inl j] ![sc, .inl i]
  have hf : Measurable f := measurable_treeEntry c ![sc, .inl j] ![sc, .inl i]
  exact (hf.comp he).const_smul (c.mass ^ 2)

private theorem measurable_mixedRestBumpKernel (A : CollisionData) (c : Constants) (i j : Hel) :
    Measurable (fun z : Angle × Angle => mixedRestBumpKernel A c z.1 z.2 i j) := by
  have h : Measurable (fun z : Angle × Angle => A.bump ⟪z.2.val, z.1.val⟫_ℝ) :=
    ((A.adjustment.1 0).1.continuous.measurable).comp (by fun_prop)
  exact h.smul (measurable_mixedRestBornKernel c i j)

private theorem mixedRestBump_bound (A : CollisionData) (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ v u i j, ‖mixedRestBumpKernel A c v u i j‖ ≤ C := by
  obtain ⟨K, hK, hb⟩ := trialPairCorrection_pointwise A c
  let P := fixedTotalMixedRestCentre c 1 one_pos
  have hP (v u : Angle) (i j : Hel) :
      mixedRestBumpKernel A c v u i j = 2 * trialPairCorrection A c (fun _ => 1)
        (boostedRestPair P u) (boostedRestPair P v) ![sc, .inl j] ![sc, .inl i] := by
    have h₁ := trialMixedRestAngularKernel_restCentre_apply A c (fun _ => 1) one_pos v u i j
    have h₀ := trialMixedRestAngularKernel_restCentre_apply A c (fun _ => 0) one_pos v u i j
    have hd := congrArg₂ Sub.sub h₁ h₀
    change trialMixedRestAngularKernel A c (fun _ => 1) P v u i j -
      trialMixedRestAngularKernel A c (fun _ => 0) P v u i j = _ - _ at hd
    simp only [one_mul, mul_zero, one_smul, zero_smul, add_zero, add_sub_cancel_left] at hd
    rw [← hd]
    simp only [trialMixedRestAngularKernel, trialPrescribedBlock, Pi.add_apply, ← mul_sub]
    have hz : trialPairCorrection A c (fun _ => 0) (boostedRestPair P u) (boostedRestPair P v)
        ![sc, .inl j] ![sc, .inl i] = 0 := by
      simp [trialPairCorrection]
    rw [hz, add_zero, add_sub_cancel_left]
  refine ⟨2 * K, by positivity, ?_⟩
  intro v u i j
  rw [hP, norm_mul, Complex.norm_ofNat]
  have h := hb (fun _ => 1) P P.property u v ![sc, .inl j] ![sc, .inl i]
  dsimp only at h
  rw [show c.G * invariantMass P.val ^ 2 / c.hbar = 1 from
    fixedTotalMixedRestCentre_massParameter c 1 one_pos, abs_one, one_mul, mul_one] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- The precise representative of the mass-normalized isolated reading. -/
theorem coe_mixedAdjustmentIsolated (A : CollisionData) (c : Constants) {T : ℝ}
    (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) :
    ⇑(mixedAdjustmentIsolated A c r t) =ᵐ[angularPhase.prod angularPhase]
      fun z => t.val⁻¹ • (physicalMixedDeflectionWeight z *
        angularSeries (trialMixedRestAngularKernel A c (mixedAdjustmentProfile r)
          (physicalRestCentre c t)) z.1.1 z.2.1 z.1.2 z.2.2) := by
  let F := trialMixedExponentialFibre A c (mixedAdjustmentProfile r)
    (continuousOn_mixedAdjustmentProfile r) (physicalRestCentre c t)
  have hF := (deflectionWeighted_memLp F).coeFn_toLp
  change ⇑(fixedTotalIsolatedMixedDeflection A c _ _ _) =ᵐ[_] _
  rw [fixedTotalIsolatedMixedDeflection, physicalRestCentre_massParameter]
  filter_upwards [hF, Lp.coeFn_smul t.val⁻¹ (weightedAngularColumn F)] with z h₁ h₂
  exact h₂.trans (congrArg (t.val⁻¹ • ·) h₁)

private theorem bornWeighted_memLp (K : AngularKernel)
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => K z.1 z.2 i j))
    {C : ℝ} (hC : ∀ v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖K v u i j‖ ≤ C) :
    MemLp (fun z : AngularIndex × AngularIndex =>
      physicalMixedDeflectionWeight z * (Complex.I * K z.1.1 z.2.1 z.1.2 z.2.2))
      2 (angularPhase.prod angularPhase) := by
  apply MemLp.of_bound (measurable_bornWeightedValue hm).aestronglyMeasurable C
  refine ae_of_all _ fun z => ?_
  rw [physicalMixedDeflectionWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1, norm_mul, Complex.norm_I, one_mul]
  exact hC _ _ _ _

/-- The weighted normalized first-order reference column. -/
def mixedRestBornBase (c : Constants) : WeightedAngularL2 :=
  (bornWeighted_memLp _ (measurable_mixedRestBornKernel c) (mixedRestBorn_bound c).choose_spec.2).toLp _

/-- The first-order response to a unit change of the trial profile. -/
def mixedRestBornDirection (A : CollisionData) (c : Constants) : WeightedAngularL2 :=
  let h := mixedRestBump_bound A c
  (bornWeighted_memLp _ (measurable_mixedRestBumpKernel A c) (C := 2 * h.choose)
    (fun v u i j => mul_le_mul (angularWeight_bounds v u).2 (h.choose_spec.2 _ _ _ _)
      (norm_nonneg _) (by norm_num))).toLp _

theorem coe_mixedRestBornDirection (A : CollisionData) (c : Constants) :
    ⇑(mixedRestBornDirection A c) =ᵐ[angularPhase.prod angularPhase]
      fun z => physicalMixedDeflectionWeight z *
        (Complex.I * mixedRestBumpKernel A c z.1.1 z.2.1 z.1.2 z.2.2) := by
  unfold mixedRestBornDirection
  dsimp only
  exact MemLp.coeFn_toLp _

theorem coe_mixedRestBornBase (c : Constants) :
    ⇑(mixedRestBornBase c) =ᵐ[angularPhase.prod angularPhase]
      fun z => physicalMixedDeflectionWeight z *
        (Complex.I * mixedRestBornKernel c z.1.1 z.2.1 z.1.2 z.2.2) :=
  MemLp.coeFn_toLp _

/-- The finite-measure factor converting pointwise prices to the angular
Hilbert norm. The underlying measure includes both spin counts. -/
def mixedAngularNormFactor : ℝ :=
  (measureUnivNNReal (angularPhase.prod angularPhase) : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹

theorem mixedAngularNormFactor_nonneg : 0 ≤ mixedAngularNormFactor := by
  unfold mixedAngularNormFactor
  positivity

/-- The nonlinear difference between two actual isolated readings, after
subtracting the exact Born direction. -/
theorem norm_mixedAdjustmentIsolated_sub_born_le (A : CollisionData) (c : Constants)
    {T : ℝ} (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter) {R S W : ℝ}
    (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hB : AngularEntryControl
      (trialMixedRestAngularKernel A c (mixedAdjustmentProfile r) (physicalRestCentre c t)) R S W)
    (hD : AngularEntryControl
      (trialMixedRestAngularKernel A c (mixedAdjustmentProfile s) (physicalRestCentre c t)) R S W)
    (hΔ : AngularEntryControl (angularSub
      (trialMixedRestAngularKernel A c (mixedAdjustmentProfile r) (physicalRestCentre c t))
      (trialMixedRestAngularKernel A c (mixedAdjustmentProfile s) (physicalRestCentre c t)))
      (R * |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t|)
      (S * |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t|)
      (W * |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t|)) :
    let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
    ‖mixedAdjustmentIsolated A c r t - mixedAdjustmentIsolated A c s t -
      d • mixedRestBornDirection A c‖ ≤
      mixedAngularNormFactor * (t.val⁻¹ * (W * |d|) * (Real.exp (36 * S) - 1)) := by
  let x := mixedAdjustmentIsolated A c r t
  let y := mixedAdjustmentIsolated A c s t
  let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
  let f := mixedRestBornDirection A c
  let B := trialMixedRestAngularKernel A c (mixedAdjustmentProfile r) (physicalRestCentre c t)
  let D := trialMixedRestAngularKernel A c (mixedAdjustmentProfile s) (physicalRestCentre c t)
  have ht : 0 < t.val := t.property
  have he : 0 ≤ Real.exp (36*S) - 1 := sub_nonneg.mpr
    (Real.one_le_exp (by positivity))
  change ‖x-y-d • f‖ ≤ mixedAngularNormFactor * (t.val⁻¹ * (W*|d|) * (Real.exp (36*S) - 1))
  unfold mixedAngularNormFactor
  apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ t.val⁻¹ * (W * |d|) * (Real.exp (36*S) - 1))
  filter_upwards [Lp.coeFn_sub (x-y) (d • f), Lp.coeFn_sub x y, Lp.coeFn_smul d f,
    coe_mixedAdjustmentIsolated A c r t, coe_mixedAdjustmentIsolated A c s t,
    coe_mixedRestBornDirection A c] with z hxy hsub hd hx hy hf
  change (x-y-d • f) z = _ at hxy
  have hx' : x z = t.val⁻¹ • (physicalMixedDeflectionWeight z *
      angularSeries B z.1.1 z.2.1 z.1.2 z.2.2) := hx
  have hy' : y z = t.val⁻¹ • (physicalMixedDeflectionWeight z *
      angularSeries D z.1.1 z.2.1 z.1.2 z.2.2) := hy
  have hf' : f z = physicalMixedDeflectionWeight z *
      (Complex.I * mixedRestBumpKernel A c z.1.1 z.2.1 z.1.2 z.2.2) := hf
  rw [hxy, Pi.sub_apply, hsub, hd, Pi.sub_apply, Pi.smul_apply, hx', hy', hf']
  let w := physicalMixedDeflectionWeight z
  let a := angularBornRemainder B z.1.1 z.2.1 z.1.2 z.2.2
  let b := angularBornRemainder D z.1.1 z.2.1 z.1.2 z.2.2
  have hsplit :
      t.val⁻¹ • (w * angularSeries B z.1.1 z.2.1 z.1.2 z.2.2) -
      t.val⁻¹ • (w * angularSeries D z.1.1 z.2.1 z.1.2 z.2.2) -
      d • (w * (Complex.I * mixedRestBumpKernel A c z.1.1 z.2.1 z.1.2 z.2.2)) =
        t.val⁻¹ • (w * (a-b)) := by
    dsimp only [a, b, angularBornRemainder, B, D, physicalRestCentre, d]
    rw [trialMixedRestAngularKernel_restCentre_apply A c _ ht,
      trialMixedRestAngularKernel_restCentre_apply A c _ ht]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv]
    have htC : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [htC]
    ring
  rw [hsplit, norm_smul, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  rw [show ‖w‖ = 1 - ⟪z.1.1.val, z.2.1.val⟫_ℝ by
    dsimp only [w]
    rw [physicalMixedDeflectionWeight, Complex.norm_real,
      Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1]]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (angularBornRemainder_sub_weight_le hB hD hΔ hS hW (abs_nonneg d)
      z.1.1 z.2.1 z.1.2 z.2.2) (inv_nonneg.mpr ht.le)

open private kernelNorm_integrable kernelControl_of_entry
  from QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionLipschitz

private theorem angularEntryControl_add {K J : AngularKernel} {R S W R' S' W' : ℝ}
    (hK : AngularEntryControl K R S W) (hJ : AngularEntryControl J R' S' W') :
    AngularEntryControl (fun v u i j => K v u i j + J v u i j) (R + R') (S + S') (W + W') := by
  have hme i j := (hK.meas i j).add (hJ.meas i j)
  have hen (v u : Angle) (i j : Hel) : ‖K v u i j + J v u i j‖ ≤ R + R' :=
    (norm_add_le _ _).trans (add_le_add (hK.entry _ _ _ _) (hJ.entry _ _ _ _))
  refine ⟨hme, hen, ?_, ?_, ?_⟩
  · intro v i j
    let f : Angle → Angle × Angle := fun u => (v,u)
    have hf : Measurable f := measurable_const.prodMk measurable_id
    have hk := kernelNorm_integrable hK.meas hK.entry hf i j
    have hj := kernelNorm_integrable hJ.meas hJ.entry hf i j
    have hsum := kernelNorm_integrable hme hen hf i j
    refine (integral_mono hsum (hk.add hj) (fun u => norm_add_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hk hj]
    exact add_le_add (hK.row v i j) (hJ.row v i j)
  · intro u i j
    let f : Angle → Angle × Angle := fun v => (v,u)
    have hf : Measurable f := measurable_id.prodMk measurable_const
    have hk := kernelNorm_integrable hK.meas hK.entry hf i j
    have hj := kernelNorm_integrable hJ.meas hJ.entry hf i j
    have hsum := kernelNorm_integrable hme hen hf i j
    refine (integral_mono hsum (hk.add hj) (fun v => norm_add_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hk hj]
    exact add_le_add (hK.col u i j) (hJ.col u i j)
  · intro v u i j
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (angularWeight_bounds v u).1).trans ?_
    rw [mul_add]
    exact add_le_add (hK.weight v u i j) (hJ.weight v u i j)

private theorem angularEntryControl_mono {K : AngularKernel} {R S W R' S' W' : ℝ}
    (h : AngularEntryControl K R S W) (hR : R ≤ R') (hS : S ≤ S') (hW : W ≤ W') :
    AngularEntryControl K R' S' W' :=
  ⟨h.meas, fun v u i j => (h.entry v u i j).trans hR,
    fun v i j => (h.row v i j).trans hS, fun u i j => (h.col u i j).trans hS,
    fun v u i j => (h.weight v u i j).trans hW⟩

private theorem abs_mixedAdjustmentProfile_le_weight {T : ℝ} (r : MixedAdjustmentTrial T)
    (t : PositiveMassParameter) : |mixedAdjustmentProfile r t| ≤ mixedProfileWeight t := by
  have hw : 0 ≤ mixedProfileWeight t := Real.rpow_nonneg t.property.le _
  conv_rhs => rw [← mul_one (mixedProfileWeight t)]
  rw [mixedAdjustmentProfile_pos, abs_mul, abs_of_nonneg hw]
  have hr : |r.val t| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (r.val.norm_coe_le_norm t).trans r.property.1
  exact mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg t.property.le _)

private theorem orderedSG_weight_small (A : CollisionData) (c : Constants) :
    ∃ e ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) e,
      ∀ v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖orderedSG c A t v u i j‖ ≤ C * t := by
  obtain ⟨e, he, hcharge⟩ := pairChargeMultiplier_small A
  obtain ⟨C, hC, hb⟩ := mixedRestBorn_bound c
  refine ⟨e, he, 2*C, by positivity, ?_⟩
  intro t ht v u i j
  have hcharge' : |pairChargeMultiplier A t ⟪u.val, v.val⟫_ℝ| ≤ 2 := by
    refine (hcharge t ht _ (angle_fraction u v).1).trans ?_
    split <;> norm_num
  have hnorm : ‖orderedSG c A t v u i j‖ =
      |pairChargeMultiplier A t ⟪u.val, v.val⟫_ℝ| *
        (t * ‖mixedRestBornKernel c v u i j‖) := by
    rw [orderedSG_reduction c A t ht.1, mixedRestTree_eq_massParameter_smul c ht.1]
    change ‖(t • mixedRestBornKernel c v u i j) *
      (pairChargeMultiplier A t ⟪u.val, v.val⟫_ℝ : ℂ)‖ = _
    rw [mul_comm, norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg ht.1.le]
  rw [hnorm]
  calc
    _ = (|pairChargeMultiplier A t ⟪u.val, v.val⟫_ℝ| * t) *
        ((1 - ⟪v.val, u.val⟫_ℝ) * ‖mixedRestBornKernel c v u i j‖) := by ring
    _ ≤ (2*t)*C :=
      mul_le_mul (mul_le_mul_of_nonneg_right hcharge' ht.1.le) (hb v u i j)
        (mul_nonneg (angularWeight_bounds v u).1 (norm_nonneg _))
        (mul_nonneg (by norm_num) ht.1.le)
    _ = _ := by ring

/-- Uniform entry, Schur, and weighted bounds for the actual isolated
profiles and their differences. The constants are independent of the
ceiling and of both profiles in the weighted unit ball. -/
theorem mixedAdjustmentAngularControl_small (A : CollisionData) (c : Constants) :
    ∃ e ∈ Ioc (0 : ℝ) 1, ∃ S W : ℝ, 0 ≤ S ∧ 0 ≤ W ∧
      ∀ t : PositiveMassParameter, t.val ≤ e → ∃ R : ℝ,
        ∀ {T : ℝ} (r s : MixedAdjustmentTrial T),
          let B := trialMixedRestAngularKernel A c (mixedAdjustmentProfile r) (physicalRestCentre c t)
          let D := trialMixedRestAngularKernel A c (mixedAdjustmentProfile s) (physicalRestCentre c t)
          let δ := |mixedAdjustmentProfile r t - mixedAdjustmentProfile s t|
          let Sₜ := S * (t.val * (1 + (Real.log (2 / t.val)) ^ 2))
          let Wₜ := W * t.val
          AngularEntryControl B R Sₜ Wₜ ∧ AngularEntryControl D R Sₜ Wₜ ∧
            AngularEntryControl (angularSub B D) (R*δ) (Sₜ*δ) (Wₜ*δ) := by
  obtain ⟨a, ha, S, hS, hSchur⟩ := orderedSG_integral_bounds_small_log c A
  obtain ⟨e, he, W, hW, hweight⟩ := orderedSG_weight_small A c
  obtain ⟨M, hM, hBump⟩ := mixedRestBump_bound A c
  let V := phaseTwo.real univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨min a e, ⟨lt_min ha.1 he.1, (min_le_left _ _).trans ha.2⟩,
    S + M*V, W + 2*M, by positivity, by positivity, ?_⟩
  intro t ht
  have ht₀ : 0 < t.val := t.property
  have ht₁ : t.val ≤ 1 := (ht.trans (min_le_left _ _)).trans ha.2
  have hta : t.val ∈ Ioc (0 : ℝ) a := ⟨ht₀, ht.trans (min_le_left _ _)⟩
  have hte : t.val ∈ Ioc (0 : ℝ) e := ⟨ht₀, ht.trans (min_le_right _ _)⟩
  obtain ⟨R, hR⟩ := orderedSG_bound c A t ht₀
  let L := t.val * (1 + (Real.log (2 / t.val)) ^ 2)
  have htL : t.val ≤ L := le_mul_of_one_le_right ht₀.le (le_add_of_nonneg_right (sq_nonneg _))
  let R' := max R 0 + M*t.val
  let hBase : AngularEntryControl (orderedSG c A t) (max R 0) (S*L) (W*t.val) :=
    ⟨measurable_ordered_fibre c A t, fun v u i j => (hR v u i j).trans (le_max_left _ _),
      (hSchur t hta).1, (hSchur t hta).2, hweight t hte⟩
  have hpert (b : ℝ) :
      AngularEntryControl (fun v u i j => (t.val*b) • mixedRestBumpKernel A c v u i j)
        (M * (t.val * |b|)) ((M * (t.val * |b|))*V) (2 * (M * (t.val * |b|))) := by
    apply kernelControl_of_entry
    · intro i j
      exact (measurable_mixedRestBumpKernel A c i j).const_smul (t.val*b)
    · intro v u i j
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht₀, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hBump v u i j) (by positivity)
  refine ⟨R', fun {T} r s => ?_⟩
  have htrial (q : MixedAdjustmentTrial T) :
      trialMixedRestAngularKernel A c (mixedAdjustmentProfile q) (physicalRestCentre c t) =
        fun v u i j => orderedSG c A t v u i j +
          (t.val * mixedAdjustmentProfile q t) • mixedRestBumpKernel A c v u i j := by
    funext v u i j
    exact trialMixedRestAngularKernel_restCentre_apply A c _ ht₀ v u i j
  have hone (q : MixedAdjustmentTrial T) : |mixedAdjustmentProfile q t| ≤ 1 :=
    (abs_mixedAdjustmentProfile_le_weight q t).trans
      (Real.rpow_le_one ht₀.le ht₁ (by norm_num))
  have hctl (q : MixedAdjustmentTrial T) :
      AngularEntryControl (trialMixedRestAngularKernel A c (mixedAdjustmentProfile q)
        (physicalRestCentre c t)) R' ((S+M*V)*L) ((W+2*M)*t.val) := by
    rw [htrial]
    have hq : M * (t.val * |mixedAdjustmentProfile q t|) ≤ M*t.val :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht₀.le (hone q)) hM
    have hq' : M * (t.val * |mixedAdjustmentProfile q t|) * V ≤ M*V*L := by
      calc
        _ ≤ M*t.val*V := mul_le_mul_of_nonneg_right hq hV
        _ = M*V*t.val := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htL (by positivity)
    refine angularEntryControl_mono (angularEntryControl_add hBase (hpert _)) ?_ ?_ ?_
    · exact add_le_add le_rfl hq
    · rw [add_mul]
      exact add_le_add le_rfl hq'
    · rw [add_mul, mul_assoc (2 : ℝ) M t.val]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨hctl r, hctl s, ?_⟩
  let d := mixedAdjustmentProfile r t - mixedAdjustmentProfile s t
  have hdiff : angularSub (trialMixedRestAngularKernel A c (mixedAdjustmentProfile r)
      (physicalRestCentre c t)) (trialMixedRestAngularKernel A c (mixedAdjustmentProfile s)
      (physicalRestCentre c t)) = fun v u i j => (t.val*d) • mixedRestBumpKernel A c v u i j := by
    funext v u i j
    simp only [angularSub, htrial, d, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [hdiff]
  change AngularEntryControl _ (R'*|d|) (((S+M*V)*L)*|d|) (((W+2*M)*t.val)*|d|)
  refine angularEntryControl_mono (hpert d) ?_ ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_right _ _)) (abs_nonneg d)
  · rw [show M * (t.val * |d|) * V = M*V*t.val*|d| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left hS) htL ht₀.le
      (by positivity)) (abs_nonneg d)
  · rw [show 2 * (M * (t.val * |d|)) = (2*M)*t.val*|d| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hW) ht₀.le) (abs_nonneg d)

end QG.Scalar.Scattering
