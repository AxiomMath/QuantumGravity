import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDensityCauchyJet

/-! The physical harmonic first jet of the literal reopened offer. -/

noncomputable section
open Matrix QG.ScalarModel QG.Canonical
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.Geometry QG.Scalar.Geometry ADM

/-- The scalar value changes by the same free restart position as the
spatial scalar rates in the density chart. -/
def reopenedOfferScalar (v : CarrierData) (Z : Development) (t : ℝ) : Function3 :=
  fun x => Z.2 (t,x) + v.q sc 0 x

abbrev HasReopenedOfferJet (c : Constants) (v : CarrierData) (Z : Development) (t : ℝ)
    (a : Aux) (τ : ℝ) (F : Development) :=
  HasDensityCauchyJet c (reopenedOfferValues c v Z t a) (reopenedOfferRates c v Z t a)
    (reopenedOfferScalar v Z t) τ F

private theorem carrierData_slice_contDiff (v : CarrierData) (i : Component) (t : ℝ) (n : ℕ) :
    ContDiff ℝ n (v.q i t) ∧ ContDiff ℝ n (v.p i t) :=
  ⟨((v.regular i).1.2.1 n).comp (contDiff_const.prodMk contDiff_id),
    ((v.regular i).2.2.1 n).comp (contDiff_const.prodMk contDiff_id)⟩

private theorem partialD_add_at {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Axis) :
    partialD (fun y => f y + g y) i x = partialD f i x + partialD g i x := by
  rw [partialD, fderiv_fun_add hf hg, _root_.add_apply]
  rfl

/-- Compatibility of the old density rates along a differentiable slice.
The derivative of a spatial trace is taken only at the fixed date. -/
theorem offerDensity_spatialRates (c : Constants) (Z : Development) (t : ℝ)
    (hg : ∀ x i j, DifferentiableAt ℝ (fun p => Z.1 p i j) (t,x))
    (hφ : ∀ x, DifferentiableAt ℝ Z.2 (t,x))
    (hN : ∀ x, DifferentiableAt ℝ (fun p => lapseOf (Z.1 p)) (t,x))
    (hV : ∀ x i, DifferentiableAt ℝ (fun p => shiftOf (Z.1 p) i) (t,x)) :
    DensityCauchySpatialRates (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)) := by
  constructor
  · exact fun x k i j => ADM.d4_space (hg x i.succ j.succ) k
  · intro x k
    change d4 (fun q => lapseOf (Z.1 q)) k.succ (t,x) =
      partialD (fun y => lapseOf (Z.1 (t,y)) - 1) k x
    rw [ADM.d4_space (hN x) k]
    simp only [partialD, fderiv_sub_const]
  · exact fun x k j => ADM.d4_space (hV x j) k
  · exact fun x k => ADM.d4_space (hφ x) k

/-- The literal free and auxiliary changes preserve the spatial derivative
relations on the density chart. -/
theorem reopenedOffer_spatialRates (c : Constants) (v : CarrierData)
    (Z : Development) (t : ℝ) (a : Aux)
    (hOld : DensityCauchySpatialRates (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
    (hH : ∀ x, DensityValuesSmoothAt (fun y => offerDensityValues Z (t,y)) 1 x)
    (hφ : ContDiff ℝ 1 (fun x => Z.2 (t,x)))
    (ha : ∀ j, ContDiff ℝ 1 (auxiliarySlot a j)) :
    DensityCauchySpatialRates (reopenedOfferValues c v Z t a) (reopenedOfferRates c v Z t a)
      (reopenedOfferScalar v Z t) := by
  have haU : ContDiff ℝ 1 a.1.1 := ha (false, none)
  have haN : ContDiff ℝ 1 a.2.1 := ha (true, none)
  have haV (j : Axis) : ContDiff ℝ 1 (a.2.2 j) := ha (true, some j)
  constructor
  · intro x k i j
    have hh := ((hH x).metric i j).differentiableAt one_ne_zero
    have hq := ((carrierData_slice_contDiff v (tt i j) 0 1).1.differentiable one_ne_zero x).const_mul c.kappa
    have hu := ((haU.differentiable one_ne_zero x).mul_const (kr i j))
    simp only [reopenedOfferRates, reopenedOfferValues, DensityRates.shiftBy, DensityValues.shiftBy,
      restartFreeRateIncrement, restartFreeValueIncrement, valuesOfJet_at, ratesOfJet_at,
      densityValuesDirection, densityRatesDirection, Matrix.add_apply, one_smul, Matrix.of_apply, one_mul]
    have hsum : DifferentiableAt ℝ
        (fun y => (offerDensityValues Z (t,y)).metric i j + c.kappa * v.q (tt i j) 0 y) x :=
      hh.add hq
    rw [partialD_add_at hsum hu, partialD_add_at hh hq, hOld.metric]
    simp only [partialD, fderiv_const_mul ((carrierData_slice_contDiff v (tt i j) 0 1).1.differentiable one_ne_zero x),
      fderiv_mul_const (haU.differentiable one_ne_zero x), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · intro x k
    simp only [reopenedOfferRates, reopenedOfferValues, DensityRates.shiftBy, DensityValues.shiftBy,
      restartFreeRateIncrement, restartFreeValueIncrement, valuesOfJet_at, ratesOfJet_at,
      densityValuesDirection, densityRatesDirection, Pi.zero_apply, one_mul, add_zero]
    rw [partialD_add_at ((hH x).lapse.differentiableAt one_ne_zero)
      (haN.differentiable one_ne_zero x), hOld.lapse]
  · intro x k j
    simp only [reopenedOfferRates, reopenedOfferValues, DensityRates.shiftBy, DensityValues.shiftBy,
      restartFreeRateIncrement, restartFreeValueIncrement, valuesOfJet_at, ratesOfJet_at,
      densityValuesDirection, densityRatesDirection, Pi.zero_apply, one_mul, add_zero]
    rw [partialD_add_at (((hH x).shift j).differentiableAt one_ne_zero)
      ((haV j).differentiable one_ne_zero x), hOld.shift]
  · intro x k
    change _ = partialD (fun y => Z.2 (t,y) + v.q sc 0 y) k x
    simp only [reopenedOfferRates, DensityRates.shiftBy,
      restartFreeRateIncrement, ratesOfJet_at, densityRatesDirection, one_mul, add_zero]
    rw [partialD_add_at (hφ.differentiable one_ne_zero x)
      ((carrierData_slice_contDiff v sc 0 1).1.differentiable one_ne_zero x), hOld.scalar]

/-- The reopened ADM fields inherit their finite regularity from the old
density profiles, the canonical free datum and the same auxiliary slot. -/
theorem reopenedOffer_densitySmooth {n : ℕ} (c : Constants) (v : CarrierData)
    (Z : Development) (t : ℝ) (a : Aux)
    (hH : ∀ x, DensityValuesSmoothAt (fun y => offerDensityValues Z (t,y)) (n+1 : ℕ) x)
    (hD : ∀ x, DensityRatesSmoothAt (fun y => offerDensityRates c Z (t,y)) n x)
    (ha : ∀ j, ContDiff ℝ (n+1 : ℕ) (auxiliarySlot a j)) :
    (∀ x, DensityValuesSmoothAt (reopenedOfferValues c v Z t a) (n+1 : ℕ) x) ∧
      ∀ x, DensityRatesSmoothAt (reopenedOfferRates c v Z t a) n x := by
  have hq (i : Component) := (carrierData_slice_contDiff v i 0 (n+1)).1
  have hp (i : Component) := (carrierData_slice_contDiff v i 0 n).2
  have hu : ContDiff ℝ (n+1 : ℕ) a.1.1 := ha (false, none)
  have hY (j : Axis) : ContDiff ℝ (n+1 : ℕ) (a.1.2 j) := ha (false, some j)
  have hN : ContDiff ℝ (n+1 : ℕ) a.2.1 := ha (true, none)
  have hV (j : Axis) : ContDiff ℝ (n+1 : ℕ) (a.2.2 j) := ha (true, some j)
  constructor
  · intro x
    constructor
    · intro i j
      simpa only [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
        valuesOfJet_at, densityValuesDirection, Matrix.add_apply, Matrix.of_apply, one_smul]
        using (((hH x).metric i j).add (contDiffAt_const.mul (hq (tt i j)).contDiffAt)).add
          (hu.contDiffAt.mul contDiffAt_const)
    · simpa only [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
        valuesOfJet_at, densityValuesDirection, one_mul, add_zero]
        using (hH x).lapse.add hN.contDiffAt
    · intro i
      simpa only [reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
        valuesOfJet_at, densityValuesDirection, Pi.zero_apply, one_mul, add_zero]
        using ((hH x).shift i).add (hV i).contDiffAt
  · intro x
    constructor
    · intro k i j
      simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
        ratesOfJet_at, densityRatesDirection, one_mul]
        using (((hD x).metric k i j).add (contDiffAt_const.mul (partialD_smooth (hq (tt i j)) k).contDiffAt)).add
          ((partialD_smooth hu k).contDiffAt.mul contDiffAt_const)
    · intro i j
      have hYi (k : Axis) := (partialD_smooth (hY i) k).contDiffAt (x := x)
      have hYj (k : Axis) := (partialD_smooth (hY j) k).contDiffAt (x := x)
      have hdiv : ContDiffAt ℝ n (fun y => ∑ k, partialD (a.1.2 k) k y) x :=
        ContDiffAt.sum fun k _ => (partialD_smooth (hY k) k).contDiffAt
      simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement, ratesOfJet,
        auxiliaryJetAt, auxiliaryJet, auxiliarySlot, Matrix.add_apply, Matrix.of_apply, one_smul]
        using (((hD x).momentum i j).add (contDiffAt_const.mul (hp (tt i j)).contDiffAt)).add
          (((hYj i).add (hYi j)).sub (contDiffAt_const.mul hdiv))
    · simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
        ratesOfJet_at, densityRatesDirection, one_mul, add_zero]
        using (hD x).scalarMomentum.add (hp sc).contDiffAt
    · intro i
      simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
        ratesOfJet_at, densityRatesDirection, one_mul, add_zero]
        using ((hD x).scalarGrad i).add (partialD_smooth (hq sc) i).contDiffAt
    · intro i
      simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
        ratesOfJet_at, densityRatesDirection, Pi.zero_apply, one_mul, add_zero]
        using ((hD x).lapse i).add (partialD_smooth hN i).contDiffAt
    · intro i j
      simpa only [reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
        ratesOfJet_at, densityRatesDirection, Pi.zero_apply, one_mul, add_zero]
        using ((hD x).shift i j).add (partialD_smooth (hV j) i).contDiffAt

private theorem reopenedOffer_momentum_symm (c : Constants) {S ξ : ℝ} {v : CarrierData}
    (hv : RestartInput S ξ v) (Z : Development) (t : ℝ) (a : Aux) (x : Space3)
    (hOld : (densitized c Z.1 (t,x)).IsSymm) :
    ((reopenedOfferRates c v Z t a x).momentum).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have he := congrFun (congrFun (hv.1.2.1.1 i j) 0) x
  have hk : kr j i = kr i j := by simp [kr, eq_comm]
  simp only [reopenedOfferRates, DensityRates.shiftBy, offerDensityRates, restartFreeRateIncrement,
    ratesOfJet, auxiliaryJetAt, Matrix.add_apply, Matrix.of_apply, one_smul, hOld.apply i j, he, hk]
  ring

/-- The affine extension realizes the literal changed ADM slice. The target
date can be zero for an elapsed-time solver or the physical offer date. -/
theorem exists_reopenedOffer_harmonicEntrance {n : ℕ} (hn : 1 ≤ n) (c : Constants)
    {S ξ : ℝ} {v : CarrierData} (hv : RestartInput S ξ v) (Z : Development) (t τ : ℝ) (a : Aux)
    (hOld : DensityCauchySpatialRates (fun x => offerDensityValues Z (t,x))
      (fun x => offerDensityRates c Z (t,x)) (fun x => Z.2 (t,x)))
    (hH : ∀ x, DensityValuesSmoothAt (fun y => offerDensityValues Z (t,y)) (n+1 : ℕ) x)
    (hD : ∀ x, DensityRatesSmoothAt (fun y => offerDensityRates c Z (t,y)) n x)
    (hφ : ContDiff ℝ n (fun x => Z.2 (t,x)))
    (hP : ∀ x, (densitized c Z.1 (t,x)).IsSymm)
    (ha : ∀ j, ContDiff ℝ (n+1 : ℕ) (auxiliarySlot a j))
    (hm : ∀ x, (reopenedOfferValues c v Z t a x).metric.PosDef ∧
      0 < 1 + (reopenedOfferValues c v Z t a x).lapseCorrection) :
    ∃ F : Development, HasReopenedOfferJet c v Z t a τ F ∧
      (∀ x, waveGauge F.1 (τ,x)) ∧ (∀ p, (F.1 p).IsSymm) ∧
      (∀ i j, ContDiff ℝ n (fun p => F.1 p i j)) ∧ ContDiff ℝ n F.2 ∧
      ∀ x, offerDensityValues F (τ,x) = reopenedOfferValues c v Z t a x ∧
        offerDensityRates c F (τ,x) = reopenedOfferRates c v Z t a x := by
  have hn' : (1 : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast hn.trans (Nat.le_succ n)
  have hle : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hRates := reopenedOffer_spatialRates c v Z t a hOld
    (fun x => ⟨fun i j => ((hH x).metric i j).of_le hn', (hH x).lapse.of_le hn',
      fun j => ((hH x).shift j).of_le hn'⟩) (hφ.of_le hle) (fun j => (ha j).of_le hn')
  obtain ⟨hH', hD'⟩ := reopenedOffer_densitySmooth c v Z t a hH hD ha
  have hφ' : ContDiff ℝ n (reopenedOfferScalar v Z t) :=
    hφ.add (carrierData_slice_contDiff v sc 0 n).1
  obtain ⟨F, hF, hGauge, hSymm, hMetric, hScalar⟩ :=
    exists_density_harmonicCauchyExtension hn c τ hH' hD' hφ' hRates hm
      (fun x => reopenedOffer_momentum_symm c hv Z t a x (hP x))
  exact ⟨F, hF, hGauge, hSymm, hMetric, hScalar,
    hF.offerDensity (fun _ i j => ((hMetric i j).of_le hle).contDiffAt) hRates hm⟩

/-- The literal ADM readouts supply all algebraic parts of the canonical
reopening. The gauge identities refer to the actual second development. -/
theorem reopened_of_offerDensity (c : Constants) (v : CarrierData) (Z F : Development) (t : ℝ)
    (a : Aux) (hφ : ∀ x, F.2 (t,x) = reopenedOfferScalar v Z t x)
    (hH : ∀ x, offerDensityValues F (t,x) = reopenedOfferValues c v Z t a x)
    (hD : ∀ x, offerDensityRates c F (t,x) = reopenedOfferRates c v Z t a x)
    (hGauge : ∀ x, gaugeData c F.1 (t,x) = gaugeData c Z.1 (t,x))
    (hGaugeTime : ∀ x, deriv (fun u => gaugeData c F.1 (u,x)) t =
      deriv (fun u => gaugeData c Z.1 (u,x)) t) :
    Reopened c v Z F t a := by
  intro x
  refine ⟨hGauge x, hGaugeTime x, ?_, ?_, ?_, ?_, fun i j => ⟨?_, ?_⟩⟩
  · rw [hφ]
    unfold reopenedOfferScalar
    ring
  · have he := congrArg DensityRates.scalarMomentum (hD x)
    simp only [offerDensityRates, reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
      ratesOfJet, one_mul, add_zero] at he
    rw [he]
    ring
  · have he := congrArg DensityValues.lapseCorrection (hH x)
    simp only [offerDensityValues, reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
      valuesOfJet_at, densityValuesDirection, one_mul, add_zero] at he
    linarith
  · intro i
    have he := congrArg (fun H : DensityValues => H.shift i) (hH x)
    simp only [offerDensityValues, reopenedOfferValues, DensityValues.shiftBy, restartFreeValueIncrement,
      valuesOfJet_at, densityValuesDirection, Pi.zero_apply, one_mul, add_zero] at he
    rw [he]
    ring
  · have he := congrArg (fun H : DensityValues => H.metric i j) (hH x)
    simp only [offerDensityValues, spatialBlock, Matrix.submatrix_apply, reopenedOfferValues, DensityValues.shiftBy,
      restartFreeValueIncrement, valuesOfJet_at, densityValuesDirection, Matrix.add_apply,
      Matrix.of_apply, one_smul] at he
    rw [he]
    ring
  · have he := congrArg (fun D : DensityRates => D.momentum i j) (hD x)
    simp only [offerDensityRates, reopenedOfferRates, DensityRates.shiftBy, restartFreeRateIncrement,
      ratesOfJet, auxiliaryJetAt, auxiliaryJet, auxiliarySlot, Matrix.add_apply, Matrix.of_apply,
      one_smul, inv_mul_eq_div] at he
    rw [he]
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
