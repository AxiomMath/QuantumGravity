import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestColumn
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairContinuity
import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing

/-! The isolated physical trial diagonal dresses the raw exit at signed times. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private ae_mixedPairFraction_pos from QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel

private abbrev RestHilbert := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev ExitColumn := Lp RestHilbert.E 2 angularPhase

/-- Ordered scalar-first trial diagonal with both Bose orderings included. -/
def trialMixedRestAngularKernel (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (P : Four) : AngularKernel :=
  fun b a j i => 2 * trialPrescribedBlock A c β 2 2
    (boostedRestPair P a) (boostedRestPair P b) ![sc, Sum.inl i] ![sc, Sum.inl j]

/-- An installed adjustment gives exactly the existing boosted mixed
diagonal kernel, with the same ordered spin entries. -/
theorem trialMixedRestAngularKernel_adjusted (A : CollisionData) (c : Constants) (δ : Adjustment)
    (P : Four) :
    trialMixedRestAngularKernel A c δ.β P = boostedOrderedSG c (adjusted A δ) true P := by
  unfold trialMixedRestAngularKernel boostedOrderedSG
  rw [trialPrescribedBlock_adjusted]
  rfl

private theorem measurable_trialMixedRestAngularKernel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : Four) (j i : Hel) :
    Measurable (fun z : Angle × Angle => trialMixedRestAngularKernel A c β P z.1 z.2 j i) := by
  have h : Measurable (Function.uncurry boostedRestPair) := measurable_boostedRestPair
  have hP : Measurable (boostedRestPair P) := h.of_uncurry_left
  exact ((measurable_trialPrescribedBlock A c β hβ ![sc, Sum.inl i] ![sc, Sum.inl j]).comp
    ((hP.comp measurable_snd).prodMk (hP.comp measurable_fst))).const_mul 2

private theorem trialMixedRestAngularKernel_locally_bounded (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ Q : futureCone in 𝓝 P, ∀ b a j i, ‖trialMixedRestAngularKernel A c β Q b a j i‖ ≤ C := by
  obtain ⟨C, hC, hBase⟩ := boostedOrderedSG_locally_bounded c A P.property
  obtain ⟨K, hK, hc⟩ := trialPairCorrection_pointwise A c
  let t (Q : Four) := c.G * invariantMass Q ^ 2 / c.hbar
  have ht : Continuous t := by unfold t invariantMass minkowski; fun_prop
  have hPos : 0 < t P := div_pos (mul_pos c.gravity
    (pow_pos (invariantMass_pos_of_future P P.property) _)) c.quantum
  have hβP := (hβ.continuousAt (Ioi_mem_nhds hPos)).comp ht.continuousAt
  have hMass : ContinuousAt (fun Q => t Q * |β (t Q)|) P.val := ht.continuousAt.mul hβP.abs
  have hBound := hMass.eventually (Iio_mem_nhds (lt_add_one (t P * |β (t P)|)))
  have hB := continuous_subtype_val.continuousAt.eventually (hBase.and hBound)
  refine ⟨C + 2 * (K * (t P * |β (t P)| + 1)), by positivity, ?_⟩
  refine hB.mono fun Q hQ => ?_
  intro b a j i
  have h0 := hc β Q Q.property a b ![sc, Sum.inl i] ![sc, Sum.inl j]
  change ‖trialPairCorrection A c β (boostedRestPair Q a) (boostedRestPair Q b)
    ![sc, Sum.inl i] ![sc, Sum.inl j]‖ ≤ K * (t Q * |β (t Q)|) at h0
  rw [trialMixedRestAngularKernel, show trialPrescribedBlock A c β 2 2 =
    pairKernel A c false + trialPairCorrection A c β from rfl, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, Pi.add_apply, mul_add]
  apply (norm_add_le _ _).trans (add_le_add (hQ.1 b a j i) ?_)
  rw [norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left
    (h0.trans (mul_le_mul_of_nonneg_left hQ.2.le hK)) (by norm_num)

private def trialMixedRestFibreKernel (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) : BoundedFibreKernel AngularIndex := by
  have h := trialMixedRestAngularKernel_locally_bounded A c β hβ P
  exact AngularKernel.boundedFibre (trialMixedRestAngularKernel A c β P) h.choose h.choose_spec.1
    (measurable_trialMixedRestAngularKernel A c β hβ P) h.choose_spec.2.self_of_nhds

private theorem continuous_trialMixedRestColumnOperator (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) :
    Continuous (fun P => (trialMixedRestFibreKernel A c β hβ P).columnOperator
      (H := RestHilbert.E) angularPhase) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  obtain ⟨C, _, hB⟩ := trialMixedRestAngularKernel_locally_bounded A c β hβ P
  apply BoundedFibreKernel.tendsto_columnOperator _ _ _ (C := C)
  · exact hB.mono (fun Q hQ (x y : AngularIndex) => hQ y.1 x.1 y.2 x.2)
  · have hAngle (a : AngularIndex) : ∀ᵐ b : AngularIndex ∂angularPhase, 0 < pairFraction a.1 b.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := Measure.count (α := Hel))).ae
        (ae_mixedPairFraction_pos a.1)
    have hMeas : Measurable (fun z : AngularIndex × AngularIndex => pairFraction z.1.1 z.2.1) := by
      unfold pairFraction
      fun_prop
    have hGood : ∀ᵐ z : AngularIndex × AngularIndex ∂angularPhase.prod angularPhase,
        0 < pairFraction z.1.1 z.2.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hMeas)).mpr
        (ae_of_all _ hAngle)
    filter_upwards [hGood] with z hz
    change Tendsto (fun Q : futureCone => trialMixedRestAngularKernel A c β Q z.2.1 z.1.1 z.2.2 z.1.2)
      (𝓝 P) (𝓝 (trialMixedRestAngularKernel A c β P z.2.1 z.1.1 z.2.2 z.1.2))
    exact ((continuousAt_trialPair_boostedRest A c β hβ P.property hz
      ![sc, Sum.inl z.1.2] ![sc, Sum.inl z.2.2]).const_mul 2).comp continuous_subtype_val.continuousAt

/-- The endpoint column includes right composition by the isolated trial
evolution at signed time s in the incident angular variable. -/
def fixedTotalDressedMixedRestColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) (s : ℝ) : ExitColumn :=
  exp (s • (Complex.I • (trialMixedRestFibreKernel A c β hβ P).columnOperator angularPhase))
    (fixedTotalMixedRestColumnLp A c P)

/-- Dressing preserves continuity at every signed time and every positive
total in the small-mass chart, on the exact incident angular L² measure. -/
theorem continuousAt_fixedTotalDressedMixedRestColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) (s : ℝ)
    (hColumn : ContinuousAt (fixedTotalMixedRestColumnLp A c) P.val) :
    ContinuousAt (fun q : futureCone × ℝ => fixedTotalDressedMixedRestColumn A c β hβ q.1 q.2) (P,s) := by
  let : NormedAlgebra ℚ (ExitColumn →L[ℂ] ExitColumn) := NormedAlgebra.restrictScalars ℚ ℂ _
  let K (q : futureCone) : ExitColumn →L[ℂ] ExitColumn :=
    (trialMixedRestFibreKernel A c β hβ q).columnOperator angularPhase
  have hK : Continuous (fun q : futureCone × ℝ => K q.1) :=
    (continuous_trialMixedRestColumnOperator A c β hβ).comp continuous_fst
  have hs : Continuous (fun q : futureCone × ℝ => (q.2 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hExp : Continuous (fun q : futureCone × ℝ => exp ((q.2 : ℂ) • (Complex.I • K q.1))) :=
    exp_continuous.comp (hs.smul (hK.const_smul Complex.I))
  have hVal : Continuous (fun q : futureCone × ℝ => q.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact hExp.continuousAt.clm_apply (hColumn.comp_of_eq hVal.continuousAt rfl)

theorem continuous_fixedTotalDressedMixedRestColumn_time (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone) :
    Continuous (fixedTotalDressedMixedRestColumn A c β hβ P) := by
  let : NormedAlgebra ℚ (ExitColumn →L[ℂ] ExitColumn) := NormedAlgebra.restrictScalars ℚ ℂ _
  let K : ExitColumn →L[ℂ] ExitColumn :=
    (trialMixedRestFibreKernel A c β hβ P).columnOperator angularPhase
  have hExp : Continuous (fun s : ℝ => exp ((s : ℂ) • (Complex.I • K))) :=
    exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  exact hExp.clm_apply continuous_const

end QG.Scalar.Scattering
