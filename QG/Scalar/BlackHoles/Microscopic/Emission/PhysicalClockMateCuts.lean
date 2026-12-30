import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution

/-! The two branches of the actual coefficient measure carry the same
key and positive age. The negative read is prescribed by reversal. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalClockMateCuts

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates coefficientMeasure)
open PhysicalClockResolution (coefficientMate coefficientCut CutMate)
open private ageBranch ageBranch_measurable recorded recorded_measurable mask maskValue maskValue_ae incl
  positiveEvent positiveEvent_measurable coefficientResolution coefficientResolution_mask dormantMark
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private mate_norm from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution
open QG.Scalar.Binding.RowMate (mateOp)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F) (j : ℕ)

abbrev Coefficients := Lp x.H.E 2 (coefficientMeasure B j)

/-- Both signed components are recorded at the same positive age. -/
def flipSide (a : ClockAnalysisDilation.Coordinates B j) : ClockAnalysisDilation.Coordinates B j :=
  (!a.1, a.2)

theorem flipSide_involutive : Function.Involutive (flipSide B j) := by
  intro a
  simp [flipSide]

theorem flipSide_measurable : Measurable (flipSide B j) :=
  (Measurable.comp (measurable_of_finite (f := Bool.not)) measurable_fst).prodMk measurable_snd

theorem flipSide_preserving : MeasurePreserving (flipSide B j) (coefficientMeasure B j)
    (coefficientMeasure B j) := by
  let e : Bool × ClockAnalysisDilation.Keys B j ≃ Bool × ClockAnalysisDilation.Keys B j :=
    Equiv.boolNot.prodCongr (Equiv.refl _)
  refine ⟨flipSide_measurable B j, ?_⟩
  unfold coefficientMeasure
  rw [Measure.map_sum (flipSide_measurable B j).aemeasurable]
  simp_rw [Measure.map_map (flipSide_measurable B j) (ageBranch_measurable B j _)]
  ext U hU
  simp only [Measure.sum_apply _ hU]
  convert e.tsum_eq (fun k => ((volume.restrict (ClockAnalysisDilation.positiveAges B j)).map
    (ageBranch B j k)) U) using 1
  apply tsum_congr
  rintro ⟨side, key⟩
  rfl

private def fibreMate := mateOp x.θ.boundary.symmetry

private theorem fibreMate_norm (v : x.H.E) : ‖fibreMate v‖ = ‖v‖ := mate_norm v

/-- Pointwise Fock conjugation after exchanging the two sides in the
actual measure. The mass key, fraction key and age are held fixed. -/
def reflectedRead : Coefficients B j →ₛₗ[starRingEnd ℂ] Coefficients B j :=
  ((fibreMate (x := x)).compLpₗ 2 (coefficientMeasure B j)).comp
    (Lp.compMeasurePreservingₗ ℂ (flipSide B j) (flipSide_preserving B j))

theorem reflectedRead_ae (g : Coefficients B j) :
    reflectedRead B j g =ᵐ[coefficientMeasure B j]
      fun a => IdleLaw.mate x (g (flipSide B j a)) := by
  exact ((fibreMate (x := x)).coeFn_compLp'
    (Lp.compMeasurePreserving (flipSide B j) (flipSide_preserving B j) g)).trans
    ((Lp.coeFn_compMeasurePreserving g (flipSide_preserving B j)).fun_comp (fibreMate (x := x)))

theorem reflectedRead_involutive : Function.Involutive (reflectedRead B j) := by
  intro g
  apply Lp.ext
  filter_upwards [reflectedRead_ae B j (reflectedRead B j g),
    (flipSide_preserving B j).quasiMeasurePreserving.ae (reflectedRead_ae B j g)] with a ha hb
  rw [ha, hb, flipSide_involutive, show IdleLaw.mate x (IdleLaw.mate x (g a)) = g a from
    x.θ.boundary.symmetry.involutive _]

theorem reflectedRead_norm (g : Coefficients B j) : ‖reflectedRead B j g‖ = ‖g‖ := by
  let h := Lp.compMeasurePreserving (flipSide B j) (flipSide_preserving B j) g
  have hn : ‖(fibreMate (x := x)).compLp h‖ = ‖h‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    exact ((fibreMate (x := x)).coeFn_compLp' h).mono fun a ha => by rw [ha, fibreMate_norm]
  exact hn.trans (Lp.norm_compMeasurePreserving g (flipSide_preserving B j))

private theorem reflectedRead_mask (g : Coefficients B j) {U V : Set (ClockAnalysisDilation.Coordinates B j)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (e : ∀ a, a ∈ U ↔ flipSide B j a ∈ V) :
    mask hU (reflectedRead B j g) = reflectedRead B j (mask hV g) := by
  apply Lp.ext
  filter_upwards [maskValue_ae (reflectedRead B j g) hU, reflectedRead_ae B j g,
    reflectedRead_ae B j (mask hV g),
    (flipSide_preserving B j).quasiMeasurePreserving.ae (maskValue_ae g hV)] with a ha hb hc hd
  change maskValue (reflectedRead B j g) hU a = reflectedRead B j (mask hV g) a
  rw [ha, hc]
  change U.indicator (reflectedRead B j g) a = fibreMate (maskValue g hV (flipSide B j a))
  rw [hd]
  by_cases h : a ∈ U
  · rw [indicator_of_mem h, indicator_of_mem ((e a).mp h), hb]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (fun hv => h ((e a).mpr hv)), map_zero]

/-- Multiplication by every measurable joint key/age event commutes
with the reflected, conjugate coefficient read. -/
theorem reflectedRead_keyAge (U : Set ClockLabel) (hU : MeasurableSet U) :
    Function.Commute (mask (recorded_measurable B j (measurable_snd hU))) (reflectedRead B j) :=
  fun g => reflectedRead_mask B j g _ _ fun _ => Iff.rfl

variable {j} (C : PhysicalCoordinates B j)

/-- The literal whole-read pairing for an already installed chart. -/
def PairedRead : Prop :=
  ∀ a, C.coordinates (coefficientMate B C a) = reflectedRead B j (C.coordinates a)

theorem cutMate_of_pairedRead (h : PairedRead B C) : CutMate B C := by
  intro U hU a
  apply C.coordinates.injective
  change C.coordinates (C.coordinates.symm (mask (recorded_measurable B j (measurable_snd hU))
    (C.coordinates (coefficientMate B C a)))) =
    C.coordinates (coefficientMate B C (C.coordinates.symm
      (mask (recorded_measurable B j (measurable_snd hU)) (C.coordinates a))))
  rw [C.coordinates.apply_symm_apply, h a, h, C.coordinates.apply_symm_apply]
  exact reflectedRead_keyAge B j U hU (C.coordinates a)

private theorem coefficientMate_involutive : Function.Involutive (coefficientMate B C) := by
  intro a
  apply C.place.injective
  rw [← PhysicalClockResolution.coefficientMate_place, ← PhysicalClockResolution.coefficientMate_place]
  exact x.θ.boundary.symmetry.involutive _

/-- The installed negative read at a key and recorded age must be the
Fock mate of the positive read at the matching key and age. -/
def NegativeReadPairing : Prop :=
  ∀ a, ∀ᵐ z ∂coefficientMeasure B j, z.1 = true →
    C.coordinates (coefficientMate B C a) (flipSide B j z) = IdleLaw.mate x (C.coordinates a z)

/-- One direction of the pairing determines the other by involution
and quasi-measure preservation of the same side flip. -/
theorem pairedRead_iff_negativeRead : PairedRead B C ↔ NegativeReadPairing B C := by
  constructor
  · intro h a
    rw [h a]
    filter_upwards [(flipSide_preserving B j).quasiMeasurePreserving.ae
      (reflectedRead_ae B j (C.coordinates a))] with z hz _
    rw [hz, flipSide_involutive]
  · intro h a
    apply Lp.ext
    have hFalse := (flipSide_preserving B j).quasiMeasurePreserving.ae (h a)
    have hTrue := h (coefficientMate B C a)
    filter_upwards [hFalse, hTrue, reflectedRead_ae B j (C.coordinates a)] with z hf ht hz
    rw [hz]
    cases hzSide : z.1
    · have hf' := hf (by simp [flipSide, hzSide])
      rw [flipSide_involutive B j z] at hf'
      exact hf'
    · have ht' := ht hzSide
      rw [coefficientMate_involutive B C] at ht'
      rw [ht']
      exact (x.θ.boundary.symmetry.involutive _).symm

theorem cutMate_of_negativeRead (h : NegativeReadPairing B C) : CutMate B C :=
  cutMate_of_pairedRead B C ((pairedRead_iff_negativeRead B C).mpr h)

section Positive

include C

private abbrev positive : Op C.K := (coefficientResolution B j C).P positiveEvent

private theorem positive_mask (a : C.K.E) :
    positive B C a = C.coordinates.symm (mask (recorded_measurable B j positiveEvent_measurable)
      (C.coordinates a)) := coefficientResolution_mask B j C positiveEvent_measurable a

private theorem positive_idempotent (a : C.K.E) : positive B C (positive B C a) = positive B C a := by
  have h := (coefficientResolution B j C).inter positiveEvent positiveEvent
    positiveEvent_measurable positiveEvent_measurable
  rw [inter_self] at h
  exact (DFunLike.congr_fun h a).symm

private theorem positive_orthogonal (a b : C.K.E) (hb : positive B C b = 0) :
    ⟪positive B C a, b⟫_ℂ = 0 := by
  rw [← (positive B C).adjoint_inner_right,
    ((coefficientResolution B j C).symm positiveEvent positiveEvent_measurable).adjoint_eq,
    hb, inner_zero_right]

private theorem positive_place (a : C.K.E) :
    C.place (positive B C a) = signedLateProjection B true j (C.place a) := by
  rw [C.positive, adjointIso C.place, positive_mask]

private theorem negative_place (a : C.K.E) :
    C.place (a - positive B C a) = signedLateProjection B false j (C.place a) := by
  have h := DFunLike.congr_fun (lateProjection_halfSum B j) (C.place a)
  rw [← C.full, comp_apply, adjointIso C.place, add_apply, ← positive_place] at h
  change C.place a = C.place (positive B C a) + _ at h
  rw [map_sub]
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

private def physicalReadMate : C.K.E →ₛₗ[starRingEnd ℂ] C.K.E :=
  (incl C.place).adjoint.toLinearMap.comp ((fibreMate (x := x)).toLinearMap.comp C.place.toLinearMap)

private theorem physicalReadMate_sq : Function.Involutive (physicalReadMate B C) :=
  coefficientMate_involutive B C

private theorem physicalReadMate_norm (a : C.K.E) : ‖physicalReadMate B C a‖ = ‖a‖ := by
  rw [← C.place.norm_map, ← C.place.norm_map a]
  change ‖C.place (coefficientMate B C a)‖ = ‖C.place a‖
  rw [← PhysicalClockResolution.coefficientMate_place, mate_norm]

private theorem physicalReadMate_positive (a : C.K.E) :
    positive B C (physicalReadMate B C a) = physicalReadMate B C (a - positive B C a) := by
  apply C.place.injective
  change C.place (positive B C (coefficientMate B C a)) = C.place (coefficientMate B C (a - positive B C a))
  rw [positive_place, ← PhysicalClockResolution.coefficientMate_place,
    ← PhysicalClockResolution.coefficientMate_place, negative_place]
  exact (PhysicalClockResolution.mate_negative B j (C.place a)).symm

private def modelReadMate : C.K.E →ₛₗ[starRingEnd ℂ] C.K.E :=
  C.coordinates.symm.toLinearEquiv.toLinearMap.comp
    ((reflectedRead B j).comp C.coordinates.toLinearEquiv.toLinearMap)

private theorem modelReadMate_apply (a : C.K.E) :
    modelReadMate B C a = C.coordinates.symm (reflectedRead B j (C.coordinates a)) := rfl

private theorem modelReadMate_sq : Function.Involutive (modelReadMate B C) := by
  intro a
  rw [modelReadMate_apply, modelReadMate_apply, C.coordinates.apply_symm_apply,
    reflectedRead_involutive, C.coordinates.symm_apply_apply]

private theorem modelReadMate_norm (a : C.K.E) : ‖modelReadMate B C a‖ = ‖a‖ := by
  rw [modelReadMate_apply, C.coordinates.symm.norm_map, reflectedRead_norm, C.coordinates.norm_map]

private theorem modelReadMate_positive (a : C.K.E) :
    positive B C (modelReadMate B C a) = modelReadMate B C (a - positive B C a) := by
  let U := recorded B j ⁻¹' positiveEvent
  have hm : MeasurableSet U := recorded_measurable B j positiveEvent_measurable
  have hcomp : mask hm.compl (C.coordinates a) = C.coordinates a - mask hm (C.coordinates a) := by
    apply Lp.ext
    filter_upwards [maskValue_ae (C.coordinates a) hm.compl, maskValue_ae (C.coordinates a) hm,
      Lp.coeFn_sub (C.coordinates a) (mask hm (C.coordinates a))] with z hneg hpos hsub
    change maskValue (C.coordinates a) hm.compl z = (C.coordinates a - mask hm (C.coordinates a)) z
    rw [hneg, hsub]
    change Uᶜ.indicator (C.coordinates a) z = C.coordinates a z - maskValue (C.coordinates a) hm z
    rw [hpos]
    by_cases hz : z ∈ U <;> simp [Set.indicator, hz]
  rw [modelReadMate_apply, modelReadMate_apply, positive_mask B C (C.coordinates.symm _), map_sub,
    positive_mask B C a, C.coordinates.apply_symm_apply, C.coordinates.apply_symm_apply]
  apply congrArg (fun v => C.coordinates.symm v)
  change mask hm (reflectedRead B j (C.coordinates a)) =
    reflectedRead B j (C.coordinates a - mask hm (C.coordinates a))
  rw [← hcomp]
  exact reflectedRead_mask B j _ hm hm.compl fun z => by
    cases z.1 <;> simp [U, recorded, positiveEvent, flipSide, *]


private abbrev ConjugateLinear := C.K.E →ₛₗ[starRingEnd ℂ] C.K.E

private def pairedVector (R T : ConjugateLinear B C) (a : C.K.E) : C.K.E :=
  positive B C a + R (positive B C (T a))

private theorem pairedVector_positive (R T : ConjugateLinear B C)
    (hR : ∀ a, positive B C (R a) = R (a - positive B C a)) (a : C.K.E) :
    positive B C (pairedVector B C R T a) = positive B C a := by
  simp only [pairedVector, map_add, positive_idempotent, hR, sub_self, map_zero, add_zero]

private theorem pairedVector_fixed (R T : ConjugateLinear B C)
    (hT : ∀ a, positive B C (T a) = T (a - positive B C a)) (a : C.K.E) :
    pairedVector B C R T (positive B C a) = positive B C a := by
  simp only [pairedVector, positive_idempotent, hT, sub_self, map_zero, add_zero]

private theorem pairedVector_intertwines (R T : ConjugateLinear B C)
    (hR : Function.Involutive R) (hT : Function.Involutive T) (a : C.K.E) :
    pairedVector B C R T (T a) = R (pairedVector B C R T a) := by
  simp only [pairedVector, hT a, map_add, hR (positive B C (T a)), add_comm]

private theorem pairedVector_inverse (R T : ConjugateLinear B C)
    (R_sq : Function.Involutive R) (T_sq : Function.Involutive T)
    (hR : ∀ a, positive B C (R a) = R (a - positive B C a))
    (hT : ∀ a, positive B C (T a) = T (a - positive B C a)) (a : C.K.E) :
    pairedVector B C R T (pairedVector B C T R a) = a := by
  change positive B C (pairedVector B C T R a) +
    R (positive B C (T (pairedVector B C T R a))) = a
  rw [pairedVector_positive B C T R hT, ← pairedVector_intertwines B C T R T_sq R_sq,
    pairedVector_positive B C T R hT]
  have h : R (positive B C (R a)) = a - positive B C a := by
    rw [hR, R_sq]
  rw [h, add_comm, sub_add_cancel]

private theorem pairedVector_norm (R T : ConjugateLinear B C)
    (hR : ∀ a, positive B C (R a) = R (a - positive B C a))
    (hT : ∀ a, positive B C (T a) = T (a - positive B C a))
    (nR : ∀ a, ‖R a‖ = ‖a‖) (nT : ∀ a, ‖T a‖ = ‖a‖) (a : C.K.E) :
    ‖pairedVector B C R T a‖ = ‖a‖ := by
  let p := positive B C a
  let b := a - p
  have hb : positive B C b = 0 := by
    simp only [b, p, map_sub, positive_idempotent, sub_self]
  have hb' : positive B C (R (positive B C (T a))) = 0 := by
    rw [hR, positive_idempotent, sub_self, map_zero]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [pairedVector, pow_two]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (positive_orthogonal B C _ _ hb'),
    nR, hT, nT]
  change ‖p‖ * ‖p‖ + ‖b‖ * ‖b‖ = ‖a‖ * ‖a‖
  rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (positive_orthogonal B C _ _ hb)]
  have he : positive B C a + b = a := by dsimp only [b, p]; abel
  rw [he]

private def pairingChange : C.K.E ≃ₗᵢ[ℂ] C.K.E where
  toFun := pairedVector B C (modelReadMate B C) (physicalReadMate B C)
  invFun := pairedVector B C (physicalReadMate B C) (modelReadMate B C)
  left_inv := pairedVector_inverse B C _ _ (physicalReadMate_sq B C) (modelReadMate_sq B C)
    (physicalReadMate_positive B C) (modelReadMate_positive B C)
  right_inv := pairedVector_inverse B C _ _ (modelReadMate_sq B C) (physicalReadMate_sq B C)
    (modelReadMate_positive B C) (physicalReadMate_positive B C)
  map_add' a b := by simp only [pairedVector, map_add, add_add_add_comm]
  map_smul' k a := by
    simp only [pairedVector, map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply, smul_add]
  norm_map' := pairedVector_norm B C _ _ (modelReadMate_positive B C) (physicalReadMate_positive B C)
    (modelReadMate_norm B C) (physicalReadMate_norm B C)

private theorem pairingChange_positive (a : C.K.E) :
    positive B C (pairingChange B C a) = positive B C a :=
  pairedVector_positive B C _ _ (modelReadMate_positive B C) a

private theorem pairingChange_fixed (a : C.K.E) :
    pairingChange B C (positive B C a) = positive B C a :=
  pairedVector_fixed B C _ _ (physicalReadMate_positive B C) a

private theorem pairingChange_intertwines (a : C.K.E) :
    pairingChange B C (physicalReadMate B C a) = modelReadMate B C (pairingChange B C a) :=
  pairedVector_intertwines B C _ _ (modelReadMate_sq B C) (physicalReadMate_sq B C) a

private theorem pairingChange_fixed_on_initial (v : x.H.E) :
    pairingChange B C ((incl C.place).adjoint (initialLateProjection B j (IdleLaw.lateInput f v))) =
      (incl C.place).adjoint (initialLateProjection B j (IdleLaw.lateInput f v)) := by
  let z := initialLateProjection B j (IdleLaw.lateInput f v)
  have hz : signedLateProjection B true j z = z :=
    DFunLike.congr_fun (initialLateProjection_positive B j) (IdleLaw.lateInput f v)
  have hp : positive B C ((incl C.place).adjoint z) = (incl C.place).adjoint z := by
    rw [← hz, C.positive, adjointIso C.place, ← positive_mask, positive_idempotent]
  exact (congrArg (pairingChange B C) hp.symm).trans ((pairingChange_fixed B C _).trans hp)

/-- Given a filled positive chart, complete the negative read by the
prescribed reversal. The physical placement and the positive read are
those supplied by the original coordinates. -/
def pairedCoordinates : PhysicalCoordinates B j where
  K := C.K
  coordinates := (pairingChange B C).trans C.coordinates
  place := C.place
  full := C.full
  positive v := by
    change signedLateProjection B true j v = C.place ((pairingChange B C).symm
      (C.coordinates.symm (mask (recorded_measurable B j positiveEvent_measurable)
          (C.coordinates (pairingChange B C ((incl C.place).adjoint v))))))
    rw [← positive_mask, pairingChange_positive]
    have h := (pairingChange B C).symm_apply_apply (positive B C ((incl C.place).adjoint v))
    rw [pairingChange_fixed] at h
    rw [h, positive_mask, ← C.positive]
  original v := by
    obtain ⟨y, hy, hread⟩ := C.original v
    refine ⟨y, hy, ?_⟩
    change C.coordinates (pairingChange B C
      ((incl C.place).adjoint (initialLateProjection B j (IdleLaw.lateInput f v)))) =ᵐ[_] _
    rw [pairingChange_fixed_on_initial]
    exact hread

/-- Only the negative read is chosen in the completion. -/
theorem pairedCoordinates_positive_read (v : x.H.E) :
    (pairedCoordinates B C).coordinates ((incl C.place).adjoint (signedLateProjection B true j v)) =
      C.coordinates ((incl C.place).adjoint (signedLateProjection B true j v)) := by
  change C.coordinates (pairingChange B C ((incl C.place).adjoint (signedLateProjection B true j v))) = _
  rw [C.positive, adjointIso C.place, ← positive_mask, pairingChange_fixed]

private theorem keyAge_cut_place (U : Set ClockLabel) (hU : MeasurableSet U) (a : C.K.E) :
    (ClockAnalysisDilation.resolution B j C).P U (C.place a) = C.place (coefficientCut B C U hU a) := by
  change (ClockAnalysisDilation.extendedSpectral C.place (coefficientResolution B j C)
    (dormantMark j)).P (Prod.snd ⁻¹' U) (C.place a) = _
  rw [ClockAnalysisDilation.extendedSpectral_on_live,
    coefficientResolution_mask B j C (measurable_snd hU)]
  rfl

private theorem positive_keyAge_cut (U : Set ClockLabel) (hU : MeasurableSet U) (a : C.K.E) :
    positive B C (coefficientCut B C U hU a) = coefficientCut B C U hU (positive B C a) := by
  let E : Set (Bool × ClockLabel) := Prod.snd ⁻¹' U
  let σ := coefficientResolution B j C
  have hm : MeasurableSet E := measurable_snd hU
  have h : Commute (σ.P positiveEvent) (σ.P E) :=
    (σ.inter _ _ positiveEvent_measurable hm).symm.trans
      ((congrArg σ.P (Set.inter_comm _ _)).trans (σ.inter _ _ hm positiveEvent_measurable))
  change σ.P positiveEvent (C.coordinates.symm (mask (recorded_measurable B j hm) (C.coordinates a))) =
    C.coordinates.symm (mask (recorded_measurable B j hm) (C.coordinates (σ.P positiveEvent a)))
  rw [← coefficientResolution_mask B j C hm, ← coefficientResolution_mask B j C hm]
  exact DFunLike.congr_fun h.eq a

/-- The completed resolution gives exactly the previously supplied
physical key and age cuts on the entire positive late range. -/
theorem pairedCoordinates_positive_resolution (U : Set ClockLabel) (hU : MeasurableSet U) (v : x.H.E) :
    (ClockAnalysisDilation.resolution B j (pairedCoordinates B C)).P U (signedLateProjection B true j v) =
      (ClockAnalysisDilation.resolution B j C).P U (signedLateProjection B true j v) := by
  let a := positive B C ((incl C.place).adjoint v)
  have ha : signedLateProjection B true j v = C.place a :=
    (C.positive v).trans (congrArg (fun z => C.place z) (positive_mask B C _).symm)
  have hp : positive B C a = a := positive_idempotent B C _
  rw [ha, keyAge_cut_place B C U hU]
  have hNew := keyAge_cut_place B (pairedCoordinates B C) U hU
    (show (pairedCoordinates B C).K.E from a)
  change (ClockAnalysisDilation.resolution B j (pairedCoordinates B C)).P U (C.place a) =
    C.place (coefficientCut B (pairedCoordinates B C) U hU a) at hNew
  rw [hNew]
  apply congrArg (fun z : C.K.E => C.place z)
  change (pairingChange B C).symm (coefficientCut B C U hU (pairingChange B C a)) =
    coefficientCut B C U hU a
  have hFixed (z : C.K.E) (hz : positive B C z = z) : pairingChange B C z = z :=
    (congrArg (pairingChange B C) hz.symm).trans ((pairingChange_fixed B C _).trans hz)
  have hcut : positive B C (coefficientCut B C U hU a) = coefficientCut B C U hU a := by
    rw [positive_keyAge_cut B C U hU a, hp]
  rw [hFixed a hp]
  apply (pairingChange B C).injective
  rw [(pairingChange B C).apply_symm_apply, hFixed _ hcut]

/-- The newly chosen negative coordinates satisfy the prescribed read
exactly, with the same physical placement and conjugation. -/
theorem pairedCoordinates_paired : PairedRead B (pairedCoordinates B C) := by
  change ∀ a : C.K.E, C.coordinates (pairingChange B C (physicalReadMate B C a)) =
    reflectedRead B j (C.coordinates (pairingChange B C a))
  intro a
  rw [pairingChange_intertwines, modelReadMate_apply, C.coordinates.apply_symm_apply]

theorem pairedCoordinates_cutMate : CutMate B (pairedCoordinates B C) :=
  cutMate_of_pairedRead B _ (pairedCoordinates_paired B C)

/-- The original negative-band read is the literal conjugate of the
given analysed positive read, at the reflected side and the same key
and recorded age. -/
theorem pairedCoordinates_original_negative (v : x.H.E) :
    ∃ y : ℝ → x.H.E, Canonical.BH.LineFibre B.clock j (Canonical.BH.blockVector B.clock j v) y ∧
      (pairedCoordinates B C).coordinates ((incl C.place).adjoint
        (PhysicalClockResolution.negativeInitialProjection B j (IdleLaw.mate x (IdleLaw.lateInput f v))))
        =ᵐ[coefficientMeasure B j]
        fun a => IdleLaw.mate x (ClockAnalysisDilation.positiveRead B j y (flipSide B j a)) := by
  let C' := pairedCoordinates B C
  let z := initialLateProjection B j (IdleLaw.lateInput f v)
  have hz : PhysicalClockResolution.negativeInitialProjection B j (IdleLaw.mate x (IdleLaw.lateInput f v)) =
      IdleLaw.mate x z := (PhysicalClockResolution.mate_initial B j _).symm
  obtain ⟨y, hy, hRead⟩ := C'.original v
  refine ⟨y, hy, ?_⟩
  change C'.coordinates ((incl C'.place).adjoint
    (PhysicalClockResolution.negativeInitialProjection B j (IdleLaw.mate x (IdleLaw.lateInput f v))))
      =ᵐ[_] _
  have hAdj : (incl C'.place).adjoint (IdleLaw.mate x z) =
      coefficientMate B C' ((incl C'.place).adjoint z) := PhysicalClockResolution.coefficientMate_read B C' z
  have hPair (a : C'.K.E) : C'.coordinates (coefficientMate B C' a) =
      reflectedRead B j (C'.coordinates a) := pairedCoordinates_paired B C a
  rw [hz, hAdj, hPair]
  apply (reflectedRead_ae B j _).trans
  filter_upwards [(flipSide_preserving B j).quasiMeasurePreserving.ae hRead] with a ha
  exact congrArg (IdleLaw.mate x) ha

end Positive

/-- Choose the prescribed negative read at each live dyad. This family
feeds the canonical resolution and both real angular multipliers. -/
def pairedFamily (D : PhysicalClockResolution.Coordinates B) : PhysicalClockResolution.Coordinates B :=
  fun j hj => pairedCoordinates B (D j hj)

theorem pairedFamily_cutMate (D : PhysicalClockResolution.Coordinates B) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) : CutMate B (pairedFamily B D j hj) :=
  pairedCoordinates_cutMate B (D j hj)

end QG.Scalar.Microscopic.PhysicalClockMateCuts
