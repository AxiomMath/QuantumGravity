import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockExtensionActions

/-! Extend the actual positive placement across the canonical physical
mate and the reflected coefficient read. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates coefficientMeasure)
open PhysicalClockMateCuts (Coefficients reflectedRead reflectedRead_norm reflectedRead_involutive)
open private incl recorded recorded_measurable positiveEvent positiveEvent_measurable mask
  maskValue_ae from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private packedPositiveMask from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions
open private reflectedRead_mask keyAge_cut_place from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockMateCuts
open private fibre_mask from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private mate_norm from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution
open private range_projection_eq from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {j : ℕ}

private abbrev Q := packedPositiveMask B j
private abbrev R := reflectedRead B j
local notation "P" => signedLateProjection B true j
local notation "N" => signedLateProjection B false j
local notation "L" => lateProjection B.clock j
private abbrev M := QG.Scalar.Binding.RowMate.mateOp x.θ.boundary.symmetry

private theorem coeff_idem (b : Coefficients B j) : Q (Q b) = Q b := by
  apply Lp.ext
  let h := recorded_measurable B j positiveEvent_measurable
  filter_upwards [maskValue_ae (Q b) h, maskValue_ae b h] with z hz hw
  rw [show Q (Q b) z = _ from hz]
  by_cases hp : z ∈ recorded B j ⁻¹' positiveEvent
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp, show Q b z = _ from hw, indicator_of_notMem hp]

private theorem coeff_orthogonal (b d : Coefficients B j) (hd : Q d = 0) :
    ⟪Q b, d⟫_ℂ = 0 := by
  let h := recorded_measurable B j positiveEvent_measurable
  have hs : ⟪Q b, d⟫_ℂ = ⟪b, Q d⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [maskValue_ae b h, maskValue_ae d h] with z hb hd
    rw [show Q b z = _ from hb, show Q d z = _ from hd]
    by_cases hp : z ∈ recorded B j ⁻¹' positiveEvent <;>
      simp [Set.indicator, hp]
  rw [hs, hd, inner_zero_right]

private theorem coeff_reflect (b : Coefficients B j) : Q (R b) = R (b - Q b) := by
  let S := recorded B j ⁻¹' positiveEvent
  let h : MeasurableSet S := recorded_measurable B j positiveEvent_measurable
  have hcomp : mask h.compl b = b - Q b := by
    apply Lp.ext
    filter_upwards [maskValue_ae b h.compl, maskValue_ae b h, Lp.coeFn_sub b (Q b)]
      with z hn hp hs
    change mask h.compl b z = (b - Q b) z
    rw [show mask h.compl b z = _ from hn, hs]
    change Sᶜ.indicator b z = b z - Q b z
    rw [show Q b z = _ from hp]
    by_cases hz : z ∈ S <;> simp [Set.indicator, hz]
  rw [← hcomp]
  exact reflectedRead_mask B j b h h.compl fun z => by
    cases z.1 <;> simp [S, recorded, positiveEvent, PhysicalClockMateCuts.flipSide, *]

private def coeffPositive (b : Coefficients B j) : PackedPositive B j :=
  ⟨Q b, (mem_packedPositive _).mpr (coeff_idem b)⟩

private theorem positive_late : P * L = P := by
  let : Module ℚ (Op x.H) := Module.compHom _ (Rat.castHom ℂ)
  let : IsAddTorsionFree (Op x.H) := IsAddTorsionFree.of_module_rat _
  apply (IsStarProjection.sub_iff_mul_eq_left
    ⟨(signedLateProjection_project B true j).2, (signedLateProjection_project B true j).1⟩
    ⟨(lateProjection_project B.clock j).2, (lateProjection_project B.clock j).1⟩).mp
  rw [lateProjection_halfSum B j, add_comm, add_sub_cancel_right]
  exact ⟨(signedLateProjection_project B false j).2, (signedLateProjection_project B false j).1⟩

private theorem mate_positive_apply (v : x.H.E) : M (P v) = N (M v) :=
  PhysicalClockResolution.mate_positive B j v

private theorem positive_negative : P * N = 0 := by
  have h := positive_late (B := B) (j := j)
  rwa [lateProjection_halfSum B j, mul_add,
    (signedLateProjection_project B true j).2, add_eq_left] at h

private theorem place_orthogonal {v z : x.H.E} (hv : P v = v) (hz : N z = z) :
    ⟪v, z⟫_ℂ = 0 := by
  rw [← hv, ← (P).adjoint_inner_right,
    (signedLateProjection_project B true j).1.adjoint_eq]
  have h : P z = 0 := by
    nth_rw 1 [← hz]
    exact DFunLike.congr_fun (positive_negative (B := B) (j := j)) z
  rw [h, inner_zero_right]

private def physicalPositive (v : x.H.E) : PhysicalPositive B j :=
  ⟨P v, (mem_physicalPositive _).mpr
    (DFunLike.congr_fun (signedLateProjection_project B true j).2 v)⟩

private abbrev LatePhysical : Submodule ℂ x.H.E := (1 - L).ker

private theorem mem_latePhysical (v : x.H.E) :
    v ∈ LatePhysical (B := B) (j := j) ↔ L v = v := by
  change ((1 - L : Op x.H) v = 0) ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

private abbrev lateHilbert : Hilbert where
  E := LatePhysical (B := B) (j := j)
  complete := (1 - L).isClosed_ker.completeSpace_coe

variable {a : QG.Canonical.BH.Inputs B} {hj : B.clock.s.floor ≤ j}
variable [SFinite (a.released.placement (r j)).labelMeasure]
variable (code : NativeCode a j) (hKeys : NativeKeySupport a hj) (U : PositiveReserveFill code hKeys)

private abbrev W := positiveExtension code hKeys U

private def signedVector (b : Coefficients B j) : x.H.E :=
  (W code hKeys U (coeffPositive b)).val + M (W code hKeys U (coeffPositive (R b))).val

private theorem signedVector_positive (b : Coefficients B j) :
    P (signedVector code hKeys U b) = (W code hKeys U (coeffPositive b)).val := by
  have h (d : PackedPositive B j) : P (W code hKeys U d).val = (W code hKeys U d).val :=
    (mem_physicalPositive _).mp (W code hKeys U d).property
  have hn (d : PackedPositive B j) : N (M (W code hKeys U d).val) = M (W code hKeys U d).val := by
    rw [← mate_positive_apply (B := B) (j := j), h]
  have hz (d : PackedPositive B j) : P (M (W code hKeys U d).val) = 0 := by
    nth_rw 1 [← hn d]
    exact DFunLike.congr_fun (positive_negative (B := B) (j := j)) (M (W code hKeys U d).val)
  rw [signedVector, map_add, h, hz, add_zero]

private theorem signedVector_mate (b : Coefficients B j) :
    signedVector code hKeys U (R b) = M (signedVector code hKeys U b) := by
  rw [signedVector, signedVector, map_add, reflectedRead_involutive,
    show ∀ v : x.H.E, M (M v) = v from x.θ.boundary.symmetry.involutive, add_comm]

private theorem signedVector_on_positive (b : PackedPositive B j) :
    signedVector code hKeys U b.val = (W code hKeys U b).val := by
  have hb := (mem_packedPositive _).mp b.property
  have h : coeffPositive b.val = b := Subtype.ext hb
  have hz : coeffPositive (R b.val) = 0 := Subtype.ext (by
    change Q (R b.val) = 0
    rw [coeff_reflect, hb, sub_self, map_zero])
  rw [signedVector, h, hz, map_zero, show (0 : PhysicalPositive B j).val = 0 from rfl,
    map_zero, add_zero]

private theorem signedVector_live (b : Coefficients B j) :
    L (signedVector code hKeys U b) = signedVector code hKeys U b := by
  have h (d : PackedPositive B j) : P (W code hKeys U d).val = (W code hKeys U d).val :=
    (mem_physicalPositive _).mp (W code hKeys U d).property
  have hp (d : PackedPositive B j) : L (W code hKeys U d).val =
      (W code hKeys U d).val := by
    have hz : N (W code hKeys U d).val = 0 := by
      nth_rw 1 [← h d]
      have he := congrArg (fun T : Op x.H => T.adjoint)
        (positive_negative (B := B) (j := j))
      change (P ∘L N).adjoint = (0 : Op x.H).adjoint at he
      rw [adjoint_comp, (signedLateProjection_project B true j).1.adjoint_eq,
        (signedLateProjection_project B false j).1.adjoint_eq] at he
      change N ∘L P = star (0 : Op x.H) at he
      rw [star_zero] at he
      exact DFunLike.congr_fun he _
    rw [lateProjection_halfSum B j, add_apply, h, hz, add_zero]
  have hMate (v : x.H.E) : L (M v) = M (L v) :=
    PhysicalClockResolution.late_commutes_mate B j v
  rw [signedVector, map_add, hp, hMate, hp]

private theorem signedVector_norm (b : Coefficients B j) :
    ‖signedVector code hKeys U b‖ = ‖b‖ := by
  have hv : P (W code hKeys U (coeffPositive b)).val = (W code hKeys U (coeffPositive b)).val :=
    (mem_physicalPositive _).mp (W code hKeys U (coeffPositive b)).property
  have hz : N (M (W code hKeys U (coeffPositive (R b))).val) =
      M (W code hKeys U (coeffPositive (R b))).val := by
    rw [← mate_positive_apply (B := B) (j := j)]
    exact congrArg M ((mem_physicalPositive _).mp (W code hKeys U (coeffPositive (R b))).property)
  have hb : Q (b - Q b) = 0 := by rw [map_sub, coeff_idem, sub_self]
  have hsum : Q b + (b - Q b) = b := by abel
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [signedVector, pow_two]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (place_orthogonal hv hz)]
  change ‖W code hKeys U (coeffPositive b)‖ * ‖W code hKeys U (coeffPositive b)‖ +
    ‖M (W code hKeys U (coeffPositive (R b))).val‖ *
    ‖M (W code hKeys U (coeffPositive (R b))).val‖ = _
  rw [show ∀ v : x.H.E, ‖M v‖ = ‖v‖ from mate_norm]
  change ‖W code hKeys U (coeffPositive b)‖ * ‖W code hKeys U (coeffPositive b)‖ +
    ‖W code hKeys U (coeffPositive (R b))‖ * ‖W code hKeys U (coeffPositive (R b))‖ = _
  simp only [LinearIsometryEquiv.norm_map]
  change ‖Q b‖ * ‖Q b‖ + ‖Q (R b)‖ * ‖Q (R b)‖ = _
  rw [coeff_reflect, reflectedRead_norm, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    _ _ (coeff_orthogonal b (b - Q b) hb), hsum]

private def signedIsometry : Coefficients B j →ₗᵢ[ℂ] (lateHilbert (B := B) (j := j)).E where
  toFun b := ⟨signedVector code hKeys U b, (mem_latePhysical _).mpr (signedVector_live code hKeys U b)⟩
  map_add' b d := Subtype.ext (by
    have h (b d : Coefficients B j) : coeffPositive (b + d) = coeffPositive b + coeffPositive d :=
      Subtype.ext (map_add Q b d)
    simp only [signedVector, map_add, h, Submodule.coe_add]
    abel)
  map_smul' z b := Subtype.ext (by
    have h (z : ℂ) (b : Coefficients B j) : coeffPositive (z • b) = z • coeffPositive b :=
      Subtype.ext (map_smul Q z b)
    simp only [signedVector, map_smulₛₗ, h, SetLike.val_smul, RingHom.id_apply,
      starRingEnd_self_apply, smul_add])
  norm_map' := signedVector_norm code hKeys U

private theorem signedIsometry_surjective : Function.Surjective (signedIsometry code hKeys U) := by
  intro v
  let b := (W code hKeys U).symm (physicalPositive v.val)
  let d := (W code hKeys U).symm (physicalPositive (M v.val))
  have hadd (g k : Coefficients B j) :
      signedVector code hKeys U (g + k) = signedVector code hKeys U g + signedVector code hKeys U k :=
    congrArg Subtype.val ((signedIsometry code hKeys U).map_add g k)
  refine ⟨b.val + R d.val, Subtype.ext ?_⟩
  change signedVector code hKeys U (b.val + R d.val) = v.val
  rw [hadd, signedVector_mate, signedVector_on_positive, signedVector_on_positive]
  change ((W code hKeys U) ((W code hKeys U).symm (physicalPositive v.val))).val +
    M ((W code hKeys U) ((W code hKeys U).symm (physicalPositive (M v.val)))).val = _
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  change P v.val + M (P (M v.val)) = v.val
  have hMate : M (P (M v.val)) = N v.val := (PhysicalClockResolution.negative_eq_mate B j v.val).symm
  rw [hMate, ← add_apply, ← lateProjection_halfSum B j]
  exact (mem_latePhysical _).mp v.property

private def signedEquiv : Coefficients B j ≃ₗᵢ[ℂ] (lateHilbert (B := B) (j := j)).E :=
  LinearIsometryEquiv.ofSurjective (signedIsometry code hKeys U) (signedIsometry_surjective code hKeys U)

private def signedPlace : Iso (lateHilbert (B := B) (j := j)) x.H :=
  (LatePhysical (B := B) (j := j)).subtypeₗᵢ

private theorem signedPlace_full :
    let V := incl (signedPlace (B := B) (j := j))
    V.comp V.adjoint = L := by
  let V := incl (signedPlace (B := B) (j := j))
  change V.comp V.adjoint = L
  refine range_projection_eq (x := x) ?_ ?_ ?_
  · refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
    · ext z
      change V (V.adjoint (V (V.adjoint z))) = V (V.adjoint z)
      rw [show ∀ t, V.adjoint (V t) = t from adjointIso signedPlace]
    · rw [adjoint_comp, adjoint_adjoint]
  · exact ⟨(lateProjection_project B.clock j).2, (lateProjection_project B.clock j).1⟩
  · ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨V (V.adjoint v), (mem_latePhysical _).mp (V.adjoint v).property⟩
    · rintro ⟨v, rfl⟩
      let t : (lateHilbert (B := B) (j := j)).E :=
        ⟨L v, (mem_latePhysical _).mpr (DFunLike.congr_fun (lateProjection_project B.clock j).2 v)⟩
      exact ⟨V t, congrArg V (adjointIso signedPlace t)⟩

private theorem signedPlace_positive (v : x.H.E) :
    P v = signedPlace (signedEquiv code hKeys U
      (Q ((signedEquiv code hKeys U).symm ((incl signedPlace).adjoint v)))) := by
  let b := (signedEquiv code hKeys U).symm ((incl signedPlace).adjoint v)
  have hb : signedVector code hKeys U b = L v := by
    change signedPlace (signedEquiv code hKeys U b) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact DFunLike.congr_fun signedPlace_full v
  change P v = signedVector code hKeys U (Q b)
  rw [show signedVector code hKeys U (Q b) = _ from
    signedVector_on_positive code hKeys U (coeffPositive b), ← signedVector_positive, hb]
  exact (DFunLike.congr_fun (positive_late (B := B) (j := j)) v).symm

private theorem signedPlace_read_positive (z : PhysicalPositive B j) :
    (signedEquiv code hKeys U).symm ((incl signedPlace).adjoint z.val) =
      ((W code hKeys U).symm z).val := by
  apply (signedEquiv code hKeys U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  let b := (W code hKeys U).symm z
  have h := signedVector_on_positive code hKeys U b
  change signedPlace (signedEquiv code hKeys U b.val) = (W code hKeys U b).val at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [← h, adjointIso signedPlace]

/-- The original analysis identifies the positive read of the signed chart.
The negative placement uses exactly the existing physical and coefficient mates. -/
def signedCoordinates (hOriginal : OriginalPositiveCompatibility (W code hKeys U)) :
    PhysicalCoordinates B j where
  K := lateHilbert
  coordinates := (signedEquiv code hKeys U).symm
  place := signedPlace
  full := signedPlace_full
  positive := signedPlace_positive code hKeys U
  original v := by
    obtain ⟨y, hy, hread⟩ := hOriginal v
    let z := initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v)
    let t : PhysicalPositive B j := ⟨z, (mem_physicalPositive _).mpr
      (DFunLike.congr_fun (initialLateProjection_positive B j) (ScalarModel.BH.IdleLaw.lateInput f v))⟩
    refine ⟨y, hy, ?_⟩
    change (signedEquiv code hKeys U).symm ((incl signedPlace).adjoint t.val) =ᵐ[_] _
    rw [signedPlace_read_positive code hKeys U t]
    exact hread t rfl

variable (hOriginal : OriginalPositiveCompatibility (W code hKeys U))

/-- On the positive physical range the signed read is the inverse of
the orthogonal extension. -/
theorem signedCoordinates_positiveRead (z : PhysicalPositive B j) :
    let C := signedCoordinates code hKeys U hOriginal
    C.coordinates ((incl C.place).adjoint z.val) = ((W code hKeys U).symm z).val :=
  signedPlace_read_positive code hKeys U z

/-- On the actual released field the signed chart reads the original
packing on the entire native range. -/
theorem signedCoordinates_released (g : LateRange a hj) :
    physicalCoefficients (signedCoordinates code hKeys U hOriginal) g = packedCoefficients code g := by
  change (signedEquiv code hKeys U).symm ((incl signedPlace).adjoint
    (physicalReleasedPositive g).val) = _
  rw [signedPlace_read_positive code hKeys U (physicalReleasedPositive g),
    positiveExtension_symm_released]
  rfl

/-- On the physical reserve the signed chart reads the inverse fill. -/
theorem signedCoordinates_reserve (z : physicalPositiveReserve a hj) :
    let C := signedCoordinates code hKeys U hOriginal
    C.coordinates ((incl C.place).adjoint z.val) = (U.symm z).val := by
  change (signedEquiv code hKeys U).symm ((incl signedPlace).adjoint
    (⟨z.val, z.property.1⟩ : PhysicalPositive B j).val) = _
  rw [signedPlace_read_positive code hKeys U ⟨z.val, z.property.1⟩,
    positiveExtension_symm_reserve]

/-- The signed chart already has the required literal mate read. -/
theorem signedCoordinates_paired :
    PhysicalClockMateCuts.PairedRead B (signedCoordinates code hKeys U hOriginal) := by
  let C := signedCoordinates code hKeys U hOriginal
  intro v
  apply C.coordinates.symm.injective
  rw [C.coordinates.symm_apply_apply]
  apply C.place.injective
  rw [← PhysicalClockResolution.coefficientMate_place]
  let b := C.coordinates v
  have hPlace (g : Coefficients B j) : C.place (C.coordinates.symm g) = signedVector code hKeys U g := by
    change signedPlace ((signedEquiv code hKeys U).symm.symm g) = _
    rw [LinearIsometryEquiv.symm_symm]
    rfl
  rw [hPlace, signedVector_mate, ← hPlace, C.coordinates.symm_apply_apply]
  rfl

theorem signedCoordinates_cutMate :
    PhysicalClockResolution.CutMate B (signedCoordinates code hKeys U hOriginal) :=
  PhysicalClockMateCuts.cutMate_of_pairedRead B _ (signedCoordinates_paired code hKeys U hOriginal)

/-- The signed chart resolution acts by the literal key–age indicator
on the two-sided coefficient measure. -/
theorem signedCoordinates_keyAgeCut {E : Set ClockLabel} (hE : MeasurableSet E)
    (b : Coefficients B j) :
    let C := signedCoordinates code hKeys U hOriginal
    (ClockAnalysisDilation.resolution B j C).P E (C.place (C.coordinates.symm b)) =
      C.place (C.coordinates.symm (installedMask B j hE b)) := by
  let C := signedCoordinates code hKeys U hOriginal
  change (ClockAnalysisDilation.resolution B j C).P E (C.place (C.coordinates.symm b)) = _
  rw [keyAge_cut_place B C E hE]
  unfold PhysicalClockResolution.coefficientCut
  rw [C.coordinates.apply_symm_apply]
  rfl

private theorem signedCoordinates_positivePlace (b : Coefficients B j) :
    PhysicalClockAngularActions.positivePlace B (signedCoordinates code hKeys U hOriginal) b =
      (W code hKeys U (coeffPositive b)).val := by
  change signedVector code hKeys U (Q b) = _
  exact signedVector_on_positive code hKeys U (coeffPositive b)

/-- The released and reserve action tests supply the physical positive
intertwining for momentum, sign, or a specified rest rotation. -/
theorem signedCoordinates_fibreIntertwines
    (Fibre : PhysicalClockAngularActions.FibreAction B (j := j)) (T : Op x.H)
    (Tnative : LateRange a hj → LateRange a hj)
    (hPacked : ∀ g, packedCoefficients code (Tnative g) = Fibre.apply (packedCoefficients code g))
    (hPhysical : ∀ g, T (physicalReleased g) = physicalReleased (Tnative g))
    (hReserve : ∀ r : packedPositiveReserve code hKeys,
      (positiveExtension code hKeys U (positiveFibreAction Fibre ⟨r.val,r.property.1⟩)).val =
        T (U r).val) :
    PhysicalClockAngularActions.PositiveIntertwines B (signedCoordinates code hKeys U hOriginal) T := by
  refine ⟨Fibre, fun b => ?_⟩
  rw [signedCoordinates_positivePlace, signedCoordinates_positivePlace]
  have h : coeffPositive (Fibre.apply b) = positiveFibreAction Fibre (coeffPositive b) :=
    Subtype.ext (fibre_mask B Fibre (recorded_measurable B j positiveEvent_measurable) b).symm
  rw [h, positiveExtension_fibreAction code hKeys U Fibre T Tnative hPacked hPhysical hReserve]

end QG.Scalar.Microscopic.ReleasedClockResolution
