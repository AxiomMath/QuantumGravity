import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveStore

/-! Key–age and actual fibre actions on both parts of the positive extension. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel coefficientMeasure)
open PhysicalClockMateCuts (Coefficients)
open PhysicalClockAngularActions (FibreAction)
open private packedPositiveMask from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockFibreActions
open private recorded recorded_measurable mask maskValue_ae positiveEvent
  positiveEvent_measurable from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation
open private fibre_mask from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private fibre_add from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPlacement

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private theorem mask_commutes {S T : Set (ClockAnalysisDilation.Coordinates B j)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (g : Coefficients B j) :
    mask hS (mask hT g) = mask hT (mask hS g) := by
  apply Lp.ext
  filter_upwards [maskValue_ae (mask hT g) hS, maskValue_ae (mask hS g) hT,
    maskValue_ae g hS, maskValue_ae g hT] with p h₁ h₂ h₃ h₄
  change mask hS (mask hT g) p = _ at h₁
  change mask hT (mask hS g) p = _ at h₂
  change mask hS g p = _ at h₃
  change mask hT g p = _ at h₄
  rw [h₁,h₂]
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp [hs,ht,h₃,h₄]

/-- The actual installed indicator acts inside the full positive coefficient half. -/
def positiveKeyAgeCut {E : Set ClockLabel} (hE : MeasurableSet E) :
    PackedPositive B j →+ PackedPositive B j where
  toFun b := ⟨installedMask B j hE b.val, (mem_packedPositive _).mpr (by
    change mask (recorded_measurable B j positiveEvent_measurable)
      (mask (recorded_measurable B j (measurable_snd hE)) b.val) = _
    rw [mask_commutes]
    exact congrArg (installedMask B j hE) ((mem_packedPositive _).mp b.property))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' b d := Subtype.ext (map_add (installedMask B j hE) b.val d.val)

/-- Every supplied pointwise coefficient action preserves the positive side. -/
def positiveFibreAction (L : FibreAction B (j := j)) : PackedPositive B j →+ PackedPositive B j where
  toFun b := ⟨L.apply b.val, (mem_packedPositive _).mpr (by
    rw [show packedPositiveMask B j (L.apply b.val) = L.apply (packedPositiveMask B j b.val) from
      (fibre_mask B L (recorded_measurable B j positiveEvent_measurable) b.val).symm]
    rw [(mem_packedPositive _).mp b.property])⟩
  map_zero' := by
    apply Subtype.ext
    change L.apply 0 = 0
    have he := fibre_add L 0 0
    rw [zero_add] at he
    exact (add_left_cancel ((add_zero (L.apply 0)).trans he)).symm
  map_add' b d := Subtype.ext (fibre_add L b.val d.val)

variable [SFinite (a.released.placement (r j)).labelMeasure]
variable (code : NativeCode a j) (hKeys : NativeKeySupport a hj) (U : PositiveReserveFill code hKeys)

/-- Only the action identities on the two summands are needed to compare
with an ambient physical operator on the whole positive half. -/
theorem positiveExtension_ambientAction (A : PackedPositive B j →+ PackedPositive B j)
    (T : Op x.H)
    (hReleased : ∀ g : LateRange a hj,
      (positiveExtension code hKeys U (A (packedReleased code hKeys g))).val =
        T (physicalReleased g))
    (hReserve : ∀ r : packedPositiveReserve code hKeys,
      (positiveExtension code hKeys U (A ⟨r.val,r.property.1⟩)).val = T (U r).val)
    (b : PackedPositive B j) :
    (positiveExtension code hKeys U (A b)).val = T (positiveExtension code hKeys U b).val := by
  obtain ⟨g,r,rfl⟩ := packedPositive_split code hKeys b
  rw [map_add, map_add, positiveExtension_sum]
  change (positiveExtension code hKeys U (A (packedReleased code hKeys g))).val +
    (positiveExtension code hKeys U (A ⟨r.val,r.property.1⟩)).val =
    T (physicalReleased g + (U r).val)
  rw [map_add, hReleased, hReserve]

/-- The released part of a joint cut is the literal binding late mask. The other test is
the action of the same physical cut on the positive reserve. -/
theorem positiveExtension_keyAgeCut {E : Set ClockLabel} (hE : MeasurableSet E) (T : Op x.H)
    (hReleased : ∀ g : LateRange a hj, T (physicalReleased g) = physicalReleased (lateMask hE g))
    (hReserve : ∀ r : packedPositiveReserve code hKeys,
      (positiveExtension code hKeys U (positiveKeyAgeCut hE ⟨r.val,r.property.1⟩)).val =
        T (U r).val)
    (b : PackedPositive B j) :
    (positiveExtension code hKeys U (positiveKeyAgeCut hE b)).val =
      T (positiveExtension code hKeys U b).val := by
  apply positiveExtension_ambientAction code hKeys U (positiveKeyAgeCut hE) T ?_ hReserve
  intro g
  have he : positiveKeyAgeCut hE (packedReleased code hKeys g) =
      packedReleased code hKeys (lateMask hE g) := by
    apply Subtype.ext
    exact (packedCoefficients_mask code g hE).symm
  rw [he, positiveExtension_released, hReleased]
  rfl

/-- A literal pointwise action on the released read and the same action
on the matched reserve determine the full positive intertwining. -/
theorem positiveExtension_fibreAction (L : FibreAction B (j := j)) (T : Op x.H)
    (N : LateRange a hj → LateRange a hj)
    (hPacked : ∀ g, packedCoefficients code (N g) = L.apply (packedCoefficients code g))
    (hPhysical : ∀ g, T (physicalReleased g) = physicalReleased (N g))
    (hReserve : ∀ r : packedPositiveReserve code hKeys,
      (positiveExtension code hKeys U (positiveFibreAction L ⟨r.val,r.property.1⟩)).val =
        T (U r).val)
    (b : PackedPositive B j) :
    (positiveExtension code hKeys U (positiveFibreAction L b)).val =
      T (positiveExtension code hKeys U b).val := by
  apply positiveExtension_ambientAction code hKeys U (positiveFibreAction L) T ?_ hReserve
  intro g
  have he : positiveFibreAction L (packedReleased code hKeys g) =
      packedReleased code hKeys (N g) :=
    Subtype.ext (hPacked g).symm
  rw [he, positiveExtension_released, hPhysical]
  rfl

/-- The reserve test can be verified in the cutoff unused store, using the same ambient
physical operator as on the released summand. -/
theorem positiveExtension_reserveActionThroughStore
    (A : PackedPositive B j →+ PackedPositive B j) (T : Op x.H)
    (Areserve : packedPositiveReserve code hKeys → packedPositiveReserve code hKeys)
    (hPacked : ∀ r : packedPositiveReserve code hKeys,
      A ⟨r.val, r.property.1⟩ = ⟨(Areserve r).val, (Areserve r).property.1⟩)
    (hPhysical : ∀ r : packedPositiveReserve code hKeys,
      T (U r).val ∈ physicalPositiveReserve a hj)
    (hStore : ∀ r : packedPositiveReserve code hKeys,
      reserveFillThroughStore code hKeys U (Areserve r) =
        physicalReserveToStore ⟨T (U r).val, hPhysical r⟩)
    (r : packedPositiveReserve code hKeys) :
    (positiveExtension code hKeys U (A ⟨r.val, r.property.1⟩)).val = T (U r).val := by
  rw [hPacked, positiveExtension_reserve]
  exact congrArg Subtype.val (physicalReserveToStore.injective (hStore r))

end QG.Scalar.Microscopic.ReleasedClockResolution
