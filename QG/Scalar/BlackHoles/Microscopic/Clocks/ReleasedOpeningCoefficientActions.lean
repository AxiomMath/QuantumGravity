import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningInstallation
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningNativeSpectrum

/-! Native-label covariance on the released field and its prescribed mate. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.IncidentCalibration.TerminalDecoder (sectionMeasure)
open QG.Canonical.ReleasedColumn (ReleaseIndex)

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel)
open ReleasedClockResolution OpeningPhysicalReduction
open QG.Scalar.Binding.RowMate (mateOp)
open private negativeReleasedProject mateConjugate_apply mate_twice
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector
open private bounded_commutes_of_events momentumCut momentum_mate
  from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private liveCut liveCut_inter from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningNativeSpectrum
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private lateIso_action from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

local notation "M" => mateOp x.θ.boundary.symmetry
local notation "Q" => signedReleasedProject a hj

/-- A physical read may move centre or internal label coordinates while
preserving the original setting and age seen by the opening. -/
structure NativePlacedAction (a : QG.Canonical.BH.Inputs B)
    (hj : B.clock.s.floor ≤ j) (T : Op x.H) where
  index : ReleaseIndex → ReleaseIndex
  nonsingular : Measure.QuasiMeasurePreserving index (sectionMeasure a (r j)) (sectionMeasure a (r j))
  label : ∀ᵐ p ∂sectionMeasure a (r j), nativeLabel (index p) = nativeLabel p
  fibre : ReleaseIndex → Op x.H
  act : LateRange a hj → LateRange a hj
  physical : ∀ g, T (physicalReleased g) = physicalReleased (act g)
  read : ∀ g, (act g).val =ᵐ[sectionMeasure a (r j)] fun p => fibre p (g.val (index p))

/-- The existing pointwise native action is the special case with fixed indices. -/
def NativePlacedAction.ofFibre {T : Op x.H} (N : NativeAction a hj)
    (hT : ∀ g, T (physicalReleased g) = physicalReleased (N.act g)) :
    NativePlacedAction a hj T where
  index := id
  nonsingular := Measure.QuasiMeasurePreserving.id _
  label := ae_of_all _ (fun _ => rfl)
  fibre := N.fibre
  act := N.act
  physical := hT
  read := N.read

theorem NativePlacedAction.commutes_mask {T : Op x.H} (A : NativePlacedAction a hj T)
    {E : Set ClockLabel} (hE : MeasurableSet E) (g : LateRange a hj) :
    A.act (lateMask hE g) = lateMask hE (A.act g) := by
  apply Subtype.ext
  apply Lp.ext
  have hmask := nativeMask_ae a j hE g.val
  have hmaskIndex : ∀ᵐ p ∂sectionMeasure a (r j),
      nativeMask a j hE g.val (A.index p) = (nativeLabel ⁻¹' E).indicator g.val (A.index p) :=
    A.nonsingular.ae hmask
  filter_upwards [A.read (lateMask hE g), A.read g, A.label,
    hmaskIndex, nativeMask_ae a j hE (A.act g).val]
    with p h₁ h₂ hLabel h₃ h₄
  change (A.act (lateMask hE g)).val p = nativeMask a j hE (A.act g).val p
  change (A.act (lateMask hE g)).val p = A.fibre p (nativeMask a j hE g.val (A.index p)) at h₁
  rw [h₁, h₃, h₄]
  have hMem : A.index p ∈ nativeLabel ⁻¹' E ↔ p ∈ nativeLabel ⁻¹' E := by
    change nativeLabel (A.index p) ∈ E ↔ nativeLabel p ∈ E
    rw [hLabel]
  by_cases h : p ∈ nativeLabel ⁻¹' E
  · rw [indicator_of_mem (hMem.mpr h), indicator_of_mem h, h₂]
  · rw [indicator_of_notMem (fun hp => h (hMem.mp hp)), indicator_of_notMem h, map_zero]

/-- A physical action intertwines the original native masks on the positive release. -/
structure NativeMaskAction (a : QG.Canonical.BH.Inputs B)
    (hj : B.clock.s.floor ≤ j) (T : Op x.H) where
  act : LateRange a hj → LateRange a hj
  physical : ∀ g, T (physicalReleased g) = physicalReleased (act g)
  commutes_mask : ∀ {E : Set ClockLabel} (hE : MeasurableSet E) (g : LateRange a hj),
    act (lateMask hE g) = lateMask hE (act g)

def NativePlacedAction.toMaskAction {T : Op x.H} (A : NativePlacedAction a hj T) :
    NativeMaskAction a hj T := ⟨A.act, A.physical, A.commutes_mask⟩

/-- Preservation on the original positive put identifies the exact native
read of the action, before imposing any key–age covariance. -/
theorem physicalReleased_action_of_put {T : Op x.H}
    (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T)
    (hPut : PreservesPut B.clock j T (releasedSource hj)) (g : LateRange a hj) :
    T (physicalReleased g) =
      physicalReleased (ambientNativeLateRead a hj (T (physicalReleased g))) := by
  let V := lateIso B.clock j
  let S := releasedSource hj
  have hS := (releasedSource_projection (B := B) hj).2
  obtain ⟨u, hu⟩ := g.property
  have hg : physicalReleased g = V (S u) := by
    change lateRead a hj u = g.val at hu
    unfold physicalReleased
    rw [← hu, ← comp_apply, lateRead_adjoint_read]
  obtain ⟨z, hz⟩ := hPut u
  have hT : T (physicalReleased g) = V (S z) := by
    rw [hg, lateIso_action hp hb, hz]
    rfl
  rw [← positiveReleasedProject_apply, positiveReleasedProject_transport, hT]
  change V (S z) = V (S (V.toContinuousLinearMap.adjoint (V (S z))))
  rw [adjointIso V (S z)]
  exact congrArg V (DFunLike.congr_fun hS z).symm

/-- For self-adjoint actions such as the momentum projection and scalar
sign, the two positive read identities suffice for signed reduction. -/
theorem signedReleased_commutes_of_selfAdjoint_read {T T' : Op x.H}
    (hT : IsSelfAdjoint T) (A : NativeMaskAction a hj T) (A' : NativeMaskAction a hj T')
    (hMate : Function.Semiconj M T' T) : Commute T Q := by
  have hpos (g : LateRange a hj) : ∃ z, T (physicalReleased g) = physicalReleased z :=
    ⟨A.act g, A.physical g⟩
  have hneg (g : LateRange a hj) : ∃ z, T (M (physicalReleased g)) = M (physicalReleased z) :=
    ⟨A'.act g, (hMate (physicalReleased g)).symm.trans (congrArg M (A'.physical g))⟩
  apply signedReleasedProject_commutes_of_actions T hpos hneg
  · rw [hT.adjoint_eq]
    exact hpos
  · rw [hT.adjoint_eq]
    exact hneg

private theorem supported_event_commutes (R : ReleasedRead a hj) {T T' : Op x.H}
    (hQ : Commute T Q) (hMate : Function.Semiconj M T' T)
    (A : NativeMaskAction a hj T) (A' : NativeMaskAction a hj T')
    {E : Set ClockLabel} (hE : MeasurableSet E) :
    Commute T (R.spectral.P E * Q) := by
  have hPos {D : Op x.H} (L : NativeMaskAction a hj D) (g : LateRange a hj) :
      D (R.spectral.P E (physicalReleased g)) = R.spectral.P E (D (physicalReleased g)) := by
    rw [R.masks E hE, L.physical, L.physical, R.masks E hE, L.commutes_mask hE]
  have hNeg (g : LateRange a hj) :
      T (R.spectral.P E (M (physicalReleased g))) =
        R.spectral.P E (T (M (physicalReleased g))) := by
    have hA (v : x.H.E) : R.spectral.P E (M v) = M (R.spectral.P E v) := R.mate E hE v
    have hT (v : x.H.E) : T (M v) = M (T' v) := (hMate v).symm
    rw [hA, hT, hT, hA, hPos A']
  ext v
  change T (R.spectral.P E (Q v)) = R.spectral.P E (Q (T v))
  rw [← show T (Q v) = Q (T v) from DFunLike.congr_fun hQ.eq v]
  change T (R.spectral.P E ((positiveReleasedProject a hj + negativeReleasedProject a hj) v)) =
    R.spectral.P E (T ((positiveReleasedProject a hj + negativeReleasedProject a hj) v))
  simp only [add_apply, positiveReleasedProject_apply, mateConjugate_apply, map_add]
  rw [hPos A, hNeg]

/-- Use the original native reads on both physical signs and a reducing
signed range to commute with every event of the opening resolution. -/
theorem openingSpectrum_commutes_of_nativeMaskAction (R : ReleasedRead a hj)
    {T T' : Op x.H} (hQ : Commute T Q) (hMate : Function.Semiconj M T' T)
    (A : NativeMaskAction a hj T) (A' : NativeMaskAction a hj T')
    {E : Set ClockLabel} (hE : MeasurableSet E) : Commute T ((openingSpectrum R).P E) := by
  have hEvent : (openingSpectrum R).P E =
      R.spectral.P E * Q + if inactiveLabel j ∈ E then 1 - Q else 0 := rfl
  rw [hEvent]
  apply (supported_event_commutes R hQ hMate A A' hE).add_right
  split
  · exact (Commute.one_right T).sub_right hQ
  · exact Commute.zero_right T

/-- Coefficient covariance preserving the native setting/age suffices
for the supported controls, including when a proper frame moves the
centre or other coordinates of a fine label. -/
theorem releasedControl_commutes_of_nativeMaskAction (R : ReleasedRead a hj)
    {T T' : Op x.H} (hQ : Commute T Q) (hMate : Function.Semiconj M T' T)
    (A : NativeMaskAction a hj T) (A' : NativeMaskAction a hj T')
    {k : ClockLabel → ℂ} (hk : IsBoundedBorel k) :
    Commute T (R.spectral.bounded k * Q) := by
  have h := bounded_commutes_of_events (openingSpectrum R) T
    (fun _ => openingSpectrum_commutes_of_nativeMaskAction R hQ hMate A A') hk
  have hRestrict : (openingSpectrum R).bounded k * Q = R.spectral.bounded k * Q := by
    have hproj : Q * Q = Q := signedReleasedProject_star.isIdempotentElem.eq
    rw [openingSpectrum_bounded_split R hk, add_mul, smul_mul_assoc, mul_assoc, sub_mul,
      one_mul, hproj, sub_self, smul_zero, add_zero]
  exact hRestrict ▸ h.mul_right hQ

section Direct

variable [SFinite (a.released.placement (r j)).labelMeasure]

private theorem nativeOpening_event_split {E : Set ClockLabel} (hE : MeasurableSet E) :
    (nativeOpeningSpectral (a := a) (hj := hj)).P E =
      (nativeReleasedRead (a := a) (hj := hj)).spectral.P E * Q +
      (if inactiveLabel j ∈ E then 1 - Q else 0) := by
  have hLive : liveCut (a := a) (hj := hj) hE * Q = liveCut (a := a) (hj := hj) hE := by
    change liveCut (a := a) (hj := hj) hE * liveCut (a := a) (hj := hj) MeasurableSet.univ = _
    rw [← liveCut_inter (a := a) (hj := hj) hE MeasurableSet.univ]
    congr 1
    exact inter_univ E
  have hDormant : (1 - Q) * Q = 0 := by
    rw [sub_mul, one_mul, signedReleasedProject_star.isIdempotentElem.eq, sub_self]
  change (if h : MeasurableSet E then liveCut (a := a) (hj := hj) h +
      (if inactiveLabel j ∈ E then 1 - Q else 0) else 0) = _ * Q + _
  change (if h : MeasurableSet E then liveCut (a := a) (hj := hj) h +
      (if inactiveLabel j ∈ E then 1 - Q else 0) else 0) =
    (if h : MeasurableSet E then liveCut (a := a) (hj := hj) h +
      (if inactiveLabel j ∈ E then 1 - Q else 0) else 0) * Q + _
  rw [dite_eq_left hE, add_mul, hLive]
  split <;> simp only [hDormant, zero_mul, add_zero]

/-- Covariance of the direct resolution on the original physical carrier. -/
theorem nativeOpeningSpectral_commutes {T T' : Op x.H}
    (hQ : Commute T Q) (hMate : Function.Semiconj M T' T)
    (A : NativeMaskAction a hj T) (A' : NativeMaskAction a hj T')
    {E : Set ClockLabel} (hE : MeasurableSet E) :
    Commute T ((nativeOpeningSpectral (a := a) (hj := hj)).P E) := by
  rw [nativeOpening_event_split hE]
  apply (supported_event_commutes nativeReleasedRead hQ hMate A A' hE).add_right
  split
  · exact (Commute.one_right T).sub_right hQ
  · exact Commute.zero_right T

/-- Every bounded Borel control of the literal key and age commutes with
these physical actions on the signed release and inactive complement. -/
theorem nativeOpeningSpectral_bounded_commutes {T T' : Op x.H}
    (hQ : Commute T Q) (hMate : Function.Semiconj M T' T)
    (A : NativeMaskAction a hj T) (A' : NativeMaskAction a hj T')
    {k : ClockLabel → ℂ} (hk : IsBoundedBorel k) :
    Commute T ((nativeOpeningSpectral (a := a) (hj := hj)).bounded k) :=
  bounded_commutes_of_events _ T (fun _ => nativeOpeningSpectral_commutes hQ hMate A A') hk

/-- Mask actions needed on the actual native release. Momentum uses the
physical total charge; the reflected event is tested separately. -/
structure NativePhysicalActions (a : QG.Canonical.BH.Inputs B)
    (hj : B.clock.s.floor ≤ j) where
  momentum : ∀ U : Set Space3, MeasurableSet U → NativeMaskAction a hj (momentumCut U)
  scalar : NativeMaskAction a hj (unitaryOp x.θ.boundary.symmetry.sign)
  rotation : ∀ R : Lorentz, R.L (1, 0) = (1, 0) →
    NativeMaskAction a hj (unitaryOp (x.F.boost R))

/-- The direct native controls imply the installed angular test on the
released part. The original put supplies reduction of the physical range. -/
theorem NativePhysicalActions.releasedAngular (A : NativePhysicalActions a hj)
    (put : PutActions B hj) {k : ClockLabel → ℂ} (hk : IsBoundedBorel k) :
    PhysicalClockResolution.AngularActions
      ((nativeOpeningSpectral (a := a) (hj := hj)).bounded k * Q) := by
  let P := (nativeOpeningSpectral (a := a) (hj := hj)).bounded k * Q
  have hQ := (OpeningPhysicalReduction.angularActions (a := a) put).2
  have transfer {T T' : Op x.H} (hT : Commute T Q) (hm : Function.Semiconj M T' T)
      (N : NativeMaskAction a hj T) (N' : NativeMaskAction a hj T') : Commute T P :=
    (nativeOpeningSpectral_bounded_commutes hT hm N N' hk).mul_right hT
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    let V := (fun p : Space3 => -p) ⁻¹' U
    have hV : MeasurableSet V := measurable_neg hU
    have he : (fun p : Space3 => -p) ⁻¹' V = U := by ext p; simp [V]
    have hm : Function.Semiconj M (momentumCut (x := x) V) (momentumCut U) := by
      change Function.Semiconj (IdleLaw.mate x) (momentumCut V) (momentumCut U)
      simpa only [he] using momentum_mate (x := x) hV
    exact (transfer (hQ.momentum U hU).symm hm (A.momentum U hU) (A.momentum V hV)).symm
  · have hT : Commute (unitaryOp x.θ.boundary.symmetry.sign) Q := by
      ext v
      exact (hQ.scalar v).symm
    have hm : Function.Semiconj M (unitaryOp x.θ.boundary.symmetry.sign)
        (unitaryOp x.θ.boundary.symmetry.sign) := QG.Scalar.Binding.RowSign.mate_sign x
    intro v
    exact DFunLike.congr_fun (transfer hT hm A.scalar A.scalar).eq.symm v
  · intro R hR
    have hT : Commute (unitaryOp (x.F.boost R)) Q := by
      ext v
      exact (hQ.rotation R hR v).symm
    have hm : Function.Semiconj M (unitaryOp (x.F.boost R)) (unitaryOp (x.F.boost R)) :=
      QG.Scalar.Binding.BindingSourceMate.rotation x R hR
    exact fun v => DFunLike.congr_fun (transfer hT hm (A.rotation R hR) (A.rotation R hR)).eq.symm v

end Direct

end QG.Scalar.Microscopic.OpeningInactiveStore
