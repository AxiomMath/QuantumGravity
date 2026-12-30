import QG.Scalar.Scattering.LowerClock.LowerClockData
import QG.Scalar.Scattering.LowerClock.LowerClockBareEnds
import QG.Scalar.Scattering.Shifts.HardShiftGatedEnds
import QG.Scalar.Scattering.Shifts.HardShiftGatedAdjoint
import QG.Scalar.Scattering.Radial.RadialProductEnds
import QG.Scalar.Scattering.Shifts.HardShiftPowers

/-! The lower insertion and shift realize the lower factor of the physical comparison. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialGroup QG.Spectral
open Canonical.LowerClock (low)

/-- The mask, gated angular sum and two collision bounds retained
from the same lower-clock construction. -/
structure LowerClockPrescription {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (L : LowerClock.Data p A ϑ d B) : Prop where
  ordinary : OrdinaryBandReserve p A
  rows : LowerOrdinaryRows p A
  gated : Nonempty (LowerClockGatedOperator p A ϑ d B)
  half : B ≤ c.mass/2
  shifts : L.shifts = hardShiftData c L.shifts.small.1 half

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- On a common lower interval the two canonical flows fix the outside
energy subspace and obey the graph bounds for radial composition.
The hard shift and insertion have both free ends for the same
physical collision data. -/
theorem exists_prescribed_lowerClockData_with_ends (h : FullCollisionCoreBounds p A)
    (ϑ : LogMass.Cutoff) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hr : OrdinaryBandReserve p A) :
    let x' := h.fullSignedRealization
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      ∃ L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands B,
        LowerClockPrescription L ∧
        (∀ v, let u := x'.F.energy.P (Ioo 0 B)ᶜ v
          L.shift.run 1 u = u ∧ L.insert.run 1 u = u) ∧
        trivialEnds x' (L.shift.run 1) ∧
        (∀ out, let q : ℝ := if out then -1/2 else 1/2
          translates x' (L.insert.run 1) out
            (RadialProduct.collisionOn (low x' B) (collision x' q))) ∧
        (GraphControl x'.F.energy (L.shift.run 1) ∧
          GraphControl x'.F.energy (L.shift.run 1).symm ∧
          DS.jointPowers x'.F (L.shift.run 1) ∧ DS.jointPowers x'.F (L.shift.run 1).symm) ∧
        (∀ out, (UniformTranslateGraphBound x' (L.shift.run 1) out ∧
          UniformTranslateGraphBound x' (L.shift.run 1).symm out) ∧
          (UniformTranslateGraphBound x' (L.insert.run 1) out ∧
          UniformTranslateGraphBound x' (L.insert.run 1).symm out)) := by
  let x' := h.fullSignedRealization
  let T := lowerClockCarrier x' ϑ
  have hT := lowerClockCarrier_skew x' ϑ
  obtain ⟨δ, hδ, C, hC, hsmall⟩ := lowerClock_full_smallGraph h hr
  obtain ⟨E₀, hE₀, hG⟩ := exists_lowerClockGatedOperator h.fullSignedPackets A ϑ
    canonicalActiveBands h.ratio_eq h.mark_radius hrows
  obtain ⟨E₁, hE₁, hangular⟩ := lowerClock_hasFreeEnds h.fullSignedPackets A canonicalActiveBands ϑ
    h.ratio_eq h.mark_radius hrows h.fullSignedRealization_generator
  refine ⟨min (min E₀ E₁) (min δ 1),
    lt_min (lt_min hE₀ hE₁) (lt_min hδ zero_lt_one), fun B hB => ?_⟩
  have hcommon := hB.2.trans (min_le_left _ _)
  obtain ⟨G⟩ := hG B ⟨hB.1, hcommon.trans (min_le_left _ _)⟩
  have hGend := hangular B ⟨hB.1, hcommon.trans (min_le_right _ _)⟩ G
  have hmass : B ≤ c.mass / 2 := (G.energy.2.trans_le (min_le_left _ _)).le
  obtain ⟨F,hF,hFsupport,hFend⟩ := h.exists_lowerClockInsertion_with_ends G T hT
    hrows hC hsmall ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ hGend
  let S := hardShiftGatedFlow (x := x') hB.1 hmass
  let L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands B :=
    { offPoles := activeBands_offPairPoles h.fullSignedPackets
      total := T
      shifts := hardShiftData c hB.1 hmass
      shift := S
      insert := F
      displaced := hardShiftGatedFlow_entries hB.1 hmass
      lifted := hF }
  have hSsupport := hardShiftGatedFlow_displacement_low (x := x') hB.1 hmass 1
  refine ⟨L, ⟨hr,hrows,⟨G⟩,hmass,rfl⟩, fun v => ⟨lowerClock_fixes_outside (S.run 1) hSsupport v,
    lowerClock_fixes_outside (F.run 1) (hFsupport 1) v⟩,
    hardShiftGatedFlow_trivialEnds hB.1 hmass
      (hardShiftGatedRaising_adjoint_freeConjugate_tendsto hB.1 hmass), ?_,
    hardShiftGatedFlow_graphs (x := x') hB.1 hmass, ?_⟩
  · intro out
    simpa only [RadialProduct.collisionOn, mul_one] using hFend out 1
  · intro out
    exact ⟨⟨lowerClock_uniformTranslateGraphBound hB.1.le _ hSsupport out,
        lowerClock_uniformTranslateGraphBound hB.1.le _ (lowerClock_displacement_symm _ hSsupport) out⟩,
      ⟨lowerClock_uniformTranslateGraphBound hB.1.le _ (hFsupport 1) out,
        lowerClock_uniformTranslateGraphBound hB.1.le _ (lowerClock_displacement_symm _ (hFsupport 1)) out⟩⟩

theorem exists_lowerClockData_with_shift_and_ends (h : FullCollisionCoreBounds p A)
    (ϑ : LogMass.Cutoff) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hr : OrdinaryBandReserve p A) :
    let x' := h.fullSignedRealization
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      ∃ L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands B,
        (∀ v, let u := x'.F.energy.P (Ioo 0 B)ᶜ v
          L.shift.run 1 u = u ∧ L.insert.run 1 u = u) ∧
        trivialEnds x' (L.shift.run 1) ∧
        (∀ out, let q : ℝ := if out then -1/2 else 1/2
          translates x' (L.insert.run 1) out
            (RadialProduct.collisionOn (low x' B) (collision x' q))) ∧
        (GraphControl x'.F.energy (L.shift.run 1) ∧
          GraphControl x'.F.energy (L.shift.run 1).symm ∧
          DS.jointPowers x'.F (L.shift.run 1) ∧ DS.jointPowers x'.F (L.shift.run 1).symm) ∧
        (∀ out, (UniformTranslateGraphBound x' (L.shift.run 1) out ∧
          UniformTranslateGraphBound x' (L.shift.run 1).symm out) ∧
          (UniformTranslateGraphBound x' (L.insert.run 1) out ∧
          UniformTranslateGraphBound x' (L.insert.run 1).symm out)) := by
  obtain ⟨E,hE,hs⟩ := h.exists_prescribed_lowerClockData_with_ends ϑ hrows hr
  refine ⟨E,hE,fun B hB => ?_⟩
  obtain ⟨L,_,hb⟩ := hs B hB
  exact ⟨L,hb⟩

theorem exists_lowerClockData_with_ends (h : FullCollisionCoreBounds p A)
    (ϑ : LogMass.Cutoff) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hr : OrdinaryBandReserve p A) :
    let x' := h.fullSignedRealization
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      ∃ L : LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands B,
        (∀ v, let u := x'.F.energy.P (Ioo 0 B)ᶜ v
          L.shift.run 1 u = u ∧ L.insert.run 1 u = u) ∧
        trivialEnds x' (L.shift.run 1) ∧
        (∀ out, let q : ℝ := if out then -1/2 else 1/2
          translates x' (L.insert.run 1) out
            (RadialProduct.collisionOn (low x' B) (collision x' q))) ∧
        (∀ out, (UniformTranslateGraphBound x' (L.shift.run 1) out ∧
          UniformTranslateGraphBound x' (L.shift.run 1).symm out) ∧
          (UniformTranslateGraphBound x' (L.insert.run 1) out ∧
          UniformTranslateGraphBound x' (L.insert.run 1).symm out)) := by
  obtain ⟨E, hE, hData⟩ := h.exists_lowerClockData_with_shift_and_ends ϑ hrows hr
  refine ⟨E, hE, fun B hB => ?_⟩
  obtain ⟨L, houtside, hshift, hinsert, _, hbound⟩ := hData B hB
  exact ⟨L, houtside, hshift, hinsert, hbound⟩

end FullCollisionCoreBounds
end QG.Scalar.Scattering
