import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Scattering.LowerClock.LowerInsertionPowers
import QG.Scalar.Scattering.Delay.DelayPulsePowers

/-! Joint-power bounds for the full lower-clock factor. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering.FullCollisionCoreBounds
open ScalarModel Canonical RadialGroup QG.Spectral
open Canonical.LowerClock (low)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The lower factor has both free ends and preserves the energy and
joint power graphs in both directions. -/
theorem exists_prescribed_lowerClockData_with_graphs (h : FullCollisionCoreBounds p A)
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
        (GraphControl x'.F.energy L.apply ∧ GraphControl x'.F.energy L.apply.symm ∧
          DS.jointPowers x'.F L.apply ∧ DS.jointPowers x'.F L.apply.symm) ∧
        (∀ out, (UniformTranslateGraphBound x' (L.shift.run 1) out ∧
          UniformTranslateGraphBound x' (L.shift.run 1).symm out) ∧
          (UniformTranslateGraphBound x' (L.insert.run 1) out ∧
          UniformTranslateGraphBound x' (L.insert.run 1).symm out)) := by
  let x' := h.fullSignedRealization
  obtain ⟨E₀, hE₀, hData⟩ := h.exists_prescribed_lowerClockData_with_ends ϑ hrows hr
  obtain ⟨E₁, hE₁, hInsert⟩ := h.exists_lowerInsertion_graphs ϑ canonicalActiveBands hrows hr
  refine ⟨min E₀ E₁, lt_min hE₀ hE₁, fun B hB => ?_⟩
  obtain ⟨L, hPrescribed, hOutside, hShiftEnds, hInsertEnds, hShiftGraphs, hTranslate⟩ :=
    hData B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  have hI := hInsert B ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ L
  have hInv : (L.insert.run 1).symm = L.insert.run (-1) := by
    ext v
    apply (L.insert.run 1).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← L.insert.group,
      show (1 : ℝ) + (-1) = 0 by norm_num, L.insert.zero]
  have hInsertGraphs : GraphControl x'.F.energy (L.insert.run 1) ∧
      GraphControl x'.F.energy (L.insert.run 1).symm ∧
      DS.jointPowers x'.F (L.insert.run 1) ∧ DS.jointPowers x'.F (L.insert.run 1).symm := by
    rw [hInv]
    exact ⟨(hI 1).1, (hI (-1)).1, (hI 1).2, (hI (-1)).2⟩
  exact ⟨L, hPrescribed, hOutside, hShiftEnds, hInsertEnds, graphs_trans hShiftGraphs hInsertGraphs, hTranslate⟩

theorem exists_lowerClockData_with_graphs (h : FullCollisionCoreBounds p A)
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
        (GraphControl x'.F.energy L.apply ∧ GraphControl x'.F.energy L.apply.symm ∧
          DS.jointPowers x'.F L.apply ∧ DS.jointPowers x'.F L.apply.symm) ∧
        (∀ out, (UniformTranslateGraphBound x' (L.shift.run 1) out ∧
          UniformTranslateGraphBound x' (L.shift.run 1).symm out) ∧
          (UniformTranslateGraphBound x' (L.insert.run 1) out ∧
          UniformTranslateGraphBound x' (L.insert.run 1).symm out)) := by
  obtain ⟨E,hE,hs⟩ := h.exists_prescribed_lowerClockData_with_graphs ϑ hrows hr
  refine ⟨E,hE,fun B hB => ?_⟩
  obtain ⟨L,_,hb⟩ := hs B hB
  exact ⟨L,hb⟩

end QG.Scalar.Scattering.FullCollisionCoreBounds
