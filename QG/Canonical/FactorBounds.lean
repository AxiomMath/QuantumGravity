import QG.ScalarModel.Realization

/-! Apply the energy-power bounds in both directions before composing the factors of Volume
V. The four later supports miss the first three sectors. -/

open QG.ScalarModel

namespace QG.Canonical

def FactorBounds {c : Constants} {x : Realized c} (f : Factors x) : Prop :=
  ∀ U ∈ [f.particle, f.radial, f.regular, f.placement, f.binding, f.clockRotation,
    f.occupied, f.emission], GraphControl x.F.energy U ∧ GraphControl x.F.energy U.symm

theorem graphControl_trans {H : Hilbert} {A : Spectrum H} {U V : Unitary H H}
    (hU : GraphControl A U) (hV : GraphControl A V) : GraphControl A (U.trans V) := by
  intro p hp
  obtain ⟨q, C, hq, hC, hVq⟩ := hV p hp
  obtain ⟨r, D, hr, hD, hUr⟩ := hU q hq
  refine ⟨r, C * D, hr, mul_pos hC hD, ?_⟩
  intro v
  obtain ⟨w, ⟨hw, hValue⟩, hNorm⟩ := hUr v
  obtain ⟨z, hGraph, hBound⟩ := hVq ⟨U v, hw⟩
  refine ⟨z, hGraph, ?_⟩
  rw [hValue] at hBound
  exact hBound.trans ((mul_le_mul_of_nonneg_left hNorm hC.le).trans_eq (mul_assoc _ _ _).symm)

private abbrev BothDirections {H : Hilbert} (A : Spectrum H) (U : Unitary H H) : Prop :=
  GraphControl A U ∧ GraphControl A U.symm

private theorem BothDirections.symm {H : Hilbert} {A : Spectrum H} {U : Unitary H H}
    (hU : BothDirections A U) : BothDirections A U.symm :=
  ⟨hU.2, hU.1⟩

private theorem BothDirections.trans {H : Hilbert} {A : Spectrum H} {U V : Unitary H H}
    (hU : BothDirections A U) (hV : BothDirections A V) : BothDirections A (U.trans V) :=
  ⟨graphControl_trans hU.1 hV.1, graphControl_trans hV.2 hU.2⟩

variable {c : Constants} {x : Realized c} {f : Factors x}

private theorem completePlacement (h : FactorBounds f) {U : Unitary x.H x.H}
    (hU : BothDirections x.F.energy U) :
    BothDirections x.F.energy
      (((((U.trans f.binding).trans f.placement).trans f.regular).trans f.particle).trans
        (f.particle.symm.trans f.radial)) := by
  have hParticle : BothDirections x.F.energy f.particle := h _ List.mem_cons_self
  have hRadial : BothDirections x.F.energy f.radial :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  have hRegular : BothDirections x.F.energy f.regular :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  have hPlacement : BothDirections x.F.energy f.placement :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  have hBinding : BothDirections x.F.energy f.binding :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  exact ((((hU.trans hBinding).trans hPlacement).trans hRegular).trans hParticle).trans
    (hParticle.symm.trans hRadial)

theorem FactorBounds.stopped (h : FactorBounds f) :
    GraphControl x.F.energy (f.stopped.trans (f.particle.symm.trans f.radial)) ∧
    GraphControl x.F.energy (f.stopped.trans (f.particle.symm.trans f.radial)).symm := by
  exact completePlacement h (h f.occupied (by simp only [List.mem_cons, eq_self, true_or, or_true]))

theorem FactorBounds.finalMap (h : FactorBounds f) :
    GraphControl x.F.energy (f.finalMap.trans (f.particle.symm.trans f.radial)) ∧
    GraphControl x.F.energy (f.finalMap.trans (f.particle.symm.trans f.radial)).symm := by
  have hEmission : BothDirections x.F.energy f.emission :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  have hOccupied : BothDirections x.F.energy f.occupied :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  have hClock : BothDirections x.F.energy f.clockRotation :=
    h _ (by simp only [List.mem_cons, eq_self, true_or, or_true])
  exact completePlacement h ((hEmission.trans hOccupied).trans hClock.symm)

theorem FactorBounds.assigned (h : FactorBounds f)
    (he : x.energyMap = f.particle.symm.trans f.radial) (hj : x.J = f.finalMap)
    (hi : IdentityInjections x) : Assigned x f := by
  refine ⟨he, hj, hi, ?_⟩
  rw [he, hj]
  exact h.finalMap

def NewSupports (f : Factors x) : Prop :=
  ∀ U ∈ [f.binding, f.clockRotation, f.occupied, f.emission], ∀ v,
    U (x.F.number.P (Set.Iic 2) v) = x.F.number.P (Set.Iic 2) v

theorem NewSupports.agree (h : NewSupports f) (v : x.H.E) :
    f.finalMap (x.F.number.P (Set.Iic 2) v) = f.stopped (x.F.number.P (Set.Iic 2) v) := by
  have he := h f.emission (by simp) v
  have ho := h f.occupied (by simp) v
  have hr := h f.clockRotation (by simp) v
  simp only [Factors.finalMap, Factors.stopped, LinearIsometryEquiv.trans_apply, he, ho,
    f.clockRotation.symm_apply_eq.mpr hr.symm]

end QG.Canonical
