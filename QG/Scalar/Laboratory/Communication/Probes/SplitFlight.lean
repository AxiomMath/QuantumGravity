import QG.Scalar.Laboratory.Communication.Probes.SplitValues
import QG.Boson.FreeFlight

/-! Identify the physical field values on free coherent inputs and on the vacuum. -/

noncomputable section

open QG.Spectral

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition Fields Canonical.AppliedStress
open private assigned_field_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalDifference

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)

variable (Y : fifth x → ℝ → Label → x.H.E)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))

include hx hY in
theorem split_flight (v : fifth x) {g : Amp} (hg : Amplitude g)
    (hv : x.J.symm v.val = S.expVec g) (s : ℝ) :
    ∃ U : SplitValues a S b (S.expVec (freeFlight s g)), ∀ z,
      x.J.symm (Y v s z) = U.linear z - (1 / c.hbar) • U.wick z := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hDom : x.J.symm v.val ∈ ((S.fock c.hbar).energy.power 5).domain := by
    rw [← hF]
    exact v.property.2
  have hFive : Graph ((S.fock c.hbar).energy.power 5) (x.J.symm v.val)
      ((S.fock c.hbar).energy.power 5 ⟨_, hDom⟩) := ⟨hDom, rfl⟩
  obtain ⟨q, hq, _⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1 : ℝ) ≤ 5) hFive
  have hPower : Graph ((S.fock c.hbar).energy.power 1)
      ((S.fock c.hbar).free s (x.J.symm v.val)) ((S.fock c.hbar).free s q) :=
    boundedPreserves (powerMeas 1) (forwardBB c.hbar s) hq
  rw [hv, S.onFreeFlight c.quantum s hg] at hPower
  obtain ⟨U, hU⟩ := SplitValues.exists_values hPower a b
  refine ⟨U, fun z => ?_⟩
  have hPhysical : Graph (x.D.field z).operator (x.J (S.expVec (freeFlight s g))) (Y v s z) := by
    simpa only [offset, hF, hv, S.onFreeFlight c.quantum s hg] using hY v s z
  exact x.J.symm_apply_eq.mpr (graphUnique hPhysical
    ((labSplitGraph_transport a S b hx z _ _).mp (hU z)))

variable (V : Label → x.H.E) (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))

include hf hx hV in
theorem split_vacuum :
    ∃ O : SplitValues a S b S.vac, ∀ z,
      x.J.symm (V z) = O.linear z - (1 / c.hbar) • O.wick z := by
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hVacuum : x.J S.vac = x.o := by
    have hv : x.o = S.vac := by
      rw [show x.o = x.F.o from x.Q.vacuum, hF]
      rfl
    rw [← hv, assigned_field_vacuum hf]
  have hFockVacuum : (S.fock c.hbar).o = S.vac := rfl
  have hPower : Graph ((S.fock c.hbar).energy.power 1) S.vac S.vac := by
    simpa only [zero_add, hFockVacuum] using (powerOne (S.fock c.hbar).energy (S.fock c.hbar).o 0).mpr
      (vacuum_energy (S.fock c.hbar))
  obtain ⟨O, hO⟩ := SplitValues.exists_values hPower a b
  refine ⟨O, fun z => ?_⟩
  have hPhysical : Graph (x.D.field z).operator (x.J S.vac) (V z) := by
    rw [hVacuum]
    exact hV z
  exact x.J.symm_apply_eq.mpr (graphUnique hPhysical
    ((labSplitGraph_transport a S b hx z _ _).mp (hO z)))

end QG.Scalar.Measurements.Laboratory
