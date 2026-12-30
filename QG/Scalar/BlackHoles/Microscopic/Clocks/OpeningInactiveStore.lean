import QG.Scalar.BlackHoles.Microscopic.Clocks.InactiveOpeningSpectrum

/-! The opening labels have a stricter requirement on the unused physical
store than the full signed coefficient read. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel)
open ReleasedClockResolution
open QG.Canonical.OpeningAngle (block half)
open QG.Canonical.BH.IdleLaw (activeKey activated Table)
open QG.ScalarModel.BH.IdleLaw (mate key)
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private appliedBlockProjection signedLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

/-- The literal positive clock projection in the canonical opening. -/
theorem half_eq_signed (v : x.H.E) :
    half B j v = signedLateProjection B true j v := by
  unfold half signedLateProjection appliedBlockProjection
  by_cases h : B.clock.s.floor ≤ j
  · simp only [ite_eq_left h, comp_apply]
    rw [lateIso_adjoint]
    rfl
  · simp only [ite_eq_right h, zero_apply]

/-- On the unused reserve the completed store read is norm preserving. -/
theorem store_norm (v : physicalPositiveReserve a hj) :
    ‖(a.released.completed j hj).store (block B j v.val)‖ = ‖v.val‖ := by
  unfold QG.Canonical.OpeningAngle.block
  rw [← lateIso_adjoint B.clock j]
  exact (physicalReserveToStore (a := a) (hj := hj)).norm_map v

/-- An active rectangle reducing the unused physical reserve must have
zero action there for any canonical opening-angle resolution. -/
theorem active_reserve_cut_zero
    {angle : IdleLaw.Setting → ℝ → ℝ} {positive cosine sine : ℕ → Op x.H}
    {σ : ℕ → Spectral x.H ClockLabel}
    (D : QG.Canonical.OpeningAngle.Data a (activeKey B) angle positive cosine sine σ)
    {s : IdleLaw.Setting} (hs : activeKey B s) {I : Set ℝ} (hI : MeasurableSet I)
    (v : physicalPositiveReserve a hj)
    (hStore : (σ j).P ({s} ×ˢ I) v.val ∈ physicalPositiveReserve a hj) :
    (σ j).P ({s} ×ˢ I) v.val = 0 := by
  have hv : positive j v.val = v.val := by
    rw [D.physical, half_eq_signed]
    exact (mem_physicalPositive v.val).mp v.property.1
  have h := (D.rectangles j hj v.val hv s hs I hI).1
  have hn := store_norm (a := a) (hj := hj) ⟨_, hStore⟩
  rw [h, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

/-- Nonzero active store mass rules out the chart as the opening PVM. -/
theorem active_reserve_mass_obstructs
    {angle : IdleLaw.Setting → ℝ → ℝ} {positive cosine sine : ℕ → Op x.H}
    {σ : ℕ → Spectral x.H ClockLabel}
    {s : IdleLaw.Setting} (hs : activeKey B s) {I : Set ℝ} (hI : MeasurableSet I)
    (v : physicalPositiveReserve a hj)
    (hStore : (σ j).P ({s} ×ˢ I) v.val ∈ physicalPositiveReserve a hj)
    (hMass : (σ j).law v.val ({s} ×ˢ I) ≠ 0) :
    ¬ QG.Canonical.OpeningAngle.Data a (activeKey B) angle positive cosine sine σ := by
  intro D
  exact hMass ((lawZero (σ j) ((measurableSet_singleton s).prod hI) v.val).mpr
    (active_reserve_cut_zero D hs hI v hStore))

/-- The unused clock spectrum remains on the same dyad. -/
def inactiveLabel (j : ℕ) : ClockLabel :=
  ((j, (0 : ℝ), (0 : ℝ)), (0 : ℝ))

theorem inactiveLabel_inactive (j : ℕ) : ¬ activeKey B (inactiveLabel j).1 := by
  intro h
  have hh := h.2.1.1
  change (0.45 : ℝ) * r j ≤ 0 at hh
  have hr : 0 < r j := by unfold r; positivity
  linarith

theorem inactiveLabel_activated (T : Table B) (j : ℕ) :
    activated B T (inactiveLabel j).1 (inactiveLabel j).2 = 0 := by
  simp [activated, inactiveLabel_inactive (B := B) j]

theorem inactiveLabel_outside_active {s : IdleLaw.Setting} (hs : activeKey B s) (I : Set ℝ) :
    inactiveLabel j ∉ ({s} ×ˢ I) := by
  intro hh
  have hEq : (inactiveLabel j).1 = s := hh.1
  exact inactiveLabel_inactive j (hEq ▸ hs)

end QG.Scalar.Microscopic.OpeningInactiveStore
