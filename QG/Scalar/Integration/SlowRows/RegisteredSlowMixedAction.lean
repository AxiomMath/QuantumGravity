import QG.Scalar.Integration.Splitting.RegisteredAnchorMixed
import QG.Scalar.Integration.Splitting.RegisteredGroupSingle
import QG.Scalar.Integration.Splitting.RegisteredGroupSpectatorRow
import QG.Scalar.Integration.Splitting.RegisteredGroupSectionCuts
import QG.Scalar.Fields.Transfers.MovingHardSpectatorFockBlock
import QG.Scalar.Scattering.RadialRegistration

/-! The physical mixed row sends split field families into grouped families. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Fields.OccupiedSandwich Scattering
open Scattering.RadialRegistration (base)
open ScalarConversion (spectatorFibres)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem slow_mixed_one_sector_empty {c : Constants} (x : Realized c) {n : ℕ}
    (e : FieldEnergy c n) (v : x.H.E) (t : ℝ) :
    x.F.number.P {(1 : ℝ)} (e.family x v t) = 0 := by
  apply Boson.wave_eq_zero x.F
  intro j
  have hCount := x.F.count ({(1 : ℝ)} : Set ℝ) (measurableSet_singleton _) j (e.family x v t)
  by_cases hj : j = 1
  · subst j
    have hne : 1 ≠ n := by
      have := e.two
      have := e.split
      omega
    filter_upwards [hCount, e.other x v t hne] with q hP hZero
    have hOne : ((1 : ℕ) : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) := by simp
    rw [hP, ite_eq_left hOne, hZero]
  · have hne : (j : ℝ) ∉ ({(1 : ℝ)} : Set ℝ) := by
      intro h
      have he : (j : ℝ) = ((1 : ℕ) : ℝ) :=
        (mem_singleton_iff.mp h).trans (Nat.cast_one : ((1 : ℕ) : ℝ) = 1).symm
      exact hj (Nat.cast_inj.mp he)
    filter_upwards [hCount] with q hP
    simp only [hP, ite_eq_right hne, Pi.zero_apply]

private theorem slow_mixed_one_action {c : Constants} (x : Realized c) (out : Bool)
    (T : Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2)) :
    FieldAction out (fieldFamilies x) (groupFamilies x) (hardFockCollision x.F T) := by
  apply FieldAction.families
  intro n e v
  have hZero : (fun t => hardFockCollision x.F T (e.family x v t)) = 0 := by
    funext t
    have h := DFunLike.congr_fun (hardFockCollision_count x.F T).2 (e.family x v t)
    simp only [ContinuousLinearMap.comp_apply, Nat.cast_one] at h
    rw [slow_mixed_one_sector_empty x e v t, map_zero] at h
    exact h.symm
  rw [hZero]
  exact (fieldClose out (groupFamilies x)).zero_mem

private theorem slow_mixed_spin_actions {c : Constants} (x : Realized c) (out : Bool)
    (cut : ShearCut) (k m : ℕ) (a : Spins 3) :
    let R := cubicMixedSpinBlock x.F c cut k m a
    FieldAction out (fieldFamilies x) (groupFamilies x) R ∧
      FieldAction out (fieldFamilies x) (groupFamilies x) R.adjoint := by
  intro R
  obtain ⟨T, hT, hRow⟩ := anchor_mixed_cuts x.F c cut k m a
  obtain ⟨A, hA, hCut⟩ := groupLeg_sections c T hT
  have hCompact : ∀ᵐ z ∂dm m, CompactGroupRow c (k := 0) (l := 1) (A z) :=
    hCut.mono fun z hz => groupSingle_compact c (A z) hz
  let : IsSeparable (dm 1) := isSeparable_of_sigmaFinite _
  rw [show R = hardFockCollision x.F T from hRow, hardFockCollision_adjoint]
  constructor
  · by_cases hm : 2 ≤ 1+m
    · have hAction := groupSpectator_action (k := 0) (l := 1) (n := m) x out T A hA hCompact hm
      exact fun u hu => hAction u (groupFamilies_field x hu)
    · have hz : m = 0 := by omega
      subst m
      exact slow_mixed_one_action x out T
  · have hAction := groupSpectator_action (k := 1) (l := 0) (n := m) x out T.adjoint
      (fun z => (A z).adjoint)
      (groupSlice_adjoint (spectatorFibres 1 m) (spectatorFibres 2 m) T A hA)
      (hCompact.mono fun _ hz => hz.adjoint) (by omega)
    exact fun u hu => hAction u (groupFamilies_field x hu)

/-- The truncated mixed row and its whole adjoint act at every total count,
including the sector with no spectators. -/
theorem slow_mixed_row_action (c : Constants) (out : Bool) (cut : ShearCut) (k n : ℕ) :
    let x := base c
    FieldAction out (fieldFamilies x) (groupFamilies x) (canonicalCubicMixedRow x.F c cut k n) := by
  intro x
  simp only [canonicalCubicMixedRow, cubicMixedRaise, map_sum]
  exact FieldAction.add
    (FieldAction.sum _ _ fun m _ => FieldAction.sum _ _ fun a _ =>
      (slow_mixed_spin_actions x out cut k m a).1)
    (FieldAction.sum _ _ fun m _ => FieldAction.sum _ _ fun a _ =>
      (slow_mixed_spin_actions x out cut k m a).2)

end QG.Scalar.Integration.RegisteredSplitting
