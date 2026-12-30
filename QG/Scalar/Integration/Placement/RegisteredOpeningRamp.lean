import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockFactor

/-! The original opening ramp on the raw clock labels. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The original age ramp on the selected settings, extended by zero. -/
def openingRampAt {ι : Type} (s : ι → ScalarModel.BH.IdleLaw.Setting)
    (y : QG.Scalar.Microscopic.PhysicalClockFactor.Label) : ℝ :=
  if y.1 ∈ Set.range s then
    Real.pi / 2 * QG.Scalar.Microscopic.openingRamp (1 + (y.2 - ScalarModel.BH.IdleLaw.opens y.1) / Real.sqrt (r y.1.1))
  else 0

/-- The scheduled key grid supplies countably many continuous age profiles. -/
theorem openingRampAt_measurable {ι : Type} (s : ι → ScalarModel.BH.IdleLaw.Setting)
    (sch : ScalarModel.BH.Schedule)
    (grid : ∀ key, let v := s key
      v.2.2 ≤ 1 / 16 ∧ (∃ n : ℤ, v.2.1 = n * weight sch v.1) ∧
        ∃ m : ℕ, v.2.2 = m * sch.ζ v.1) :
    Measurable (openingRampAt s) := by
  let gridKey (a : ℕ × ℤ × ℕ) : ScalarModel.BH.IdleLaw.Setting :=
    (a.1, a.2.1 * weight sch a.1, a.2.2 * sch.ζ a.1)
  have hc : (Set.range s).Countable := (Set.countable_range gridKey).mono (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨_, ⟨n, hn⟩, ⟨m, hm⟩⟩ := grid k
    exact ⟨((s k).1, n, m), Prod.ext rfl (Prod.ext hn.symm hm.symm)⟩)
  let masked (g : ScalarModel.BH.IdleLaw.Setting → ℝ) (y : QG.Scalar.Microscopic.PhysicalClockFactor.Label) :=
    (Set.range s).indicator g y.1
  have hMasked (g : ScalarModel.BH.IdleLaw.Setting → ℝ) : Measurable (masked g) := by
    have hm : Measurable ((Set.range s).indicator g) := by
      refine measurable_of_measurable_on_compl_countable (Set.range s) hc ?_
      have he : ((Set.range s)ᶜ).domRestrict ((Set.range s).indicator g) = fun _ => (0 : ℝ) :=
        funext fun t => Set.indicator_of_notMem t.property g
      rw [he]
      exact measurable_const
    exact hm.comp measurable_fst
  let profile (y : QG.Scalar.Microscopic.PhysicalClockFactor.Label) :=
    Real.pi / 2 * QG.Scalar.Microscopic.openingRamp
      (1 + (y.2 - masked ScalarModel.BH.IdleLaw.opens y) / masked (fun t => Real.sqrt (r t.1)) y)
  have hProfile : Measurable profile :=
    measurable_const.mul ((QG.Scalar.Microscopic.openingRamp_shape.2.1 0).continuous.measurable.comp
      (measurable_const.add ((measurable_snd.sub (hMasked ScalarModel.BH.IdleLaw.opens)).div
        (hMasked (fun t => Real.sqrt (r t.1))))))
  have he : openingRampAt s = fun y => if y.1 ∈ Set.range s then profile y else 0 := by
    funext y
    by_cases hy : y.1 ∈ Set.range s
    · simp only [openingRampAt, ite_eq_left hy, profile, masked, Set.indicator_of_mem hy]
    · simp only [openingRampAt, ite_eq_right hy]
  rw [he]
  exact Measurable.ite (measurable_fst hc.measurableSet) hProfile measurable_const

/-- Equality of the live settings identifies the raw ramp with the installed angle. -/
theorem openingRampAt_installed {ι : Type} (s : ι → ScalarModel.BH.IdleLaw.Setting)
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    (B : Canonical.BH.System w f J F) (S : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family B)
    (h : ∀ t, t ∈ Set.range s ↔ Canonical.BH.IdleLaw.activeKey B t) :
    openingRampAt s = fun y => Canonical.BH.IdleLaw.activated B S.table y.1 y.2 := by
  funext y
  rw [openingRampAt, Canonical.BH.IdleLaw.activated]
  by_cases ht : Canonical.BH.IdleLaw.activeKey B y.1
  · rw [ite_eq_left ((h y.1).2 ht), dite_eq_left ht]
    rfl
  · rw [ite_eq_right (fun hs => ht ((h y.1).1 hs)), dite_eq_right ht]

end QG.Scalar.Integration.RegisteredEmission
