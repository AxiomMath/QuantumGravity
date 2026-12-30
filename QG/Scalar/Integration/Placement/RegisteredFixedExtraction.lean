import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperInstallation

/-! Extraction across a principal unitary on the exact binding heads.
The strip floor precedes the binding chains. Take the adjoint only
after reassembling the full orthogonal sum of the strip images. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH
open QG.Canonical.BindingRanges
open QG.Scalar.Binding.BindingChainAssembly
open QG.Scalar.Binding.BindingVacancyBanks (assignedVacancy)
open private strip_zero_or_overlap overlap_bounds from QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
open private unitaryOp_mul_fixed from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private fixedProjection from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
open private assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {b : Radius}
    {p : Body.Calibration b} {j : ℕ} {G : QG.Scalar.Binding.FixedCompression.Inputs p x j}

def OnStrips (x : Realized c) (j : ℕ) (U : Unitary x.H x.H) : Prop :=
  ∀ i ≥ j, ∀ m v, (assignedVacancy x i m 0).reads v → U v = v

theorem OnStrips.trans {U V : Unitary x.H x.H}
    (h : OnStrips x j U) (g : OnStrips x j V) : OnStrips x j (U.trans V) := by
  intro i hi m v hv
  rw [LinearIsometryEquiv.trans_apply, h i hi m v hv, g i hi m v hv]

theorem OnStrips.eventually {U : Unitary x.H x.H} (h : OnStrips x j U) :
    ∀ᶠ i in atTop, ∀ m v, (assignedVacancy x i m 0).reads v → U v = v :=
  eventually_atTop.mpr ⟨j, h⟩

theorem strips_of_eventually {U : Unitary x.H x.H}
    (h : ∀ᶠ i in atTop, ∀ m v, (assignedVacancy x i m 0).reads v → U v = v) :
    ∀ᶠ j in atTop, OnStrips x j U := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop k).mono fun _ hj i hi => hk i (hj.trans hi)

theorem head_fixed (A : Inputs G) {U : Unitary x.H x.H} (h : OnStrips x j U) :
    unitaryOp U * A.head = A.head := by
  apply ContinuousLinearMap.ext
  intro v
  have hs := (QG.Scalar.Binding.BindingCompletionGraph.strip_sum G v).mapL A.head
  have hh : A.head * G.fixed = A.head := (completionData A).headFixed
  change HasSum _ ((A.head * G.fixed) v) at hs
  rw [hh] at hs
  apply (hs.mapL (unitaryOp U)).unique
  apply hs.congr_fun
  rintro ⟨m, i⟩
  change U ((A.head * stripProjection G m i) v) = (A.head * stripProjection G m i) v
  rcases strip_zero_or_overlap G m i with hz | ⟨hm, hi⟩
  · rw [hz, mul_zero, zero_apply, map_zero]
  have hmi := (overlap_bounds ((le_max_left 1024 j).trans hm) hi).1
  obtain ⟨w, hw⟩ : (A.head * stripProjection G m i) v ∈ Set.range (A.assigned.level 0 (m, i)) := by
    rw [A.assignedHeadRange]
    exact ⟨v, rfl⟩
  rw [← hw]
  exact h i (((le_max_right 1024 j).trans hm).trans hmi) m _ (assigned_read A m i 0 w)

/-- Compare the projected inverse, including inputs outside the head.
No estimate on the complementary inverse of U enters the calculation. -/
theorem extract (A : Inputs G) {U : Unitary x.H x.H} (h : OnStrips x j U) (v : x.H.E) :
    G.fixed ((unitary A).symm (U.symm v)) = G.fixed ((unitary A).symm v) := by
  have hh := head_fixed A h
  rw [← unitaryOp_mul_fixed A] at hh
  have he := congrArg star hh
  rw [star_mul, star_mul, (fixedProjection G).isSelfAdjoint.star_eq] at he
  have hs (T : Unitary x.H x.H) : star (unitaryOp T) = unitaryOp T.symm := T.adjoint_eq_symm
  rw [hs, hs] at he
  exact DFunLike.congr_fun he v

end QG.Scalar.Integration.RegisteredHead
