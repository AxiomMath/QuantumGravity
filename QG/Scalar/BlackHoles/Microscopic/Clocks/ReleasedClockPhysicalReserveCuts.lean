import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockStoreAge

/-! Physical cutoff reserve and the entered key action on the whole completed read. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel)
open private cut cutProject cut_commutes_left from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private clockProjection_mul pullLeftProject transportProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private apply_signedPositive orthogonal_iff_read_zero from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveStore

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}
  {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev V (B : QG.Canonical.BH.System w f J F) (j : ℕ) :=
  (lateIso B.clock j).toContinuousLinearMap

private abbrev N (hj : B.clock.s.floor ≤ j) := (B.clockEntry.reversal j hj).negativeJoined

private theorem negative_project : Body.project (N hj) :=
  pullLeftProject (B.clock.join j) (B.clockEntry.reversal j hj).negativeProjection

private theorem cut_negative_commute : Commute (cut (B := B) j) (N hj) :=
  cut_commutes_left (B := B) j (B.clockEntry.reversal j hj).negative

private theorem cutoffNegative_project : Body.project (N hj * cut (B := B) j) :=
  clockProjection_mul negative_project
    ⟨(cutProject (B := B) j).isSelfAdjoint, (cutProject (B := B) j).isIdempotentElem.eq⟩
    cut_negative_commute.symm

/-- The ambient orthogonal projection onto the physical store patch at
the entered positive age cutoff. -/
def physicalReserveProject (hj : B.clock.s.floor ≤ j) : Op x.H :=
  V B j ∘L (N hj * cut (B := B) j) ∘L (V B j).adjoint

theorem physicalReserveProject_project : Body.project (physicalReserveProject hj) :=
  transportProject (lateIso B.clock j) cutoffNegative_project

theorem physicalReserveProject_mem (z : x.H.E) :
    physicalReserveProject hj z ∈ physicalPositiveReserve a hj := by
  let v := (V B j).adjoint z
  let q := N hj (cut (B := B) j v)
  have hd : cut (B := B) j q = q := by
    change cut (B := B) j (N hj (cut (B := B) j v)) = q
    rw [show cut (B := B) j (N hj (cut (B := B) j v)) = N hj (cut (B := B) j (cut (B := B) j v))
      from DFunLike.congr_fun cut_negative_commute.eq (cut (B := B) j v)]
    rw [show cut (B := B) j (cut (B := B) j v) = cut (B := B) j v
      from DFunLike.congr_fun (cutProject (B := B) j).isIdempotentElem.eq v]
  have hn : N hj q = q := DFunLike.congr_fun negative_project.2 (cut (B := B) j v)
  change V B j q ∈ physicalPositiveReserve a hj
  rw [physicalPositiveReserve_iff_unused, apply_signedPositive (hj := hj),
    show (V B j).adjoint (V B j q) = q from adjointIso (lateIso B.clock j) q, hd]
  exact ⟨rfl, hn⟩

theorem physicalReserveProject_fixed (z : physicalPositiveReserve a hj) :
    physicalReserveProject hj z.val = z.val := by
  obtain ⟨hp, hn⟩ := (physicalPositiveReserve_iff_unused z.val).mp z.property
  let v := (V B j).adjoint z.val
  rw [apply_signedPositive (hj := hj)] at hp
  have hd : cut (B := B) j v = v :=
    (adjointIso (lateIso B.clock j) _).symm.trans (congrArg (V B j).adjoint hp)
  change V B j (N hj (cut (B := B) j v)) = z.val
  rw [hd, show N hj v = v from hn]
  exact (congrArg (V B j) hd).symm.trans hp

/-- The native read of an ambient vector uses the same inverse of the
entered placement and the whole completed cutoff read. -/
def ambientNativeLateRead (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    (z : x.H.E) : LateRange a hj :=
  ⟨lateRead a hj ((V B j).adjoint z), _, rfl⟩

theorem ambientNativeLateRead_released (g : LateRange a hj) :
    ambientNativeLateRead a hj (physicalReleased g) = g := by
  apply Subtype.ext
  change lateRead a hj ((V B j).adjoint (V B j ((lateRead a hj).adjoint g.val))) = g.val
  rw [show (V B j).adjoint (V B j ((lateRead a hj).adjoint g.val)) = (lateRead a hj).adjoint g.val
    from adjointIso (lateIso B.clock j) _, lateRead_adjoint_on_range]

theorem ambientNativeLateRead_reserve (r : physicalPositiveReserve a hj) :
    ambientNativeLateRead a hj r.val = 0 := by
  apply Subtype.ext
  exact (orthogonal_iff_read_zero r.val).mp r.property.2

/-- On the actual positive half the entered native read and the cutoff
store projection give the physical orthogonal decomposition. -/
theorem physicalPositive_native_add_reserve (z : PhysicalPositive B j) :
    physicalReleased (ambientNativeLateRead a hj z.val) + physicalReserveProject hj z.val = z.val := by
  let v := (V B j).adjoint z.val
  have hp := (mem_physicalPositive z.val).mp z.property
  rw [apply_signedPositive (hj := hj)] at hp
  change V B j ((lateRead a hj).adjoint (lateRead a hj v)) + V B j (N hj (cut (B := B) j v)) = z.val
  rw [show (lateRead a hj).adjoint (lateRead a hj v) = releasedSource hj v
    from DFunLike.congr_fun (lateRead_adjoint_read a hj) v, ← map_add]
  change V B j (((1 - N hj) (cut (B := B) j v)) + N hj (cut (B := B) j v)) = z.val
  rw [sub_apply, one_apply_eq_self, sub_add_cancel]
  exact hp

/-- In particular the physical reserve projection annihilates every
whole completed native section. -/
theorem physicalReserveProject_released (g : LateRange a hj) :
    physicalReserveProject hj (physicalReleased g) = 0 := by
  have he := physicalPositive_native_add_reserve (a := a) (hj := hj) (physicalReleasedPositive g)
  change physicalReleased (ambientNativeLateRead a hj (physicalReleased g)) +
    physicalReserveProject hj (physicalReleased g) = physicalReleased g at he
  rw [ambientNativeLateRead_released] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

private theorem nativeMask_adjoint {U : Set ClockLabel} (hU : MeasurableSet U) :
    (nativeMask a j hU).adjoint = nativeMask a j hU := by
  let M := nativeMask a j hU
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro d
  rw [M.adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [nativeMask_ae a j hU g, nativeMask_ae a j hU d] with p hg hd
  rw [hg, hd]
  by_cases hp : nativeLabel p ∈ U <;> simp [hp]

private theorem nativeMask_sq {U : Set ClockLabel} (hU : MeasurableSet U) (g : Native a j) :
    nativeMask a j hU (nativeMask a j hU g) = nativeMask a j hU g := by
  apply Lp.ext
  filter_upwards [nativeMask_ae a j hU (nativeMask a j hU g), nativeMask_ae a j hU g] with p hq hg
  rw [hq]
  by_cases hp : nativeLabel p ∈ U
  · exact indicator_of_mem (show p ∈ nativeLabel ⁻¹' U from hp) _
  · have hnp : p ∉ nativeLabel ⁻¹' U := hp
    rw [indicator_of_notMem hnp, hg, indicator_of_notMem hnp]

/-- The physical joint cut forced by the whole completed range. This
operator is zero on the separate unused hard patch. -/
def physicalNativeKeyCut (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j)
    {U : Set ClockLabel} (hU : MeasurableSet U) : Op x.H :=
  V B j ∘L (lateRead a hj).adjoint ∘L nativeMask a j hU ∘L lateRead a hj ∘L (V B j).adjoint

theorem physicalNativeKeyCut_apply {U : Set ClockLabel} (hU : MeasurableSet U) (z : x.H.E) :
    physicalNativeKeyCut a hj hU z = physicalReleased (lateMask hU (ambientNativeLateRead a hj z)) := rfl

theorem physicalNativeKeyCut_project {U : Set ClockLabel} (hU : MeasurableSet U) :
    Body.project (physicalNativeKeyCut a hj hU) := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, ?_⟩
  · unfold physicalNativeKeyCut
    simp only [adjoint_comp, adjoint_adjoint, nativeMask_adjoint hU, comp_assoc]
  · ext z
    change physicalNativeKeyCut a hj hU (physicalNativeKeyCut a hj hU z) = physicalNativeKeyCut a hj hU z
    simp only [physicalNativeKeyCut_apply, ambientNativeLateRead_released]
    congr 1
    apply Subtype.ext
    exact nativeMask_sq hU _

end QG.Scalar.Microscopic.ReleasedClockResolution
