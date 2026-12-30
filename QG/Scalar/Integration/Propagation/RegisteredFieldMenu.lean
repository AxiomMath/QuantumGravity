import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily

/-! The signed field letters for the marked opening before the radial extension. -/

noncomputable section

open Set

namespace QG.Scalar.Integration

open ScalarModel Witness Boson

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 4096

namespace RegisteredContinuation

variable {c : Constants} (F : FactorFamily (elementaryBoundary c))

private def fieldUnitList : List (Unitary completedHilbert completedHilbert) :=
  [ F.particle.map, F.particle.map.symm,
    F.regular.map, F.regular.map.symm,
    F.placement.map, F.placement.map.symm,
    F.binding.map, F.binding.map.symm,
    F.clockRotation.map, F.clockRotation.map.symm,
    F.occupied.map, F.occupied.map.symm,
    F.emission.map, F.emission.map.symm,
    F.finalMap.map, F.finalMap.map.symm,
    F.stopped.map, F.stopped.map.symm,
    F.relative.map, F.relative.map.symm ]

/-- The seven field components and the final, stopped and relative
products, each in both orientations. -/
def fieldUnits : Set (Unitary completedHilbert completedHilbert) :=
  {U | U ∈ fieldUnitList F}

theorem fieldUnits_finite : (fieldUnits F).Finite :=
  List.finite_toSet _

@[simp] theorem regular_mem_fieldUnits : F.regular.map ∈ fieldUnits F :=
  List.mem_of_getElem? (l := fieldUnitList F) (i := 2) rfl

@[simp] theorem regular_symm_mem_fieldUnits : F.regular.map.symm ∈ fieldUnits F :=
  List.mem_of_getElem? (l := fieldUnitList F) (i := 3) rfl

@[simp] theorem finalMap_mem_fieldUnits : F.finalMap.map ∈ fieldUnits F := by
  exact List.mem_of_getElem? (l := fieldUnitList F) (i := 14) rfl

@[simp] theorem finalMap_symm_mem_fieldUnits : F.finalMap.map.symm ∈ fieldUnits F := by
  exact List.mem_of_getElem? (l := fieldUnitList F) (i := 15) rfl

@[simp] theorem stopped_mem_fieldUnits : F.stopped.map ∈ fieldUnits F := by
  exact List.mem_of_getElem? (l := fieldUnitList F) (i := 16) rfl

@[simp] theorem stopped_symm_mem_fieldUnits : F.stopped.map.symm ∈ fieldUnits F := by
  exact List.mem_of_getElem? (l := fieldUnitList F) (i := 17) rfl

@[simp] theorem relative_mem_fieldUnits : F.relative.map ∈ fieldUnits F := by
  exact List.mem_of_getElem? (l := fieldUnitList F) (i := 18) rfl

@[simp] theorem relative_symm_mem_fieldUnits : F.relative.map.symm ∈ fieldUnits F := by
  exact List.mem_of_getElem? (l := fieldUnitList F) (i := 19) rfl

end RegisteredContinuation

namespace Marked.Opening

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n}
    {O : RegisteredReserveInputs (.marked T)}

/-- The same finite signed menu applies to every radial extension of the
marked family, including its actual clock rotation. -/
theorem fieldMenu (M : Opening O) (H : M.Bounds)
    (particle regular placement : FactorMap (elementaryBoundary c)) :
    ∃ U : Set (Unitary completedHilbert completedHilbert), U.Finite ∧
      ∀ radial, RegisteredContinuation.fieldUnits
        (M.family H ⟨particle, radial, regular, placement⟩) = U := by
  exact ⟨_, RegisteredContinuation.fieldUnits_finite
    (M.family H ⟨particle, particle, regular, placement⟩), fun _ => rfl⟩

end Marked.Opening

end QG.Scalar.Integration
