import QG.Scalar.Integration.Experiments.RegisteredFieldTail

/-! The field tail from the displacement and clock actions of the
actual registered placement. -/

noncomputable section

namespace QG.Scalar.Integration.Marked.Opening

open Scattering.RadialRegistration (base FieldTail)
open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Scattering Fields
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
    (L : Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F p o
local notation "f" => registeredFactors F p o

set_option backward.isDefEq.respectTransparency false in
/-- The supplied placement displacement and clock range cut actions
give the marked head action and the full five-factor escape test. -/
theorem fieldTail_of_actions
    {J : ℝ} (d : Canonical.BH.HighClock X f J)
    (place : FieldCutAction X (unitaryOp (f).placement - 1))
    (clock : FieldCutAction X (fieldClockRange d).starProjection)
    (count : ∀ v, finiteCount X 2 v → (f).placement v = v)
    (head : O.Q = (ofClock F p o d).Q P.placement.map)
    {C₀ : ℝ} (copies : PolygonCopies L.generators C₀ N)
    (one : Function.Injective copies.s)
    (grid : ∀ q, let u := copies.s q
      u.2.2 ≤ 1/16 ∧ (∃ n : ℤ, u.2.1 = n * weight d.s u.1) ∧ ∃ m : ℕ, u.2.2 = m * d.s.ζ u.1)
    (frames : ∀ q, uniformFrames (copies.μ q))
    (poles : ∀ q, (copies.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole)
    (Q : FactorMap (elementaryBoundary c))
    (low : ∀ v, Q.map (particleCut completedSectors 4 v) = particleCut completedSectors 4 v)
    (free : Canonical.CellFrame.decaysOnFree (base c)
      (unitaryOp (H := (base c).H) Q.map - 1))
    (split : ∀ out, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (unitaryOp (H := (base c).H) Q.map)) :
    FieldTail Q P.placement (QG.Scalar.Binding.PrivateBinding.bind T) (L.rotation H P) O.occupied (L.emission H) := by
  let Z := ofClock F p o d
  let U := (F).placement.map
  have hHead : FieldCutAction X (fieldCutLevelSum O.Q) := by
    rw [head]
    refine FieldCutAction.levelSum_of_unitary_range (x := X)
      (Z.Q U) (Z.project U) (Z.apart U) U (fieldClockRange d) clock place ?_
    intro j v
    refine Z.on_Q U (p := fun w : completedHilbert.E => U w ∈ fieldClockRange d)
      (by rw [map_zero]; exact (fieldClockRange d).zero_mem) ?_ v
    intro hj u
    change U (U.symm (d.put j (Z.cut j u))) ∈ fieldClockRange d
    rw [U.apply_symm_apply]
    exact Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem ⟨j, hj⟩ ⟨Z.cut j u, rfl⟩)
  have displacements := L.fieldCutDisplacements H P hHead
  have inverse := L.inverseClockAction H P hHead
  have admitted := copies.onGrid d.s d.scales one grid frames poles
  have emission := RegisteredEmission.factorCut_of_admitted L.bank admitted
  have hEscape : FieldCutEscape X (fieldPlacement f) := by
    have h₁ := FieldCutEscape.of_displacement emission
    have h₂ := FieldCutEscape.of_displacement displacements.2
    have h₃ := FieldCutEscape.of_displacement inverse
    have h₄ := FieldCutEscape.of_displacement displacements.1
    have h₅ := FieldCutEscape.of_displacement place
    exact (((h₁.trans h₂).trans h₃).trans h₄).trans h₅
  exact ⟨L.cover H P, count, RegisteredSplitting.outer_fixes_one Q low, hEscape, free, split⟩

end QG.Scalar.Integration.Marked.Opening
