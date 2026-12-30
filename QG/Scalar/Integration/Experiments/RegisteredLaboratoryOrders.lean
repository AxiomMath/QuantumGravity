import QG.Scalar.Integration.Placement.RegisteredProductOrders
import QG.Scalar.Integration.Placement.RegisteredCountRows

noncomputable section

namespace QG.Scalar.Integration.Marked

open ScalarModel Boson Witness
open Scattering.RadialRegistration (base)
open private family_number_of_parts from QG.Scalar.Integration.Propagation.RegisteredFamilyPowers

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

set_option backward.isDefEq.respectTransparency false in
/-- The marked binding and the three identity factors supply the late
orders of the laboratory family on the original sector space. -/
theorem laboratory_product_orders {c : Constants} {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (F : FactorFamily (elementaryBoundary c))
    (hbind : F.binding = QG.Scalar.Binding.PrivateBinding.bind T)
    (hclock : F.clockRotation.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (hoccupied : F.occupied.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (hemission : F.emission.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    (particle : JointOrders (base c).F F.particle.map)
    (radial : JointOrders (base c).F F.radial.map)
    (regular : JointOrders (base c).F F.regular.map)
    (placement : JointOrders (base c).F F.placement.map) : RegisteredProductOrders F := by
  let E := (base c).F.energy
  have hBinding : CutGrowth E (unitaryOp F.binding.map) 1 ∧
      CutGrowth E (unitaryOp F.binding.map.symm) (5 / 3) := by
    rw [hbind]
    have h := CutGrowth.binding T.chains
    exact ⟨h.forward, h.inverse⟩
  have hFinal : finalLateMap F = F.binding.map := by
    unfold finalLateMap
    rw [hclock, hoccupied, hemission]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have hStopped : stoppedLateMap F = F.binding.map := by
    unfold stoppedLateMap
    rw [hoccupied]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have hRelative : F.relative.map = LinearIsometryEquiv.refl ℂ completedHilbert.E := by
    change ((F.occupied.map.trans F.clockRotation.map).trans F.occupied.map.symm).trans
      F.emission.map.symm = _
    rw [hclock, hoccupied, hemission]
    exact LinearIsometryEquiv.ext fun _ => rfl
  have identity {U : Unitary completedHilbert completedHilbert}
      (hU : U = LinearIsometryEquiv.refl ℂ completedHilbert.E) :
      CutGrowth E (unitaryOp U) 1 ∧ CutGrowth E (unitaryOp U.symm) (5 / 3) := by
    rw [hU]
    exact ⟨CutGrowth.one E, (CutGrowth.one E).mono (by norm_num)⟩
  have growth : RegisteredLateGrowth F := by
    refine ⟨?_, ?_, ?_, ?_, (identity hRelative).1.mono (by norm_num), (identity hRelative).2, ?_⟩
    · rw [hFinal]
      exact hBinding.1
    · rw [hStopped]
      exact hBinding.1
    · rw [hFinal]
      exact hBinding.2
    · rw [hStopped]
      exact hBinding.2
    · intro U hU
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact hBinding
      · exact identity hoccupied
      · exact identity hclock
      · exact identity hemission
  have fixed : FixesExcess F (max 5 3) := by
    change FixesExcess F 5
    let K := max (6 : ℝ) (1 / ExcessCount.rowSlope c ^ (5 : ℕ))
    refine ⟨K, (by norm_num : (0 : ℝ) ≤ 6).trans (le_max_left _ _), ?_⟩
    intro v hv
    have binding : F.binding.map v = v := by
      rw [hbind]
      exact ExcessCount.markedBinding T hv le_rfl (le_max_right _ _) (le_max_left _ _)
    exact ⟨binding, DFunLike.congr_fun hoccupied v, DFunLike.congr_fun hclock v,
      DFunLike.congr_fun hemission v⟩
  have late := growth.late_number_of_fixed (l := 3) fixed
  have binding := late F.binding.map List.mem_cons_self
  have occupied := late F.occupied.map (List.mem_cons_of_mem _ List.mem_cons_self)
  have rotation := late F.clockRotation.map
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have emission := late F.emission.map
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨family_number_of_parts F particle radial regular placement binding rotation occupied emission,
    fun _ hq => growth.relative_powers hq, ?_⟩
  intro q hq
  have h := growth.joint_of_fixed (l := 3) fixed hq
  norm_num [show max 5 3 = (5 : ℕ) from rfl] at h
  exact h

end QG.Scalar.Integration.Marked
