import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateRegisteredBinding
import QG.Scalar.Integration.Placement.RegisteredFixedFloor
import QG.Scalar.Integration.Placement.RegisteredFixedExtraction
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! The mixed fixed-head price and chronological inverse on the same
localized table used to install the physical binding. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.RegisteredHead

open ScalarModel ScalarModel.BH Boson Fields Witness QG.Approximation Recognition QG.Spectral
open QG.Scalar.Binding (radiusCalibration)
open QG.Scalar.Binding.BindingVacancyBanks (assignedVacancy)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {j : ℕ} {τ K : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table S j)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

local notation "T₀" => @QG.Scalar.Binding.PrivateRegistered.table c j τ S T axes m F p o
local notation "U₀" =>
  LinearIsometryEquiv.trans (LinearIsometryEquiv.trans F.placement.map F.regular.map) F.particle.map

variable {packets : Packets (finalCut F p o)} {collision : CollisionData}
    (R : Canonical.RadialProduct.Data packets collision (registeredFactors F p o))
    (hBind : F.binding.map = (QG.Scalar.Binding.PrivateBinding.bind T).map)
    (hOwn : ∀ v, F.occupied.map (T.fixed.fixed v) = T.fixed.fixed v)
    (hClock : ∀ v, F.clockRotation.map (T.fixed.fixed v) = T.fixed.fixed v)
    (hEmission : ∀ v, F.emission.map (T.fixed.fixed v) = T.fixed.fixed v)
    (hPlace : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy (finalCut F p o) i row 0).reads v → (registeredFactors F p o).placement v = v)
    (hReg : ∀ᶠ i : ℕ in atTop, ∀ row v,
      (assignedVacancy (finalCut F p o) i row 0).reads v → (registeredFactors F p o).regular v = v)

local notation "I₀" =>
  @QG.Scalar.Binding.PrivateRegistered.install c j τ S T axes m F p o
    hOwn hClock hEmission packets collision R hBind hPlace hReg

private def markedAssignment : Body.Assignment (registeredFactors F p o) radiusCalibration :=
  let I := I₀
  QG.Scalar.Binding.FixedCompression.assignment (x := (finalCut F p o)) (p := radiusCalibration) (j := j) (f := (registeredFactors F p o))
    (T₀).fixed I.1

local notation "M₀" => markedAssignment T F p o R hBind hOwn hClock hEmission hPlace hReg

/-- The two copies use the binding from the installation of the very same
localized table. The row bound is chosen before that installation. -/
theorem marked_floor (hK : 1 ≤ K) (hRows : Rows c j K) {u y : completedHilbert.E}
    (hy : Graph ((completedSectors.fock c.hbar).energy.power (23/15)) u y) :
    Mixed c ((M₀).fixed (F.binding.map.symm u)) (4*K*(4/c.mass)^(23/15 : ℝ)*‖y‖) := by
  let I := I₀
  let M := M₀
  change Mixed c (M.fixed (F.binding.map.symm u)) _
  have hf : max 1024 j ≤ M.first := le_rfl
  exact floor_of_binding (F := F) (p := p) (o := o) hK hRows M I.2.1 hf (T₀).energy hy

/-- Remove the field prefix from the fixed projection using the assigned
depth-zero strips of the installed binding chains. -/
theorem marked_extract (hStrips : OnStrips (finalCut F p o) j U₀) (u : completedHilbert.E) :
    (M₀).fixed (F.binding.map.symm ((U₀).symm u)) =
      (M₀).fixed (F.binding.map.symm u) := by
  change (T₀).fixed.fixed (F.binding.map.symm ((U₀).symm u)) =
    (T₀).fixed.fixed (F.binding.map.symm u)
  have hb : F.binding.map = QG.Scalar.Binding.BindingChainAssembly.unitary (QG.Scalar.Binding.PrivateRegistered.chains T F p o) :=
    QG.Scalar.Binding.PrivateRegistered.installed T F p o hBind
  rw [hb]
  exact extract (QG.Scalar.Binding.PrivateRegistered.chains T F p o) hStrips u

/-- The fixed head bypasses the three terminal maps by the unmoved identity
in the installed completion. The residual retains their chronological order. -/
theorem marked_chronological (hK : 1 ≤ K) (hRows : Rows c j K)
    (hStrips : OnStrips (finalCut F p o) j U₀) {L : ℝ} (hL : 1 ≤ L)
    {v y : completedHilbert.E}
    (hy : Graph ((completedSectors.fock c.hbar).energy.power (23/15)) v y) :
    let u : completedHilbert.E := completedSectors.scaling L v
    let a : completedHilbert.E := F.binding.map.symm (F.placement.map.symm
      (F.regular.map.symm (F.particle.map.symm u)))
    let head : completedHilbert.E := (M₀).fixed a
    let rest : completedHilbert.E := F.emission.map.symm
      (F.occupied.map.symm (F.clockRotation.map (a-head)))
    (finalCut F p o).J.symm u = head + rest ∧ Mixed c head (4*K*(4/c.mass)^(23/15 : ℝ)*‖y‖) := by
  intro u a head rest
  have hscale : (completedSectors.fock c.hbar).energy.graphBound (23/15) u ‖y‖ := by
    simpa only [max_eq_left (inv_le_one_of_one_le₀ hL), Real.one_rpow, one_mul] using
      sharpReturn_scaling_power c completedSectors (zero_lt_one.trans_le hL)
        (by norm_num : (0:ℝ) ≤ 23/15) hy
  obtain ⟨z, hz, hb⟩ := hscale
  refine ⟨split_of_marker (F := F) (p := p) (o := o) M₀ u, ?_⟩
  have he : head = (M₀).fixed (F.binding.map.symm u) :=
    marked_extract T F p o R hBind hOwn hClock hEmission hPlace hReg hStrips u
  rw [he]
  exact (marked_floor T F p o R hBind hOwn hClock hEmission hPlace hReg hK hRows hz).mono
    (mul_le_mul_of_nonneg_left hb (by positivity [mass_pos c]))

end QG.Scalar.Integration.RegisteredHead
