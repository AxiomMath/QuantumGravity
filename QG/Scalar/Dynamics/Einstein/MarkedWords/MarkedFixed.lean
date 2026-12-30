import QG.Scalar.Integration.Experiments.RegisteredMarkedProducts

/-! The fixed head of the elementary marked binding has the mixed graph price. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Recognition Spectral
open QG.Scalar.Binding QG.Scalar.Integration
open RegisteredHead (Mixed OnStrips Rows)
open Scattering.RadialRegistration (base)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : PrivateSchedule.Schedule (elementaryInputs c).witness radiusCalibration τ}
    {T : PrivateBinding.Table S n} {O : RegisteredReserveInputs (.marked T)}
    (L : Marked.Opening O) (H : L.Bounds) (P : PrincipalFactors c)
    {axes : WeightedAxes} {m : ℕ → ℕ}
    (p : CutPlan (L.family H P).finalLaws axes m) (o : OperatingData completedHilbert)

local notation "F" => L.family H P
local notation "X" => finalCut F p o
local notation "f" => registeredFactors F p o
local notation "T₀" => PrivateRegistered.table T F p o

/-- The registered two-copy price on the same fixed projection of the
unscaled elementary argument after inverse binding. -/
theorem response_marked_fixed
    (hV : OnStrips (base c) n P.placement.map)
    (hZ : OnStrips (base c) n P.regular.map)
    {packets : Packets X} {A : CollisionData}
    (R : Canonical.RadialProduct.Data packets A f) {K : ℝ} (hK : 1 ≤ K) (rows : Rows c n K) :
    ∃ C ≥ (0 : ℝ), ∀ v y : completedHilbert.E,
      Graph ((elementaryInputs c).witness.F.energy.power (23/15)) v y →
      Mixed c (T.fixed.fixed ((PrivateBinding.bind T).map.symm v)) (C * ‖y‖) := by
  have h := L.fixed H P
  have hPlace : OnStrips X n (f).placement := hV
  have hReg : OnStrips X n (f).regular := hZ
  let C := 4 * K * (4 / c.mass) ^ (23/15 : ℝ)
  refine ⟨C, by positivity [mass_pos c], ?_⟩
  intro v y hy
  have hFixed := RegisteredHead.marked_floor T F p o R rfl (fun z => (h z).1)
    (fun z => (h z).2.1) (fun z => (h z).2.2) hPlace.eventually hReg.eventually hK rows hy
  change Mixed c ((T₀).fixed.fixed ((PrivateBinding.bind T).map.symm v)) (C * ‖y‖) at hFixed
  rw [PrivateRegistered.same_fixed T F p o] at hFixed
  exact hFixed

end QG.Scalar.Fields
