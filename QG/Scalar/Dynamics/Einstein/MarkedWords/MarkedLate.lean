import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedActive
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedInactive
import QG.Scalar.Dynamics.Einstein.MarkedWords.BankHead

/-! On the whole incoming graph, split once before the clock and then
recombine after the very same two inverse shifts. -/

noncomputable section
open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Witness Boson Recognition QG.Scalar.Microscopic
open QG.Scalar.Integration.RegisteredHead (OnStrips Mixed)
open QG.Scalar.Binding.MovingShiftGraph (HeadBand)
open QG.Scalar.Microscopic.RadialEmissionBank (completion factorUnitary)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {n : ℕ} {τ : ℝ}
    {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table S n} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (L : QG.Scalar.Integration.Marked.Opening O) (P : QG.Scalar.Integration.PrincipalFactors c)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
local notation "V" => P.placement.map
set_option quotPrecheck false in
local notation "b" => (QG.Scalar.Binding.PrivateBinding.bind T).map

set_option backward.isDefEq.respectTransparency false in
theorem response_marked_late
    (strips : OnStrips X₀ n V) (band : HeadBand X₀ (fun j v => V (O.Q j v)) r)
    (radial : ∀ j v, (EmissionBanks.depthPatch X₀ (true,j) 0).reads v → V v = v)
    (hg : QG.Scalar.Integration.CompletionGrowth (X₀).F.energy (completion L.bank))
    (hV : QG.Scalar.Integration.PowerOrderOn (X₀).F.energy (V).symm univ (23/15) 1)
    (hFixed : ∃ C ≥ (0 : ℝ), ∀ v y : completedHilbert.E,
      Graph ((X₀).F.energy.power (23/15)) v y →
      Mixed c (T.fixed.fixed ((b).symm v)) (C * ‖y‖))
    (hBank : ResponseBankSeries L.bank) :
    ∃ K ≥ (0 : ℝ), ∀ v y : completedHilbert.E, Graph ((X₀).F.energy.power (23/15)) v y →
      let u : completedHilbert.E := (b).symm ((V).symm v)
      Mixed c ((factorUnitary L.bank).symm (O.occupied.map.symm
        (PhysicalClockFactor.unitary (L.clock P) u))) (K * ‖y‖) := by
  obtain ⟨C, hC, active⟩ := response_marked_active L P band radial hBank
  obtain ⟨D, hD, inactive⟩ := response_marked_inactive L P strips band radial hg hV hFixed
    (response_marked_emission L hBank)
  refine ⟨C+D, add_nonneg hC hD, ?_⟩
  intro v y hy u
  let U : Unitary completedHilbert completedHilbert :=
    ((PhysicalClockFactor.unitary (L.clock P)).trans O.occupied.map.symm).trans
      (factorUnitary L.bank).symm
  let a : completedHilbert.E := responseClockActive (PhysicalClockFactor.blocks (L.clock P)) u
  have h := (active v y hy).add (inactive v y hy)
  change Mixed c (U a + U (u - a)) (C * ‖y‖ + D * ‖y‖) at h
  rw [← map_add, show a + (u - a) = u by abel, ← add_mul] at h
  exact h

end QG.Scalar.Fields
