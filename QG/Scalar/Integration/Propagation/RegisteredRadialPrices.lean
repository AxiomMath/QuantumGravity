import QG.Scalar.Integration.Propagation.RegisteredUniformClipGraph
import QG.Scalar.Integration.Propagation.RegisteredUniformInsertion
import QG.Scalar.Integration.Propagation.RegisteredUniformPrice
import QG.Scalar.Integration.Propagation.RegisteredUniformSwap
import QG.Scalar.Scattering.Radial.RadialSelection

/-! The prefix through the fitted comparison and lower wave operator
is fixed. The remaining two unitary factors have joint graph prices
uniform over every continuation of that same fit. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Boson Scattering QG.Scalar.Measurements.Laboratory
open Scattering.RadialRegistration (base)
open private swap_eq_inverse from QG.Scalar.Scattering.UpperClock.Operators.CellSwapPowers

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)

local notation "X" => S.core.fullSignedRealization
local notation "V" => physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve
local notation "Data₀" => Canonical.UpperClock.Data S.design V
local notation "π₀" => completedSectors.fock c.hbar

private theorem backwards (U : Data₀) :
    (U.insert.run 1).symm = U.insert.run (-1) := by
  ext v
  apply (U.insert.run 1).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← U.insert.group,
    show (1 : ℝ) + (-1) = 0 by norm_num, U.insert.zero]

variable (ordinary : OrdinaryBandReserve (packets (base c)) A)
    (frozen : UpperFrozenReserve (packets (base c)) A)

include ordinary frozen

/-- Both signs are bounded at their actual signed times. -/
theorem upper_insertion_price (s : ℝ) :
    ∃ P : JointPrice, ∀ U : Data₀, P.Controls c (U.insert.run s) := by
  apply uniform_joint_price (c := c) (fun U : Data₀ => U.insert.run s) 66
  intro r
  obtain ⟨C, hC, all⟩ := exists_uniformUpperInsertion S.core ordinary frozen S.design V s r
  obtain ⟨B, hB, graphs⟩ := upper_graphs_of_cell_clip_uniform X S.mesh r C hC
  refine ⟨B, hB, ?_⟩
  intro U
  obtain ⟨cell, below, clip⟩ := all U
  exact graphs (U.insert.run s) cell below clip

private theorem upper_prices :
    ∃ P Q : JointPrice, ∀ U : Data₀, let T := U.frame.swap.trans (U.insert.run 1)
      P.Controls c T ∧ Q.Controls c T.symm := by
  have swap : ∃ P : JointPrice, ∀ U : Data₀, P.Controls c U.frame.swap := by
    apply uniform_joint_price (c := c) (fun U : Data₀ => U.frame.swap) 12
    intro r
    obtain ⟨B, hB, bound⟩ := uniform_swap_graphs X S.mesh r
    exact ⟨B, hB, fun U => (bound U).2⟩
  obtain ⟨R, hR⟩ := swap
  obtain ⟨P, hP⟩ := upper_insertion_price S ordinary frozen 1
  obtain ⟨Q, hQ⟩ := upper_insertion_price S ordinary frozen (-1)
  refine ⟨R.trans P, Q.trans R, fun U => ⟨(hR U).trans (hP U), ?_⟩⟩
  change (Q.trans R).Controls c ((U.insert.run 1).symm.trans U.frame.swap.symm)
  rw [backwards S U, swap_eq_inverse U.frame]
  exact (hQ U).trans (hR U)

/-- Cancel the two upper factors in a graph bound for the common
comparison. The resulting graph bound refers only to S. -/
private theorem fixed_orders (ext : ∃ U : Data₀, U.fit = S.fit) :
    let pulse := (delayCanonicalPulse S.core.fullSignedPackets A S.design (trialPhysicalLogCutoff c)).apply
    JointOrders (X).F ((pulse.trans S.fit.map).trans S.low.apply) := by
  intro pulse
  obtain ⟨U, fit⟩ := ext
  have full : JointOrders (X).F (Canonical.RadialProduct.comparison S.low U) :=
    ⟨(S.bounds U fit).graphs.2.2.1, (S.bounds U fit).graphs.2.2.2⟩
  have swap : JointOrders (X).F U.frame.swap :=
    ⟨(swap_graphs U).2.2.1, (swap_graphs U).2.2.2⟩
  have insert : JointOrders (X).F (U.insert.run 1) := by
    have h := upperInsertion_graphs S.core ordinary frozen U
    refine ⟨(h 1).2, ?_⟩
    rw [backwards S U]
    exact (h (-1)).2
  have eq : (Canonical.RadialProduct.comparison S.low U).trans
      (U.frame.swap.trans (U.insert.run 1)).symm = (pulse.trans S.fit.map).trans S.low.apply := by
    apply LinearIsometryEquiv.ext
    intro v
    change U.frame.swap.symm ((U.insert.run 1).symm
      (U.insert.run 1 (U.frame.swap (S.low.apply (U.fit.map (pulse v)))))) =
        S.low.apply (S.fit.map (pulse v))
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, fit]
  rw [← eq]
  exact full.compose (swap.compose insert).inverse

/-- Prices on the actual regular and radial product in both directions.
The chosen extension may depend on the laboratory exchange, the opening,
the whole final map, the stopped map and all their signed continuations. -/
theorem regular_radial_prices (ext : ∃ U : Data₀, U.fit = S.fit)
    {Z : Unitary completedHilbert completedHilbert} (hZ : JointOrders π₀ Z) :
    ∃ P Q : JointPrice, ∀ (U : Data₀) (hU : U.fit = S.fit),
      let Y := Z.trans (RadialRegistration.factor S.core (S.bounds U hU)).map
      P.Controls c Y ∧ Q.Controls c Y.symm := by
  let pulse := (delayCanonicalPulse S.core.fullSignedPackets A S.design (trialPhysicalLogCutoff c)).apply
  let B := Z.trans ((pulse.trans S.fit.map).trans S.low.apply)
  have hB : JointOrders π₀ B := hZ.compose (fixed_orders S ordinary frozen ext)
  obtain ⟨P, Q, hP, hQ⟩ := JointPrice.exists_of_jointOrders hB
  obtain ⟨P', Q', upper⟩ := upper_prices S ordinary frozen
  refine ⟨P.trans P', Q'.trans Q, ?_⟩
  intro U hU Y
  let T := U.frame.swap.trans (U.insert.run 1)
  have eq : Y = B.trans T := by
    apply LinearIsometryEquiv.ext
    intro v
    exact congrArg (fun H : Canonical.UpperClock.Fit S.design V =>
      T (S.low.apply (H.map (pulse (Z v))))) hU
  rw [eq]
  exact ⟨hP.trans (upper U).1, (upper U).2.trans hQ⟩

end QG.Scalar.Integration.RegisteredContinuation
