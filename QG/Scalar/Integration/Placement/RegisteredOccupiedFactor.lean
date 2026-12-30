import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion
import QG.Scalar.Integration.Placement.RegisteredOccupiedBands
import QG.Scalar.Integration.Placement.RegisteredOccupiedExcess
import QG.Scalar.Integration.Splitting.RegisteredSplittingMotion
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
import QG.Scalar.Scattering.Radial.RadialMotionProduct

/-! Choose the carrier floor before the collision fit. Support of the
two occupied actions on its exact complement to the active trial pays
for the vacuum, all joint powers, and the prescribed unchanged columns. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private vacuum_in_energy from QG.Scalar.Scattering.Radial.RadialMotionProduct
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {a B K : ℝ} {m : ℕ}

/-- The same start is valid for both occupied factors on every later
choice of windows and trial. Here B is the laboratory slab edge. -/
theorem occupied_start (c : Constants) {B : ℝ} (hB : 0 < B) :
    ∃ E₀ > (0 : ℝ), ∀ E ≥ E₀, B / 2 < c.mass * E ∧ (Real.log E)^3 / E ≤ 1 := by
  obtain ⟨E, hE, hLog⟩ := exists_occupiedCarrierStart
  refine ⟨max E (B / c.mass), hE.trans_le (le_max_left _ _), ?_⟩
  intro d hd
  have hl : B ≤ c.mass * d := (div_le_iff₀' (mass_pos c)).mp ((le_max_right _ _).trans hd)
  exact ⟨(half_lt_self hB).trans_le hl, hLog d ((le_max_left _ _).trans hd)⟩

/-- The action, carrier and energy ratio determine a factor on the
elementary boundary, with the very same operators on the fitted trial. -/
theorem occupied_factor (A : Canonical.CellRegion.Data (base c) W a m)
    (hB : 0 < B) (hStart : ∀ E ≥ A.carrierStart, B / 2 < c.mass * E ∧ (Real.log E)^3 / E ≤ 1)
    (U : Unitary completedHilbert completedHilbert)
    (hSandwich : let P := occupiedProjection c W A.carrierStart
      ∀ u, U u - u = P (U (P u) - P u))
    (hMotion : ∀ M : RadialMotion, Function.Commute U (M.act (base c)))
    (hK : 0 < K)
    (hTransfer : ∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (K * d) (U v) ∧ boundedEnergy (base c) (K * d) (U.symm v)) :
    ∃ S : FactorMap (elementaryBoundary c), S.map = U ∧
      OuterBands c B K S.map ∧ JointOrders (base c).F S.map ∧
      ∀ v, S.map (A.active v) = A.active v ∧ S.map.symm (A.active v) = A.active v := by
  have hP := occupiedProjection_project c W A.carrierStart
  have hCarrier := occupiedProjection_support c W A.carrierStart
  have hBand := occupiedCarrier_bands A.carrierStart_pos (fun E hE => (hStart E hE).2)
    le_rfl (hStart _ le_rfl).1 hP hCarrier U hSandwich hK hTransfer
  have hJ := occupiedCarrier_joint hP hCarrier U hSandwich hK hTransfer
  have hU : Preserves (base c) U :=
    ⟨(hBand.low _ (vacuum_in_energy (base c) measurableSet_Iic (half_pos hB).le)).1, hMotion⟩
  have hE : (base c).F.energy.nonnegative := (elementaryBoundary c).free.positive
  have hf := rareReturn_outer_graphControl_of_transfer (base c).F.energy hE U hK
    (fun d hd v hv => (hTransfer d hd v hv).1)
  have hi := rareReturn_outer_graphControl_of_transfer (base c).F.energy hE U.symm hK
    (fun d hd v hv => (hTransfer d hd v hv).2)
  exact ⟨⟨U, hU.equivariant, hf, hi⟩, rfl, hBand, hJ, occupiedProjection_fixes_active A U hSandwich⟩

end QG.Scalar.Integration.RegisteredSplitting
