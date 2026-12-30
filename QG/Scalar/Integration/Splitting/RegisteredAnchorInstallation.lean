import QG.Scalar.Integration.Splitting.RegisteredAnchorTransfer
import QG.Scalar.Integration.Placement.RegisteredOccupiedSum
import QG.Scalar.Integration.Placement.RegisteredOccupiedFactor

/-! The occupied anchor in `sp:I:qu:occupied`. Each index of H appears once in class order
0, 1, 2, at time −1/ℏ. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Canonical.RadialDelay (Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {B Ec a : ℝ} {m : ℕ}
    {U : Unitary completedHilbert completedHilbert}

def Anchor (c : Constants) (W : Windows) (Ec : ℝ) (H : ℕ → Op completedHilbert)
    (U : Unitary completedHilbert completedHilbert) : Prop :=
  ∃ X : ℕ → Unitary completedHilbert completedHilbert,
    (∀ k < 3, OccupiedSum c W Ec (anchorInterval c k) (fun i => H (3*i+k)) (-1/c.hbar) (X k)) ∧
    U = ((X 0).trans (X 1)).trans (X 2)

/-- The support, signed motion and self-adjointness of the averaged
rows suffice to choose the factor. No global graph estimate is assumed. -/
theorem install_anchor (A : Canonical.CellRegion.Data (base c) W a m)
    (hB : 0 < B) (hStart : ∀ e ≥ A.carrierStart, B / 2 < c.mass * e ∧ (Real.log e)^3 / e ≤ 1)
    (H : ℕ → Op completedHilbert)
    (hH : ∀ j, OccupiedBlock c W A.carrierStart
      (Ioo (9/20 * (c.mass * r j)) (11/5 * (c.mass * r j))) (H j)) :
    ∃ Sa : FactorMap (elementaryBoundary c),
      Anchor c W A.carrierStart H Sa.map ∧
      OuterBands c B 125 Sa.map ∧ JointOrders (base c).F Sa.map ∧
      ∀ v, Sa.map (A.active v) = A.active v ∧ Sa.map.symm (A.active v) = A.active v := by
  have hRow (k i : ℕ) : OccupiedBlock c W A.carrierStart (anchorInterval c k i) (H (3*i+k)) :=
    hH (3*i+k)
  choose X hX using fun k => exists_occupiedSum (anchorInterval_measurable c k)
    (anchorInterval_disjoint c k) (hRow k) (-1/c.hbar)
  have hTransfer := anchor_transfer X (fun k _ => (hX k).off) (fun k _ => (hX k).reduces)
  have hP := occupiedProjection_sandwich_trans
    (occupiedProjection_sandwich_trans (hX 0).sandwich (hX 1).sandwich) (hX 2).sandwich
  let V := ((X 0).trans (X 1)).trans (X 2)
  have hM (M : RadialMotion) : Function.Commute V (M.act (base c)) :=
    ((hX 2).motion M).comp_left (((hX 1).motion M).comp_left ((hX 0).motion M))
  obtain ⟨Sa, he, hBand, hJoint, hA⟩ :=
    occupied_factor A hB hStart V hP hM (by norm_num : (0:ℝ) < 125) hTransfer
  exact ⟨Sa, ⟨X, fun k _ => hX k, he⟩, hBand, hJoint, hA⟩

variable {H : ℕ → Op completedHilbert}

theorem Anchor.free (h : Anchor c W Ec H U) (hH : ∀ j, decaysOnFree (base c) (H j)) :
    decaysOnFree (base c) (unitaryOp (H := (base c).H) U - 1) := by
  obtain ⟨X, hX, rfl⟩ := h
  have hFree (k : ℕ) (hk : k < 3) := (hX k hk).free (fun i => hH (3*i+k))
  exact decaysOnFree_trans (decaysOnFree_trans (hFree 0 (by decide)) (hFree 1 (by decide)))
    (hFree 2 (by decide))

theorem Anchor.fieldPair (h : Anchor c W Ec H U) (out : Bool)
    (hH : ∀ j, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (H j)) :
    FieldPair (base c) out U := by
  obtain ⟨X, hX, rfl⟩ := h
  have hf (k : ℕ) (hk : k < 3) := (hX k hk).fieldPair out (fun i => hH (3*i+k))
  exact ((hf 0 (by decide)).trans (hf 1 (by decide))).trans (hf 2 (by decide))

end QG.Scalar.Integration.RegisteredSplitting
