import QG.Scalar.Integration.SlowRows.RegisteredSlowDiagonal
import QG.Scalar.Integration.Placement.RegisteredOccupiedFactor

/-! Correct the full slow boundary by the opposite date of its
own slab diagonal. Apply the slow slab evolution last. -/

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

def Slow (c : Constants) (W : Windows) (Ec B : ℝ) (K F : ℕ → Op completedHilbert)
    (U : Unitary completedHilbert completedHilbert) : Prop :=
  let t := -1 / c.hbar
  ∃ S C D : Unitary completedHilbert completedHilbert,
    OccupiedSum c W Ec (rareReturn_outerDyadicSlab B) K t S ∧
    OccupiedSum c W Ec (rareReturn_outerDyadicBoundaryWindow B) F t C ∧
    OccupiedSum c W Ec (rareReturn_outerDyadicBoundaryWindow B)
      (fun j => slowDiagonal c B j (F j)) (-t) D ∧
    U = (C.trans D).trans S

/-- Both families of bounded compressions act on the original
occupation carrier. Only the full boundary rows enter as inputs. -/
theorem install_slow (A : Canonical.CellRegion.Data (base c) W a m)
    (hB : 0 < B) (hStart : ∀ e ≥ A.carrierStart, B < c.mass * e ∧ (Real.log e)^3 / e ≤ 1)
    (K F : ℕ → Op completedHilbert)
    (hK : ∀ j, OccupiedBlock c W A.carrierStart (rareReturn_outerDyadicSlab B j) (K j))
    (hF : ∀ j, OccupiedBlock c W A.carrierStart (rareReturn_outerDyadicBoundaryWindow B j) (F j)) :
    ∃ Ss : FactorMap (elementaryBoundary c),
      Slow c W A.carrierStart B K F Ss.map ∧
      OuterBands c B 3 Ss.map ∧ JointOrders (base c).F Ss.map ∧
      ∀ v, Ss.map (A.active v) = A.active v ∧ Ss.map.symm (A.active v) = A.active v := by
  let t := -1 / c.hbar
  obtain ⟨hI, hi, _, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hj, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  obtain ⟨S, hS⟩ := exists_occupiedSum hI hi hK t
  obtain ⟨C, hC⟩ := exists_occupiedSum hJ hj hF t
  obtain ⟨D, hD⟩ := exists_occupiedSum hJ hj
    (fun j => (hF j).slowDiagonal_of_full hB) (-t)
  let V := (C.trans D).trans S
  have hP := occupiedProjection_sandwich_trans
    (occupiedProjection_sandwich_trans hC.sandwich hD.sandwich) hS.sandwich
  have hM (M : RadialMotion) : Function.Commute V (M.act (base c)) :=
    (hS.motion M).comp_left ((hD.motion M).comp_left (hC.motion M))
  have hInit := occupiedProjection_fixes_initial c W (hStart _ le_rfl).1 S hS.sandwich
  have hTransfer (d : ℝ) (hd : 0 < d) (v : completedHilbert.E) (hv : boundedEnergy (base c) d v) :
      boundedEnergy (base c) (3*d) (V v) ∧ boundedEnergy (base c) (3*d) (V.symm v) := by
    refine rareReturn_outer_dyadic_transfer (base c).F.energy hB S (C.trans D) hInit hS.reduces
      ?_ ?_ hd hv
    · intro w
      exact (congrArg D (hC.off w)).trans (hD.off w)
    · intro j w
      exact (hD.reduces j (C w)).trans (congrArg D (hC.reduces j w))
  obtain ⟨Ss, he, hBand, hJoint, hA⟩ := occupied_factor A hB
    (fun e h => ⟨(half_lt_self hB).trans (hStart e h).1, (hStart e h).2⟩)
    V hP hM (by norm_num : (0:ℝ) < 3) hTransfer
  exact ⟨Ss, ⟨S, C, D, hS, hC, hD, he⟩, hBand, hJoint, hA⟩

variable {K F : ℕ → Op completedHilbert}

theorem Slow.free (h : Slow c W Ec B K F U) (hB : 0 < B)
    (hK : ∀ j, decaysOnFree (base c) (K j)) (hF : ∀ j, decaysOnFree (base c) (F j)) :
    decaysOnFree (base c) (unitaryOp (H := (base c).H) U - 1) := by
  obtain ⟨S, C, D, hS, hC, hD, rfl⟩ := h
  have hd := hD.free (fun j => slowDiagonal_free c hB j _ (hF j))
  exact decaysOnFree_trans (decaysOnFree_trans (hC.free hF) hd) (hS.free hK)

theorem Slow.fieldPair (h : Slow c W Ec B K F U) (hB : 0 < B) (out : Bool)
    (hK : ∀ j, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K j))
    (hF : ∀ j, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (F j)) :
    FieldPair (base c) out U := by
  obtain ⟨S, C, D, hS, hC, hD, rfl⟩ := h
  have hd := hD.fieldPair out (fun j => slowDiagonal_field c hB j _ out (hF j))
  exact ((hC.fieldPair out hF).trans hd).trans (hS.fieldPair out hK)

end QG.Scalar.Integration.RegisteredSplitting
