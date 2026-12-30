import QG.Scalar.Scattering.Radial.RadialGeneratorForm
import QG.Scalar.Scattering.Radial.RadialCorePower
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellClip
import QG.Scalar.Scattering.UpperClock.Operators.UpperCellGraphCore

/-! The physical upper generator on a cell. Project the input before
testing the weak commutator so that it is needed only on this energy band.
Both the projection and the two compressions are contractions. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialDelay UpperClock

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ} {d : Design c M}

private theorem weighted_contraction {H : Hilbert} {W D : Op H} (hd : Commute W D)
    (hn : ‖D‖ ≤ 1) (v : H.E) : ‖W (D v)‖ ≤ ‖W v‖ := by
  rw [show W (D v) = D (W v) from DFunLike.congr_fun hd.eq v]
  exact (D.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)

/-- The price uses only the carrier norm and the energy-band commutator.
In particular there is no factor depending on the dimension of the frame. -/
theorem upperCellAction_clip {full : Bool} {V : CellReserve.Data x M ϑ} {X : Op x.H}
    (g : GeneratorLaw p A full) (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) {W : Op x.H} {C : ℝ}
    (hW : IsSelfAdjoint W) (hcompat : UpperClipCompatible d V F T j W)
    (hC : 0 ≤ C) (hcomm : RadialCommutator x (c.mass * M.edge (j+1)) W C)
    (u : collisionCoreSubmodule x) :
    |(⟪W u,W (upperCellAction g F hc T j u)⟫_ℂ).re| ≤ C * ‖T.op‖ * ‖W u‖^2 := by
  obtain ⟨hP,hd,hT,hw⟩ := hcompat
  let P := cellProjection x M j
  let D := compress d V F j
  let B := cellRadial (M := M) T j
  obtain ⟨n,_,_,hn⟩ := u.property
  have hcount := cellProjection_count x M j n hn
  let z : collisionCoreSubmodule x :=
    ⟨P u,n,_,cellProjection_boundedEnergy x M j u,hcount⟩
  have hz : P z = z := DFunLike.congr_fun (cellProjection_idempotent x M j) (u : x.H.E)
  let v := D z
  have hv : P v = v := compress_cell_fixed F j hz
  have hvE := cellProjection_boundedEnergy x M j v
  rw [hv] at hvE
  have hvW : P (W v) = W v :=
    (DFunLike.congr_fun hP.symm.eq v).trans (congrArg W hv)
  have hwE := cellProjection_boundedEnergy x M j (W v)
  rw [hvW] at hwE
  have hwv : W v ∈ collisionCore x :=
    ⟨n,_,hwE,hw n _ (compress_finiteCount F hc j n hcount)⟩
  let hD (w : x.H.E) (h : w ∈ collisionCore x) := compress_collisionCore F hc j h
  let hBD (w : x.H.E) (h : w ∈ collisionCore x) :=
    cellRadial_collisionCore (M := M) T j (hD w h)
  let K₁ := collisionColumn g D hD
  let K₂ := collisionColumn g (B * D) hBD
  have estimate := hcomm.anticommutator (B := B) hC g hW
    (cellRadial_skew T j (carrier_star_eq_neg T)) ((hP.mul_right hT).mul_right hP)
    (fun _ h => cellRadial_collisionCore T j h) (cellRadial_boundedEnergy T j)
    (hD z z.property) hvE hwv hwE (collisionColumn_graph g D hD z)
    (collisionColumn_graph g (B * D) hBD z)
  have hbound : ‖W v‖ ≤ ‖W u‖ := by
    have hnorm : ‖P‖ ≤ 1 :=
      IsStarProjection.norm_le _ ⟨cellProjection_idempotent x M j, cellProjection_selfAdjoint x M j⟩
    exact (weighted_contraction hd (upper_compress_norm_le_one d V F j) z).trans
      (weighted_contraction hP hnorm u)
  have htest := radial_weighted_adjoint hW hP u (upperCellAction g F hc T j z)
  rw [(cellProjection_selfAdjoint x M j).adjoint_eq, upperCellAction_inCell] at htest
  rw [← upperCellAction_project_input g F hc T (carrier_star_eq_neg T) j u z rfl, htest]
  change |(⟪W z,W ((-(1/4 : ℂ)) • D.adjoint (B (K₁ z) + K₂ z))⟫_ℂ).re| ≤ _
  rw [← map_smul D.adjoint, radial_weighted_adjoint hW hd]
  exact estimate.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (upper_cellRadial_norm_le M T j) hC) (pow_le_pow_left₀ (norm_nonneg _) hbound 2)
      (sq_nonneg _) (mul_nonneg hC (norm_nonneg _)))

/-- Propagation by the full group on an individual cell, at any signed time. -/
theorem upperFullCellGroup_clip (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ)
    {W : Op h.fullSignedRealization.H} {C : ℝ}
    (hW : IsSelfAdjoint W) (hcompat : UpperClipCompatible d V F T j W)
    (hC : 0 ≤ C)
    (hcomm : RadialCommutator h.fullSignedRealization (c.mass * M.edge (j+1)) W C)
    (s : ℝ) (v : h.fullSignedRealization.H.E) :
    ‖W ((upperFullCellGroup h F hc T j).U s v)‖ ≤ Real.exp (C * ‖T.op‖ * |s|) * ‖W v‖ := by
  obtain ⟨S,hS,hcore⟩ := upperFullCellGroup_graphCore h F hc T j
  refine radialCore_norm_le _ hS hcore W (mul_nonneg hC (norm_nonneg _)) ?_ s v
  intro u hu y hy
  rw [hy.unique (upperFullCellGroup_derivative h F hc T j ⟨u,hu⟩)]
  exact upperCellAction_clip h.fullSignedRealization_generator F hc T j hW hcompat hC hcomm ⟨u,hu⟩

end QG.Scalar.Scattering
