import QG.Scalar.Geometry.Radial.Evolution.RadialLinearScalar
import QG.Scalar.Geometry.Radial.Evolution.RadialLinearTensorMetric
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumClosure

/-! The four uncommuted physical rate identities on a single selected
direction imply one common raw order-six remainder bound. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix
open private tensor_raw_principal_row from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumClosure
open private scalarGenerator from QG.Scalar.Geometry.Radial.Evolution.RadialLinearScalar

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- Order-zero readouts of one completed-phase rate on one stationary
direction. Tensor readouts use the physical spatial orthogonal projector. -/
structure RadialSelectedPhaseRate (r : SelectedScalarDirection A K C) (F : Phase) : Prop where
  scalar : ∀ (a : Option Axis) (N : Function3) (hN : MemLp N 2 volume),
    (∀ x, HasDerivAt (fun s => scalarGenerator r a s x) (N x) 0) →
    radialLinearWord F sc a [] (by simp) = hN.toLp N
  momentum : ∀ (N : Axis → Axis → Function3) (hN : ∀ p q, SpatialLpJets 2 6 (N p q)),
    (∀ p q x, HasDerivAt (fun s => units.kappa * (r.gen s x).momentum p q) (N p q x) 0) →
    radialTensorMomentumCLM [] (by simp) F = spatialTT.starProjection
      (spatialTensorL2 (fun x => Matrix.of fun p q => N p q x) (fun p q => (hN p q).value))
  gradient : ∀ (a : Axis) (N : Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume),
    (∀ i j x, HasDerivAt (fun s =>
      partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x) (N x i j) 0) →
    ∀ p q, radialLinearWord F (tt p q) (some a) [] (by simp) =
      (spatialTT.starProjection (spatialTensorL2 N hN)) (p,q)

def radialLinearSlot (F : Phase) (i : RadialEnergySlotSix) : RadialLinearL2 :=
  radialLinearWord F i.1.2 i.2 (List.ofFn i.1.1.2)
    (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.1.1.1.isLt)

/-- Every raw slot of the same selected direction has the assigned
principal row and a common physical Lebesgue L² price relative to X₆. -/
theorem radial_linear_raw_remainder (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (F : Phase),
      RadialSelectedPhaseRate r F → ∀ i, ∃ R : RadialLinearL2, ‖R‖ ≤ B * r.weight ∧
        ⇑(radialLinearSlot F i) =ᵐ[volume] fun x =>
          R x + ∑ k, ∑ j, radialRawPrincipalSix A r.t k x i j *
            partialD (rawRadialProfileSix r.w j) k x := by
  choose Bs hBs hS using fun a : Option Axis => radial_linear_scalar_raw_price (A := A) hK hC a
  choose Bg hBg hG using fun a : Axis => radial_linear_tensor_metric_raw_price (A := A) hK hC a
  obtain ⟨Bm, hBm, X, hX, hDeriv, hMomentum⟩ := radial_tensor_momentum_screened_price (A := A) hK hC
  let B := Bm + (∑ a, Bs a) + ∑ a, Bg a
  have hSumS : 0 ≤ ∑ a, Bs a := Finset.sum_nonneg fun a _ => hBs a
  have hSumG : 0 ≤ ∑ a, Bg a := Finset.sum_nonneg fun a _ => hBg a
  refine ⟨B, by positivity, fun r F hRate i => ?_⟩
  rcases i with ⟨⟨l,c⟩,b⟩
  have hl : (List.ofFn l.2).length ≤ 6 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt
  rcases c with ⟨p,q⟩ | ⟨⟩
  · cases b with
    | none =>
      obtain ⟨R, hR, hRow⟩ := hMomentum r (List.ofFn l.2) hl
      have hWords := radial_tensor_momentum_phase_projected_words F (fun p q => X r (p,q))
        (fun p q => hX r (p,q)) (hRate.momentum _ (fun p q => hX r (p,q)) (hDeriv r))
        (List.ofFn l.2) hl
      have hEntry := congrArg (fun s : TensorL2 => s (p,q)) hWords
      refine ⟨R (p,q), (hR _).trans (mul_le_mul_of_nonneg_right ?_ r.weight_nonneg), ?_⟩
      · dsimp only [B]; linarith
      · change ⇑(radialTensorMomentumCLM (List.ofFn l.2) hl F (p,q)) =ᵐ[volume] _
        rw [hEntry]
        exact (hRow p q).trans (.of_forall fun x => congrArg (R (p,q) x + ·)
          (tensor_raw_principal_row r l p q x).symm)
    | some a =>
      obtain ⟨R, hR, hRow⟩ := hG a r F (hRate.gradient a) l p q
      refine ⟨R, hR.trans (mul_le_mul_of_nonneg_right ?_ r.weight_nonneg), hRow⟩
      exact (Finset.single_le_sum (fun j _ => hBg j) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (add_nonneg hBm hSumS))
  · obtain ⟨R, hR, hRow⟩ := hS b r F (hRate.scalar b) l
    refine ⟨R, hR.trans (mul_le_mul_of_nonneg_right ?_ r.weight_nonneg), hRow⟩
    exact (Finset.single_le_sum (fun j _ => hBs j) (Finset.mem_univ b)).trans
      ((le_add_of_nonneg_left hBm).trans (le_add_of_nonneg_right hSumG))

end QG.Scalar.Geometry.Dirichlet
