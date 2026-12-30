import QG.Scalar.Fields.Slices.FramedWaveEnergy

/-! The Euclidean energy and flux of the framed system are exactly the
geometric ADM energy and flux of its unframed state. -/

noncomputable section

open Matrix
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel

/-- The spatial Cholesky frame preserves the polarized full ADM energy. -/
theorem admFrameState_dot {h R : Mat3} (hR : Rᵀ * R = h⁻¹) (u v : ADMFirstOrderState) :
    admFrameState R u ⬝ᵥ admFrameState R v = admWaveEnergyPair h u v := by
  unfold dotProduct
  simp only [Fintype.sum_option, admFrameState, admWaveEnergyPair]
  have h : (∑ i : Axis, (R *ᵥ u.2.1) i * (R *ᵥ v.2.1) i) =
      admSpatialPair h⁻¹ u.2.1 v.2.1 := by
    change (R *ᵥ u.2.1) ⬝ᵥ (R *ᵥ v.2.1) = _
    rw [admSpatialPair, ← hR, ← mulVec_mulVec, dotProduct_transpose_mulVec]
    exact dotProduct_comm ..
  rw [h]
  ring

/-- The quadratic energy on the product index is the sum of the original
energies of the individual fields. -/
theorem framedWaveEnergy_eq_adm {ι : Type*} [Fintype ι]
    {h R : Mat3} (hR : Rᵀ * R = h⁻¹) (U : ι → ADMFirstOrderState) (p : Four) :
    framedWaveEnergy (fun _ : Four => fun i : ι × ADMWaveSlot => admFrameState R (U i.1) i.2) p =
      admWaveSystemEnergy h U := by
  unfold framedWaveEnergy admWaveSystemEnergy
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [pow_two, dotProduct] using admFrameState_dot hR (U i) (U i)

/-- Conjugating each principal matrix gives the geometric energy flux,
with its signed shift and normal–spatial exchange unchanged. -/
theorem framedWaveFlux_eq_adm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h R : Mat3} (hR : Rᵀ * R = h⁻¹) (N : ℝ) (V : Axis → ℝ)
    (U : ι → ADMFirstOrderState) (p : Four) (k : Axis) :
    framedWaveFlux (fun k _ => admFrameSystemPrincipal R N V (fun j => axis k j))
      (fun _ : Four => fun i : ι × ADMWaveSlot => admFrameState R (U i.1) i.2) k p =
      admWaveSystemFlux h N V U k := by
  unfold framedWaveFlux admWaveSystemFlux admWaveFlux
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have h₁ (j : ADMWaveSlot) :
      (∑ l : ι × ADMWaveSlot, admFrameSystemPrincipal R N V (fun j => axis k j) (i,j) l *
        admFrameState R (U l.1) l.2) =
      admFrameState R (admWaveSymbol h N V (fun j => axis k j) (U i)) j :=
    admFrameSystemPrincipal_intertwines hR N V (fun j => axis k j) U i j
  simp_rw [h₁]
  exact admFrameState_dot hR (U i) (admWaveSymbol h N V (fun j => axis k j) (U i))

end QG.Scalar.Fields
