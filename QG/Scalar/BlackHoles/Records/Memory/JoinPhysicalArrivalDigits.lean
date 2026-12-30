import QG.Scalar.BlackHoles.Records.Memory.JoinOldMemorySections
import QG.Scalar.BlackHoles.Records.Memory.CentralSpectrumWeight

/-! Sections of the original arrival in the full installed old field code. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open private loadCoeff_zero_schmidt from QG.Scalar.BlackHoles.Records.Memory.CentralSpectrumWeight

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private def fieldBodySlice (V : Run Q r) (a : OldString Q.radiation) : Between x.H (Dits Q.load.rem) :=
  Q.load.P.toContinuousLinearMap.adjoint.comp
    ((pairWith (swapLegs Q.load.frame.divide) (V.oldReceipt.fieldCode (ket a))).adjoint.comp
      x.J.symm.toLinearIsometry.toContinuousLinearMap)

private def fieldBodyVector (V : Run Q r) (a : OldString Q.radiation) (k : Fin Q.load.rem) :
    x.H.E :=
  x.J (Q.load.frame.divide.pair (V.oldReceipt.fieldCode (ket a)) (Q.load.P (ket k)))

private theorem fieldBodySlice_entry (V : Run Q r) (a : OldString Q.radiation) (k : Fin Q.load.rem)
    (z : x.H.E) :
    ⟪ket k, fieldBodySlice V a z⟫_ℂ = ⟪fieldBodyVector V a k, z⟫_ℂ := by
  rw [fieldBodySlice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪Q.load.frame.divide.pair (V.oldReceipt.fieldCode (ket a)) (Q.load.P (ket k)),
    x.J.symm z⟫_ℂ = _
  rw [← x.J.inner_map_map, x.J.apply_symm_apply]
  rfl

/-- The source comparison is restricted to the actual full old field code
and the body range used by the load. There is no separate projection onto
the old Schmidt span of the admitted column. -/
def physicalArrivalOldDigits (V : Run Q r) (z : x.H.E) (j : Fin (D d R Q.start)) :
    (OldRegister Q.radiation).E :=
  WithLp.toLp 2 (fun a => ⟪ket j, Q.load.W (fieldBodySlice V a z)⟫_ℂ)

set_option maxHeartbeats 650000 in
private theorem fieldBodySlice_pair (V : Run Q r) (a : OldString Q.radiation)
    (u : (Dits Q.load.old).E) (w : (Dits Q.load.rem).E) :
    fieldBodySlice V a (Q.load.place (Q.load.split.pair u w)) =
      ⟪ket a, V.inverse.oldInput u⟫_ℂ • w := by
  apply eqByTotal (ket_total (Fin Q.load.rem))
  intro k
  have hu := congrArg (fun S : Iso (Dits Q.load.old) Q.load.frame.O => S u) V.oldReceipt.incoming
  change V.oldReceipt.fieldCode (V.inverse.oldInput u) = Q.load.O u at hu
  rw [fieldBodySlice_entry, fieldBodyVector, Q.load.physical, x.J.inner_map_map,
    Q.load.frame.divide.inner, ← hu, V.oldReceipt.fieldCode.inner_map_map,
    Q.load.P.inner_map_map, inner_smul_right]

set_option maxHeartbeats 1200000 in
theorem physicalArrivalOldDigits_admitted (V : Run Q r) (v : Letters.E) (j : Fin (D d R Q.start)) :
    physicalArrivalOldDigits V (Q.load.place (Q.load.ψ v)) j = admittedOldDigitVector V v j := by
  let L := Q.load
  let b := EuclideanSpace.basisFun (Fin L.old) ℂ
  let ψ := L.ψ v
  have hexpand (a : OldString Q.radiation) :
      fieldBodySlice V a (L.place ψ) =
        ∑ l : Fin L.old, ⟪ket a, V.inverse.oldInput (ket l)⟫_ℂ • schmidtSlice L.split ψ (ket l) := by
    conv_lhs => rw [schmidtSlice_reconstruct L.split b ψ]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun l _ => fieldBodySlice_pair V a (ket l) _
  apply PiLp.ext
  intro a
  have hket : ⟪ket a, admittedOldDigitVector V v j⟫_ℂ = (admittedOldDigitVector V v j).ofLp a := by
    simp only [ket, EuclideanSpace.basisFun_inner]
  rw [← hket]
  change ⟪ket j, L.W (fieldBodySlice V a (L.place ψ))⟫_ℂ = _
  simp only [hexpand, admittedOldDigitVector, map_sum, map_smul, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [loadCoeff_zero_schmidt]
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
private theorem fieldBodyVector_orthonormal (V : Run Q r) :
    Orthonormal ℂ (fun p : OldString Q.radiation × Fin Q.load.rem => fieldBodyVector V p.1 p.2) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [fieldBodyVector, fieldBodyVector, x.J.inner_map_map, Q.load.frame.divide.inner,
    V.oldReceipt.fieldCode.inner_map_map, Q.load.P.inner_map_map, ket_inner, ket_inner]
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

set_option maxHeartbeats 1250000 in
/-- Restricting to the full old code and the actual finite body grid
contracts the sum of squared digit-section errors. -/
theorem physicalArrivalOldDigits_difference_le (V : Run Q r) (u z : x.H.E) :
    ∑ j, ‖physicalArrivalOldDigits V u j - physicalArrivalOldDigits V z j‖ ^ 2 ≤ ‖u - z‖ ^ 2 := by
  let w := u - z
  have hd (j : Fin (D d R Q.start)) :
      physicalArrivalOldDigits V u j - physicalArrivalOldDigits V z j = physicalArrivalOldDigits V w j := by
    apply PiLp.ext
    intro a
    simp only [physicalArrivalOldDigits, PiLp.sub_apply, PiLp.toLp_apply, w,
      map_sub, inner_sub_right]
  calc
    _ = ∑ j : Fin (D d R Q.start), ∑ a : OldString Q.radiation,
        ‖⟪ket j, Q.load.W (fieldBodySlice V a w)⟫_ℂ‖ ^ 2 := by
      simp_rw [hd]
      simp only [physicalArrivalOldDigits, EuclideanSpace.norm_sq_eq]
    _ = ∑ a : OldString Q.radiation, ∑ k : Fin Q.load.rem, ‖⟪fieldBodyVector V a k, w⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (∑ j, ‖⟪EuclideanSpace.basisFun (Fin (D d R Q.start)) ℂ j,
        Q.load.W (fieldBodySlice V a w)⟫_ℂ‖ ^ 2) = _
      rw [OrthonormalBasis.sum_sq_norm_inner_right, Q.load.W.norm_map,
        ← (EuclideanSpace.basisFun (Fin Q.load.rem) ℂ).sum_sq_norm_inner_right]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (fieldBodySlice_entry V a k w)
    _ ≤ _ := by
      rw [← Fintype.sum_prod_type' (fun a k => ‖⟪fieldBodyVector V a k, w⟫_ℂ‖ ^ 2)]
      exact (fieldBodyVector_orthonormal V).sum_inner_products_le w

set_option maxHeartbeats 900000 in
/-- The existing graph approach pays the actual old-digit discrepancy with
the squared admission tolerance, on the entire logical unit ball. -/
theorem admittedOldDigits_physicalArrival_le (V : Run Q r) (v : Letters.E) (hv : ‖v‖ ≤ 1) :
    ∑ j, ‖admittedOldDigitVector V v j - physicalArrivalOldDigits V (arrival A i R h v) j‖ ^ 2 ≤ δ ^ 2 := by
  obtain ⟨y, _, hy⟩ := Q.load.approach v hv
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  change ‖arrival A i R h v - Q.load.place (Q.load.ψ v)‖ + ‖y‖ / c.mass ≤ δ at hy
  have hnorm : ‖Q.load.place (Q.load.ψ v) - arrival A i R h v‖ ≤ δ := by
    rw [norm_sub_rev]
    exact le_trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hm.le)) hy
  simp only [← physicalArrivalOldDigits_admitted V v]
  exact (physicalArrivalOldDigits_difference_le _ _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

end QG.Scalar.Records
