import QG.Scalar.Measurements.Stations.Recovery.FiveCodeEntries

/-! The two-erasure test on the literal five-qubit stabilizer code. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

open FiveCodeEntries

private theorem isometry_entry
    (V : Encoder) (A : Op (Register (Shares.String 5))) (l r : Bit) :
    isometry V A (ket r) l = ⟪V (ket l), A (V (ket r))⟫_ℂ := by
  rw [← register_ket_inner l]
  let T := V.toContinuousLinearMap
  change ⟪ket l, T.adjoint (A (T (ket r)))⟫_ℂ = ⟪T (ket l), A (T (ket r))⟫_ℂ
  exact T.adjoint_inner_right (ket l) (A (T (ket r)))

private theorem isometry_eq_of_entries (V : Encoder) (A : Op (Register (Shares.String 5))) (R : Op Qubit)
    (h : ∀ l r : Bit, ⟪V (ket l), A (V (ket r))⟫_ℂ = R (ket r) l) : isometry V A = R := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun Bit ℂ).toBasis.ext
  intro r
  exact PiLp.ext fun l => (isometry_entry V A l r).trans (h l r)

private theorem encoder_two_erasure (C : Encoder) (hC : ∀ l : Bit, C (ket l) = fiveCodeword l)
    (E : Mask) (hE : E.card = 2) (a b : Shares.String 5) :
    isometry C (erasureMatrix E a b) = if ∀ k ∈ E, a k = b k then (1/4:ℝ) • 1 else 0 := by
  obtain ⟨j,k,hjk,rfl⟩ := Finset.card_eq_two.mp hE
  let A := erasureMatrix {j,k} a b
  let R : Op Qubit := if ∀ x ∈ ({j,k} : Mask), a x = b x then (1/4:ℝ) • 1 else 0
  let f (l r : Bit) : ℂ := if (a j = b j ∧ a k = b k) ∧ l = r then 1/4 else 0
  have hLeft (l r : Bit) : ⟪C (ket l), A (C (ket r))⟫_ℂ = f l r := by
    have hColumns := congrArg₂ (fun u v : (Register (Shares.String 5)).E => ⟪u, A v⟫_ℂ) (hC l) (hC r)
    have hCompressed := erasure_inner_pair hjk a b l r
    with_reducible exact hColumns.trans hCompressed
  have hRight (l r : Bit) : R (ket r) l = f l r := by
    have hMatch : (∀ x ∈ ({j,k} : Mask), a x = b x) ↔ (a j = b j ∧ a k = b k) := by simp
    unfold R f
    by_cases h : a j = b j ∧ a k = b k
    · rw [ite_eq_left (hMatch.mpr h), smul_apply, one_apply_eq_self]
      change ((1/4:ℝ) • ((ket r : Qubit.E) l)) = _
      rw [register_ket_apply]
      by_cases hlr : l = r
      · rw [ite_eq_left hlr, ite_eq_left ⟨h, hlr⟩]
        norm_num [Complex.real_smul]
      · rw [ite_eq_right hlr, ite_eq_right (fun hlr' => hlr hlr'.2), smul_zero]
    · rw [ite_eq_right (fun hm => h (hMatch.mp hm)), ite_eq_right (fun hlr => h hlr.1)]
      exact rfl
  with_reducible exact isometry_eq_of_entries C A R fun l r => (hLeft l r).trans (hRight l r).symm

/-- The actual code compresses a matrix unit on either erased site pair
to one quarter of the identity on diagonal units, and to zero otherwise. -/
theorem fiveEncoder_two_erasure (E : Mask) (hE : E.card = 2) (a b : Shares.String 5) :
    isometry fiveEncoder (erasureMatrix E a b) = if ∀ k ∈ E, a k = b k then (1/4:ℝ) • 1 else 0 :=
  encoder_two_erasure fiveEncoder fiveEncoder_ket E hE a b

/-- The five-qubit witness for the station network. -/
theorem fiveCode_exists : ∃ C₅ : Encoder, FiveCode C₅ :=
  ⟨fiveEncoder, fiveEncoder_range, fiveEncoder_two_erasure⟩

end QG.Scalar.Measurements.Stations
