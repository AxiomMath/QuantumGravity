import QG.Scalar.Measurements.Stations.Recovery.OuterCodeColumns

/-! The image and sign tests give zero compression for every small Pauli word. -/

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

private theorem binaryPairing_add_right {s : ℕ} (z x y : BinaryWord s) :
    binaryPairing z (x+y) = binaryPairing z x + binaryPairing z y := by
  simp only [binaryPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem outer_phase_sum {s k d : ℕ} (A : OuterMatrix s k d) (z : BinaryWord s)
    (hz : outerSyndrome A z ≠ 0) (u : Shares.String k) :
    (∑ v : BinaryWord d, binaryCharacter (binaryPairing z (outerImage A (outerInputPair u v)))) = 0 := by
  classical
  have hPivot : ∃ j, outerSyndrome A z j = 1 := by
    by_contra! h
    exact hz (funext fun j => (binary_zero_or_one (outerSyndrome A z j)).resolve_right (h j))
  obtain ⟨j, hj⟩ := hPivot
  let shift : BinaryWord d := Pi.single j 1
  let g (v : BinaryWord d) := binaryCharacter (binaryPairing z (outerImage A (outerInputPair u v)))
  have hShift (v : BinaryWord d) : outerInputPair u (v+shift) =
      outerInputPair u v + Pi.single (Sum.inr j) 1 := by
    funext l
    cases l with
    | inl l => simp [outerInputPair]
    | inr l => by_cases h : l = j <;> simp [outerInputPair, shift, h]
  have hSingle : binaryPairing z (outerImage A (Pi.single (Sum.inr j) 1)) = outerSyndrome A z j := by
    rw [outerImage, Matrix.mulVec_single_one]
    rfl
  have hFlip (v : BinaryWord d) : g (v+shift) = -g v := by
    have hImage : outerImage A (outerInputPair u (v+shift)) =
        outerImage A (outerInputPair u v) + outerImage A (Pi.single (Sum.inr j) 1) := by
      rw [hShift, outerImage, Matrix.mulVec_add]
      rfl
    dsimp only [g]
    rw [hImage, binaryPairing_add_right, hSingle, hj, binaryCharacter_add, binaryCharacter_one, mul_neg_one]
  have hSum := Fintype.sum_equiv (Equiv.addRight shift) (fun v => -g v) g (fun v => (hFlip v).symm)
  rw [Finset.sum_neg_distrib] at hSum
  exact CharZero.neg_eq_self_iff.mp hSum

private theorem outer_pauli_ket {s k d : ℕ} (A : OuterMatrix s k d) (p : Fin s → Fin 4)
    (u t : Shares.String k) (v w : BinaryWord d) :
    ⟪ket (outerPosition A u v), operator p (ket (outerPosition A t w))⟫_ℂ =
      ((∏ j, pauliConstant (p j)) * binaryCharacter (binaryPairing (pauliZ ∘ p)
        (outerImage A (outerInputPair u v)))) *
          (if outerImage A (outerInputPair u v) + pauliX ∘ p = outerImage A (outerInputPair t w)
            then 1 else 0) := by
  classical
  rw [register_ket_inner, pauli_operator_binary, register_ket_apply]
  have h :
      (bitOfBinary ∘ ((binaryOfBit ∘ outerPosition A u v) + pauliX ∘ p) = outerPosition A t w) ↔
        (outerImage A (outerInputPair u v) + pauliX ∘ p = outerImage A (outerInputPair t w)) := Iff.rfl
  by_cases he : outerImage A (outerInputPair u v) + pauliX ∘ p = outerImage A (outerInputPair t w)
  · rw [ite_eq_left (h.mpr he), ite_eq_left he]
    rfl
  · rw [ite_eq_right (fun hh => he (h.mp hh)), ite_eq_right he]
    rfl

private theorem outer_pauli_sum_zero {s k d : ℕ} {A : OuterMatrix s k d} (hA : OuterMatrixGood A)
    (p : Fin s → Fin 4) (u t : Shares.String k) (hpos : 0 < (Finset.univ.filter fun j => p j ≠ 0).card)
    (hsmall : (Finset.univ.filter fun j => p j ≠ 0).card ≤ s/40) :
    (∑ v : BinaryWord d, ∑ w : BinaryWord d,
      ⟪ket (outerPosition A u v), operator p (ket (outerPosition A t w))⟫_ℂ) = 0 := by
  classical
  let X : BinaryWord s := pauliX ∘ p
  let Z : BinaryWord s := pauliZ ∘ p
  let G : ℂ := ∏ j, pauliConstant (p j)
  obtain ⟨hx, hz, hn⟩ := pauli_label_weights p
  by_cases hX : X = 0
  · have hZ : Z ≠ 0 := (hn hpos).resolve_left (not_not_intro hX)
    have hSign := hA.signs Z hZ (hz.trans hsmall)
    have hRow (v : BinaryWord d) : (∑ w : BinaryWord d,
        ⟪ket (outerPosition A u v), operator p (ket (outerPosition A t w))⟫_ℂ) =
          if u = t then G * binaryCharacter (binaryPairing Z (outerImage A (outerInputPair u v))) else 0 := by
      calc
        _ = ∑ w : BinaryWord d, (G * binaryCharacter (binaryPairing Z (outerImage A (outerInputPair u v)))) *
            (if u = t ∧ v = w then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro w _
          rw [outer_pauli_ket]
          change _ * (if outerImage A (outerInputPair u v) + X = outerImage A (outerInputPair t w)
            then 1 else 0) = _
          rw [hX, add_zero]
          have h : outerImage A (outerInputPair u v) = outerImage A (outerInputPair t w) ↔
              u = t ∧ v = w := outerPosition_eq_iff hA u t v w
          by_cases he : u = t ∧ v = w
          · rw [ite_eq_left (h.mpr he), ite_eq_left he]
          · rw [ite_eq_right (fun hh => he (h.mp hh)), ite_eq_right he]
        _ = _ := by by_cases h : u = t <;> simp [h]
    calc
      _ = ∑ v : BinaryWord d, if u = t then G * binaryCharacter (binaryPairing Z
          (outerImage A (outerInputPair u v))) else 0 := Finset.sum_congr rfl fun v _ => hRow v
      _ = 0 := by
        by_cases hu : u = t
        · simp only [ite_eq_left hu, ← Finset.mul_sum, outer_phase_sum A Z hSign u, mul_zero]
        · simp [hu]
  · refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
    rw [outer_pauli_ket]
    have he : ¬(outerImage A (outerInputPair u v) + X = outerImage A (outerInputPair t w)) := by
      intro he
      have hDifference : X = outerImage A (outerInputPair t w - outerInputPair u v) := by
        rw [outerImage, Matrix.mulVec_sub]
        change X = outerImage A (outerInputPair t w) - outerImage A (outerInputPair u v)
        exact eq_sub_iff_add_eq.mpr (by rwa [add_comm])
      have hInput : outerInputPair t w - outerInputPair u v ≠ 0 := by
        intro hZero
        apply hX
        rw [hDifference, hZero, outerImage, Matrix.mulVec_zero]
      have hLarge := hA.image _ hInput
      rw [← hDifference] at hLarge
      exact (not_lt_of_ge (hx.trans hsmall)) hLarge
    rw [ite_eq_right he, mul_zero]

private theorem outerColumn_pauli_zero {s k d : ℕ} {A : OuterMatrix s k d} (hA : OuterMatrixGood A)
    (p : Fin s → Fin 4) (u t : Shares.String k) (hpos : 0 < (Finset.univ.filter fun j => p j ≠ 0).card)
    (hsmall : (Finset.univ.filter fun j => p j ≠ 0).card ≤ s/40) :
    ⟪outerColumn A u, operator p (outerColumn A t)⟫_ℂ = 0 := by
  simp only [outerColumn, map_smul, inner_smul_left, inner_smul_right, map_sum, inner_sum, sum_inner]
  rw [← Finset.mul_sum, Finset.sum_comm, outer_pauli_sum_zero hA p u t hpos hsmall, mul_zero, mul_zero]

private theorem register_compression_zero {ι κ : Type} [Fintype ι] [Fintype κ]
    (V : Iso (Register ι) (Register κ)) (A : Op (Register κ))
    (h : ∀ l r : ι, ⟪V (ket l), A (V (ket r))⟫_ℂ = 0) : isometry V A = 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
  intro r
  apply PiLp.ext
  intro l
  change isometry V A (ket r) l = 0
  rw [← register_ket_inner l]
  let T := V.toContinuousLinearMap
  change ⟪ket l, T.adjoint (A (T (ket r)))⟫_ℂ = 0
  exact (T.adjoint_inner_right (ket l) (A (T (ket r)))).trans (h l r)

/-- The uniform auxiliary superposition suppresses each nonzero small
Pauli word on the entire logical subspace. -/
theorem outerEncoder_distance {s k d : ℕ} (A : OuterMatrix s k d) (hA : OuterMatrixGood A)
    (p : Fin s → Fin 4) (hpos : 0 < (Finset.univ.filter fun j => p j ≠ 0).card)
    (hsmall : (Finset.univ.filter fun j => p j ≠ 0).card ≤ s/40) :
    isometry (outerEncoder A hA) (operator p) = 0 := by
  refine register_compression_zero (outerEncoder A hA) (operator p) fun l r => ?_
  calc
    _ = ⟪outerColumn A l, operator p (outerColumn A r)⟫_ℂ :=
      congrArg₂ (fun u v : (Register (Shares.String s)).E => ⟪u, operator p v⟫_ℂ)
        (outerEncoder_ket A hA l) (outerEncoder_ket A hA r)
    _ = 0 := outerColumn_pauli_zero hA p l r hpos hsmall

end QG.Scalar.Measurements.Stations
