import QG.Scalar.Measurements.Stations.Recovery.OuterCodeMatrix

/-! Uniform superpositions on the auxiliary binary coordinates. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

/-- The linear isometry obtained from orthonormal columns in an output
register. -/
def registerColumnIsometry {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → (Register κ).E) (hu : Orthonormal ℂ u) : Iso (Register ι) (Register κ) := by
  let basis := EuclideanSpace.basisFun ι ℂ
  let T := basis.toBasis.constr ℂ u
  have hT : T ∘ (basis.toBasis : ι → (Register ι).E) = u := by
    funext i
    exact basis.toBasis.constr_basis ℂ u i
  exact T.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal (hT.symm ▸ hu)

theorem registerColumnIsometry_ket {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι → (Register κ).E) (hu : Orthonormal ℂ u) (i : ι) :
    registerColumnIsometry u hu (ket i) = u i :=
  (EuclideanSpace.basisFun ι ℂ).toBasis.constr_basis ℂ u i

def outerInputPair {k d : ℕ} (u : Shares.String k) (v : BinaryWord d) : OuterInput k d :=
  Sum.elim (binaryOfBit ∘ u) v

def outerPosition {s k d : ℕ} (A : OuterMatrix s k d) (u : Shares.String k) (v : BinaryWord d) :
    Shares.String s := bitOfBinary ∘ outerImage A (outerInputPair u v)

theorem outerPosition_eq_iff {s k d : ℕ} {A : OuterMatrix s k d} (hA : OuterMatrixGood A)
    (u t : Shares.String k) (v w : BinaryWord d) :
    outerPosition A u v = outerPosition A t w ↔ u = t ∧ v = w := by
  constructor
  · intro h
    have hImage : outerImage A (outerInputPair u v) = outerImage A (outerInputPair t w) :=
      congrArg (fun x : Shares.String s => binaryOfBit ∘ x) h
    have hPair := outerImage_injective hA hImage
    exact ⟨funext fun j => congrFun hPair (Sum.inl j), funext fun j => congrFun hPair (Sum.inr j)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def outerAmplitude (d : ℕ) : ℂ := (((Real.sqrt (Fintype.card (BinaryWord d)))⁻¹ : ℝ) : ℂ)

def outerColumn {s k d : ℕ} (A : OuterMatrix s k d) (u : Shares.String k) : (Register (Shares.String s)).E :=
  outerAmplitude d • ∑ v : BinaryWord d, ket (outerPosition A u v)

private theorem outerAmplitude_norm (d : ℕ) :
    (starRingEnd ℂ) (outerAmplitude d) * (outerAmplitude d * (Fintype.card (BinaryWord d) : ℂ)) = 1 := by
  have hD : (0 : ℝ) < Fintype.card (BinaryWord d) := by exact_mod_cast Fintype.card_pos
  have hSq := Real.sq_sqrt hD.le
  have hR : (Real.sqrt (Fintype.card (BinaryWord d)))⁻¹ *
      ((Real.sqrt (Fintype.card (BinaryWord d)))⁻¹ * (Fintype.card (BinaryWord d) : ℝ)) = 1 := by
    field_simp [ne_of_gt (Real.sqrt_pos.2 hD)]
    nlinarith
  rw [outerAmplitude, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hR

private theorem outer_ket_gram {s k d : ℕ} {A : OuterMatrix s k d} (hA : OuterMatrixGood A)
    (u t : Shares.String k) (v w : BinaryWord d) :
    ⟪ket (outerPosition A u v), ket (outerPosition A t w)⟫_ℂ =
      if u = t ∧ v = w then 1 else 0 := by
  classical
  rw [register_ket_inner, register_ket_apply]
  exact ite_congr (outerPosition_eq_iff hA u t v w).eq (fun _ => rfl) (fun _ => rfl)

theorem outerColumn_orthonormal {s k d : ℕ} {A : OuterMatrix s k d} (hA : OuterMatrixGood A) :
    Orthonormal ℂ (outerColumn A) := by
  classical
  rw [orthonormal_iff_ite]
  intro u t
  have hGram : (∑ v : BinaryWord d, ∑ w : BinaryWord d,
      ⟪ket (outerPosition A u v), ket (outerPosition A t w)⟫_ℂ) =
        if u = t then (Fintype.card (BinaryWord d) : ℂ) else 0 := by
    calc
      _ = ∑ v : BinaryWord d, ∑ w : BinaryWord d, if u = t ∧ v = w then (1:ℂ) else 0 :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => outer_ket_gram hA u t v w
      _ = _ := by by_cases h : u = t <;> simp [h]
  simp only [outerColumn, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  rw [← Finset.mul_sum, Finset.sum_comm, hGram]
  split
  · rw [mul_left_comm]
    exact outerAmplitude_norm d
  · simp

def outerEncoder {s k d : ℕ} (A : OuterMatrix s k d) (hA : OuterMatrixGood A) :
    Iso (Register (Shares.String k)) (Register (Shares.String s)) :=
  registerColumnIsometry (outerColumn A) (outerColumn_orthonormal hA)

theorem outerEncoder_ket {s k d : ℕ} (A : OuterMatrix s k d) (hA : OuterMatrixGood A)
    (u : Shares.String k) : outerEncoder A hA (ket u) = outerColumn A u :=
  registerColumnIsometry_ket (outerColumn A) (outerColumn_orthonormal hA) u

end QG.Scalar.Measurements.Stations
