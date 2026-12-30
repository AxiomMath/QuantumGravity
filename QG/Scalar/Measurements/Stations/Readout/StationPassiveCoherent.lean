import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateOccupationChart
import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Passive one-particle transformations on the complete occupation space. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness QG.Spectral QG.Scalar.Laboratory.TaggedFock
open private occupationCoefficient occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

set_option autoImplicit false

variable {ι : Type} [Fintype ι]

abbrev StationPassiveNumber (ι : Type) [Fintype ι] := StationCountRegister (ι →₀ ℕ)

abbrev stationPassiveBasis (a : ι → ℕ) : (StationPassiveNumber ι).E :=
  stationCountBasis _ (Finsupp.equivFunOnFinite.symm a)

def stationPassiveExp (z : ι → ℂ) : (StationPassiveNumber ι).E :=
  occupationExp (Finsupp.equivFunOnFinite.symm z)

theorem stationPassiveExp_total : Total (stationPassiveExp (ι := ι)) := by
  apply (totalSpan _).mpr
  have h : Set.range (stationPassiveExp (ι := ι)) = Set.range (occupationExp (I := ι)) :=
    Finsupp.equivFunOnFinite.symm.surjective.range_comp _
  rw [h]
  exact (totalSpan _).mp occupationExp_total

theorem stationPassiveExp_inner (z w : ι → ℂ) :
    ⟪stationPassiveExp z, stationPassiveExp w⟫_ℂ = Complex.exp (∑ i, conj (z i) * w i) := by
  let f : ι →₀ ℂ := Finsupp.equivFunOnFinite.symm z
  change ⟪occupationExp f, occupationExp (Finsupp.equivFunOnFinite.symm w)⟫_ℂ = _
  rw [occupationExp_inner]
  congr 1
  rw [Finset.sum_coe_sort f.support (fun i => conj (f i) * (Finsupp.equivFunOnFinite.symm w) i)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : f i = 0 := Finsupp.notMem_support_iff.mp hi
  rw [hz, map_zero, zero_mul]

theorem stationPassiveExp_entry (a : ι → ℕ) (z : ι → ℂ) :
    ⟪stationPassiveBasis a, stationPassiveExp z⟫_ℂ =
      ∏ i, occupationCoefficient (z i) (a i) := by
  unfold stationPassiveBasis
  rw [← HilbertBasis.repr_apply_apply]
  change occupationExp (Finsupp.equivFunOnFinite.symm z) (Finsupp.equivFunOnFinite.symm a) = _
  rw [occupationExp_apply, occupationProduct, Finsupp.prod_fintype]
  all_goals simp [occupationCoefficient]

def stationPassiveComplex (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  M.map Complex.ofReal

variable [DecidableEq ι]

theorem stationPassiveComplex_orthogonal (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1) :
    (stationPassiveComplex M)ᵀ * stationPassiveComplex M = 1 := by
  ext i j
  have h := congrArg (fun A : Matrix ι ι ℝ => (A i j : ℂ)) hM
  simpa only [stationPassiveComplex, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite, Complex.ofReal_one,
    Complex.ofReal_zero] using h

omit [DecidableEq ι] in
private theorem stationPassiveComplex_conj (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    (fun i => conj ((stationPassiveComplex M *ᵥ z) i)) =
      stationPassiveComplex M *ᵥ (fun i => conj (z i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, stationPassiveComplex,
    Matrix.map_apply, Complex.conj_ofReal]

/-- The coherent vectors determine a unitary for every real orthogonal transformation. -/
theorem stationPassiveExp_unitary (M : Matrix ι ι ℝ) (hM : Mᵀ * M = 1) :
    ∃ U : Unitary (StationPassiveNumber ι) (StationPassiveNumber ι), ∀ z,
      U (stationPassiveExp z) = stationPassiveExp (stationPassiveComplex M *ᵥ z) := by
  let X := stationPassiveComplex M
  have hX : Xᵀ * X = 1 := stationPassiveComplex_orthogonal M hM
  have hOnto : Function.Surjective (fun z => X *ᵥ z) := by
    intro z
    refine ⟨Xᵀ *ᵥ z, ?_⟩
    change X *ᵥ (Xᵀ *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hX, Matrix.one_mulVec]
  apply totalEquiv stationPassiveExp_total
  · apply (totalSpan _).mpr
    rw [show Set.range (fun z => stationPassiveExp (X *ᵥ z)) =
      Set.range (stationPassiveExp (ι := ι)) from
      hOnto.range_comp (stationPassiveExp (ι := ι))]
    exact (totalSpan _).mp stationPassiveExp_total
  · apply Matrix.ext
    intro z w
    rw [Matrix.gram_apply, Matrix.gram_apply, stationPassiveExp_inner, stationPassiveExp_inner]
    congr 1
    change (fun i => conj (z i)) ⬝ᵥ w = (fun i => conj ((X *ᵥ z) i)) ⬝ᵥ (X *ᵥ w)
    rw [stationPassiveComplex_conj, dotProduct_comm (stationPassiveComplex M *ᵥ _) (X *ᵥ w),
      ← Matrix.dotProduct_transpose_mulVec X (fun i => conj (z i)),
      Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]

end QG.Scalar.Measurements.Stations
