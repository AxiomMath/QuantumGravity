import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicTensorBound
import QG.Scalar.Measurements.NullFaces.Operators.FaceCutWickKernel
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryLowering

/-! Combined-cut bounds for the normal-ordered replacement with two system
slots and one copied auxiliary slot. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Witness

variable {H K Y : Hilbert} {ι : Type} [Fintype ι] {hbar : ℝ}

def faceCubicSlice {d e : ℕ} (w : ℝ) (L : Modes d × Modes e → ℂ) :
    Modes d × Modes e → ℂ :=
  fun p => ((1 + (Real.sqrt w)⁻¹ : ℝ) : ℂ) * L p

def faceCubicSliceMass {d e : ℕ} (ω : Space3 → ℝ) (w : ℝ) (L : Modes d × Modes e → ℂ) : ℝ :=
  ∫ p, ‖faceWickWeightedKernel ω (faceCubicSlice w L) p‖ ^ 2 ∂(dm d).prod (dm e)

private theorem faceCubicSliceMass_eq {d e : ℕ} (ω : Space3 → ℝ) (w : ℝ)
    (L : Modes d × Modes e → ℂ) :
    faceCubicSliceMass ω w L =
      (1 + (Real.sqrt w)⁻¹) ^ 2 * ∫ p, ‖faceWickWeightedKernel ω L p‖ ^ 2 ∂(dm d).prod (dm e) := by
  have h : 0 ≤ 1 + (Real.sqrt w)⁻¹ := by positivity
  unfold faceCubicSliceMass
  calc
    _ = ∫ p, (1 + (Real.sqrt w)⁻¹) ^ 2 * ‖faceWickWeightedKernel ω L p‖ ^ 2
        ∂(dm d).prod (dm e) := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        dsimp only
        rw [show faceWickWeightedKernel ω (faceCubicSlice w L) p =
              ((1 + (Real.sqrt w)⁻¹ : ℝ) : ℂ) * faceWickWeightedKernel ω L p by
            simp only [faceWickWeightedKernel, faceCubicSlice]
            ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg h, mul_pow]
    _ = _ := integral_const_mul _ _

/-- A bounded normal-ordered representative for each auxiliary ordering.
The measures of the system slots are Lebesgue in momentum and counting in
spin. The auxiliary slot is counting measure over the selected family. -/
theorem faceCombinedCubic_cut_exists (F : Fock H hbar) {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k) (hm : Measurable ω)
    (J : Split H K Y) (b : HilbertBasis (ι → ℕ) ℂ K.E)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (C : Spectrum Y) {d e : ℕ} (hde : d + e ≤ 2) (L : ι → Modes d × Modes e → ℂ)
    (hL : ∀ i, AEStronglyMeasurable (L i) ((dm d).prod (dm e)))
    (hLW : ∀ i, MemLp (faceWickWeightedKernel ω (faceCubicSlice (w i) (L i))) 2
      ((dm d).prod (dm e))) :
    ∃ T : ι → Op H,
      (∀ i v x, (faceStepEnergy F hm).P (Iic D) x = x →
        ⟪v,T i x⟫_ℂ = Removal.form (faceFockSectors F) (fun _ p => faceCubicSlice (w i) (L i) p.1) v x) ∧
      let P := C.P (Iic D)
      let A := fun i => faceAuxiliaryLower b w hw D i
      let B := fun i => (faceAuxiliaryLower b w hw (D + R) i).adjoint
      let mass := Real.sqrt (∑ i, faceCubicSliceMass ω (w i) (L i))
      ‖(∑ i, J.left.pull (T i) * J.right.pull (A i)) * P‖ ≤ Real.sqrt D * (9 * (1 + D) * mass) ∧
      ‖(∑ i, J.left.pull (T i) * J.right.pull (B i)) * P‖ ≤
        Real.sqrt (D + R) * (9 * (1 + D) * mass) := by
  have hex (i : ι) := faceWickKernel_cut_exists F hω hωPos hm hD hde (faceCubicSlice (w i) (L i))
    ((hL i).const_mul _) (hLW i)
  choose T hT hForm using hex
  refine ⟨T, hForm, ?_⟩
  dsimp only
  let P := C.P (Iic D)
  let c : ℝ := 9 * (1 + D)
  let M := fun i => faceCubicSliceMass ω (w i) (L i)
  let costs := fun i => c * Real.sqrt (M i)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hMass (i : ι) : 0 ≤ M i := integral_nonneg (fun _ => sq_nonneg _)
  have hs : Real.sqrt (∑ i, (costs i) ^ 2) = c * Real.sqrt (∑ i, M i) := by
    simp only [costs, mul_pow, Real.sq_sqrt (hMass _), ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hP : ‖P‖ ≤ 1 := by
    change ‖C.P (Iic D)‖ ≤ 1
    rw [← boundedInd C measurableSet_Iic]
    apply boundedNorm C (indBB measurableSet_Iic) zero_le_one
    intro x
    by_cases hx : x ∈ Iic D <;> simp [ind, hx]
  have hRestrict (S : Op Y) : ‖S * P‖ ≤ ‖S‖ :=
    (norm_mul_le _ _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (norm_nonneg S))
  have hT' (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) : ‖T i‖ ≤ costs i := hT i
  constructor
  · apply (hRestrict _).trans
    rw [← hs]
    exact faceCubicTensor_lowering_bound J Finset.univ T (faceAuxiliaryLower b w hw D) costs hT'
      (Real.sqrt_nonneg _) (fun v => by
        rw [Real.sq_sqrt hD]
        exact faceAuxiliaryLower_column_bound b w hw hD v)
  · apply (hRestrict _).trans
    rw [← hs]
    exact faceCubicTensor_creation_bound J Finset.univ T (faceAuxiliaryLower b w hw (D + R)) costs hT'
      (Real.sqrt_nonneg _) (fun v => by
        rw [Real.sq_sqrt (add_nonneg hD hR)]
        exact faceAuxiliaryLower_column_bound b w hw (add_nonneg hD hR) v)

/-- Summing the weighted Hilbert–Schmidt fibre bound over a finite family.
The input costs are the energies of the Green-pairing rows before the
auxiliary slot weight is applied. -/
theorem faceCubicSliceMass_sum_le {d e : ℕ} (ω : Space3 → ℝ) (w : ι → ℝ)
    (L : ι → Modes d × Modes e → ℂ) (g : ι → ℝ) {Fibre Green : ℝ}
    (hFibre : ∀ i, (∫ p, ‖faceWickWeightedKernel ω (L i) p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      Fibre ^ 2 * (g i) ^ 2)
    (hGreen : ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * (g i) ^ 2 ≤ Green ^ 2) :
    ∑ i, faceCubicSliceMass ω (w i) (L i) ≤ Fibre ^ 2 * Green ^ 2 := by
  calc
    _ ≤ ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * (Fibre ^ 2 * (g i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [faceCubicSliceMass_eq]
      exact mul_le_mul_of_nonneg_left (hFibre i) (sq_nonneg _)
    _ = Fibre ^ 2 * ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * (g i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hGreen (sq_nonneg _)

end QG.Scalar.Laboratory
