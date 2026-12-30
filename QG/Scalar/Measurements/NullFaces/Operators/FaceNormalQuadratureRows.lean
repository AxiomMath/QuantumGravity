import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryCutGraph
import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicSelectedCut

/-! A finite family of normal kernels coupled to copied quadratures. The
auxiliary inverse-half weight enters before the square sum over modes. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Witness

private theorem faceNormal_const_mul {H : Hilbert} (S : Sectors H) {d e : ℕ}
    (K : Modes d × Modes e → ℂ) (c : ℂ) (z x : H.E) :
    normal S (fun p => c * K p) z x = c * normal S K z x := by
  simp only [normal, entry, mul_assoc, integral_const_mul, tsum_mul_left]

set_option maxHeartbeats 1100000 in
/-- A bounded representative for the coupled sum has the specified matrix
element on the separate cuts and the collective norm bound on the original
combined cut. The two forms of the copied ladder share the same row costs. -/
theorem faceSelected_normalQuadrature_rows {H Y : Hilbert} {hbar : ℝ}
    {ι : Type} {u : ι → Amp} {s : Finset ι}
    (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (C : Spectrum Y)
    {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k) (hm : Measurable ω)
    (w : s → ℝ) (hw : ∀ i, 0 < w i) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    {d e : ℕ} (hde : d + e ≤ 2) (K : s → Modes d × Modes e → ℂ)
    (hK : ∀ i, AEStronglyMeasurable (K i) ((dm d).prod (dm e)))
    (hKW : ∀ i, MemLp (faceWickWeightedKernel ω (K i)) 2 ((dm d).prod (dm e)))
    (g : s → ℝ) {Fibre Green : ℝ} (hF : 0 ≤ Fibre) (hG : 0 ≤ Green)
    (hFibre : ∀ i, (∫ p, ‖faceWickWeightedKernel ω (K i) p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      Fibre ^ 2 * (g i) ^ 2)
    (hGreen : ∑ i, (1 + (Real.sqrt (w i))⁻¹) ^ 2 * (g i) ^ 2 ≤ Green ^ 2)
    (q : ℂ) :
    let b := faceAuxiliaryOccupationBasis F hu hOrtho
    let Z := fun i => faceAuxiliaryQuadratureCut b w hw D R i q
    ∃ N : Op Y,
      (∀ (x z : H.E) (v a : (faceSelectedFock F u s).E),
        (faceStepEnergy F hm).P (Iic D) x = x →
        ⟪J.pair z a, N (J.pair x v)⟫_ℂ =
          ∑ i, normal (faceFockSectors F) (K i) z x * ⟪a, Z i v⟫_ℂ) ∧
      ‖N * C.P (Iic D)‖ ≤ ‖q‖ * (Real.sqrt D + Real.sqrt (D + R)) *
        (9 * (1 + D) * (Fibre * Green)) := by
  intro b Z
  let A := fun i => faceAuxiliaryLower b w hw D i
  let B := fun i => (faceAuxiliaryLower b w hw (D + R) i).adjoint
  let m := fun i => ((1 + (Real.sqrt (w i))⁻¹ : ℝ) : ℂ)
  have hKW' (i : s) : MemLp (faceWickWeightedKernel ω (faceCubicSlice (w i) (K i))) 2
      ((dm d).prod (dm e)) := by
    convert (hKW i).const_mul (m i) using 1
    funext p
    simp only [faceWickWeightedKernel, faceCubicSlice, m]
    ring
  obtain ⟨T, hT, hNorm⟩ := faceCombinedCubic_cut_exists F hω hωPos hm J b w hw hD hR C hde K hK hKW'
  let V : Op Y := ∑ i, J.left.pull (T i) * J.right.pull (A i)
  let W : Op Y := ∑ i, J.left.pull (T i) * J.right.pull (B i)
  let a : ℂ := Complex.I * conj q
  let b' : ℂ := -Complex.I * q
  refine ⟨a • V + b' • W, ?_, ?_⟩
  · intro x z v y hx
    have hT' (i : s) : ⟪z, T i x⟫_ℂ = m i * normal (faceFockSectors F) (K i) z x :=
      (hT i z x hx).trans (faceNormal_const_mul _ _ _ _ _)
    have hZ (i : s) : ⟪y, Z i v⟫_ℂ =
        (a * m i) * ⟪y, A i v⟫_ℂ + (b' * m i) * ⟪y, B i v⟫_ℂ := by
      have hQ : q / (faceAuxiliaryLowerWeight (w i) : ℂ) = q * m i := by
        simp only [faceAuxiliaryLowerWeight, m, Complex.ofReal_inv, div_inv_eq_mul]
      have hm' : conj (m i) = m i := Complex.conj_ofReal _
      simp only [Z, faceAuxiliaryQuadratureCut, hQ, map_mul, hm', smul_apply, sub_apply,
        inner_smul_right, inner_sub_right, A, B, a, b']
      ring
    simp only [V, W, add_apply, smul_apply, sum_apply, mul_apply_eq_comp, J.second, J.first,
      inner_add_right, inner_smul_right, inner_sum, J.inner, hT', hZ, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · let M := Real.sqrt (∑ i, faceCubicSliceMass ω (w i) (K i))
    have hM : M ≤ Fibre * Green := by
      apply (Real.sqrt_le_sqrt (faceCubicSliceMass_sum_le ω w K g hFibre hGreen)).trans_eq
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hF hG)]
    have hr : 0 ≤ 9 * (1 + D) := by positivity
    have ha : ‖a‖ = ‖q‖ := by simp [a]
    have hb' : ‖b'‖ = ‖q‖ := by simp [b']
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, ha, hb']
    calc
      _ ≤ ‖q‖ * (Real.sqrt D * (9 * (1 + D) * M)) +
          ‖q‖ * (Real.sqrt (D + R) * (9 * (1 + D) * M)) :=
        add_le_add (mul_le_mul_of_nonneg_left hNorm.1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hNorm.2 (norm_nonneg _))
      _ = ‖q‖ * (Real.sqrt D + Real.sqrt (D + R)) * (9 * (1 + D) * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hr) (by positivity)

end QG.Scalar.Laboratory
