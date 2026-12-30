import QG.Scalar.Fields.Reconstruction.WaveCutDerivativeTail

/-! Uniform control of the omitted forcing by the first two spatial
derivatives of each projected state. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel

/-- The differential expression evaluated on a spatial state and its
coordinate derivatives in the ordinary Lebesgue L² space. -/
def waveSpatialCore {ι : Type*} [Fintype ι]
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) (du : Axis → ι → WaveFourierL2) (i : ι) : WaveFourierL2 :=
  (∑ k, ∑ j, waveCoefficientMul (A k i j) (du k j)) + ∑ j, waveCoefficientMul (B i j) (u j)

theorem waveCutCore_eq_spatial {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) :
    waveCutCore n A B u = waveSpatialCore A B (waveProject n u) (waveProjectDerivative n · u) := by
  funext i
  rw [waveCutCore_apply]
  rfl

theorem waveSpatialCore_norm {ι : Type*} [Fintype ι]
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) (du : Axis → ι → WaveFourierL2) (i : ι)
    {M N U V : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : ∀ k j, ‖A k i j‖ ≤ M) (hB : ∀ j, ‖B i j‖ ≤ N)
    (hu : ∀ j, ‖u j‖ ≤ U) (hd : ∀ k j, ‖du k j‖ ≤ V) :
    ‖waveSpatialCore A B u du i‖ ≤ Fintype.card ι * (3 * M * V + N * U) := by
  unfold waveSpatialCore
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (∑ _k : Axis, ∑ _j : ι, M * V) + ∑ _j : ι, N * U := by
      apply add_le_add
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        exact (waveCoefficientMul_norm _ _).trans
          (mul_le_mul (hA k j) (hd k j) (norm_nonneg _) hM)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (waveCoefficientMul_norm _ _).trans
          (mul_le_mul (hB j) (hu j) (norm_nonneg _) hN)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- If the state lies below the smaller cutoff, differentiating its
unprojected right-hand side at any larger cutoff has a uniform bound. -/
theorem waveCut_residualDerivative_norm {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    (j : Axis) (A A' : Axis → ι → ι → WaveCoefficient) (B B' : ι → ι → WaveCoefficient)
    (a : Axis → ι → ι → Space3 → ℂ) (b : ι → ι → Space3 → ℂ)
    (hA : ∀ k i l, Differentiable ℝ (a k i l)) (hB : ∀ i l, Differentiable ℝ (b i l))
    (ha : ∀ k i l, ⇑(A k i l) =ᵐ[volume] a k i l)
    (hb : ∀ i l, ⇑(B i l) =ᵐ[volume] b i l)
    (ha' : ∀ k i l, ⇑(A' k i l) =ᵐ[volume] fun x => fderiv ℝ (a k i l) x (axis j))
    (hb' : ∀ i l, ⇑(B' i l) =ᵐ[volume] fun x => fderiv ℝ (b i l) x (axis j))
    (u f : ι → WaveFourierL2) (hu : waveProject n u = u) {M N U V W S : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hAc : ∀ k i l, ‖A k i l‖ ≤ M) (hBc : ∀ i l, ‖B i l‖ ≤ N)
    (hAc' : ∀ k i l, ‖A' k i l‖ ≤ M) (hBc' : ∀ i l, ‖B' i l‖ ≤ N)
    (hu₀ : ∀ i, ‖u i‖ ≤ U) (hu₁ : ∀ k i, ‖waveProjectDerivative n k u i‖ ≤ V)
    (hu₂ : ∀ k i, ‖waveProjectDerivative n k (waveProjectDerivative n j u) i‖ ≤ W)
    (hf : ∀ i, ‖waveProjectDerivative m j f i‖ ≤ S) (i : ι) :
    ‖waveProjectDerivative m j (waveCutCore n A B u + f) i‖ ≤
      Fintype.card ι * (3 * M * W + N * V) + Fintype.card ι * (3 * M * V + N * U) + S := by
  have liftRange (v : ι → WaveFourierL2) (hv : waveProject n v = v) :
      waveProject m v = v := by rw [← hv, waveProject_nested' hnm]
  have liftDeriv (k : Axis) (v : ι → WaveFourierL2) (hv : waveProject n v = v) :
      waveProjectDerivative m k v = waveProjectDerivative n k v := by
    funext l
    change spatialWaveCutDerivative m k (v l) = spatialWaveCutDerivative n k (v l)
    have h := spatialWaveCutDerivative_nested hnm k (v l)
    rwa [show spatialWaveCutoff n (v l) = v l from congrFun hv l] at h
  have liftCore (v : ι → WaveFourierL2) (hv : waveProject n v = v) :
      waveCutCore m A B v = waveCutCore n A B v := by
    rw [← waveCutCore_nested hnm A B, hv]
  have huj : waveProject n (waveProjectDerivative n j u) = waveProjectDerivative n j u :=
    waveProject_projectDerivative n j u
  rw [← liftCore u hu, map_add, waveCutCore_derivative m j A A' B B' a b hA hB ha hb ha' hb',
    liftDeriv j u hu, map_add, Pi.add_apply, Pi.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (hf i))
  apply add_le_add
  · change ‖spatialWaveCutoff m (waveCutCore m A B (waveProjectDerivative n j u) i)‖ ≤ _
    refine ((spatialWaveCutoff m).le_opNorm _).trans ?_
    have h := mul_le_mul_of_nonneg_right (spatialWaveCutoff_norm m)
      (norm_nonneg (waveCutCore m A B (waveProjectDerivative n j u) i))
    refine (by simpa only [one_mul] using h : _ ≤ _).trans ?_
    rw [waveCutCore_eq_spatial, liftRange _ huj]
    have hd : (waveProjectDerivative m · (waveProjectDerivative n j u)) =
        (waveProjectDerivative n · (waveProjectDerivative n j u)) :=
      funext fun k => liftDeriv k _ huj
    rw [hd]
    exact waveSpatialCore_norm _ _ _ _ i hM hN (fun k l => hAc k i l) (hBc i) (hu₁ j) hu₂
  · change ‖spatialWaveCutoff m (waveCutCore m A' B' u i)‖ ≤ _
    refine ((spatialWaveCutoff m).le_opNorm _).trans ?_
    have h := mul_le_mul_of_nonneg_right (spatialWaveCutoff_norm m)
      (norm_nonneg (waveCutCore m A' B' u i))
    refine (by simpa only [one_mul] using h : _ ≤ _).trans ?_
    rw [waveCutCore_eq_spatial, liftRange _ hu]
    have hd : (waveProjectDerivative m · u) = (waveProjectDerivative n · u) :=
      funext fun k => liftDeriv k _ hu
    rw [hd]
    exact waveSpatialCore_norm _ _ _ _ i hM hN (fun k l => hAc' k i l) (hBc' i) hu₀ hu₁

end QG.Scalar.Fields
