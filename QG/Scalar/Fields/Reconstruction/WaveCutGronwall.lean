import QG.Scalar.Fields.Reconstruction.WaveCutEnergy
import QG.Scalar.Fields.Reconstruction.LocalizedWaveEnergy

/-! Radius-independent Grönwall estimates for the cut equation and its
finite collections of differentiated components. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel

private theorem waveCut_zeroOrder_energy {ι : Type*} [Fintype ι] (n : ℕ)
    (B : ι → ι → WaveCoefficient) (u f : ι → WaveFourierL2) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ i j, ‖B i j‖ ≤ M) :
    (∑ i, ‖waveCutCore n 0 B u i + f i‖ ^ 2) ≤
      (2 * (Fintype.card ι : ℝ) ^ 3 * M ^ 2) * ∑ i, ‖u i‖ ^ 2 +
        2 * ∑ i, ‖f i‖ ^ 2 := by
  let E : ℝ := ∑ i, ‖u i‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU (i : ι) : ‖u i‖ ≤ Real.sqrt E := by
    have h : ‖u i‖ ^ 2 ≤ E := Finset.single_le_sum
      (f := fun i => ‖u i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr h
  have hcomp (i : ι) : ‖waveCutCore n 0 B u i‖ ≤ (Fintype.card ι : ℝ) * M * Real.sqrt E := by
    simp only [waveCutCore_apply, Pi.zero_apply, map_zero, zero_apply, Finset.sum_const_zero, zero_add]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : ι, M * Real.sqrt E := by
        refine Finset.sum_le_sum fun j _ => (waveCoefficientMul_norm _ _).trans ?_
        refine mul_le_mul (hB i j) (?_ : ‖spatialWaveCutoff n (u j)‖ ≤ Real.sqrt E)
          (norm_nonneg _) hM
        have h := (spatialWaveCutoff n).le_opNorm (u j)
        calc
          _ ≤ ‖spatialWaveCutoff n‖ * ‖u j‖ := h
          _ ≤ 1 * ‖u j‖ := mul_le_mul_of_nonneg_right (spatialWaveCutoff_norm n) (norm_nonneg _)
          _ ≤ _ := by simpa only [one_mul] using hU j
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsq (i : ι) : ‖waveCutCore n 0 B u i‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) ^ 2 * M ^ 2) * E := by
    calc
      _ ≤ ((Fintype.card ι : ℝ) * M * Real.sqrt E) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hcomp i) _
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hE]
  have hi (i : ι) : ‖waveCutCore n 0 B u i + f i‖ ^ 2 ≤
      2 * (((Fintype.card ι : ℝ) ^ 2 * M ^ 2) * E) + 2 * ‖f i‖ ^ 2 := by
    have htriangle := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (waveCutCore n 0 B u i) (f i)) 2
    nlinarith only [htriangle, hsq i, sq_nonneg (‖waveCutCore n 0 B u i‖ - ‖f i‖)]
  calc
    _ ≤ ∑ i, (2 * (((Fintype.card ι : ℝ) ^ 2 * M ^ 2) * E) + 2 * ‖f i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp only [E]
      ring

theorem waveCutCore_split {ι : Type*} [Fintype ι] (n : ℕ)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (u : ι → WaveFourierL2) :
    waveCutCore n A B u = waveCutCore n A 0 u + waveCutCore n 0 B u := by
  funext i
  simp [waveCutCore_apply]

/-- Energy of any finite-dimensional symmetric principal cut system.
The bounded zeroth-order matrix may include all lower-order couplings
between the components, in particular the differentiated components. -/
theorem waveCut_energy_gronwall {ι : Type*} [Fintype ι]
    (n : ℕ) {a b : ℝ} (A : ℝ → Axis → Space3 → Matrix ι ι ℝ)
    (AC : ℝ → Axis → ι → ι → WaveCoefficient) (BC : ℝ → ι → ι → WaveCoefficient)
    (U f : ℝ → ι → WaveFourierL2) {M N B S : ℝ}
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hrep : ∀ t ∈ Icc a b, ∀ k i j, ⇑(AC t k i j) =ᵐ[volume] fun x => (A t k x i j : ℂ))
    (hA : ∀ t ∈ Icc a b, ∀ k i j, ContDiff ℝ 1 (fun x => A t k x i j))
    (hs : ∀ t ∈ Icc a b, ∀ k x, (A t k x).IsSymm)
    (hM : ∀ t ∈ Icc a b, ∀ k i j x, ‖A t k x i j‖ ≤ M)
    (hD : ∀ t ∈ Icc a b, ∀ k i j x, ‖partialD (fun y => A t k y i j) k x‖ ≤ N)
    (hBC : ∀ t ∈ Icc a b, ∀ i j, ‖BC t i j‖ ≤ B)
    (hf : ∀ t ∈ Icc a b, ∑ i, ‖f t i‖ ^ 2 ≤ S)
    (hU : ∀ t ∈ Icc a b, waveProject n (U t) = U t ∧
      HasDerivAt U (waveProject n (waveCutCore n (AC t) (BC t) (U t) + f t)) t) :
    ∀ t ∈ Icc a b,
      (∑ i, ‖U t i‖ ^ 2) ≤ gronwallBound (∑ i, ‖U a i‖ ^ 2)
        (1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2) + 2 * (Fintype.card ι : ℝ) ^ 3 * B ^ 2)
        (2 * S) (t - a) := by
  let E (t : ℝ) := ∑ i, ‖U t i‖ ^ 2
  have hE : ContinuousOn E (Icc a b) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
    exact (continuous_apply i).comp_continuousOn fun t ht =>
      (hU t ht).2.continuousAt.continuousWithinAt
  apply spatial_energy_le (R := deriv E) hE
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hd := (hU t ht').2
    rw [waveCutCore_split, add_assoc] at hd
    obtain ⟨r, hr, _⟩ := waveCut_energy_upper n (A t) (AC t) (hrep t ht') U
      (waveCutCore n 0 (BC t) (U t) + f t) t hN (hU t ht').1 (hA t ht') (hs t ht')
      (hM t ht') (hD t ht') hd
    exact hr.congr_deriv hr.deriv.symm
  · intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hd := (hU t ht').2
    rw [waveCutCore_split, add_assoc] at hd
    obtain ⟨r, hr, hrle⟩ := waveCut_energy_upper n (A t) (AC t) (hrep t ht') U
      (waveCutCore n 0 (BC t) (U t) + f t) t hN (hU t ht').1 (hA t ht') (hs t ht')
      (hM t ht') (hD t ht') hd
    change HasDerivAt E r t at hr
    rw [hr.deriv]
    have hzero := waveCut_zeroOrder_energy n (BC t) (U t) (f t) hB (hBC t ht')
    simp only [Pi.add_apply] at hrle
    dsimp only [E]
    linarith only [hrle, hzero, hf t ht']

end QG.Scalar.Fields
