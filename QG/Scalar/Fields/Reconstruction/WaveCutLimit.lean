import QG.Scalar.Fields.Reconstruction.WaveCutDerivativeTail

/-! Uniform convergence of the approximate evolutions from the
unprojected forcing tails. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel

/-- Uniform strong convergence on a closed time slab. The tail condition
is the discarded part of the original right-hand side, in physical
Lebesgue L² on the same interval. -/
theorem waveCut_uniformLimit {ι : Type*} [Fintype ι] {a b : ℝ}
    (A : ℝ → Axis → Space3 → Matrix ι ι ℝ)
    (AC : ℝ → Axis → ι → ι → WaveCoefficient) (BC : ℝ → ι → ι → WaveCoefficient)
    (U : ℕ → ℝ → ι → WaveFourierL2) (f : ℝ → ι → WaveFourierL2)
    (u : ι → WaveFourierL2) {M N B : ℝ}
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hrep : ∀ t ∈ Icc a b, ∀ k i j, ⇑(AC t k i j) =ᵐ[volume] fun x => (A t k x i j : ℂ))
    (hA : ∀ t ∈ Icc a b, ∀ k i j, ContDiff ℝ 1 (fun x => A t k x i j))
    (hs : ∀ t ∈ Icc a b, ∀ k x, (A t k x).IsSymm)
    (hM : ∀ t ∈ Icc a b, ∀ k i j x, ‖A t k x i j‖ ≤ M)
    (hD : ∀ t ∈ Icc a b, ∀ k i j x, ‖partialD (fun y => A t k y i j) k x‖ ≤ N)
    (hBC : ∀ t ∈ Icc a b, ∀ i j, ‖BC t i j‖ ≤ B)
    (hU₀ : ∀ n, U n a = waveProject n u)
    (hU : ∀ n t, t ∈ Icc a b → waveProject n (U n t) = U n t ∧
      HasDerivAt (U n) (waveProject n (waveCutCore n (AC t) (BC t) (U n t) + f t)) t)
    (S : ℕ → ℝ) (hS₀ : ∀ n, 0 ≤ S n) (hS : Tendsto S atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, let g := waveCutCore n (AC t) (BC t) (U n t) + f t
      ∑ i, ‖g i - waveProject n g i‖ ^ 2 ≤ S n) :
    ∃ V : ℝ → ι → WaveFourierL2, TendstoUniformlyOn U V atTop (Icc a b) ∧
      ContinuousOn V (Icc a b) := by
  let K : ℝ := 1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2) + 2 * (Fintype.card ι : ℝ) ^ 3 * B ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  let E (n : ℕ) : ℝ := ∑ i, ‖u i - waveProject n u i‖ ^ 2
  have hE (n : ℕ) : 0 ≤ E n := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hEzero : Tendsto E atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι))]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hp : Tendsto (fun n => waveProject n u i) atTop (𝓝 (u i)) :=
      spatialWaveCutoff_tendsto (u i)
    simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using
      ((tendsto_const_nhds (x := u i)).sub hp).norm.pow 2
  let R (n : ℕ) : ℝ := (E n + 2 * S n / K) * Real.exp (K * (b - a))
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := (hEzero.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hS |>.div_const K)).mul_const
      (Real.exp (K * (b - a)))
    simpa [R] using h
  have hbound (n m : ℕ) (hnm : n ≤ m) (t : ℝ) (ht : t ∈ Icc a b)
      (hfn : ∀ s ∈ Icc a b, let g := waveCutCore n (AC s) (BC s) (U n s) + f s
        ∑ i, ‖g i - waveProject n g i‖ ^ 2 ≤ S n) :
      (∑ i, ‖U m t i - U n t i‖ ^ 2) ≤ R n := by
    have h := waveCut_compare_energy hnm A AC BC (U n) (U m) f u hN hB
      hrep hA hs hM hD hBC (hU₀ n) (hU₀ m) (hU n) (hU m) hfn t ht
    apply h.trans
    change gronwallBound (E n) K (2 * S n) (t - a) ≤ R n
    rw [gronwallBound_of_K_ne_0 hK.ne']
    have he := Real.exp_monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK.le)
    unfold R
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left he (hE n)) ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [he])
      (div_nonneg (mul_nonneg (by norm_num) (hS₀ n)) hK.le)
  have hC : UniformCauchySeqOn U atTop (Icc a b) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((hR.eventually (gt_mem_nhds (sq_pos_of_pos hε))).and hf)
    have hdist (n m : ℕ) (hn : n₀ ≤ n) (hnm : n ≤ m) (t : ℝ) (ht : t ∈ Icc a b) :
        dist (U m t) (U n t) < ε := by
      rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun i => ?_
      have hi : ‖U m t i - U n t i‖ ^ 2 ≤ ∑ j, ‖U m t j - U n t j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖U m t j - U n t j‖) (Finset.mem_univ i)
      have h := (hi.trans (hbound n m hnm t ht (hn₀ n hn).2)).trans_lt (hn₀ n hn).1
      change ‖U m t i - U n t i‖ < ε
      by_contra! hbad
      exact h.not_ge (pow_le_pow_left₀ hε.le hbad 2)
    refine ⟨n₀, fun m hm n hn t ht => ?_⟩
    rcases le_total n m with h | h
    · exact hdist n m hn h t ht
    · rw [dist_comm]
      exact hdist m n hm h t ht
  classical
  have hsV (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ v, Tendsto (fun n => U n t) atTop (𝓝 v) :=
    cauchySeq_tendsto_of_complete (hC.cauchySeq ht)
  let V (t : ℝ) := if ht : t ∈ Icc a b then (hsV t ht).choose else 0
  have hV : TendstoUniformlyOn U V atTop (Icc a b) := by
    refine hC.tendstoUniformlyOn_of_tendsto fun t ht => ?_
    simpa only [V, dite_eq_left ht] using (hsV t ht).choose_spec
  refine ⟨V, hV, hV.continuousOn ((Eventually.of_forall fun n t ht => ?_).frequently)⟩
  exact (hU n t ht).2.continuousAt.continuousWithinAt

/-- Uniform convergence from a bound on the first spatial derivatives
of the unprojected right-hand sides at every larger cutoff. -/
theorem waveCut_uniformLimit_of_rhs_bound {ι : Type*} [Fintype ι] {a b : ℝ}
    (A : ℝ → Axis → Space3 → Matrix ι ι ℝ)
    (AC : ℝ → Axis → ι → ι → WaveCoefficient) (BC : ℝ → ι → ι → WaveCoefficient)
    (U : ℕ → ℝ → ι → WaveFourierL2) (f : ℝ → ι → WaveFourierL2)
    (u : ι → WaveFourierL2) {M N B C : ℝ}
    (hN : 0 ≤ N) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hrep : ∀ t ∈ Icc a b, ∀ k i j, ⇑(AC t k i j) =ᵐ[volume] fun x => (A t k x i j : ℂ))
    (hA : ∀ t ∈ Icc a b, ∀ k i j, ContDiff ℝ 1 (fun x => A t k x i j))
    (hs : ∀ t ∈ Icc a b, ∀ k x, (A t k x).IsSymm)
    (hM : ∀ t ∈ Icc a b, ∀ k i j x, ‖A t k x i j‖ ≤ M)
    (hD : ∀ t ∈ Icc a b, ∀ k i j x, ‖partialD (fun y => A t k y i j) k x‖ ≤ N)
    (hBC : ∀ t ∈ Icc a b, ∀ i j, ‖BC t i j‖ ≤ B)
    (hU₀ : ∀ n, U n a = waveProject n u)
    (hU : ∀ n t, t ∈ Icc a b → waveProject n (U n t) = U n t ∧
      HasDerivAt (U n) (waveProject n (waveCutCore n (AC t) (BC t) (U n t) + f t)) t)
    (hf : ∀ n m, n ≤ m → ∀ t ∈ Icc a b, ∀ i,
      let g := waveCutCore n (AC t) (BC t) (U n t) + f t
      ∑ j, ‖spatialWaveCutDerivative m j (g i)‖ ^ 2 ≤ C) :
    ∃ V : ℝ → ι → WaveFourierL2, TendstoUniformlyOn U V atTop (Icc a b) ∧
      ContinuousOn V (Icc a b) := by
  let S (n : ℕ) := (Fintype.card ι * C) * (((2 * Real.pi)⁻¹ * (n : ℝ)⁻¹) ^ 2)
  have hS₀ (n : ℕ) : 0 ≤ S n := by dsimp [S]; positivity
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa [S] using ((hlim.const_mul (2 * Real.pi)⁻¹).pow 2).const_mul (Fintype.card ι * C)
  refine waveCut_uniformLimit A AC BC U f u hN hB hrep hA hs hM hD hBC hU₀ hU S hS₀ hS ?_
  filter_upwards [eventually_gt_atTop 0] with n hn t ht
  let g := waveCutCore n (AC t) (BC t) (U n t) + f t
  have hh : 0 < (2 * Real.pi * n) ^ 2 := by positivity
  have hs' (i : ι) : ‖g i - waveProject n g i‖ ^ 2 ≤ C * ((2 * Real.pi * n) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hh, mul_comm]
    exact spatialWaveCutoff_tail_le_derivatives n (g i) (fun m hm => hf n m hm t ht i)
  calc
    _ ≤ ∑ _i : ι, C * ((2 * Real.pi * n) ^ 2)⁻¹ :=
      Finset.sum_le_sum fun i _ => hs' i
    _ = S n := by
      simp only [S, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← inv_pow, mul_inv]
      ring

end QG.Scalar.Fields
