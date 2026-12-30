import QG.Scalar.Scattering.SoftLimits.Packets.Profiles
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth exclusion of small two-leg invariant masses on the Cartesian shell. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace NNReal

namespace QG.Scalar.Scattering
open ScalarModel

private def latePairMassSq {n : ℕ} (i j : Fin n) (k : Shell n) : ℝ :=
  invariantMass (nullVec (k i) + nullVec (k j)) ^ 2

private def latePairFactor {n : ℕ} (δ : ℝ) (i j : Fin n) (k : Shell n) : ℝ :=
  step (latePairMassSq i j k / δ^2)

/-- Cut off each ordered pair of distinct legs at one Cartesian mass floor. -/
def latePairMask {n : ℕ} (δ : ℝ) (k : Shell n) : ℝ :=
  ∏ i, ∏ j ∈ Finset.univ.erase i, latePairFactor δ i j k

private theorem latePair_step_mem (x : ℝ) : step x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem latePair_prod_mem {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ Icc 0 1) : (∏ i ∈ s, f i) ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg fun i hi => (h i hi).1,
    Finset.prod_le_one₀ (fun i hi => (h i hi).1) (fun i hi => (h i hi).2)⟩

/-- The same pair mass floor is detected in every ordered pair. -/
theorem latePairMask_spec {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (k : Shell n) :
    latePairMask δ k ∈ Icc 0 1 ∧
    (latePairMask δ k ≠ 0 → ∀ i j, i ≠ j →
      δ ≤ invariantMass (nullVec (k i) + nullVec (k j))) ∧
    ((∀ i j, i ≠ j → 2 * δ ≤ invariantMass (nullVec (k i) + nullVec (k j))) →
      latePairMask δ k = 1) := by
  refine ⟨latePair_prod_mem _ _ (fun _ _ => latePair_prod_mem _ _
    (fun _ _ => latePair_step_mem _)), ?_, ?_⟩
  · intro h i j hij
    by_contra! hlt
    have hm : 0 ≤ invariantMass (nullVec (k i) + nullVec (k j)) := Real.sqrt_nonneg _
    have hsq := (sq_lt_sq₀ hm hδ.le).mpr hlt
    have hz : latePairFactor δ i j k = 0 :=
      step_zero _ ((div_le_one (sq_pos_of_pos hδ)).mpr hsq.le)
    exact h (Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩) hz))
  · intro h
    unfold latePairMask
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    have hmass := h i j (Finset.mem_erase.mp hj).1.symm
    have hm : 0 ≤ invariantMass (nullVec (k i) + nullVec (k j)) := Real.sqrt_nonneg _
    have hsq : (2 * δ)^2 ≤ latePairMassSq i j k :=
      (sq_le_sq₀ (by positivity) hm).mpr hmass
    exact step_one _ ((le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by nlinarith [sq_nonneg δ]))

/-- Relabeling the full shell leaves the ordered pair cutoff unchanged. -/
theorem latePairMask_perm {n : ℕ} (δ : ℝ) (k : Shell n) (σ : Equiv.Perm (Fin n)) :
    latePairMask δ (k ∘ σ) = latePairMask δ k := by
  unfold latePairMask
  apply Fintype.prod_equiv σ
  intro i
  apply Finset.prod_equiv σ
  · intro j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h he => h (σ.injective he), fun h he => h (congrArg σ he)⟩
  · exact fun _ _ => rfl

private theorem latePairMassSq_eq {n : ℕ} (i j : Fin n) (k : Shell n) :
    latePairMassSq i j k = 2 * (‖k i‖ * ‖k j‖ - ⟪k i,k j⟫_ℝ) := by
  rw [latePairMassSq, null_pair_mass_sq, minkowski, nullVec, nullVec]
  ring

private theorem latePairFactor_smooth {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (i j : Fin n) :
    ContDiff ℝ 1 (latePairFactor δ i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  have he : latePairMassSq i j =
      (fun q : Shell n => 2 * (‖q i‖ * ‖q j‖ - ⟪q i,q j⟫_ℝ)) :=
    funext (latePairMassSq_eq i j)
  by_cases h : k i = 0 ∨ k j = 0
  · have hz : latePairMassSq i j k = 0 := by
      rw [he]
      rcases h with h | h <;> simp [h]
    have hc : ContinuousAt (fun q : Shell n => latePairMassSq i j q / δ^2) k := by
      rw [he]
      fun_prop
    have hlt : latePairMassSq i j k / δ^2 < 1 := by simp [hz]
    have hzero : latePairFactor δ i j =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with q hq
      exact step_zero _ (le_of_lt hq)
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · push Not at h
    have hi : ContDiffAt ℝ 1 (fun q : Shell n => q i) k := contDiffAt_apply ℝ Space3 i k
    have hj : ContDiffAt ℝ 1 (fun q : Shell n => q j) k := contDiffAt_apply ℝ Space3 j k
    have hs : ContDiffAt ℝ 1 (latePairMassSq i j) k := by
      rw [he]
      exact contDiffAt_const.mul (((hi.norm ℝ h.1).mul (hj.norm ℝ h.2)).sub (hi.inner ℝ hj))
    exact (step_smooth 1).contDiffAt.comp k (hs.div contDiffAt_const (pow_ne_zero 2 hδ.ne'))

private theorem latePair_step_lipschitz : ∃ K : ℝ≥0, LipschitzWith K step := by
  have hs := step_smooth 1
  have hc : Continuous (fun x => ‖fderiv ℝ step x‖) :=
    (hs.continuous_fderiv (by norm_num)).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image hc.continuousOn
  refine ⟨⟨max K 0, le_max_right _ _⟩, lipschitzWith_of_nnnorm_fderiv_le
    (hs.differentiable (by norm_num)) (fun x => ?_)⟩
  change ‖fderiv ℝ step x‖ ≤ max K 0
  by_cases hx : x ∈ Icc (1 : ℝ) 2
  · exact (hK (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have hconst : ∃ c : ℝ, step =ᶠ[𝓝 x] Function.const ℝ c := by
      rcases lt_or_ge x 1 with hl | hl
      · have he : ∀ᶠ y in 𝓝 x, y < 1 := Iio_mem_nhds hl
        exact ⟨0, he.mono fun y hy => step_zero y hy.le⟩
      · have hu : 2 < x := lt_of_not_ge (fun hu => hx ⟨hl, hu⟩)
        have he : ∀ᶠ y in 𝓝 x, 2 < y := Ioi_mem_nhds hu
        exact ⟨1, he.mono fun y hy => step_one y hy.le⟩
    obtain ⟨c, hconst⟩ := hconst
    rw [hconst.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]
    exact le_max_right _ _

private theorem latePairMassSq_sub_le {n : ℕ} (i j : Fin n) (k q : Shell n)
    (hk : ‖k‖ ≤ 2) (hq : ‖q‖ ≤ 2) :
    ‖latePairMassSq i j k - latePairMassSq i j q‖ ≤ 16 * ‖k-q‖ := by
  have hki := (norm_le_pi_norm k i).trans hk
  have hqj := (norm_le_pi_norm q j).trans hq
  have hsub (l : Fin n) : ‖k l - q l‖ ≤ ‖k - q‖ := norm_le_pi_norm (k-q) l
  have hp : |‖k i‖ * ‖k j‖ - ‖q i‖ * ‖q j‖| ≤ 4 * ‖k-q‖ := by
    have he : ‖k i‖ * ‖k j‖ - ‖q i‖ * ‖q j‖ =
        ‖k i‖ * (‖k j‖ - ‖q j‖) + (‖k i‖ - ‖q i‖) * ‖q j‖ := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg (k i)), abs_of_nonneg (norm_nonneg (q j))]
    have hj' := mul_le_mul hki ((abs_norm_sub_norm_le (k j) (q j)).trans (hsub j))
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    have hi' := mul_le_mul ((abs_norm_sub_norm_le (k i) (q i)).trans (hsub i)) hqj
      (norm_nonneg _) (norm_nonneg _)
    linarith only [hi', hj']
  have hi : |⟪k i,k j⟫_ℝ - ⟪q i,q j⟫_ℝ| ≤ 4 * ‖k-q‖ := by
    have he : ⟪k i,k j⟫_ℝ - ⟪q i,q j⟫_ℝ = ⟪k i,k j - q j⟫_ℝ + ⟪k i - q i,q j⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    have hj' := (abs_real_inner_le_norm (k i) (k j - q j)).trans
      (mul_le_mul hki (hsub j) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2))
    have hi' := (abs_real_inner_le_norm (k i - q i) (q j)).trans
      (mul_le_mul (hsub i) hqj (norm_nonneg _) (norm_nonneg _))
    linarith only [hi', hj']
  rw [latePairMassSq_eq, latePairMassSq_eq, Real.norm_eq_abs]
  have he : 2 * (‖k i‖ * ‖k j‖ - ⟪k i,k j⟫_ℝ) - 2 * (‖q i‖ * ‖q j‖ - ⟪q i,q j⟫_ℝ) =
      2 * ((‖k i‖ * ‖k j‖ - ‖q i‖ * ‖q j‖) - (⟪k i,k j⟫_ℝ - ⟪q i,q j⟫_ℝ)) := by ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have habs := abs_sub_le (‖k i‖ * ‖k j‖ - ‖q i‖ * ‖q j‖) 0
    (⟪k i,k j⟫_ℝ - ⟪q i,q j⟫_ℝ)
  simp only [sub_zero, zero_sub, abs_neg] at habs
  linarith only [habs, hp, hi]

private theorem latePairFactor_deriv {n : ℕ} {K : ℝ≥0} (hK : LipschitzWith K step)
    {δ : ℝ} (i j : Fin n) (k : Shell n) (hk : ‖k‖ ≤ 1) :
    ‖fderiv ℝ (latePairFactor δ i j) k‖ ≤ (16 * K : ℝ) / δ^2 := by
  let D : ℝ≥0 := ⟨(16 * K : ℝ) / δ^2, by positivity⟩
  have hl : LipschitzOnWith D (latePairFactor δ i j) (Metric.ball (0 : Shell n) 2) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [dist_eq_norm, dist_eq_norm]
    change ‖step (latePairMassSq i j p / δ^2) - step (latePairMassSq i j q / δ^2)‖ ≤
      (16 * K : ℝ) / δ^2 * ‖p-q‖
    have hp' : ‖p‖ ≤ 2 := (mem_ball_zero_iff.mp hp).le
    have hq' : ‖q‖ ≤ 2 := (mem_ball_zero_iff.mp hq).le
    calc
      _ ≤ (K : ℝ) * ‖latePairMassSq i j p / δ^2 - latePairMassSq i j q / δ^2‖ :=
        hK.norm_sub_le _ _
      _ = (K : ℝ) * (‖latePairMassSq i j p - latePairMassSq i j q‖ / δ^2) := by
        rw [← sub_div, norm_div, Real.norm_of_nonneg (sq_nonneg δ)]
      _ ≤ (K : ℝ) * (16 * ‖p-q‖ / δ^2) := by
        gcongr
        exact latePairMassSq_sub_le i j p q hp' hq'
      _ = _ := by ring
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hk.trans_lt (by norm_num)))) hl

private theorem latePair_prod_smooth {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (h : ∀ i ∈ s, ContDiff ℝ 1 (f i)) :
    ContDiff ℝ 1 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ 1 (fun _ : E => (1 : ℝ)))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem latePair_prod_deriv {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (k : E) (D : ℝ)
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) k) (hf : ∀ i ∈ s, f i k ∈ Icc 0 1)
    (hD : ∀ i ∈ s, ‖fderiv ℝ (f i) k‖ ≤ D) :
    ‖fderiv ℝ (fun x => ∏ i ∈ s, f i x) k‖ ≤ (s.card : ℝ) * D := by
  classical
  rw [fderiv_finsetProd hd]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, D := Finset.sum_le_sum fun i hi => by
      have hb := latePair_prod_mem (s.erase i) (fun j => f j k)
        (fun j hj => hf j (Finset.mem_of_mem_erase hj))
      rw [norm_smul, Real.norm_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (hD i hi)
    _ = _ := by simp [nsmul_eq_mul]

/-- The shell jet price is uniform in the pair mass floor at each count. -/
theorem latePairMask_jet (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ δ > 0,
    ContDiff ℝ 1 (latePairMask (n := n) δ) ∧
    ∀ k : Shell n, ‖k‖ ≤ 1 → ‖fderiv ℝ (latePairMask δ) k‖ ≤ C / δ^2 := by
  obtain ⟨K, hK⟩ := latePair_step_lipschitz
  refine ⟨(n : ℝ) * ((n - 1 : ℕ) : ℝ) * (16 * K), by positivity, fun δ hδ => ?_⟩
  let R (i : Fin n) (k : Shell n) := ∏ j ∈ Finset.univ.erase i, latePairFactor δ i j k
  have hs (i : Fin n) : ContDiff ℝ 1 (R i) :=
    latePair_prod_smooth _ _ fun j _ => latePairFactor_smooth hδ i j
  refine ⟨latePair_prod_smooth _ R fun i _ => hs i, fun k hk => ?_⟩
  calc
    _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) *
        (((n-1 : ℕ) : ℝ) * ((16*K : ℝ) / δ^2)) :=
      latePair_prod_deriv _ R k _ (fun i _ => (hs i).contDiffAt.differentiableAt (by norm_num))
        (fun i _ => latePair_prod_mem _ _ fun _ _ => latePair_step_mem _) (fun i _ => by
          have hd := latePair_prod_deriv (Finset.univ.erase i) (latePairFactor δ i) k
            ((16*K : ℝ) / δ^2)
            (fun j _ => (latePairFactor_smooth hδ i j).contDiffAt.differentiableAt (by norm_num))
            (fun _ _ => latePair_step_mem _) (fun j _ => latePairFactor_deriv hK i j k hk)
          simpa only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            using hd)
    _ = _ := by rw [Finset.card_univ, Fintype.card_fin]; ring

end QG.Scalar.Scattering
