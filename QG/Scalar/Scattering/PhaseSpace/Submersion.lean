import QG.Scalar.Scattering.PhaseSpace.Kinematics

/-! The total and conservation mismatch are submersions on the massive shells. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

theorem hasFDerivAt_norm_direction {p : Space3} (hp : p ≠ 0) :
    HasFDerivAt (fun q : Space3 => ‖q‖) (innerSL ℝ (unitDirection p)) p := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have h := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  have he : (1 / (2 * ‖p‖)) • (2 : ℕ) • innerSL ℝ p = innerSL ℝ (unitDirection p) := by
    ext v
    simp only [unitDirection, innerSL_apply_apply, real_inner_smul_left, smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  rwa [he] at h

private def totalDerivative {n : ℕ} (k : Shell n) : Shell n →L[ℝ] Four :=
  ∑ i, ((innerSL ℝ (unitDirection (k i))).prod (ContinuousLinearMap.id ℝ Space3)).comp
    (ContinuousLinearMap.proj i)

private theorem hasFDerivAt_total {n : ℕ} (k : Shell n) (hk : ∀ i, k i ≠ 0) :
    HasFDerivAt (total (n := n)) (totalDerivative k) k := by
  have hterm (i : Fin n) : HasFDerivAt (fun p : Shell n => nullVec (p i))
      (((innerSL ℝ (unitDirection (k i))).prod (ContinuousLinearMap.id ℝ Space3)).comp
        (ContinuousLinearMap.proj i)) k := by
    have hnull : HasFDerivAt nullVec
        ((innerSL ℝ (unitDirection (k i))).prod (ContinuousLinearMap.id ℝ Space3)) (k i) :=
      (hasFDerivAt_norm_direction (hk i)).prodMk (ContinuousLinearMap.id ℝ Space3).hasFDerivAt
    have hproj : HasFDerivAt (fun p : Shell n => p i) (ContinuousLinearMap.proj (R := ℝ) i) k :=
      hasFDerivAt_apply i k
    exact hnull.comp k hproj
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i

private theorem totalDerivative_single {n : ℕ} (k : Shell n) (i : Fin n) (w : Space3) :
    totalDerivative k (Pi.single i w) = (⟪unitDirection (k i), w⟫_ℝ, w) := by
  simp only [totalDerivative, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private theorem exists_distinct_directions {n : ℕ} (k : Shell n) (hk : massShell k) :
    ∃ i j : Fin n, unitDirection (k i) ≠ unitDirection (k j) := by
  by_contra h
  have hdir (i j : Fin n) : unitDirection (k i) = unitDirection (k j) := by
    by_contra hij
    exact h ⟨i, j, hij⟩
  have hm : 0 < -minkowski (total k) (total k) := Real.sqrt_pos.mp hk.2
  by_cases hnon : Nonempty (Fin n)
  · obtain ⟨i⟩ := hnon
    let v := unitDirection (k i)
    have hv : ‖v‖ = 1 := by
      unfold v unitDirection
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hk.1 i))]
    have hlegs (j : Fin n) : k j = ‖k j‖ • v := by
      rw [show v = unitDirection (k j) from hdir i j, unitDirection, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hk.1 j)), one_smul]
    have htotal : total k = (∑ j, ‖k j‖, (∑ j, ‖k j‖) • v) := by
      apply Prod.ext
      · simp only [total, Prod.fst_sum, nullVec]
      · simp only [total, Prod.snd_sum, nullVec, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => hlegs j
    rw [htotal] at hm
    simp only [minkowski, real_inner_self_eq_norm_sq, norm_smul, hv, mul_one,
      Real.norm_eq_abs, sq_abs] at hm
    nlinarith
  · let _ : IsEmpty (Fin n) := not_nonempty_iff.mp hnon
    have htotal : total k = 0 := by simp [total]
    simp [htotal, minkowski] at hm

theorem total_submersion {n : ℕ} (k : Shell n) (hk : massShell k) :
    ContDiffAt ℝ 1 (total (n := n)) k ∧ Function.Surjective (fderiv ℝ (total (n := n)) k) := by
  refine ⟨?_, ?_⟩
  · unfold total nullVec
    apply ContDiffAt.sum
    intro i _
    have hi := contDiffAt_apply ℝ Space3 i k (n := 1)
    exact (hi.norm ℝ (hk.1 i)).prodMk hi
  · rw [(hasFDerivAt_total k hk.1).fderiv]
    obtain ⟨i, j, hij⟩ := exists_distinct_directions k hk
    let d := unitDirection (k i) - unitDirection (k j)
    have hd : d ≠ 0 := sub_ne_zero.mpr hij
    have henergy : totalDerivative k (Pi.single i d - Pi.single j d) = (‖d‖ ^ 2, 0) := by
      rw [map_sub, totalDerivative_single, totalDerivative_single]
      apply Prod.ext
      · change ⟪unitDirection (k i), d⟫_ℝ - ⟪unitDirection (k j), d⟫_ℝ = ‖d‖ ^ 2
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      · exact sub_self _
    intro y
    let e := (y.1 - ⟪unitDirection (k i), y.2⟫_ℝ) / ‖d‖ ^ 2
    refine ⟨Pi.single i y.2 + e • (Pi.single i d - Pi.single j d), ?_⟩
    rw [map_add, map_smul, totalDerivative_single, henergy]
    apply Prod.ext
    · change ⟪unitDirection (k i), y.2⟫_ℝ + e * ‖d‖ ^ 2 = y.1
      dsimp only [e]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))]
      ring
    · simp

def mismatch {r s : ℕ} (z : Shell r × Shell s) : Four :=
  total z.1 - total z.2

theorem mismatch_submersion {r s : ℕ} (z : Shell r × Shell s)
    (hp : massShell z.1) (hq : massShell z.2) :
    ContDiffAt ℝ 1 (mismatch (r := r) (s := s)) z ∧
      Function.Surjective (fderiv ℝ (mismatch (r := r) (s := s)) z) := by
  obtain ⟨hL, hsurj⟩ := total_submersion z.1 hp
  obtain ⟨hR, _⟩ := total_submersion z.2 hq
  let fst := ContinuousLinearMap.fst ℝ (Shell r) (Shell s)
  let snd := ContinuousLinearMap.snd ℝ (Shell r) (Shell s)
  refine ⟨(hL.comp z fst.contDiff.contDiffAt).sub (hR.comp z snd.contDiff.contDiffAt), ?_⟩
  have hdL := (hL.differentiableAt one_ne_zero).hasFDerivAt.comp z fst.hasFDerivAt
  have hdR := (hR.differentiableAt one_ne_zero).hasFDerivAt.comp z snd.hasFDerivAt
  intro y
  obtain ⟨v, hv⟩ := hsurj y
  refine ⟨(v, 0), ?_⟩
  have hd : HasFDerivAt mismatch
      (((fderiv ℝ total z.1).comp fst) - ((fderiv ℝ total z.2).comp snd)) z := hdL.sub hdR
  rw [hd.fderiv]
  simpa [fst, snd] using hv

end QG.Scalar.Scattering
