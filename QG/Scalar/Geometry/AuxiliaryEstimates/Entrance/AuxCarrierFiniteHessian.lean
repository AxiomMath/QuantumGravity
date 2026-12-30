import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNestedCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Pass the vacuum Hessian estimate from smooth test fields to compact C² fields. -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap QG.ScalarModel QG.Geometry
open scoped ENNReal Topology ContDiff Convolution Pointwise

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private physicalVacuumDivergence_eq_sum vacuumFluxCoeff
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceCutoff
open private testAuxiliarySlots
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVacuumL4

set_option maxHeartbeats 1400000

private def endBump (n : ℕ) : ContDiffBump (0 : Space3) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith

private def endSmooth (n : ℕ) (f : Function3) : Function3 :=
  (endBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f

private theorem endSmooth_contDiff (n : ℕ) {f : Function3} (hf : Continuous f) :
    ContDiff ℝ ∞ (endSmooth n f) := by
  apply contDiff_infty.mpr
  intro m
  exact (endBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (endBump n).contDiff_normed hf.locallyIntegrable

private theorem endSmooth_compact (n : ℕ) {f : Function3} (hf : HasCompactSupport f) :
    HasCompactSupport (endSmooth n f) :=
  (endBump n).hasCompactSupport_normed.convolution _ hf

private theorem endSmooth_partialD (n : ℕ) {f : Function3} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) (i : Axis) :
    partialD (endSmooth n f) i = endSmooth n (partialD f i) := by
  funext x
  have h := hK.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    ((endBump n).integrable_normed (μ := volume)).locallyIntegrable hf x
  rw [partialD, show fderiv ℝ (endSmooth n f) x = _ from h.fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ)
    ((endBump n).integrable_normed (μ := volume)).locallyIntegrable (hK.fderiv ℝ)
    (hf.continuous_fderiv one_ne_zero) x (axis i)

private theorem endSmooth_add (n : ℕ) {f g : Function3} (hf : Continuous f) (hg : Continuous g)
    (hKf : HasCompactSupport f) (hKg : HasCompactSupport g) :
    endSmooth n (f + g) = endSmooth n f + endSmooth n g := by
  have hρ := ((endBump n).integrable_normed (μ := volume)).locallyIntegrable
  exact (hKf.convolutionExists_right _ hρ hf).distrib_add
    (hKg.convolutionExists_right _ hρ hg)

private theorem endSmooth_mul_const (n : ℕ) (r : ℝ) (f : Function3) :
    endSmooth n (r • f) = r • endSmooth n f := by
  funext x
  simp only [endSmooth, convolution, lsmul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext t
  ring

private theorem endSmooth_norm_tendsto {f : Function3} (hf : Continuous f)
    (hK : HasCompactSupport f) :
    Tendsto (fun n => lpNorm (endSmooth n f) 4 volume) atTop (𝓝 (lpNorm f 4 volume)) := by
  have hr : Tendsto (fun n => (endBump n).rOut) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hp (x : Space3) : Tendsto (fun n => endSmooth n f x) atTop (𝓝 (f x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hr hf x
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuous hf
  let K : Set Space3 := closedBall (0 : Space3) 1 + tsupport f
  have hK₁ : IsCompact K := (isCompact_closedBall 0 1).add hK.isCompact
  have hCon (n : ℕ) (x : Space3) : ‖endSmooth n f x‖ ≤ B := by
    rw [endSmooth, convolution]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, (endBump n).normed volume t * B := by
        apply integral_mono
          (hK.convolutionExists_right _ ((endBump n).integrable_normed (μ := volume)).locallyIntegrable
            hf x).norm
          (((endBump n).integrable_normed (μ := volume)).mul_const B)
        intro t
        simp only
        rw [lsmul_apply, norm_smul, Real.norm_of_nonneg ((endBump n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hB (x-t)) ((endBump n).nonneg_normed t)
      _ = B := by rw [integral_mul_const, (endBump n).integral_normed, one_mul]
  have hSupport (n : ℕ) : Function.support (endSmooth n f) ⊆ K := by
    refine (support_convolution_subset _).trans (add_subset_add ?_ subset_closure)
    rw [(endBump n).support_normed_eq]
    apply ball_subset_closedBall.trans (closedBall_subset_closedBall (show (endBump n).rOut ≤ 1 from ?_))
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hInt : Tendsto (fun n => ∫ x, ‖endSmooth n f x‖ ^ (4 : ℝ)) atTop
      (𝓝 (∫ x, ‖f x‖ ^ (4 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (K.indicator (fun _ => B ^ (4 : ℝ)))
    · exact fun n => ((endSmooth_contDiff n hf).continuous.norm.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable
    · exact (integrable_indicator_iff hK₁.measurableSet).mpr
        (integrableOn_const (hK₁.measure_lt_top.ne))
    · intro n
      refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact Real.rpow_le_rpow (norm_nonneg _) (hCon n x) (by norm_num)
      · rw [indicator_of_notMem hx, Function.notMem_support.mp (fun h => hx (hSupport n h)),
          norm_zero, Real.zero_rpow (by norm_num)]
    · exact .of_forall fun x => (hp x).norm.rpow_const (Or.inr (by norm_num))
  have hLp (g : Function3) (hg : Continuous g) :
      lpNorm g 4 volume = (∫ x, ‖g x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  simp_rw [hLp _ (endSmooth_contDiff _ hf).continuous, hLp f hf]
  exact hInt.rpow_const (Or.inr (by norm_num))


private theorem compact_finsetSum {ι : Type*} (I : Finset ι) (f : ι → Function3)
    (h : ∀ i ∈ I, HasCompactSupport (f i)) :
    HasCompactSupport (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Function3))
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem continuous_function_sum {ι : Type*} (I : Finset ι) (f : ι → Function3)
    (h : ∀ i ∈ I, Continuous (f i)) : Continuous (∑ i ∈ I, f i) := by
  rw [show (∑ i ∈ I, f i) = (fun x => ∑ i ∈ I, f i x) from funext fun x => Finset.sum_apply ..]
  exact continuous_finsetSum _ h

private theorem endSmooth_sum {ι : Type*} (n : ℕ) (I : Finset ι) (f : ι → Function3)
    (hf : ∀ i ∈ I, Continuous (f i)) (hK : ∀ i ∈ I, HasCompactSupport (f i)) :
    endSmooth n (∑ i ∈ I, f i) = ∑ i ∈ I, endSmooth n (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [endSmooth, convolution_zero]
  | @insert i I hI ih =>
    rw [Finset.sum_insert hI, Finset.sum_insert hI]
    have hc : ∀ j ∈ I, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hk : ∀ j ∈ I, HasCompactSupport (f j) := fun j hj => hK j (Finset.mem_insert_of_mem hj)
    rw [endSmooth_add n (hf i (Finset.mem_insert_self ..))
      (continuous_function_sum _ _ hc)
      (hK i (Finset.mem_insert_self ..)) (compact_finsetSum _ _ hk), ih hc hk]

/-- On compact C² auxiliary fields the vacuum source controls the full
Lebesgue L⁴ Hessian. The constant is the Schwartz estimate's constant
times the finite number of Hessian entries. -/
theorem exists_compactAux_hessian_L4_C2 (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Aux},
      (∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) →
      (∀ j, HasCompactSupport (auxiliarySlot a j)) →
      auxiliaryHessianL4 a ≤ C *
        ∑ j : AuxiliarySlot, lpNorm (divergence (fun i x => physicalVacuumFlux c a x i j)) 4 volume := by
  obtain ⟨C,hC,hEst⟩ := physicalVacuum_hessian_L4 c
  let N : ℝ := Fintype.card ((AuxiliarySlot × Axis) × Axis)
  refine ⟨N * C, mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hC, ?_⟩
  intro a ha hK
  let u (n : ℕ) (j : AuxiliarySlot) : Test :=
    (endSmooth_compact n (hK j)).toSchwartzMap (endSmooth_contDiff n (ha j).continuous)
  let b (n : ℕ) := testAuxiliarySlots (u n)
  have hb (n : ℕ) (j : AuxiliarySlot) : auxiliarySlot (b n) j = endSmooth n (auxiliarySlot a j) := by
    rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl
  let P (a : Aux) (j : AuxiliarySlot) := divergence (fun i x => physicalVacuumFlux c a x i j)
  let H (a : Aux) (j : AuxiliarySlot) (i k : Axis) := partialD (partialD (auxiliarySlot a j) k) i
  have hH (n : ℕ) (j : AuxiliarySlot) (i k : Axis) : H (b n) j i k = endSmooth n (H a j i k) := by
    dsimp only [H]
    rw [hb, endSmooth_partialD n ((ha j).of_le (by decide)) (hK j),
      endSmooth_partialD n (partialD_smooth (m := 1) (ha j) k) ((hK j).fderiv_apply ℝ (axis k))]
  have hHc (j : AuxiliarySlot) (i k : Axis) : Continuous (H a j i k) :=
    partialD_continuous (partialD_smooth (m := 1) (ha j) k) i
  have hHK (j : AuxiliarySlot) (i k : Axis) : HasCompactSupport (H a j i k) :=
    ((hK j).fderiv_apply ℝ (axis k)).fderiv_apply ℝ (axis i)
  let F (j : AuxiliarySlot) (i : Axis) (l : AuxiliarySlot × Axis) : Function3 :=
    vacuumFluxCoeff c i j l • H a l.1 i l.2
  have hFc (j i l) : Continuous (F j i l) := (hHc l.1 i l.2).const_smul _
  have hFK (j i l) : HasCompactSupport (F j i l) := by
    exact (hHK l.1 i l.2).smul_left (f := fun _ => vacuumFluxCoeff c i j l)
  have haSum (j : AuxiliarySlot) : P a j = ∑ i : Axis, ∑ l : AuxiliarySlot × Axis, F j i l := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, F, H] using
      physicalVacuumDivergence_eq_sum c ha j x
  have hb2 (n : ℕ) (j : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (b n) j) :=
    (hb n j).symm ▸ ((endSmooth_contDiff n (ha j).continuous).of_le (by simp))
  have hbSum (n : ℕ) (j : AuxiliarySlot) : P (b n) j =
      ∑ i : Axis, ∑ l : AuxiliarySlot × Axis,
        vacuumFluxCoeff c i j l • endSmooth n (H a l.1 i l.2) := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, ← hH, H] using
      physicalVacuumDivergence_eq_sum c (hb2 n) j x
  have hP (n : ℕ) (j : AuxiliarySlot) : P (b n) j = endSmooth n (P a j) := by
    rw [haSum, endSmooth_sum n _ _ (fun i _ => continuous_function_sum _ _ (fun l _ => hFc j i l))
      (fun i _ => compact_finsetSum _ _ (fun l _ => hFK j i l)), hbSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [endSmooth_sum n _ _ (fun l _ => hFc j i l) (fun l _ => hFK j i l)]
    apply Finset.sum_congr rfl
    intro l _
    exact (endSmooth_mul_const n _ _).symm
  have hPc (j : AuxiliarySlot) : Continuous (P a j) := by
    rw [haSum]
    exact continuous_function_sum _ _ fun i _ => continuous_function_sum _ _ fun l _ => hFc j i l
  have hPK (j : AuxiliarySlot) : HasCompactSupport (P a j) := by
    rw [haSum]
    exact compact_finsetSum _ _ fun i _ => compact_finsetSum _ _ fun l _ => hFK j i l
  have hEst' (j : AuxiliarySlot) (i k : Axis) :
      lpNorm (H a j i k) 4 volume ≤ C * ∑ l : AuxiliarySlot, lpNorm (P a l) 4 volume := by
    apply le_of_tendsto_of_tendsto (endSmooth_norm_tendsto (hHc j i k) (hHK j i k))
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ => endSmooth_norm_tendsto (hPc l) (hPK l)))
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [← hH]
    simp_rw [← hP]
    have hj : auxiliarySlot (b n) j = (u n j : Function3) := by
      rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl
    simp only [H, hj]
    exact hEst (u n) j i k
  unfold auxiliaryHessianL4
  refine (Finset.sum_le_sum (fun l _ => hEst' l.1.1 l.2 l.1.2)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, mul_assoc, P]

theorem exists_cutoff_hessian_L4_C2 (c : Constants) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ : Function3} {a : Aux}, ContDiff ℝ 2 χ →
      HasCompactSupport χ → (∀ j, ContDiff ℝ 2 (auxiliarySlot a j)) →
      auxiliaryHessianL4 (cutAux χ a) ≤
        C * ∑ j : AuxiliarySlot, lpNorm
          (divergence (fun i x => physicalVacuumFlux c (cutAux χ a) x i j)) 4 volume := by
  obtain ⟨C,hC,h⟩ := exists_compactAux_hessian_L4_C2 c
  refine ⟨C,hC, fun {χ a} hχ hχK ha => h (a := cutAux χ a) ?_ ?_⟩
  · intro j
    rw [auxiliarySlot_cutAux]
    exact hχ.mul (ha j)
  · intro j
    rw [auxiliarySlot_cutAux]
    exact hχK.mul_right

end QG.Scalar.Geometry.AuxiliaryPrice
