import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionHighActive

/-! One-particle active norm bounds for the staged scalar and pair
conversions. The tensor dyads enter through their ordinary (L²) norms. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Boson.Removal
open QG.Scalar.Integration.RegisteredSpeciesConversion
open QG.Scalar.Binding.BindingSourceFubini (productFubini)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open ScalarConversion
open private scalarKet extractSpin from QG.Scalar.Fields.Occupation.ScalarConversionFock
open private stageIntoLowSpace from QG.Scalar.Fields.Occupation.ScalarConversionStage
open private pairSourceRegion_measurable pairTargetRegion_measurable
  from QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion

private theorem position_active_lp_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (u : Lp ℂ 2 μ) :
    ‖u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂μ := by
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hc : (∫ p, ((‖u p‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hi
  rw [integral_complex_ofReal] at hc
  exact (Complex.ofReal_injective hc).symm

private theorem position_active_disjoint_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (I : Finset ℕ) (S : ℕ → Set X) (hDisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (u : Lp ℂ 2 μ) (f : ℕ → Lp ℂ 2 μ) (hRead : ∀ i, f i =ᵐ[μ] (S i).indicator u) :
    ∑ i ∈ I, ‖f i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  simp_rw [position_active_lp_sq]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (f i)).integrable_norm_pow (by decide))]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => (Lp.memLp (f i)).integrable_norm_pow (by decide)))
    ((Lp.memLp u).integrable_norm_pow (by decide))
  filter_upwards [ae_all_iff.mpr hRead] with p hp
  by_cases h : ∃ i ∈ I, p ∈ S i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi (fun k _ hki => by
      rw [hp k, indicator_of_notMem (fun hpk => Set.disjoint_left.mp (hDisj hki) hpk hpi), norm_zero]
      norm_num), hp i, indicator_of_mem hpi]
  · rw [Finset.sum_eq_zero (fun i hi => by
      rw [hp i, indicator_of_notMem (fun hpi => h ⟨i,hi,hpi⟩), norm_zero]
      norm_num)]
    positivity

private theorem position_active_orthogonal_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (I : Finset ℕ) (f : ℕ → E)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ I, f i‖ ^ 2 = ∑ i ∈ I, ‖f i‖ ^ 2 := by
  have he : ⟪∑ i ∈ I, f i, ∑ i ∈ I, f i⟫_ℂ = ∑ i ∈ I, ⟪f i, f i⟫_ℂ := by
    simp only [sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i hi =>
      Finset.sum_eq_single_of_mem i hi (fun j hj hji => h j hj i hi hji)
  have hRe (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simpa only [Complex.re_sum, hRe] using congrArg Complex.re he

/-- A uniform norm on the installed tensor dyads bounds the total active
pair transfer. The incident bands and receiving annuli are disjoint. -/
theorem position_stage_pair_norm (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hD : ∀ i ∈ stageLabels B, ‖D i‖ ≤ L) :
    ‖stagePairTransfer D c a B‖ ≤ L := by
  apply opNorm_le_bound _ hL
  intro u
  let I := stageLabels B
  let f (i : ℕ) := stageWeight B i • pairDyad D c a B i u
  have hSource : Pairwise (fun i k => Disjoint (pairSourceRegion c a B i) (pairSourceRegion c a B k)) := by
    intro i k hik
    exact Set.disjoint_left.mpr (fun p hi hk =>
      Set.disjoint_left.mp (lowBands_disjoint ha hik) hi.2.1 hk.2.1)
  have hTarget : Pairwise (fun i k => Disjoint (pairTargetRegion c a B i) (pairTargetRegion c a B k)) := by
    intro i k hik
    exact Set.disjoint_left.mpr (fun p hi hk =>
      Set.disjoint_left.mp (annuli_disjoint ha hik) (hi 0).2.1 (hk 0).2.1)
  have hOrth (i : ℕ) (_ : i ∈ I) (k : ℕ) (_ : k ∈ I) (hik : i ≠ k) : ⟪f i, f k⟫_ℂ = 0 := by
    change ⟪stageWeight B i • pairDyad D c a B i u, stageWeight B k • pairDyad D c a B k u⟫_ℂ = 0
    rw [show (stageWeight B i) • pairDyad D c a B i u =
      (stageWeight B i : ℂ) • pairDyad D c a B i u from rfl,
      show (stageWeight B k) • pairDyad D c a B k u =
      (stageWeight B k : ℂ) • pairDyad D c a B k u from rfl,
      inner_smul_left, inner_smul_right]
    suffices he : ⟪pairDyad D c a B i u, pairDyad D c a B k u⟫_ℂ = 0 by simp [he]
    rw [L2.inner_def, ← integral_zero]
    apply integral_congr_ae
    filter_upwards [pairDyad_support D c a B i u, pairDyad_support D c a B k u] with p hi hk
    by_cases hz : pairDyad D c a B i u p = 0
    · rw [hz, inner_zero_left]
    · have hz' : pairDyad D c a B k u p = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp (hTarget hik) (hi hz) (hk hne)
      rw [hz', inner_zero_right]
  have hTerm (i : ℕ) (hi : i ∈ I) : ‖f i‖ ≤ L * ‖pairSourceCut c a B i u‖ := by
    have hWeight := stageTaper_range ((2 : ℝ)^i / stageScale B)
    change 0 ≤ stageWeight B i ∧ stageWeight B i ≤ 1 at hWeight
    rw [show ‖f i‖ = stageWeight B i * ‖pairDyad D c a B i u‖ by
      simp only [f, norm_smul, Real.norm_of_nonneg hWeight.1]]
    refine (mul_le_of_le_one_left (norm_nonneg _) hWeight.2).trans ?_
    have hOut : ‖pairTargetCut c a B i‖ ≤ 1 := hardModeCut_norm _
    calc
      _ ≤ ‖D i (pairSourceCut c a B i u)‖ := by
        simpa only [pairDyad, comp_apply, one_mul] using
          (pairTargetCut c a B i).le_of_opNorm_le hOut (D i (pairSourceCut c a B i u))
      _ ≤ _ := (D i).le_of_opNorm_le (hD i hi) _
  have hCut := position_active_disjoint_norm I (pairSourceRegion c a B) hSource u
    (fun i => pairSourceCut c a B i u)
    (fun i => hardModeCut_ae (pairSourceRegion_measurable c a B i) u)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply]
  change ‖∑ i ∈ I, f i‖ ^ 2 ≤ (L * ‖u‖) ^ 2
  rw [position_active_orthogonal_sum I f hOrth, mul_pow]
  calc
    _ ≤ ∑ i ∈ I, L ^ 2 * ‖pairSourceCut c a B i u‖ ^ 2 :=
      Finset.sum_le_sum fun i hi => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hTerm i hi) _
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hCut (sq_nonneg L)

/-- The scalar active transfer is a contraction on its literal momentum
carrier, by orthogonality of the normalized daughters of distinct dyads. -/
theorem position_stage_scalar_norm (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ‖stageTransfer c ha B‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  let I := stageLabels B
  let f (i : ℕ) := stageWeight B i • stageDyad c ha B i u
  have hSource : Pairwise (fun i k => Disjoint (stageBand c a B i) (stageBand c a B k)) := by
    intro i k hik
    exact Set.disjoint_left.mpr (fun p hi hk =>
      Set.disjoint_left.mp (lowBands_disjoint ha hik) hi.1 hk.1)
  have hOrth (i : ℕ) (_ : i ∈ I) (k : ℕ) (_ : k ∈ I) (hik : i ≠ k) : ⟪f i, f k⟫_ℂ = 0 := by
    change ⟪(stageWeight B i : ℂ) • stageDyad c ha B i u,
      (stageWeight B k : ℂ) • stageDyad c ha B k u⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, ← adjoint_inner_right,
      stageDyad_adjoint_other c ha B hik, inner_zero_right]
    simp
  have hTerm (i : ℕ) : ‖f i‖ ≤ ‖stageSource c a B i u‖ := by
    have hWeight := stageTaper_range ((2 : ℝ)^i / stageScale B)
    change 0 ≤ stageWeight B i ∧ stageWeight B i ≤ 1 at hWeight
    rw [show ‖f i‖ = stageWeight B i * ‖stageDyad c ha B i u‖ by
      simp only [f, norm_smul, Real.norm_of_nonneg hWeight.1]]
    refine (mul_le_of_le_one_left (norm_nonneg _) hWeight.2).trans_eq ?_
    change ‖ScalarConversion.isometry ha i (stageIntoLowSpace c a B i u)‖ = _
    rw [LinearIsometry.norm_map]
    rfl
  have hCut := position_active_disjoint_norm I (stageBand c a B) hSource u
    (fun i => stageSource c a B i u) (fun i => stageSource_ae c a B i u)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [stageTransfer, _root_.sum_apply, _root_.smul_apply]
  change ‖∑ i ∈ I, f i‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [position_active_orthogonal_sum I f hOrth]
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hTerm i) _).trans hCut

private theorem position_mode_scalar_norm (n : ℕ) : ‖modeScalar n‖ ≤ 1 := by
  have hKet : ‖scalarKet n‖ = 1 := by
    unfold scalarKet
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [measureReal_def]
  have hE : ‖extractSpin n‖ ≤ 1 := by rw [extractSpin, innerSL_apply_norm, hKet]
  apply opNorm_le_bound _ zero_le_one
  intro u
  let ψ := productFubini (volume : Measure (Shell n)) (count : Measure (Spins n))
  change ‖((extractSpin n).compLpL 2 volume) (ψ u)‖ ≤ 1 * ‖u‖
  have hNorm : ‖ψ u‖ = ‖u‖ := ψ.norm_map u
  exact (((extractSpin n).compLpL 2 volume).le_of_opNorm_le
    (((extractSpin n).norm_compLpL_le (p := 2) (μ := (volume : Measure (Shell n)))).trans hE) _).trans_eq
      (congrArg (fun x : ℝ => 1*x) hNorm)

/-- The scalar active conversion stays a contraction after imposing and
reading the physical scalar tags. -/
theorem position_stage_scalar_mode_norm (c : Constants) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ‖stageModeTransfer c ha B‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro u
  let v := modeScalar 1 u
  let x := shellOne v
  let y := stageTransfer c ha B x
  have hAdj : ‖(modeScalar 3).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact position_mode_scalar_norm 3
  change ‖(modeScalar 3).adjoint y‖ ≤ 1 * ‖u‖
  rw [one_mul]
  calc
    _ ≤ ‖y‖ := by simpa only [one_mul] using (modeScalar 3).adjoint.le_of_opNorm_le hAdj y
    _ ≤ ‖x‖ := by
      simpa only [one_mul] using (stageTransfer c ha B).le_of_opNorm_le (position_stage_scalar_norm c ha B) x
    _ = ‖v‖ := shellOne.norm_map v
    _ ≤ _ := by simpa only [one_mul] using (modeScalar 1).le_of_opNorm_le (position_mode_scalar_norm 1) u

end QG.Scalar.Dynamics.Radiation
