import QG.Scalar.Integration.LocalTests.RegisteredTensorProfile
import QG.Scalar.Geometry.CalibrationNative.NativeFractionFitRegularity

/-! Smoothness and integrability of the compact annular tensor profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.TensorTests
open Fields.ScalarConversion (annulusLower annulusUpper bump bump_smooth bump_support)
open Geometry.NativeFractionFitRegularity (contDiffOn_integral_of_sections)
open private four_le_annulusLower bump_zero_upper from QG.Scalar.Fields.Occupation.ScalarConversion

set_option autoImplicit false

private theorem bump_eventually_zero {a : ℝ} (ha : 0 < a) (j : ℕ) :
    bump a j =ᶠ[𝓝 (0 : Space3)] fun _ => 0 := by
  have hLower : 0 < annulusLower a j := (by positivity : 0 < 4 * a).trans_le
    (four_le_annulusLower ha j)
  have hNear : ∀ᶠ k : Space3 in 𝓝 0, ‖k‖ < annulusLower a j :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds (by simpa only [norm_zero] using hLower))
  filter_upwards [hNear] with k hk
  by_contra hNonzero
  have hSupport : k ∈ Function.support (bump a j) := hNonzero
  rw [bump_support ha j] at hSupport
  exact (not_lt_of_ge hk.le) hSupport.1

private theorem contraction_smooth (v : Fibre) : ContDiff ℝ ∞ (contraction v) := by
  have hCoord (i : Axis) : ContDiff ℝ ∞ (fun k : Space3 => (k i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) i).contDiff
  unfold contraction
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((hCoord i).mul (hCoord j)).mul contDiff_const

/-- The annular bumps remove the singularities of both daughter screens. -/
theorem raw_smooth {a : ℝ} (ha : 0 < a) (j : ℕ) (v : Fibre) (s : Spins 2) :
    ContDiff ℝ ∞ (fun z : Space3 × Space3 => raw a j z.1 z.2 v s) := by
  let daughter (z : Space3 × Space3) := z.1 - z.2
  have hDaughter : ContDiff ℝ ∞ daughter := contDiff_fst.sub contDiff_snd
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hk : z.2 = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hAt : Tendsto (fun q : Space3 × Space3 => q.2) (𝓝 z) (𝓝 (0 : Space3)) := by
      rw [← hk]
      exact continuous_snd.continuousAt
    filter_upwards [(bump_eventually_zero ha j).comp_tendsto hAt] with q hq
    change bump a j q.2 = 0 at hq
    simp [raw, hq]
  by_cases hl : daughter z = 0
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have hAt : Tendsto daughter (𝓝 z) (𝓝 (0 : Space3)) := by
      rw [← hl]
      exact hDaughter.continuous.continuousAt
    filter_upwards [(bump_eventually_zero ha j).comp_tendsto hAt] with q hq
    change bump a j (q.1 - q.2) = 0 at hq
    simp [raw, hq]
  have hBumps : ContDiff ℝ ∞ (fun q : Space3 × Space3 =>
      ((bump a j q.2 * bump a j (daughter q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((bump_smooth a j).comp contDiff_snd).mul ((bump_smooth a j).comp hDaughter))
  have hContraction : ContDiff ℝ ∞ (fun q : Space3 × Space3 =>
      contraction v q.2 + contraction v (daughter q)) :=
    ((contraction_smooth v).comp contDiff_snd).add ((contraction_smooth v).comp hDaughter)
  have hOverlap : ContDiffAt ℝ ∞ (fun q : Space3 × Space3 => overlap q.2 (daughter q) s) z := by
    unfold overlap
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
      ((contDiffAt_screenCoordinate (tt i l) (s 0) hk).comp z contDiff_snd.contDiffAt).mul
        ((contDiffAt_screenCoordinate (tt i l) (s 1) hl).comp z hDaughter.contDiffAt)
  exact (hBumps.contDiffAt.mul hContraction.contDiffAt).mul hOverlap

private def density (a : ℝ) (j : ℕ) (v : Fibre) (z : Space3 × Space3) : ℝ :=
  ∑ s, ‖raw a j z.1 z.2 v s‖ ^ 2

private theorem density_smooth {a : ℝ} (ha : 0 < a) (j : ℕ) (v : Fibre) :
    ContDiff ℝ ∞ (density a j v) :=
  ContDiff.sum fun s _ => (raw_smooth ha j v s).norm_sq ℝ

private theorem density_zero {a : ℝ} (ha : 0 < a) (j : ℕ) (v : Fibre) (z : Space3 × Space3)
    (h : annulusUpper a j ≤ ‖z.2‖ ∨ annulusUpper a j ≤ ‖z.1 - z.2‖) : density a j v z = 0 := by
  rcases h with h | h
  · simp [density, raw, bump_zero_upper ha h]
  · simp [density, raw, bump_zero_upper ha h]

private theorem density_compact {a : ℝ} (ha : 0 < a) (j : ℕ) (v : Fibre) :
    HasCompactSupport (density a j v) := by
  let R := annulusUpper a j
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Space3) (2 * R)).prod (isCompact_closedBall (0 : Space3) R))
  rintro ⟨p, k⟩ hz
  have hk : ‖k‖ < R := lt_of_not_ge fun h => hz (density_zero ha j v (p, k) (Or.inl h))
  have hl : ‖p - k‖ < R := lt_of_not_ge fun h => hz (density_zero ha j v (p, k) (Or.inr h))
  have hp : ‖p‖ ≤ 2 * R := by
    calc
      ‖p‖ = ‖p - k + k‖ := by rw [sub_add_cancel]
      _ ≤ ‖p - k‖ + ‖k‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hl, hk]
  exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hp,
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hk.le⟩

/-- Each total momentum has an integrable outgoing squared density. -/
theorem density_integrable {a : ℝ} (ha : 0 < a) (j : ℕ) (p : Space3) (v : Fibre) :
    Integrable (fun k : Space3 => ∑ s, ‖raw a j p k v s‖ ^ 2) volume := by
  change Integrable (fun k : Space3 => density a j v (p, k)) volume
  have hSection : Continuous (fun k : Space3 => density a j v (p, k)) :=
    (density_smooth ha j v).continuous.comp (continuous_const.prodMk continuous_id)
  apply hSection.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space3) (annulusUpper a j))
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun hn => hk (density_zero ha j v (p, k) (Or.inl hn.le))

private theorem power_smooth {a : ℝ} (ha : 0 < a) (j : ℕ) (v : Fibre) :
    ContDiff ℝ ∞ (fun p => power a j p v) := by
  let G := density a j v
  let K := Metric.closedBall (0 : Space3) (annulusUpper a j)
  have hPower : (fun p => power a j p v) = fun p => ∫ k in K, G (p, k) := by
    funext p
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk =>
      density_zero ha j v (p, k) (Or.inl (by
        have hn : ¬ ‖k‖ ≤ annulusUpper a j := by
          simpa only [K, Metric.mem_closedBall, dist_zero_right] using hk
        exact (lt_of_not_ge hn).le)))).symm
  rw [hPower]
  apply contDiffOn_univ.mp
  apply contDiffOn_infty.mpr
  intro m
  have hG : ContDiff ℝ ∞ G := density_smooth ha j v
  obtain ⟨C, hC₀, hC⟩ := (density_compact ha j v).exists_bound_iteratedFDeriv hG m
  refine contDiffOn_integral_of_sections (μ := volume.restrict K) m isOpen_univ
    (f := fun k p => G (p, k))
    (fun k => (hG.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const))
    (fun p _ => (hG.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
    (W := fun _ _ => C) (fun _ _ => integrableOn_const measure_closedBall_lt_top.ne) ?_
  intro i hi p _ k
  let L := ContinuousLinearMap.inl ℝ Space3 Space3
  let T (z : Space3 × Space3) := G (z + (0, k))
  have hT : ContDiff ℝ ∞ T := hG.comp (contDiff_id.add contDiff_const)
  have hEq : (fun q => G (q, k)) = T ∘ L := by
    funext q
    simp [T, L]
  rw [hEq, L.iteratedFDeriv_comp_right hT p (by simp)]
  have hTranslation : iteratedFDeriv ℝ i T (L p) = iteratedFDeriv ℝ i G (p, k) := by
    dsimp only [T]
    rw [iteratedFDeriv_comp_add_right]
    simp [L]
  rw [hTranslation]
  have hNorm := (iteratedFDeriv ℝ i G (p, k)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hNorm
  refine hNorm.trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC i hi (p, k)))
  exact pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inl_le_one ℝ Space3 Space3)

/-- The squared axial normalization is smooth at every nonzero momentum. -/
theorem mass_smoothAt {a : ℝ} (ha : 0 < a) (j : ℕ) {p : Space3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (mass a j) p := by
  have hAxis : ContDiffAt ℝ ∞ (fun q : Space3 => ‖q‖ • axis 0) p :=
    (contDiffAt_norm ℝ hp).smul contDiffAt_const
  exact (((power_smooth ha j (axialTensor 1 0)).contDiffAt).comp p hAxis).div_const 2


end QG.Scalar.Integration.RegisteredTensor
