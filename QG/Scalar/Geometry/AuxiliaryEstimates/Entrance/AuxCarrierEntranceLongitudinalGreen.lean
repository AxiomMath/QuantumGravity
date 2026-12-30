import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceRegularizedKernel
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceNewtonApproximation
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceVectorGreenSurface
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxNewtonTail

/-! The exact signed Green representation of the longitudinal equation
with an integrable value source and an inverse-square flux. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem partialD_reflect {f : Function3} {x y : Space3}
    (hf : DifferentiableAt ℝ f (x-y)) (k : Axis) :
    partialD (fun z => f (x-z)) k y = -partialD f k (x-y) := by
  have hd := hf.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  show fderiv ℝ (fun z => f (x-z)) y (axis k) = _
  rw [show fderiv ℝ (fun z => f (x-z)) y = _ from hd.fderiv]
  simp [partialD]

private theorem vectorLap_reflect {G : Vector3} (hG : ∀ j, ContDiff ℝ 2 (G j))
    (x y : Space3) (i : Axis) :
    vectorLap (fun j z => G j (x-z)) i y = vectorLap G i (x-y) := by
  have h₁ (j : Axis) : ContDiff ℝ 1 (G j) := (hG j).of_le (by decide)
  have hD (j k : Axis) : partialD (fun z => G j (x-z)) k =
      fun z => -partialD (G j) k (x-z) := by
    funext z
    exact partialD_reflect ((h₁ j).differentiable one_ne_zero (x-z)) k
  have hDiv : divergence (fun j z => G j (x-z)) = fun z => -divergence G (x-z) := by
    funext z
    simp only [divergence, hD, Finset.sum_neg_distrib]
  have hDiff (j k : Axis) : DifferentiableAt ℝ (partialD (G j) k) (x-y) :=
    (partialD_smooth (m := 1) (hG j) k).differentiable one_ne_zero (x-y)
  have hdiv := (divergence_smooth hG).differentiable one_ne_zero (x-y)
  have hDD (f : Function3) (hf : DifferentiableAt ℝ f (x-y)) (k : Axis) :
      partialD (fun z => -f (x-z)) k y = partialD f k (x-y) := by
    rw [show (fun z => -f (x-z)) = fun z => (-1 : ℝ) * f (x-z) by simp, partialD_scale]
    dsimp only
    rw [partialD_reflect hf]
    ring
  simp only [vectorLap, grad2, hD, hDiv, hDD _ hdiv, hDD _ (hDiff _ _)]

private theorem integrable_newton_majorant {v : Function3} (hv : Continuous v)
    (hi : Integrable v) (x : Space3) : Integrable (fun y => ‖x-y‖⁻¹ * ‖v y‖) := by
  let N (y : Space3) := truncatedNewtonKernel 1 (x-y)
  have hN := ((volume : Measure Space3).measurePreserving_sub_left x).integrable_comp_of_integrable
    (truncatedNewtonKernel_integrable 1)
  obtain ⟨B,hB⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hv.continuousOn
  apply ((hN.const_mul B).add hi.norm).mono'
    (((continuous_const.sub continuous_id).norm.measurable.inv.aestronglyMeasurable).mul hi.norm.aestronglyMeasurable)
  refine .of_forall fun y => ?_
  change ‖‖x-y‖⁻¹ * ‖v y‖‖ ≤ B * N y + ‖v y‖
  rw [Real.norm_of_nonneg (by positivity)]
  have hZ : ‖x-y‖ = ‖y-x‖ := norm_sub_rev _ _
  by_cases hy : ‖x-y‖ < 1
  · have hNear : y ∈ closedBall x 1 := by rw [mem_closedBall, dist_eq_norm, ← hZ]; exact hy.le
    have he : N y = ‖x-y‖⁻¹ := by simp [N, truncatedNewtonKernel, hy]
    rw [he]
    exact ((mul_le_mul_of_nonneg_left (hB y hNear) (inv_nonneg.mpr (norm_nonneg _))).trans_eq
      (mul_comm _ _)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have he : N y = 0 := by simp [N, truncatedNewtonKernel, hy]
    rw [he, mul_zero, zero_add]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_of_not_gt hy))

private theorem integrable_flux_majorant {f : Function3} (hf : Continuous f)
    {D : ℝ} (hD : 0 ≤ D) (hF : ∀ᵐ y ∂volume, ‖f y‖ ≤ D * (‖y‖ ^ 2)⁻¹)
    (x : Space3) (hx : 0 < ‖x‖) :
    Integrable (fun y => (‖x-y‖ ^ 2)⁻¹ * ‖f y‖) := by
  let K (z : Space3) : ℝ := (‖z‖ ^ 2)⁻¹
  have hm : Measurable K := by unfold K; fun_prop
  have h := (derivative_newton_tail zero_le_one hD hm hf.measurable
    (fun z => by simp [K, Real.norm_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹)])
    hF x hx).1.norm
  have hnonneg (z : Space3) : 0 ≤ K z := by unfold K; positivity
  simpa only [norm_mul, Real.norm_of_nonneg (hnonneg _), K] using h

private theorem ae_sub_ne_zero (x : Space3) :
    ∀ᵐ y ∂volume, x-y ≠ 0 := by
  rw [ae_iff]
  rw [show {y : Space3 | ¬ x-y ≠ 0} = {x} by ext y; simp [sub_eq_zero, eq_comm]]
  exact measure_singleton x

private theorem integrable_regularized_convolution {K W f : Function3} {C : ℝ}
    (hK : Continuous K) (hf : Continuous f) (x : Space3)
    (hi : Integrable (fun y => W (x-y) * ‖f y‖))
    (hBound : ∀ z, z ≠ 0 → ‖K z‖ ≤ C * W z) :
    Integrable (fun y => K (x-y) * f y) := by
  apply (hi.const_mul C).mono'
    ((hK.comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  filter_upwards [ae_sub_ne_zero x] with y hy
  change ‖K (x-y) * f y‖ ≤ C * (W (x-y) * ‖f y‖)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hBound _ hy) (norm_nonneg _)

private theorem tendsto_regularized_convolution {K : ℝ → Function3} {L W f : Function3} {C : ℝ}
    (hK : ∀ ε, 0 < ε → Continuous (K ε)) (hf : Continuous f) (x : Space3)
    (hi : Integrable (fun y => W (x-y) * ‖f y‖))
    (hBound : ∀ ε, 0 < ε → ∀ z, z ≠ 0 → ‖K ε z‖ ≤ C * W z)
    (hLimit : ∀ z, z ≠ 0 → Tendsto (fun ε : ℝ => K ε z) (𝓝[>] 0) (𝓝 (L z))) :
    Tendsto (fun ε : ℝ => ∫ y, K ε (x-y) * f y) (𝓝[>] 0) (𝓝 (∫ y, L (x-y) * f y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * (W (x-y) * ‖f y‖)) ?_ ?_
    (hi.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (((hK ε hε).comp (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_sub_ne_zero x] with y hy
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hBound ε hε _ hy) (norm_nonneg _)
  · filter_upwards [ae_sub_ne_zero x] with y hy
    exact (hLimit _ hy).mul_const (f y)

private theorem reflected_kernel_exterior {ε : ℝ} (hε : 0 < ε) (x : Space3) (i : Axis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space3, max 1 (2 * ‖x‖) ≤ ‖y‖ → ∀ j,
      ‖regularizedLongitudinalGreen ε j i (x-y)‖ ≤ C * ‖y‖ ^ (-1 : ℝ) ∧
      ∀ k, ‖partialD (fun z => regularizedLongitudinalGreen ε j i (x-z)) k y‖ ≤ C * ‖y‖ ^ (-2 : ℝ) := by
  let C := 96 / (32 * Real.pi)
  refine ⟨C, by positivity, fun y hy j => ?_⟩
  have hY : 0 < ‖y‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hy)
  have hTriangle : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    calc
      ‖y‖ = ‖x-(x-y)‖ := by rw [show x-(x-y) = y by abel]
      _ ≤ _ := norm_sub_le _ _
  have hHalf : ‖y‖ / 2 ≤ ‖x-y‖ := by
    have h := (le_max_right 1 (2 * ‖x‖)).trans hy
    linarith
  have hNZ : x-y ≠ 0 := norm_pos_iff.mp ((half_pos hY).trans_le hHalf)
  refine ⟨?_,fun k => ?_⟩
  · rw [Real.rpow_neg_one]
    refine (norm_regularizedLongitudinalGreen_le hε j i hNZ).trans ?_
    have hInv := inv_anti₀ (half_pos hY) hHalf
    rw [inv_div] at hInv
    calc
      _ ≤ 12 / (32 * Real.pi) * (2 / ‖y‖) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ ≤ C * ‖y‖⁻¹ := by
        dsimp [C]
        rw [div_eq_mul_inv 2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  · rw [partialD_reflect ((regularizedLongitudinalGreen_smooth hε j i (n := 1)).differentiable
      one_ne_zero _), norm_neg, Real.rpow_neg (norm_nonneg y), Real.rpow_two]
    refine (norm_partialD_regularizedLongitudinalGreen_le hε j i k hNZ).trans ?_
    have hInv := inv_anti₀ (sq_pos_of_pos (half_pos hY)) (pow_le_pow_left₀ (by positivity) hHalf 2)
    calc
      _ ≤ 24 / (32 * Real.pi) * ((‖y‖ / 2) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = C * (‖y‖ ^ 2)⁻¹ := by
        dsimp [C]
        field_simp [Real.pi_ne_zero, hY.ne']
        ring


private theorem integral_regularized_green_zero {U V : Vector3} {F : Axis → Vector3}
    (hU : ∀ j, ContDiff ℝ 2 (U j)) (hF : ∀ j k, ContDiff ℝ 1 (F j k))
    (hEq : ∀ y : Space3, ∀ j, vectorLap U j y + divergence (F j) y = V j y)
    {R D : ℝ} (hD : 0 ≤ D)
    (hUend : ∀ y : Space3, R ≤ ‖y‖ → ∀ j,
      ‖U j y‖ ≤ D * ‖y‖ ^ (-1 / 2 : ℝ) ∧ ∀ k, ‖partialD (U j) k y‖ ≤ D * ‖y‖ ^ (-3 / 2 : ℝ))
    (hFend : ∀ y : Space3, R ≤ ‖y‖ → ∀ j k, ‖F j k y‖ ≤ D * ‖y‖ ^ (-2 : ℝ))
    {ε : ℝ} (hε : 0 < ε) (x : Space3) (i : Axis)
    (hA : ∀ j, Integrable (fun y => regularizedLongitudinalGreen ε j i (x-y) * V j y))
    (hB : ∀ j k, Integrable (fun y => partialD (regularizedLongitudinalGreen ε j i) k (x-y) * F j k y))
    (hM : Integrable (fun y => regularizedNewtonMass ε (x-y) * U i y)) :
    ((∑ j : Axis, ∫ y, regularizedLongitudinalGreen ε j i (x-y) * V j y) +
      (∫ y, regularizedNewtonMass ε (x-y) * U i y)) -
      (∑ j : Axis, ∑ k : Axis, ∫ y, partialD (regularizedLongitudinalGreen ε j i) k (x-y) * F j k y) = 0 := by
  let K (j : Axis) := regularizedLongitudinalGreen ε j i
  let G (j : Axis) : Function3 := fun y => K j (x-y)
  let A (j : Axis) : Function3 := fun y => K j (x-y) * V j y
  let B (j k : Axis) : Function3 := fun y => partialD (K j) k (x-y) * F j k y
  let M : Function3 := fun y => regularizedNewtonMass ε (x-y) * U i y
  have hK (j : Axis) : ContDiff ℝ 2 (K j) := regularizedLongitudinalGreen_smooth hε j i
  have hG (j : Axis) : ContDiff ℝ 2 (G j) := (hK j).comp (contDiff_const.sub contDiff_id)
  have hD₁ (j k : Axis) (y : Space3) : partialD (G j) k y = -partialD (K j) k (x-y) :=
    partialD_reflect (((hK j).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero _) k
  have hD₂ (j : Axis) (y : Space3) : vectorLap G j y = -kr j i * regularizedNewtonMass ε (x-y) := by
    change vectorLap (fun l z => K l (x-z)) j y = _
    rw [vectorLap_reflect hK, vectorLap_regularizedLongitudinalGreen hε]
  have hDiv : divergence (vectorGreenCurrent G U F) =
      fun y => ((∑ j : Axis, A j y) + M y) - ∑ j : Axis, ∑ k : Axis, B j k y := by
    funext y
    rw [vectorGreenCurrent_divergence hG hU hF]
    have hj (j : Axis) :
        G j y * (vectorLap U j y + divergence (F j) y) - vectorLap G j y * U j y +
          (∑ k, partialD (G j) k y * F j k y) =
        A j y + (if j = i then M y else 0) - ∑ k, B j k y := by
      simp_rw [hEq y, hD₂, hD₁, neg_mul, Finset.sum_neg_distrib]
      by_cases hj : j = i <;> simp [hj, kr, G, A, B, M] <;> ring
    simp only [hj, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hA' : Integrable (fun y => ∑ j : Axis, A j y) :=
    integrable_finsetSum _ (fun j _ => hA j)
  have hB' (j : Axis) : Integrable (fun y => ∑ k : Axis, B j k y) :=
    integrable_finsetSum _ (fun k _ => hB j k)
  have hB'' : Integrable (fun y => ∑ j : Axis, ∑ k : Axis, B j k y) :=
    integrable_finsetSum _ (fun j _ => hB' j)
  have hI : Integrable (divergence (vectorGreenCurrent G U F)) := by
    rw [hDiv]
    exact (hA'.add hM).sub hB''
  obtain ⟨C,hC,hExterior⟩ := reflected_kernel_exterior hε x i
  let T := max R (max 1 (2 * ‖x‖))
  have hSurf := vectorGreenCurrent_surface_zero (R := T) hC hD
    (fun y hy j => (hExterior y ((le_max_right _ _).trans hy) j).1)
    (fun y hy j k => (hExterior y ((le_max_right _ _).trans hy) j).2 k)
    (fun y hy j => (hUend y ((le_max_left _ _).trans hy) j).1)
    (fun y hy j k => (hUend y ((le_max_left _ _).trans hy) j).2 k)
    (fun y hy j k => hFend y ((le_max_left _ _).trans hy) j k)
  have hZero := tendsto_nhds_unique (surface_limit (vectorGreenCurrent_smooth hG hU hF) hI) hSurf
  rw [hDiv] at hZero
  have hM' : Integrable M := hM
  have hAM : Integrable (fun y => (∑ j : Axis, A j y) + M y) := hA'.add hM'
  have hAi (j : Axis) : Integrable (A j) := hA j
  have hBi (j k : Axis) : Integrable (B j k) := hB j k
  change (∫ y, ((∑ j : Axis, A j y) + M y) - ∑ j : Axis, ∑ k : Axis, B j k y) = 0 at hZero
  rw [integral_sub hAM hB'', integral_add hA' hM',
    integral_finsetSum _ (fun j _ => hAi j), integral_finsetSum _ (fun j _ => hB' j)] at hZero
  simp_rw [integral_finsetSum _ (fun k _ => hBi _ k)] at hZero
  exact hZero

/-- Signed longitudinal Newton representation on spatial Lebesgue measure.
The potentials and their gradients have the stated exterior bounds. The flux
has an a.e. global inverse-square envelope and the same pointwise rate at infinity. -/
theorem longitudinal_newton_with_flux {U V : Vector3} {F : Axis → Vector3}
    (hU : ∀ j, ContDiff ℝ 2 (U j)) (hV : ∀ j, Continuous (V j))
    (hVi : ∀ j, Integrable (V j)) (hF : ∀ j k, ContDiff ℝ 1 (F j k))
    (hEq : ∀ y : Space3, ∀ j, vectorLap U j y + divergence (F j) y = V j y)
    {R D : ℝ} (hD : 0 ≤ D)
    (hUend : ∀ y : Space3, R ≤ ‖y‖ → ∀ j,
      ‖U j y‖ ≤ D * ‖y‖ ^ (-1 / 2 : ℝ) ∧ ∀ k, ‖partialD (U j) k y‖ ≤ D * ‖y‖ ^ (-3 / 2 : ℝ))
    (hFend : ∀ y : Space3, R ≤ ‖y‖ → ∀ j k, ‖F j k y‖ ≤ D * ‖y‖ ^ (-2 : ℝ))
    (hFae : ∀ j k, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂volume, ‖F j k y‖ ≤ M * (‖y‖ ^ 2)⁻¹)
    (x : Space3) (hx : 0 < ‖x‖) (i : Axis) :
    U i x = -(∑ j : Axis, ∫ y, longitudinalGreen j i (x-y) * V j y) +
      ∑ j : Axis, ∑ k : Axis, ∫ y, longitudinalGreenGradient j i k (x-y) * F j k y := by
  let A (ε : ℝ) (j : Axis) : Function3 := fun y => regularizedLongitudinalGreen ε j i (x-y) * V j y
  let B (ε : ℝ) (j k : Axis) : Function3 := fun y =>
    partialD (regularizedLongitudinalGreen ε j i) k (x-y) * F j k y
  let M (ε : ℝ) : Function3 := fun y => regularizedNewtonMass ε (x-y) * U i y
  have hVi' (j : Axis) := integrable_newton_majorant (hV j) (hVi j) x
  have hFi (j k : Axis) : Integrable (fun y => (‖x-y‖ ^ 2)⁻¹ * ‖F j k y‖) := by
    obtain ⟨C,hC,hCae⟩ := hFae j k
    exact integrable_flux_majorant (hF j k).continuous hC hCae x hx
  have hKs (ε : ℝ) (hε : 0 < ε) (j : Axis) : Continuous (regularizedLongitudinalGreen ε j i) :=
    (regularizedLongitudinalGreen_smooth hε j i (n := 1)).continuous
  have hDs (ε : ℝ) (hε : 0 < ε) (j k : Axis) :
      Continuous (partialD (regularizedLongitudinalGreen ε j i) k) :=
    partialD_continuous (regularizedLongitudinalGreen_smooth hε j i) k
  have hBound : ∃ C : ℝ, ∀ y, ‖U i y‖ ≤ C := by
    let T := max 1 R
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space3) T).exists_bound_of_continuousOn
      (hU i).continuous.continuousOn
    refine ⟨max C D, fun y => ?_⟩
    by_cases hy : ‖y‖ ≤ T
    · exact (hC y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
    · have hT := (lt_of_not_ge hy).le
      have h₁ : 1 ≤ ‖y‖ := (le_max_left 1 R).trans hT
      have hPow : ‖y‖ ^ (-1 / 2 : ℝ) ≤ 1 := by
        rw [← Real.rpow_zero ‖y‖]
        exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
      exact ((hUend y ((le_max_right 1 R).trans hT) i).1.trans
        (mul_le_of_le_one_right hD hPow)).trans (le_max_right _ _)
  obtain ⟨Ubound,hUb⟩ := hBound
  have hEq₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((∑ j : Axis, ∫ y, A ε j y) + (∫ y, M ε y)) -
        (∑ j : Axis, ∑ k : Axis, ∫ y, B ε j k y) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_regularized_green_zero hU hF hEq hD hUend hFend hε x i
      (fun j => integrable_regularized_convolution (hKs ε hε j) (hV j) x (hVi' j)
        (fun _ hz => norm_regularizedLongitudinalGreen_le hε j i hz))
      (fun j k => integrable_regularized_convolution (hDs ε hε j k) (hF j k).continuous x (hFi j k)
        (fun _ hz => norm_partialD_regularizedLongitudinalGreen_le hε j i k hz))
      (integrable_regularizedNewtonMass_mul hε (hU i).continuous hUb x)
  have hA (j : Axis) : Tendsto (fun ε : ℝ => ∫ y, A ε j y) (𝓝[>] 0)
      (𝓝 (∫ y, longitudinalGreen j i (x-y) * V j y)) :=
    tendsto_regularized_convolution (fun ε hε => hKs ε hε j) (hV j) x (hVi' j)
      (fun ε hε _ hz => norm_regularizedLongitudinalGreen_le hε j i hz)
      (fun _ hz => tendsto_regularizedLongitudinalGreen j i hz)
  have hB (j k : Axis) : Tendsto (fun ε : ℝ => ∫ y, B ε j k y) (𝓝[>] 0)
      (𝓝 (∫ y, longitudinalGreenGradient j i k (x-y) * F j k y)) :=
    tendsto_regularized_convolution (fun ε hε => hDs ε hε j k) (hF j k).continuous x (hFi j k)
      (fun ε hε _ hz => norm_partialD_regularizedLongitudinalGreen_le hε j i k hz)
      (fun _ hz => tendsto_partialD_regularizedLongitudinalGreen j i k hz)
  have hM := tendsto_integral_regularizedNewtonMass_mul (hU i).continuous hUb x
  have ha := tendsto_finsetSum Finset.univ (fun j _ => hA j)
  have hb := tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum Finset.univ (fun k _ => hB j k))
  have h := (ha.add hM).sub hb
  have hZero := tendsto_nhds_unique h (tendsto_const_nhds.congr' (.mono hEq₀ fun _ he => he.symm))
  linarith

end QG.Scalar.Geometry.AuxiliaryPrice
