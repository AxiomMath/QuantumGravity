import QG.Scalar.Integration.Charts.CanonicalLagrangeTime
import QG.Scalar.Integration.Charts.FiniteFlux
import QG.Scalar.Integration.Charts.ProperMotionRegularity

/-! Exterior control of the affine ADM corner on a marked slice. -/

noncomputable section

open Filter MeasureTheory Matrix Metric
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Integration

open QG.ScalarModel
open QG.Geometry (divergence partialD_continuous)
open QG.Geometry.Hamiltonian (pairing)
open QG.Scalar.Geometry.ADM
open QG.Scalar.Fields (affineMetric affineMetric_zero einsteinScalarLagrangeCurrent)
open private matrix_det_smooth matrix_inv_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth
open private tendsto_profile_zero from QG.Scalar.Integration.Charts.ProperMotionRegularity

private def admTimeWeight (G : Tensor) : ℝ :=
  Real.sqrt (spatialBlock G).det / blockLapse G

private abbrev shiftCoefficient (i : Axis) (G : Tensor) : ℝ := shiftOf G i

private theorem admCoefficients_smooth {G : Tensor}
    (hd : 0 < (spatialBlock G).det) (hN : 0 < blockLapseSq G) :
    ContDiffAt ℝ 2 admTimeWeight G ∧ ∀ i, ContDiffAt ℝ 2 (shiftCoefficient i) G := by
  have he (i j : Index) : ContDiffAt ℝ 2 (fun T : Tensor => T i j) G := by
    let entry : Tensor →ₗ[ℝ] ℝ :=
      ⟨⟨fun T => T i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact entry.toContinuousLinearMap.contDiff.contDiffAt
  have hs (i j : Axis) : ContDiffAt ℝ 2 (fun T : Tensor => spatialBlock T i j) G := he _ _
  have hV (i : Axis) : ContDiffAt ℝ 2 (shiftCoefficient i) G :=
    ContDiffAt.sum fun j _ => (matrix_inv_smooth hs hd.ne' i j).mul (he 0 j.succ)
  have hN₂ : ContDiffAt ℝ 2 blockLapseSq G := by
    unfold blockLapseSq dotProduct
    exact (ContDiffAt.sum fun i _ => (he 0 i.succ).mul (hV i)).sub (he 0 0)
  exact ⟨((matrix_det_smooth hs).sqrt hd.ne').div (hN₂.sqrt hN.ne')
    (Real.sqrt_pos.2 hN).ne', hV⟩

private theorem flatADM_positive :
    0 < (spatialBlock flat4).det ∧ 0 < blockLapseSq flat4 := by
  have hB : spatialBlock flat4 = 1 := by ext i j; rfl
  refine ⟨by rw [hB, Matrix.det_one]; norm_num, ?_⟩
  have hrow (i : Axis) : flat4 0 i.succ = 0 := by simp [flat4, assemble]
  norm_num [blockLapseSq, dotProduct, hrow, flat4, assemble]

private def normedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : E →L[ℝ] ℝ := fderiv ℝ f x

private def admCorner (c : Constants) (G U V : Tensor) (i : Axis) : ℝ :=
  let R := normedFDeriv admTimeWeight G
  let S := normedFDeriv (shiftCoefficient i) G
  (R V * S U - R U * S V) / c.gamma

/-- The flat-linearized ADM corner retains both spacetime metric directions
and replaces the background in the two coefficient differentials by Minkowski. -/
def flatAffineTimeShiftCross (c : Constants) (u v : Source) (i : Axis) (q : ScalarModel.Four) : ℝ :=
  admCorner c flat4 (u.1 q) (v.1 q) i

private theorem deriv_adm_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {G U : E} (h : DifferentiableAt ℝ f G) :
    deriv (fun a : ℝ => f (G + a • U)) 0 = fderiv ℝ f G U := by
  have hRay := ((hasDerivAt_id' (0 : ℝ)).smul_const U).const_add G
  have hAt : HasFDerivAt f (fderiv ℝ f G) (G + (0 : ℝ) • U) := by
    simpa only [zero_smul, add_zero] using h.hasFDerivAt
  simpa only [one_smul, Function.comp_def] using (hAt.comp_hasDerivAt 0 hRay).deriv

private theorem affineTimeShiftCross_eq_admCorner
    {g : Metric4} {φ : Function4} {u v : Source} {q : ScalarModel.Four}
    (H : AffineTimePlane g φ u v q) (c : Constants) (i : Axis) :
    affineTimeShiftCross c g u v i q = admCorner c (g q) (u.1 q) (v.1 q) i := by
  have hPos := H.positive _ H.center
  simp only [timePlaneMetric, affineMetric_zero] at hPos
  obtain ⟨hR, hS⟩ := admCoefficients_smooth hPos.2.1.det_pos hPos.2.2
  change (deriv (fun a : ℝ => admTimeWeight (g q + a • v.1 q)) 0 *
      deriv (fun a : ℝ => shiftCoefficient i (g q + a • u.1 q)) 0 -
    deriv (fun a : ℝ => admTimeWeight (g q + a • u.1 q)) 0 *
      deriv (fun a : ℝ => shiftCoefficient i (g q + a • v.1 q)) 0) / c.gamma = _
  simp only [admCorner, normedFDeriv,
    deriv_adm_ray (hR.differentiableAt (by decide)), deriv_adm_ray ((hS i).differentiableAt (by decide))]

private theorem bracket_pos (r : Space3) : 0 < ScalarModel.bracket r := by
  unfold ScalarModel.bracket
  positivity

private theorem norm_le_bracket (r : Space3) : ‖r‖ ≤ ScalarModel.bracket r :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- The regular marked end gives the flat base limit and the componentwise
weight-one bound for its actual marked parameter derivative. -/
theorem markedMetricEnd_of_regularProfile {c : Constants} {Z : ℝ → Development}
    {mark : ℝ → ScalarModel.Four} {O : Set ScalarModel.Four} {I : Set ℝ} {R a : ℝ}
    (hEnd : QG.Canonical.EndFamily.Regular c Z mark O I R) (ha : a ∈ I) :
    Tendsto (fun r : Space3 => (Z a).1 ((mark a).1,r)) (cocompact Space3) (𝓝 flat4) ∧
      ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3, ∀ i j,
        ScalarModel.bracket r * ‖deriv (fun b => (Z b).1 ((mark b).1,r) i j) a‖ ≤ C := by
  choose C hC using fun ij : Index × Index => (hEnd.metric ij.1 ij.2).decay 0
  constructor
  · apply tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h : Tendsto (fun r : Space3 => (Z a).1 ((mark a).1,r) i j - flat4 i j)
        (cocompact Space3) (𝓝 0) :=
      tendsto_profile_zero (R := R) (C := C (i,j)) fun r hr => by
        simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, pow_one] using (hC (i,j) a ha r hr).1
    simpa only [sub_add_cancel, zero_add] using h.add_const (flat4 i j)
  · obtain ⟨maxC, hMax⟩ := (Set.finite_range C).bddAbove
    refine ⟨max maxC 0, le_max_right _ _, ?_⟩
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with r hr i j
    exact (by simpa only [norm_iteratedFDeriv_zero, Nat.zero_add, pow_one, deriv_sub_const]
        using (hC (i,j) a ha r hr).2 :
        ScalarModel.bracket r * ‖deriv (fun b => (Z b).1 ((mark b).1,r) i j) a‖ ≤ C (i,j)).trans
      ((hMax ⟨(i,j), rfl⟩).trans (le_max_left _ _))

private theorem scaledTensor_bounded {U : Space3 → Tensor} {k : ℕ}
    (h : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r ^ k * ‖U r i j‖ ≤ C) :
    IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ fun r => (ScalarModel.bracket r ^ k) • U r) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨4*C, eventually_map.mpr ?_⟩
  filter_upwards [h] with r hr
  change ‖(ScalarModel.bracket r ^ k) • U r‖ ≤ 4*C
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Index, ∑ _j : Index, C ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hij : ‖((ScalarModel.bracket r ^ k) • U r) i j‖ ≤ C := by
        simpa only [Matrix.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg (pow_nonneg (bracket_pos r).le k)] using hr i j
      exact pow_le_pow_left₀ (norm_nonneg _) hij 2
    _ = (4*C)^2 := by simp [Fintype.card_fin]; ring

private theorem bounded_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Space3 → E →L[ℝ] ℝ} {U : Space3 → E}
    (hA : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ A))
    (hU : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ U)) :
    IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ fun r => A r (U r)) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hU
  refine ⟨max a 0 * max b 0, eventually_map.mpr ?_⟩
  filter_upwards [eventually_map.mp ha, eventually_map.mp hb] with r hr hs
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hr.trans (le_max_left _ _)) (hs.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))

private theorem tendsto_apply_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Space3 → E →L[ℝ] ℝ} {U : Space3 → E}
    (hAB : Tendsto (fun r => A r - B r) (cocompact Space3) (𝓝 0))
    (hU : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ U)) :
    Tendsto (fun r => A r (U r) - B r (U r)) (cocompact Space3) (𝓝 0) := by
  simpa only [_root_.sub_apply] using
    hAB.op_zero_isBoundedUnder_le hU (fun (L : E →L[ℝ] ℝ) x => L x) ContinuousLinearMap.le_opNorm

private theorem tendsto_rateProduct_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A₀ B₀ : E →L[ℝ] ℝ} {A B : Space3 → E →L[ℝ] ℝ} {U V : Space3 → E}
    (hA : Tendsto A (cocompact Space3) (𝓝 A₀))
    (hB : Tendsto B (cocompact Space3) (𝓝 B₀))
    (hU : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ U))
    (hV : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ V)) :
    Tendsto (fun r => A r (U r) * B r (V r) - A₀ (U r) * B₀ (V r)) (cocompact Space3) (𝓝 0) := by
  have hAd : Tendsto (fun r => A r - A₀) (cocompact Space3) (𝓝 0) := by
    simpa only [sub_self] using hA.sub (tendsto_const_nhds (x := A₀))
  have hBd : Tendsto (fun r => B r - B₀) (cocompact Space3) (𝓝 0) := by
    simpa only [sub_self] using hB.sub (tendsto_const_nhds (x := B₀))
  have hLeft := (tendsto_apply_sub hAd hU).zero_mul_isBoundedUnder_le
    (bounded_apply hB.norm.isBoundedUnder_le hV)
  have hA₀ : Tendsto (fun _ : Space3 => A₀) (cocompact Space3) (𝓝 A₀) :=
    tendsto_const_nhds
  have hRight := isBoundedUnder_le_mul_tendsto_zero
    (bounded_apply hA₀.norm.isBoundedUnder_le hU)
    (tendsto_apply_sub hBd hV)
  apply (by simpa only [add_zero] using hLeft.add hRight :
    Tendsto (fun r => (A r (U r) - A₀ (U r)) * B r (V r) +
      A₀ (U r) * (B r (V r) - B₀ (V r))) (cocompact Space3) (𝓝 0)).congr
  intro r
  ring

private theorem weighted_admCorner (c : Constants) (G U V : Tensor) (i : Axis) (w : ℝ) :
    w ^ 2 * admCorner c G U V i = admCorner c G (w • U) (w • V) i := by
  simp only [admCorner, map_smul, smul_eq_mul]
  ring

/-- Critical decay of the two directions makes the difference between the
actual affine corner and its flat-linearized value little-o of bracket⁻². -/
theorem affineTimeShiftCross_sub_flat_weight_tendsto_zero
    {g : Metric4} {φ : Function4} {u v : Source} (c : Constants) (t : ℝ)
    (H : ∀ r : Space3, AffineTimePlane g φ u v (t,r))
    (hBase : Tendsto (fun r : Space3 => g (t,r)) (cocompact Space3) (𝓝 flat4))
    (hu : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖u.1 (t,r) i j‖ ≤ C)
    (hv : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖v.1 (t,r) i j‖ ≤ C)
    (i : Axis) :
    Tendsto (fun r : Space3 => ScalarModel.bracket r ^ 2 *
      (affineTimeShiftCross c g u v i (t,r) - flatAffineTimeShiftCross c u v i (t,r)))
      (cocompact Space3) (𝓝 0) := by
  obtain ⟨hR, hS⟩ := admCoefficients_smooth flatADM_positive.1 flatADM_positive.2
  have hRa := (hR.continuousAt_fderiv (by decide)).tendsto.comp hBase
  have hSa := ((hS i).continuousAt_fderiv (by decide)).tendsto.comp hBase
  have hU := scaledTensor_bounded (U := fun r => u.1 (t,r)) (k := 1) (by simpa only [pow_one] using hu)
  have hV := scaledTensor_bounded (U := fun r => v.1 (t,r)) (k := 1) (by simpa only [pow_one] using hv)
  have hCross := ((tendsto_rateProduct_sub hRa hSa hV hU).sub
    (tendsto_rateProduct_sub hRa hSa hU hV)).div_const c.gamma
  have hWeighted :
    Tendsto (fun r : Space3 => admCorner c (g (t,r))
      (ScalarModel.bracket r ^ 1 • u.1 (t,r)) (ScalarModel.bracket r ^ 1 • v.1 (t,r)) i -
        admCorner c flat4 (ScalarModel.bracket r ^ 1 • u.1 (t,r)) (ScalarModel.bracket r ^ 1 • v.1 (t,r)) i)
      (cocompact Space3) (𝓝 0) := by
    rw [sub_self, zero_div] at hCross
    apply hCross.congr
    intro r
    dsimp [admCorner, normedFDeriv]
    ring
  apply hWeighted.congr
  intro r
  rw [affineTimeShiftCross_eq_admCorner (H r), flatAffineTimeShiftCross, mul_sub,
    pow_one, ← weighted_admCorner, ← weighted_admCorner]

/-- The exhausting radial integral of a density on the marked Euclidean slice. -/
def markedCutoffIntegral (f : Function3) (n : ℕ) : ℝ :=
  ∫ r, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r * f r

private theorem markedCutoffDivergence_tendsto_zero {V : Vector3}
    (hV : ∀ i, ContDiff ℝ 1 (V i))
    (hEnd : ∀ i, Tendsto (fun r => ScalarModel.bracket r ^ 2 * V i r) (cocompact Space3) (𝓝 0)) :
    Tendsto (markedCutoffIntegral (divergence V)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hFlux⟩ := shiftEndCutoff_flux_bound
  have hR : Tendsto shiftEndRadius atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.2
  intro a ha
  let ε := a / (K+1)
  have hKp : 0 < K+1 := by positivity
  have hε : 0 < ε := div_pos ha hKp
  have htail : ∀ᶠ r in cocompact Space3, ∀ i, ScalarModel.bracket r ^ 2 * ‖V i r‖ ≤ ε :=
    eventually_all.mpr fun i => ((Metric.tendsto_nhds.mp (hEnd i)) ε hε).mono fun r hr => by
      rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (sq_nonneg _)] at hr
      exact hr.le
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at htail
  obtain ⟨s, hs⟩ := eventually_atTop.mp htail
  filter_upwards [hR.eventually_ge_atTop s] with n hn
  rw [dist_zero_right]
  refine (hFlux hV (shiftEndRadius_pos n) hε.le (fun r hr _ i => ?_)).trans_lt ?_
  · apply (le_div_iff₀ (sq_pos_of_pos (shiftEndRadius_pos n))).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (shiftEndRadius_pos n).le (hr.trans (norm_le_bracket r)) 2)
      (norm_nonneg _)).trans (hs ‖r‖ (hn.trans hr) r rfl i)
  · dsimp [ε]
    rw [← mul_div_assoc, div_lt_iff₀ hKp]
    nlinarith

private theorem divergence_sub_eq {J L : Vector3}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hL : ∀ i, ContDiff ℝ 1 (L i)) (r : Space3) :
    divergence (J - L) r = divergence J r - divergence L r := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change partialD (J i - L i) i r = _
  simp only [partialD, fderiv_sub ((hJ i).differentiable one_ne_zero r)
    ((hL i).differentiable one_ne_zero r), _root_.sub_apply]

private theorem markedCutoffDivergence_sub {J L : Vector3}
    (hJ : ∀ i, ContDiff ℝ 1 (J i)) (hL : ∀ i, ContDiff ℝ 1 (L i)) (n : ℕ) :
    markedCutoffIntegral (divergence (J - L)) n =
      markedCutoffIntegral (divergence J) n - markedCutoffIntegral (divergence L) n := by
  let χ := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  have hInt {V : Vector3} (hV : ∀ i, ContDiff ℝ 1 (V i)) :
      Integrable (fun r => χ r * divergence V r) := by
    have hD : Continuous (divergence V) :=
      continuous_finsetSum Finset.univ fun i _ => partialD_continuous (hV i) i
    exact (χ.continuous.mul hD).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right
  unfold markedCutoffIntegral
  rw [← integral_sub (hInt hJ) (hInt hL)]
  exact integral_congr_ae (.of_forall fun r => by
    change χ r * divergence (J - L) r = χ r * divergence J r - χ r * divergence L r
    rw [divergence_sub_eq hJ hL, mul_sub])

private theorem flatAffineTimeShiftCross_smoothAt
    {u v : Source} (c : Constants) (i : Axis) {p : ScalarModel.Four}
    (hu : ContDiffAt ℝ 1 u.1 p) (hv : ContDiffAt ℝ 1 v.1 p) :
    ContDiffAt ℝ 1 (flatAffineTimeShiftCross c u v i) p := by
  let R := normedFDeriv admTimeWeight flat4
  let S := normedFDeriv (shiftCoefficient i) flat4
  exact (((R.contDiff.contDiffAt.comp p hv).mul (S.contDiff.contDiffAt.comp p hu)).sub
    ((R.contDiff.contDiffAt.comp p hu).mul (S.contDiff.contDiffAt.comp p hv))).div_const c.gamma

private theorem affineCorner_slice_smooth {g : Metric4} {φ : Function4} {u v : Source}
    (c : Constants) (t : ℝ) (H : ∀ r : Space3, AffineTimePlane g φ u v (t,r)) :
    ∀ i, ContDiff ℝ 1 (fun r : Space3 => affineTimeShiftCross c g u v i (t,r)) :=
  fun i => contDiff_iff_contDiffAt.mpr fun r =>
    (((H r).affineTimeShiftCross_smooth c i).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp r
      (contDiff_const.prodMk contDiff_id).contDiffAt

private theorem flatCorner_slice_smooth {u v : Source} (c : Constants) (t : ℝ)
    (hu : ∀ r : Space3, ContDiffAt ℝ 1 u.1 (t,r)) (hv : ∀ r : Space3, ContDiffAt ℝ 1 v.1 (t,r)) :
    ∀ i, ContDiff ℝ 1 (fun r : Space3 => flatAffineTimeShiftCross c u v i (t,r)) :=
  fun i => contDiff_iff_contDiffAt.mpr fun r =>
    (flatAffineTimeShiftCross_smoothAt c i (hu r) (hv r)).comp r
      (contDiff_const.prodMk contDiff_id).contDiffAt

/-- At the critical inverse-bracket decay, the actual and flat-linearized
corner fluxes differ by a sequence tending to zero. -/
theorem affineCorner_cutoff_sub_flat_tendsto_zero
    {g : Metric4} {φ : Function4} {u v : Source} (c : Constants) (t : ℝ)
    (H : ∀ r : Space3, AffineTimePlane g φ u v (t,r))
    (hu : ∀ r : Space3, ContDiffAt ℝ 1 u.1 (t,r)) (hv : ∀ r : Space3, ContDiffAt ℝ 1 v.1 (t,r))
    (hBase : Tendsto (fun r : Space3 => g (t,r)) (cocompact Space3) (𝓝 flat4))
    (hU : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖u.1 (t,r) i j‖ ≤ C)
    (hV : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖v.1 (t,r) i j‖ ≤ C) :
    Tendsto (fun n => markedCutoffIntegral (divergence fun i r => affineTimeShiftCross c g u v i (t,r)) n -
      markedCutoffIntegral (divergence fun i r => flatAffineTimeShiftCross c u v i (t,r)) n)
      atTop (𝓝 0) := by
  have hJ := affineCorner_slice_smooth c t H
  have hL := flatCorner_slice_smooth c t hu hv
  exact (markedCutoffDivergence_tendsto_zero (fun i => (hJ i).sub (hL i))
    (affineTimeShiftCross_sub_flat_weight_tendsto_zero c t H hBase hU hV)).congr
      (markedCutoffDivergence_sub hJ hL)

private theorem markedCutoffIntegral_current_eq
    {g : Metric4} {φ : Function4} {u v : Source} (c : Constants) (t : ℝ)
    (H : ∀ r : Space3, AffineTimePlane g φ u v (t,r))
    (hu : ∀ r : Space3, ContDiffAt ℝ 1 u.1 (t,r)) (hv : ∀ r : Space3, ContDiffAt ℝ 1 v.1 (t,r))
    (hus : ∀ r : Space3, ∀ᶠ q in 𝓝 (t,r), (u.1 q).IsSymm)
    (hvs : ∀ r : Space3, ∀ᶠ q in 𝓝 (t,r), (v.1 q).IsSymm)
    (n : ℕ) (hPair : Integrable (fun r : Space3 =>
      shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
        pairing (affineTimeDirection c g φ u (t,r)) (affineTimeDirection c g φ v (t,r)))) :
    markedCutoffIntegral (fun r : Space3 => -einsteinScalarLagrangeCurrent c g φ u v 0 (t,r)) n =
      markedCutoffIntegral (fun r : Space3 =>
        pairing (affineTimeDirection c g φ u (t,r)) (affineTimeDirection c g φ v (t,r))) n +
      markedCutoffIntegral (divergence fun i r => affineTimeShiftCross c g u v i (t,r)) n := by
  let χ := shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)
  let J : Vector3 := fun i r => affineTimeShiftCross c g u v i (t,r)
  have hD : Continuous (divergence J) :=
    continuous_finsetSum Finset.univ fun i _ => partialD_continuous (affineCorner_slice_smooth c t H i) i
  have hJ : Integrable (fun r => χ r * divergence J r) :=
    (χ.continuous.mul hD).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right
  unfold markedCutoffIntegral
  rw [← integral_add hPair hJ]
  apply integral_congr_ae (.of_forall fun r => ?_)
  change χ r * (-einsteinScalarLagrangeCurrent c g φ u v 0 (t,r)) =
    χ r * pairing (affineTimeDirection c g φ u (t,r)) (affineTimeDirection c g φ v (t,r)) +
      χ r * divergence J r
  rw [(H r).neg_lagrangeCurrent_time_eq_pairing_add_divergence c (hu r) (hv r) (hus r) (hvs r), mul_add]
  simp only [J, sliceDensityDivergence, divergence,
    d4_space (((H r).affineTimeShiftCross_smooth c _).differentiableAt (by simp))]

/-- With a canonical cutoff limit fixed, the covariant time cutoff has the
same limit exactly when the signed flat-linearized corner flux vanishes. -/
theorem lagrangeTime_cutoff_tendsto_iff_flatCorner
    {g : Metric4} {φ : Function4} {u v : Source} (c : Constants) (t : ℝ)
    (H : ∀ r : Space3, AffineTimePlane g φ u v (t,r))
    (hu : ∀ r : Space3, ContDiffAt ℝ 1 u.1 (t,r)) (hv : ∀ r : Space3, ContDiffAt ℝ 1 v.1 (t,r))
    (hus : ∀ r : Space3, ∀ᶠ q in 𝓝 (t,r), (u.1 q).IsSymm)
    (hvs : ∀ r : Space3, ∀ᶠ q in 𝓝 (t,r), (v.1 q).IsSymm)
    (hBase : Tendsto (fun r : Space3 => g (t,r)) (cocompact Space3) (𝓝 flat4))
    (hU : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖u.1 (t,r) i j‖ ≤ C)
    (hV : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖v.1 (t,r) i j‖ ≤ C)
    (hPair : ∀ n, Integrable (fun r : Space3 =>
      shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r *
        pairing (affineTimeDirection c g φ u (t,r)) (affineTimeDirection c g φ v (t,r))))
    {a : ℝ} (ha : Tendsto (markedCutoffIntegral fun r : Space3 =>
      pairing (affineTimeDirection c g φ u (t,r)) (affineTimeDirection c g φ v (t,r))) atTop (𝓝 a)) :
    Tendsto (markedCutoffIntegral fun r : Space3 => -einsteinScalarLagrangeCurrent c g φ u v 0 (t,r))
      atTop (𝓝 a) ↔
    Tendsto (markedCutoffIntegral (divergence fun i r => flatAffineTimeShiftCross c u v i (t,r)))
      atTop (𝓝 0) := by
  have hEq (n : ℕ) := markedCutoffIntegral_current_eq c t H hu hv hus hvs n (hPair n)
  have hCorner := affineCorner_cutoff_sub_flat_tendsto_zero c t H hu hv hBase hU hV
  constructor
  · intro h
    have h' := (h.sub ha).sub hCorner
    rw [sub_self, sub_self] at h'
    apply h'.congr
    intro n
    rw [hEq]
    ring
  · intro h
    have h' := (ha.add h).add hCorner
    simp only [add_zero] at h'
    apply h'.congr
    intro n
    rw [hEq]
    ring

private theorem scaledTensor_tendsto_zero_of_weight_two {U : Space3 → Tensor}
    (hU : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r ^ 2 * ‖U r i j‖ ≤ C) :
    Tendsto (fun r => ScalarModel.bracket r • U r) (cocompact Space3) (𝓝 0) := by
  have hBracket : Tendsto ScalarModel.bracket (cocompact Space3) atTop :=
    tendsto_atTop.mpr fun b => (tendsto_norm_cocompact_atTop.eventually_ge_atTop b).mono
      fun r hr => hr.trans (norm_le_bracket r)
  have hInv := tendsto_inv_atTop_zero.comp hBracket
  exact (hInv.zero_smul_isBoundedUnder_le (scaledTensor_bounded (k := 2) hU)).congr fun r => by
    change (ScalarModel.bracket r)⁻¹ • ((ScalarModel.bracket r ^ 2) • U r) = _
    rw [smul_smul, pow_two, ← mul_assoc, inv_mul_cancel₀ (bracket_pos r).ne', one_mul]

private theorem weight_one_of_weight_two {U : Space3 → Tensor}
    (hU : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r ^ 2 * ‖U r i j‖ ≤ C) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3, ∀ i j, ScalarModel.bracket r * ‖U r i j‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hU
  refine ⟨C, hC, h.mono fun r hr i j => ?_⟩
  have hw : 1 ≤ ScalarModel.bracket r := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖r‖])
  have hw' : ScalarModel.bracket r ≤ ScalarModel.bracket r ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hw (bracket_pos r).le
  exact (mul_le_mul_of_nonneg_right hw' (norm_nonneg _)).trans (hr i j)

/-- An inverse-square bound for the first direction and an inverse-bracket
bound for the second suffice to make the signed flat corner flux vanish. -/
theorem flatAffineCorner_cutoff_tendsto_zero_of_weight_two
    {u v : Source} (c : Constants) (t : ℝ)
    (hu : ∀ r : Space3, ContDiffAt ℝ 1 u.1 (t,r)) (hv : ∀ r : Space3, ContDiffAt ℝ 1 v.1 (t,r))
    (hU : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r ^ 2 * ‖u.1 (t,r) i j‖ ≤ C)
    (hV : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖v.1 (t,r) i j‖ ≤ C) :
    Tendsto (markedCutoffIntegral (divergence fun i r => flatAffineTimeShiftCross c u v i (t,r)))
      atTop (𝓝 0) := by
  apply markedCutoffDivergence_tendsto_zero (flatCorner_slice_smooth c t hu hv)
  intro i
  let R := normedFDeriv admTimeWeight flat4
  let S := normedFDeriv (shiftCoefficient i) flat4
  let U (r : Space3) := ScalarModel.bracket r • u.1 (t,r)
  let V (r : Space3) := ScalarModel.bracket r • v.1 (t,r)
  have hU₀ : Tendsto U (cocompact Space3) (𝓝 0) := scaledTensor_tendsto_zero_of_weight_two hU
  have hVb : IsBoundedUnder (· ≤ ·) (cocompact Space3) (norm ∘ V) := by
    simpa only [pow_one, V] using (scaledTensor_bounded (U := fun r => v.1 (t,r)) (k := 1)
      (by simpa only [pow_one] using hV))
  have hR₀ : Tendsto (fun r => R (U r)) (cocompact Space3) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using R.continuous.continuousAt.tendsto.comp hU₀
  have hS₀ : Tendsto (fun r => S (U r)) (cocompact Space3) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using S.continuous.continuousAt.tendsto.comp hU₀
  have hRb := bounded_apply (tendsto_const_nhds (x := R) (f := cocompact Space3)).norm.isBoundedUnder_le hVb
  have hSb := bounded_apply (tendsto_const_nhds (x := S) (f := cocompact Space3)).norm.isBoundedUnder_le hVb
  have hL := isBoundedUnder_le_mul_tendsto_zero hRb hS₀
  have hR := hR₀.zero_mul_isBoundedUnder_le hSb
  have hMain := (hL.sub hR).div_const c.gamma
  rw [sub_self, zero_div] at hMain
  apply hMain.congr
  intro r
  change admCorner c flat4 (U r) (V r) i = ScalarModel.bracket r ^ 2 * flatAffineTimeShiftCross c u v i (t,r)
  exact (weighted_admCorner c flat4 (u.1 (t,r)) (v.1 (t,r)) i (ScalarModel.bracket r)).symm

/-- The signed actual corner flux vanishes when the first direction has
inverse-square metric decay on the marked slice. -/
theorem affineCorner_cutoff_tendsto_zero_of_weight_two
    {g : Metric4} {φ : Function4} {u v : Source} (c : Constants) (t : ℝ)
    (H : ∀ r : Space3, AffineTimePlane g φ u v (t,r))
    (hu : ∀ r : Space3, ContDiffAt ℝ 1 u.1 (t,r)) (hv : ∀ r : Space3, ContDiffAt ℝ 1 v.1 (t,r))
    (hBase : Tendsto (fun r : Space3 => g (t,r)) (cocompact Space3) (𝓝 flat4))
    (hU : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r ^ 2 * ‖u.1 (t,r) i j‖ ≤ C)
    (hV : ∃ C ≥ (0 : ℝ), ∀ᶠ r in cocompact Space3,
      ∀ i j, ScalarModel.bracket r * ‖v.1 (t,r) i j‖ ≤ C) :
    Tendsto (markedCutoffIntegral (divergence fun i r => affineTimeShiftCross c g u v i (t,r)))
      atTop (𝓝 0) := by
  have hE := affineCorner_cutoff_sub_flat_tendsto_zero c t H hu hv hBase
    (weight_one_of_weight_two hU) hV
  have hL := flatAffineCorner_cutoff_tendsto_zero_of_weight_two c t hu hv hU hV
  simpa only [zero_add, sub_add_cancel] using hE.add hL

end QG.Scalar.Integration
