import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceRescaledFlux
import QG.Geometry.Hamiltonian.FreeNorm
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Factoring the coordinate connection current around its conformal part. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM QG.Geometry.SpatialSimilarity
open private matrix_det_smooth matrix_inv_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private def fluxFactor (M : Mat3) (i j k l : Axis) : ℝ :=
  Real.sqrt M.det * M⁻¹ i j * M⁻¹ k l

private def fluxFactorSum (A : Axis → Axis → Axis → Axis → ℝ) (G : Axis → Axis → Axis → ℝ)
    (k : Axis) :=
  (∑ i, ∑ j, ∑ l, A i j k l * G l i j) - ∑ i, ∑ j, ∑ l, A i k j l * G l i j

private theorem flux_eq_factorSum (H : Metric3) (k : Axis) (x : Space3) :
    Energy.flux H k x =
      fluxFactorSum (fluxFactor (H x)) (fun a i j => flatGamma H a i j x) k := by
  unfold Energy.flux connFlux fluxFactorSum fluxFactor
  simp only [densInv, Matrix.smul_apply, smul_eq_mul, gamma_formula, Finset.mul_sum, mul_assoc]

private theorem linearFlux_eq_factorSum (H : Metric3) (hs : MatSmooth 1 H)
    (hm : ∀ x, (H x).IsSymm) (k : Axis) (x : Space3) :
    admVector H k x = fluxFactorSum (fluxFactor 1) (fun a i j => flatGamma H a i j x) k := by
  rw [← flat_connFlux hs hm]
  simp [connFlux, fluxFactorSum, fluxFactor, Matrix.one_apply, kr, ite_mul]

private theorem fluxFactor_scalar (s : ℝ) (hs : 0 < s) (i j k l : Axis) :
    Real.sqrt s * fluxFactor (s • (1 : Mat3)) i j k l = fluxFactor 1 i j k l := by
  have hinv : (s • (1 : Mat3))⁻¹ = s⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hs.ne', one_mul, one_smul]
  have hdet : (s • (1 : Mat3)).det = s ^ 2 * s := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    ring
  simp only [fluxFactor, hdet, hinv, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le,
    Matrix.smul_apply, smul_eq_mul, inv_one, Matrix.det_one, Real.sqrt_one, one_mul]
  linear_combination ((1 : Mat3) i j * (1 : Mat3) k l * s⁻¹ * s⁻¹ * s) * Real.sq_sqrt hs.le +
    ((1 : Mat3) i j * (1 : Mat3) k l * (s⁻¹ * s + 1)) * (inv_mul_cancel₀ hs.ne')

private theorem fluxFactorSum_sub (A B : Axis → Axis → Axis → Axis → ℝ)
    (G : Axis → Axis → Axis → ℝ) (k : Axis) :
    fluxFactorSum A G k - fluxFactorSum B G k =
      fluxFactorSum (fun i j l m => A i j l m - B i j l m) G k := by
  simp only [fluxFactorSum, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem fluxFactorSum_mul (b : ℝ) (A : Axis → Axis → Axis → Axis → ℝ)
    (G : Axis → Axis → Axis → ℝ) (k : Axis) :
    b * fluxFactorSum A G k = fluxFactorSum (fun i j l m => b * A i j l m) G k := by
  simp only [fluxFactorSum, mul_sub, Finset.mul_sum, mul_assoc]

/-- The rescaled flux defect contains a coefficient difference between the
full metric and its conformal part. Both coefficients multiply the same
first metric derivatives. -/
theorem rescaledFlux_eq_conformalCoefficientDifference (H : Metric3) (hs : MatSmooth 1 H)
    (hm : ∀ x, (H x).IsSymm) (s : ℝ) (hsPos : 0 < s) (k : Axis) (x : Space3) :
    Real.sqrt s * Energy.flux H k x - admVector H k x =
      fluxFactorSum (fun i j l m => Real.sqrt s *
          (fluxFactor (H x) i j l m - fluxFactor (s • (1 : Mat3)) i j l m))
        (fun a i j => flatGamma H a i j x) k := by
  rw [flux_eq_factorSum, linearFlux_eq_factorSum H hs hm, fluxFactorSum_mul, fluxFactorSum_sub]
  congr 1
  funext i j l m
  rw [mul_sub, fluxFactor_scalar s hsPos i j l m]

private abbrev MetricEntries := Axis → Axis → ℝ

private def metricEntries (H : Mat3) : MetricEntries := fun i j => H i j

private theorem fluxFactors_lipschitz_near_flat :
    ∃ r > (0 : ℝ), ∃ C : ℝ≥0, ∀ M N : MetricEntries,
      ‖M - (fun i j => kr i j)‖ < r → ‖N - (fun i j => kr i j)‖ < r →
      ∀ i j k l, ‖fluxFactor (Matrix.of M) i j k l - fluxFactor (Matrix.of N) i j k l‖ ≤
        C * ‖M - N‖ := by
  let D : MetricEntries := fun i j => kr i j
  let F (M : MetricEntries) (i j k l : Axis) := fluxFactor (Matrix.of M) i j k l
  have hdet : 0 < (Matrix.of D).det := by
    have h : Matrix.of D = (1 : Mat3) := rfl
    rw [h, Matrix.det_one]
    norm_num
  have hM (i j : Axis) : ContDiffAt ℝ 1 (fun M : MetricEntries => Matrix.of M i j) D :=
    (((ContinuousLinearMap.proj (R := ℝ) j : (Axis → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) i : MetricEntries →L[ℝ] (Axis → ℝ))).contDiff.contDiffAt)
  have hF : ContDiffAt ℝ 1 F D := by
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => ?_
    exact (((matrix_det_smooth hM).sqrt hdet.ne').mul
      (matrix_inv_smooth hM hdet.ne' i j)).mul (matrix_inv_smooth hM hdet.ne' k l)
  obtain ⟨C,U,hU,hLip⟩ := hF.exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,C,fun M N hM hN i j k l => ?_⟩
  have hb := hLip.dist_le_mul M (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
    N (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
  rw [dist_eq_norm, dist_eq_norm] at hb
  let P := F M - F N
  change ‖P i j k l‖ ≤ _
  exact ((norm_le_pi_norm (P i j k) l).trans ((norm_le_pi_norm (P i j) k).trans
    ((norm_le_pi_norm (P i) j).trans (norm_le_pi_norm P i)))).trans hb

private theorem falls_of_norm_le_weight {d : ℕ} {f : Function3} {K : ℝ}
    (hf : Continuous f) (hK : ∀ x, ‖f x‖ ≤ K * weight d x) : Falls d f := by
  have hpos (x : Space3) : 0 < weight d x := by unfold weight; positivity
  let F : BoundedField := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x / weight d x) (hf.div (weightBCF d).continuous (fun x => (hpos x).ne')) K
    (fun x => by
      rw [norm_div, Real.norm_of_nonneg (hpos x).le, div_le_iff₀ (hpos x)]
      exact hK x)
  refine ⟨fun _ => F, analyticAt_const, .of_forall fun _ x => ?_⟩
  change f x = weight d x * (f x / weight d x)
  rw [mul_comm, div_mul_cancel₀ _ (hpos x).ne']

private theorem fluxFactor_continuousAt {H : Metric3} {x : Space3}
    (hH : ∀ i j, Continuous (fun y => H y i j)) (hp : 0 < (H x).det)
    (i j k l : Axis) : ContinuousAt (fun y => fluxFactor (H y) i j k l) x := by
  have h₀ (i j : Axis) : ContDiffAt ℝ 0 (fun y => H y i j) x :=
    (contDiff_zero.mpr (hH i j)).contDiffAt
  exact ((((matrix_det_smooth h₀).sqrt hp.ne').mul (matrix_inv_smooth h₀ hp.ne' i j)).mul
    (matrix_inv_smooth h₀ hp.ne' k l)).continuousAt

private theorem coefficient_difference_falls {H : Metric3} {s : Function3} {d : ℕ}
    (hH : ∀ i j, Continuous (fun x => H x i j)) (hpos : ∀ x, 0 < (H x).det)
    (hs : Continuous s) (hspos : ∀ x, 0 < s x)
    (hDiff : ∀ i j, Falls d (fun x => H x i j - (s x • (1 : Mat3)) i j))
    {C : ℝ≥0} (hLip : ∀ x i j k l,
      ‖fluxFactor (H x) i j k l - fluxFactor (s x • (1 : Mat3)) i j k l‖ ≤
        C * ‖metricEntries (H x) - metricEntries (s x • (1 : Mat3))‖) (i j k l : Axis) :
    Falls d (fun x => fluxFactor (H x) i j k l - fluxFactor (s x • (1 : Mat3)) i j k l) := by
  choose F hF using fun i j => (hDiff i j).rep
  let K : ℝ := ∑ a, ∑ b, ‖F a b‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (a b : Axis) : ‖F a b‖ ≤ K :=
    (Finset.single_le_sum (fun z _ => norm_nonneg (F a z)) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun w _ => norm_nonneg (F z w))
        (Finset.mem_univ a))
  have hsM (a b : Axis) : Continuous (fun x => (s x • (1 : Mat3)) a b) :=
    hs.mul_const _
  have hposM (x : Space3) : 0 < (s x • (1 : Mat3)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (hspos x) _
  refine falls_of_norm_le_weight (K := C * K) ?_ fun x => ?_
  · exact continuous_iff_continuousAt.mpr fun x =>
      (fluxFactor_continuousAt hH (hpos x) i j k l).sub
        (fluxFactor_continuousAt hsM (hposM x) i j k l)
  · refine (hLip x i j k l).trans ?_
    rw [mul_assoc, mul_comm K]
    have hw : 0 ≤ weight d x := by unfold weight; positivity
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hw hK)).2
    intro a
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hw hK)).2
    intro b
    change ‖H x a b - (s x • (1 : Mat3)) a b‖ ≤ _
    rw [hF a b x, norm_mul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (((F a b).norm_coe_le_norm x).trans (hb a b)) hw

/-- On a small metric range, rapid decay of the difference from a scalar
matrix controls the rescaled ADM defect using bounded first jets. -/
theorem exists_rescaledFlux_falls_of_conformal {d : ℕ} :
    ∃ r > (0 : ℝ), ∀ {H : Metric3} {s : Function3},
      (_hHs : MatSmooth 1 H) → (∀ x, (H x).IsSymm) → (∀ x, 0 < (H x).det) →
      Continuous s → (∀ x, 0 < s x) → Falls 0 (fun x => Real.sqrt (s x)) →
      (∀ x, ‖metricEntries (H x) - (fun i j => kr i j)‖ < r) →
      (∀ x, ‖metricEntries (s x • (1 : Mat3)) - (fun i j => kr i j)‖ < r) →
      (∀ i j, Falls d (fun x => H x i j - (s x • (1 : Mat3)) i j)) →
      (∀ i j k, Falls 0 (flatGamma H i j k)) →
      ∀ i, Falls d (fun x => Real.sqrt (s x) * Energy.flux H i x - admVector H i x) := by
  obtain ⟨r,hr,C,hC⟩ := fluxFactors_lipschitz_near_flat
  refine ⟨r,hr,?_⟩
  intro H s hHs hSym hpos hs hspos hsBound hflat hsflat hDiff hD i
  have hFall (a b k l : Axis) := coefficient_difference_falls (fun i j => (hHs i j).continuous)
    hpos hs hspos hDiff (C := C) (fun x => hC (metricEntries (H x)) (metricEntries (s x • (1 : Mat3))) (hflat x) (hsflat x)) a b k l
  simp_rw [rescaledFlux_eq_conformalCoefficientDifference H hHs hSym _ (hspos _) i]
  unfold fluxFactorSum
  apply Decay.sub (d := d)
  all_goals
    apply Falls.sum Finset.univ
    intro a _
    apply Falls.sum Finset.univ
    intro b _
    apply Falls.sum Finset.univ
    intro k _
    simpa only [Nat.zero_add, Nat.add_zero] using (hsBound.mul (hFall _ _ _ _)).mul (hD k a b)

end QG.Scalar.Geometry.AuxiliaryPrice
