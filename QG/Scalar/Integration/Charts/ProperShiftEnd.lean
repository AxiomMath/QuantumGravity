import QG.Scalar.Integration.Charts.ProperCompactSmearing
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Exterior weights and cutoff errors for spatial shifts of the actual
constrained marked slice. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Integration

open QG.Canonical.ProperChange QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

/-- One exterior radius and one bound for the base slice and its first
parameter tangent. All metric and momentum bounds are componentwise. -/
structure MovedSliceExterior (A T : SliceData) (R C : ℝ) : Prop where
  metric (r : Space3) (hr : R < ‖r‖) (i j : Axis) :
    ScalarModel.bracket r * ‖A.1 r i j - flat4 i.succ j.succ‖ ≤ C ∧
    ScalarModel.bracket r * ‖T.1 r i j‖ ≤ C
  momentum (r : Space3) (hr : R < ‖r‖) (i j : Axis) :
    ScalarModel.bracket r^2 * ‖A.2.1 r i j‖ ≤ C ∧ ScalarModel.bracket r^2 * ‖T.2.1 r i j‖ ≤ C
  scalar (r : Space3) (hr : R < ‖r‖) :
    ScalarModel.bracket r * ‖A.2.2.1 r‖ ≤ C ∧ ScalarModel.bracket r * ‖T.2.2.1 r‖ ≤ C
  scalarMomentum (r : Space3) (hr : R < ‖r‖) :
    ScalarModel.bracket r^2 * ‖A.2.2.2 r‖ ≤ C ∧ ScalarModel.bracket r^2 * ‖T.2.2.2 r‖ ≤ C

variable {c : Constants} {Z : Development} {u : OpenPartialHomeomorph ScalarModel.Four ScalarModel.Four}
  {old new : Set ScalarModel.Four} {p : ScalarModel.Four}

private theorem end_profile_zero {I : Set ℝ} {R : ℝ} {k : ℕ} {f : ℝ → Function3}
    (h : QG.Canonical.EndFamily.Profile I R k f) (h₀ : 0 ∈ I) :
    ∃ C : ℝ, ∀ r, R < ‖r‖ → ScalarModel.bracket r^k * ‖f 0 r‖ ≤ C ∧
      ScalarModel.bracket r^k * ‖deriv (fun a => f a r) 0‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.decay 0
  refine ⟨C, fun r hr => ?_⟩
  simpa only [zero_add, norm_iteratedFDeriv_zero] using hC 0 h₀ r hr

/-- The exterior laws of the moved development give the regularity and
decay on the actual marked slice, with parameter differentiation taken
after restriction to its moving marked time. -/
theorem movedSlice_exterior (F : ConstrainedFamily c Z u old new p) :
    ∃ R > (0 : ℝ), ∃ C > (0 : ℝ), MovedSliceExterior (F.movedSlice 0) F.movedTangent R C := by
  obtain ⟨I, _, _, h₀, R, hR, _, h⟩ := F.ends
  choose g hg using fun i j : Axis => end_profile_zero (h.metric i.succ j.succ) h₀
  choose P hP using fun i j : Axis => end_profile_zero (h.momentum i j) h₀
  obtain ⟨S, hS⟩ := end_profile_zero h.scalar h₀
  obtain ⟨M, hM⟩ := end_profile_zero h.scalarMomentum h₀
  obtain ⟨Cg, hCg⟩ := (Set.finite_range fun a : Axis × Axis => g a.1 a.2).bddAbove
  obtain ⟨CP, hCP⟩ := (Set.finite_range fun a : Axis × Axis => P a.1 a.2).bddAbove
  let C := max 1 (max (max Cg CP) (max S M))
  have hCg' : Cg ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCP' : CP ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hS' : S ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM' : M ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨R, hR, C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  constructor
  · intro r hr i j
    have hb : g i j ≤ C := (hCg ⟨(i,j),rfl⟩).trans hCg'
    have hh := hg i j r hr
    rw [deriv_sub_const] at hh
    have h₁ := hh.1.trans hb
    have h₂ := hh.2.trans hb
    exact ⟨by simpa only [ConstrainedFamily.movedSlice, sliceData,
      QG.Canonical.Lab.sliceMetric, spatialBlock, Matrix.submatrix_apply, pow_one] using h₁,
      by simpa only [ConstrainedFamily.movedTangent, sliceDerivative, Matrix.of_apply,
        ConstrainedFamily.movedSlice, sliceData, QG.Canonical.Lab.sliceMetric,
        spatialBlock, Matrix.submatrix_apply, pow_one] using h₂⟩
  · intro r hr i j
    have hb : P i j ≤ C := (hCP ⟨(i,j),rfl⟩).trans hCP'
    exact ⟨(hP i j r hr).1.trans hb, (hP i j r hr).2.trans hb⟩
  · intro r hr
    simpa only [ConstrainedFamily.movedTangent, sliceDerivative, ConstrainedFamily.movedSlice,
      sliceData, pow_one] using And.intro ((hS r hr).1.trans hS') ((hS r hr).2.trans hS')
  · intro r hr
    exact ⟨(hM r hr).1.trans hM', (hM r hr).2.trans hM'⟩

/-- A fixed smooth bump rescaled to the transition annulus of radii
`R` and `2 * R`. -/
def shiftEndCutoff (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : Space3) :=
  ⟨R, 2*R, hR, by linarith⟩

private theorem shiftEndCutoff_dilate {R : ℝ} (hR : 0 < R) :
    (shiftEndCutoff R hR : Function3) =
      fun r => shiftEndCutoff 1 zero_lt_one (R⁻¹ • r) := by
  funext r
  simp only [ContDiffBump.apply, shiftEndCutoff, sub_zero,
    mul_div_cancel_right₀ _ hR.ne', div_one, inv_one, one_smul, mul_one]

/-- The derivative of the cutoff vanishes off the closed transition annulus. -/
theorem shiftEndCutoff_partialD_zero {R : ℝ} (hR : 0 < R) (i : Axis) {r : Space3}
    (hr : ‖r‖ < R ∨ 2*R < ‖r‖) : partialD (shiftEndCutoff R hR) i r = 0 := by
  rcases hr with hr | hr
  · have he := (shiftEndCutoff R hR).eventuallyEq_one_of_mem_ball
      (mem_ball_zero_iff.mpr hr)
    rw [partialD, (he.fderiv (𝕜 := ℝ)).eq_of_nhds]
    simp
  · have hmem : r ∈ (closedBall (0 : Space3) (2*R))ᶜ := by
      simpa only [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] using hr
    have he : (shiftEndCutoff R hR : Function3) =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
      apply (shiftEndCutoff R hR).zero_of_le_dist
      simpa only [shiftEndCutoff, dist_zero_right] using
        (lt_of_not_ge (fun hh => hy (mem_closedBall_zero_iff.mpr hh))).le
    rw [partialD, (he.fderiv (𝕜 := ℝ)).eq_of_nhds]
    simp

/-- One constant bounds all cutoff coordinate derivatives by `D / R`. -/
theorem shiftEndCutoff_partialD_bound :
    ∃ D ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 0 < R) (i : Axis) (r : Space3),
      ‖partialD (shiftEndCutoff R hR) i r‖ ≤ D/R := by
  have hB (i : Axis) : ∃ D : ℝ, ∀ r ∈ closedBall (0 : Space3) 2,
      ‖partialD (shiftEndCutoff 1 zero_lt_one) i r‖ ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space3) 2).bddAbove_image
      (partialD_continuous (shiftEndCutoff 1 zero_lt_one).contDiff i).norm.continuousOn
    exact ⟨D, fun r hr => hD ⟨r,hr,rfl⟩⟩
  choose D hD using hB
  obtain ⟨M, hM⟩ := (Set.finite_range D).bddAbove
  refine ⟨max 0 M, le_max_left _ _, fun R hR i r => ?_⟩
  have he : partialD (shiftEndCutoff R hR) i r =
      R⁻¹ * partialD (shiftEndCutoff 1 zero_lt_one) i (R⁻¹ • r) := by
    rw [shiftEndCutoff_dilate hR]
    simp only [partialD, fderiv_comp_smul, smul_apply, smul_eq_mul]
  have hb : ‖partialD (shiftEndCutoff 1 zero_lt_one) i (R⁻¹ • r)‖ ≤ max 0 M := by
    by_cases hr : R⁻¹ • r ∈ closedBall (0 : Space3) 2
    · exact (hD i _ hr).trans ((hM ⟨i,rfl⟩).trans (le_max_right _ _))
    · have hr' : 2*1 < ‖R⁻¹ • r‖ := by simpa [mem_closedBall_zero_iff] using hr
      rw [shiftEndCutoff_partialD_zero zero_lt_one i (Or.inr hr'), norm_zero]
      exact le_max_left _ _
  rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hR.le)

/-- Pure shift multiplied by a scalar spatial cutoff. -/
def cutSpatialShift (χ : Function3) (V : Vector3) : Potentials :=
  ⟨0, fun i r => χ r * V i r⟩

/-- Terms in the pure shift generator with one derivative falling on
the cutoff. The scalar transport term has no such derivative. -/
def shiftCutoffDirection (A : SliceData) (χ : Function3) (V : Vector3) (r : Space3) : Direction :=
  ⟨Matrix.of fun i j => ∑ k,
      (A.1 r k j * V k r * partialD χ i r + A.1 r i k * V k r * partialD χ j r),
    Matrix.of fun i j => ∑ k,
      (A.2.1 r i j * V k r * partialD χ k r - A.2.1 r k j * V i r * partialD χ k r -
        A.2.1 r i k * V j r * partialD χ k r),
    0, ∑ i, A.2.2.2 r * V i r * partialD χ i r⟩

/-- Pairing density of the cutoff correction against a slice tangent. -/
def shiftCutoffDensity (A T : SliceData) (χ : Function3) (V : Vector3) (r : Space3) : ℝ :=
  pairing (shiftCutoffDirection A χ V r) (directionAt T r)

private theorem pure_shift_generator (c : Constants) (A : SliceData) (V : Vector3) (r : Space3) :
    directionAt (sliceGenerator c A ⟨0, V⟩) r =
      ⟨metricLie A.1 V r, momentumLie A.2.1 V r,
        ∑ i, V i r * partialD A.2.2.1 i r,
        divergence (transport V A.2.2.2) r⟩ := by
  have hs : Hamiltonian.stress c (sliceFields c A) slicePotentials 0 r = 0 := by
    have hh : CurvatureChange.hessian ((sliceFields c A).metric c slicePotentials) 0 r = 0 := by
      ext i j
      simp [CurvatureChange.hessian, covHess, partialD]
    ext i j
    simp [Hamiltonian.stress, CurvatureChange.load, hh, dot3, raised]
  have hflow : scalarFlow A.1 (sliceFields c A) 0 V =
      transport V A.2.2.2 := by
    funext i y
    simp [scalarFlow, transport, sliceFields]
  change generator c (sliceFields c A) slicePotentials 0 V r = _
  simp only [generator, sliceFields_metric, sliceFields_momentum, hflow, hs,
    Pi.zero_apply, zero_smul, zero_add, sub_zero, zero_mul]
  rfl

/-- Exact product formula on the actual canonical pairing density. -/
theorem shiftCutoff_pairing (c : Constants) (A T : SliceData) (χ : Function3)
    (V : Vector3) (r : Space3) (hχ : DifferentiableAt ℝ χ r)
    (hV : ∀ i, DifferentiableAt ℝ (V i) r) (hπ : DifferentiableAt ℝ A.2.2.2 r) :
    pairingDensity (sliceGenerator c A (cutSpatialShift χ V)) T r =
      χ r * pairingDensity (sliceGenerator c A ⟨0,V⟩) T r + shiftCutoffDensity A T χ V r := by
  let U : Vector3 := fun i x => χ x * V i x
  let D := shiftCutoffDirection A χ V r
  have hm (i j : Axis) : metricLie A.1 U r i j =
      χ r * metricLie A.1 V r i j + D.metric i j := by
    simp only [metricLie, lieMetric, Matrix.of_apply, D, shiftCutoffDirection,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [U, partialD_mul hχ (hV k)]
    ring
  have hp (i j : Axis) : momentumLie A.2.1 U r i j =
      χ r * momentumLie A.2.1 V r i j + D.momentum i j := by
    simp only [momentumLie, Matrix.of_apply, D, shiftCutoffDirection,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [U, partialD_mul hχ (hV k), partialD_mul hχ (hV i), partialD_mul hχ (hV j)]
    ring
  have hφ : (∑ i, U i r * partialD A.2.2.1 i r) =
      χ r * ∑ i, V i r * partialD A.2.2.1 i r := by
    simp only [U, Finset.mul_sum, mul_assoc]
  have hπ' : divergence (transport U A.2.2.2) r =
      χ r * divergence (transport V A.2.2.2) r + D.pi := by
    simp only [divergence, D, shiftCutoffDirection, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change partialD (fun x => (χ x * V k x) * A.2.2.2 x) k r =
      χ r * partialD (fun x => V k x * A.2.2.2 x) k r + A.2.2.2 r * V k r * partialD χ k r
    have he : (fun x => (χ x * V k x) * A.2.2.2 x) =
        fun x => χ x * (V k x * A.2.2.2 x) := funext fun _ => mul_assoc _ _ _
    have hprod : DifferentiableAt ℝ (fun x => V k x * A.2.2.2 x) r := (hV k).mul hπ
    rw [he, partialD_mul hχ hprod]
    ring
  change pairingDensity (sliceGenerator c A ⟨0,U⟩) T r = _
  simp only [pairingDensity, pure_shift_generator]
  change _ = _ + pairing D (directionAt T r)
  simp only [pairing, hm, hp, hφ, hπ', dot3, add_mul, show D.phi = 0 from rfl,
    zero_mul, add_zero, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private def flatSize : ℝ := ∑ i : Axis, ∑ j : Axis, ‖flat4 i.succ j.succ‖

private theorem flatSize_nonneg : 0 ≤ flatSize :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem norm_flat_le_flatSize (i j : Axis) : ‖flat4 i.succ j.succ‖ ≤ flatSize := by
  unfold flatSize
  exact (Finset.single_le_sum (f := fun j : Axis => ‖flat4 i.succ j.succ‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i : Axis => ∑ j : Axis, ‖flat4 i.succ j.succ‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

private theorem norm_axis_sum_le {f : Axis → ℝ} {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M) :
    ‖∑ i, f i‖ ≤ 3*M := by
  calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, M := Finset.sum_le_sum fun i _ => h i
    _ = 3*M := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      norm_num

private theorem norm_dot3_le {A B : Mat3} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) :
    ‖dot3 A B‖ ≤ 3*(3*(a*b)) :=
  norm_axis_sum_le fun i => norm_axis_sum_le fun j => by
    rw [norm_mul]
    exact mul_le_mul (hA i j) (hB i j) (norm_nonneg _) ha

private theorem shiftCutoffDensity_zero (A T : SliceData) {χ : Function3} (V : Vector3)
    {r : Space3} (hχ : ∀ i, partialD χ i r = 0) : shiftCutoffDensity A T χ V r = 0 := by
  simp [shiftCutoffDensity, shiftCutoffDirection, pairing, dot3, hχ]

private theorem shiftCutoffDensity_pointwise {A T : SliceData} {R C : ℝ}
    (h : MovedSliceExterior A T R C) (hC : 0 ≤ C) {χ : Function3} {V : Vector3}
    {r : Space3} (hr : R < ‖r‖) {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (hV : ∀ i, ‖V i r‖ ≤ e) (hχ : ∀ i, ‖partialD χ i r‖ ≤ d) :
    ‖shiftCutoffDensity A T χ V r‖ ≤ 138*(C+flatSize) * (C / ScalarModel.bracket r^2)*e*d := by
  let M := C + flatSize
  let W := ScalarModel.bracket r
  let P := C/W^2
  let D := shiftCutoffDirection A χ V r
  have hM : 0 ≤ M := add_nonneg hC flatSize_nonneg
  have hW : 1 ≤ W := Geometry.one_le_bracket r
  have hW₂ : 0 < W^2 := by positivity
  have hP : 0 ≤ P := div_nonneg hC hW₂.le
  have hmetric (i j : Axis) : ‖A.1 r i j‖ ≤ M := by
    have hflat : ‖A.1 r i j - flat4 i.succ j.succ‖ ≤ C :=
      (le_mul_of_one_le_left (norm_nonneg _) hW).trans (h.metric r hr i j).1
    rw [show A.1 r i j = A.1 r i j - flat4 i.succ j.succ + flat4 i.succ j.succ by ring]
    exact (norm_add_le _ _).trans (add_le_add hflat (norm_flat_le_flatSize i j))
  have htmetric (i j : Axis) : ‖T.1 r i j‖ ≤ M :=
    ((le_mul_of_one_le_left (norm_nonneg _) hW).trans (h.metric r hr i j).2).trans
      (le_add_of_nonneg_right flatSize_nonneg)
  have hmom (i j : Axis) : ‖A.2.1 r i j‖ ≤ P :=
    (le_div_iff₀ hW₂).mpr (by rw [mul_comm]; exact (h.momentum r hr i j).1)
  have htmom (i j : Axis) : ‖T.2.1 r i j‖ ≤ P :=
    (le_div_iff₀ hW₂).mpr (by rw [mul_comm]; exact (h.momentum r hr i j).2)
  have hφ : ‖T.2.2.1 r‖ ≤ M :=
    ((le_mul_of_one_le_left (norm_nonneg _) hW).trans (h.scalar r hr).2).trans
      (le_add_of_nonneg_right flatSize_nonneg)
  have hπ : ‖A.2.2.2 r‖ ≤ P :=
    (le_div_iff₀ hW₂).mpr (by rw [mul_comm]; exact (h.scalarMomentum r hr).1)
  have hprod {a K : ℝ} (hK : 0 ≤ K) (ha : ‖a‖ ≤ K) (i j : Axis) :
      ‖a * V i r * partialD χ j r‖ ≤ K*e*d := by
    simp only [norm_mul]
    exact mul_le_mul (mul_le_mul ha (hV i) (norm_nonneg _) hK) (hχ j) (norm_nonneg _)
      (mul_nonneg hK he)
  have hDg (i j : Axis) : ‖D.metric i j‖ ≤ 3*(M*e*d+M*e*d) :=
    norm_axis_sum_le fun k => (norm_add_le _ _).trans
      (add_le_add (hprod hM (hmetric k j) k i) (hprod hM (hmetric i k) k j))
  have hDP (i j : Axis) : ‖D.momentum i j‖ ≤ 3*(P*e*d+P*e*d+P*e*d) :=
    norm_axis_sum_le fun k => (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hprod hP (hmom i j) k k) (hprod hP (hmom k j) i k)))
      (hprod hP (hmom i k) j k))
  have hDπ : ‖D.pi‖ ≤ 3*(P*e*d) := norm_axis_sum_le fun i => hprod hP hπ i i
  change ‖pairing D (directionAt T r)‖ ≤ 138*M*P*e*d
  simp only [pairing, directionAt, show D.phi = 0 from rfl, zero_mul, add_zero]
  calc
    _ ≤ ‖dot3 D.metric (T.2.1 r)‖ + ‖dot3 D.momentum (T.1 r)‖ + ‖D.pi * T.2.2.1 r‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 3*(3*(3*(M*e*d+M*e*d)*P)) + 3*(3*(3*(P*e*d+P*e*d+P*e*d)*M)) + 3*(P*e*d)*M := by
      apply add_le_add (add_le_add
        (norm_dot3_le (by positivity) hDg htmom) (norm_dot3_le (by positivity) hDP htmetric))
      rw [norm_mul]
      exact mul_le_mul hDπ hφ (norm_nonneg _) (by positivity)
    _ = 138*M*P*e*d := by ring

/-- A single constant bounds the (L^1) correction by the maximum shift
amplitude on the transition annulus, uniformly in its radius. -/
theorem shiftCutoff_integral_bound {A T : SliceData} {R₀ C : ℝ}
    (h : MovedSliceExterior A T R₀ C) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ (V : Vector3) {R : ℝ} (hR : 0 < R), R₀ < R →
      ∀ {e : ℝ}, 0 ≤ e → (∀ r : Space3, R ≤ ‖r‖ → ‖r‖ ≤ 2*R → ∀ i, ‖V i r‖ ≤ e) →
        (∫ r, ‖shiftCutoffDensity A T (shiftEndCutoff R hR) V r‖) ≤ B*e := by
  obtain ⟨D, hD, hder⟩ := shiftEndCutoff_partialD_bound
  let K := 138*(C+flatSize)*C*D
  let B := (Real.pi*4/3)*8*K
  have hflat := flatSize_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨B, by dsimp [B]; positivity, fun V R hR hR₀ e he hV => ?_⟩
  let E := closedBall (0 : Space3) (2*R)
  let g : Function3 := E.indicator fun _ => K*e/R^3
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const ((isCompact_closedBall _ _).measure_lt_top.ne))
  have hpt (r : Space3) : ‖shiftCutoffDensity A T (shiftEndCutoff R hR) V r‖ ≤ g r := by
    by_cases houter : ‖r‖ ≤ 2*R
    · rw [show g r = K*e/R^3 from Set.indicator_of_mem (mem_closedBall_zero_iff.mpr houter) _]
      by_cases hinner : R ≤ ‖r‖
      · have hbr : R ≤ ScalarModel.bracket r := hinner.trans (by
          apply Real.le_sqrt_of_sq_le
          linarith)
        have hratio : C/ScalarModel.bracket r^2 ≤ C/R^2 :=
          div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hR.le hbr _)
        calc
          _ ≤ 138*(C+flatSize)*(C/ScalarModel.bracket r^2)*e*(D/R) :=
            shiftCutoffDensity_pointwise h hC (hR₀.trans_le hinner) he (by positivity)
              (hV r hinner houter) (fun i => hder R hR i r)
          _ ≤ 138*(C+flatSize)*(C/R^2)*e*(D/R) := by gcongr
          _ = K*e/R^3 := by dsimp [K]; field_simp
      · rw [shiftCutoffDensity_zero A T V (fun i =>
          shiftEndCutoff_partialD_zero hR i (Or.inl (lt_of_not_ge hinner))), norm_zero]
        positivity
    · rw [show g r = 0 from Set.indicator_of_notMem (fun hm =>
        houter (mem_closedBall_zero_iff.mp hm)) _,
        shiftCutoffDensity_zero A T V (fun i =>
          shiftEndCutoff_partialD_zero hR i (Or.inr (lt_of_not_ge houter))), norm_zero]
  calc
    _ ≤ ∫ r, g r := integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hg (.of_forall hpt)
    _ = B*e := by
      change (∫ r, E.indicator (fun _ => K*e/R^3) r) = _
      rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*R),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
      dsimp [B]
      field_simp
      ring

/-- Radii of the exhausting spatial cutoffs used for the pure shift. -/
def shiftEndRadius (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)

theorem shiftEndRadius_pos (n : ℕ) : 0 < shiftEndRadius n := by unfold shiftEndRadius; positivity

private theorem shiftEndRadius_tendsto : Tendsto shiftEndRadius atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- Exhaustion at every fixed spatial point. -/
theorem shiftEndCutoff_eventually_one (r : Space3) :
    ∀ᶠ n in atTop, shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n) r = 1 := by
  filter_upwards [shiftEndRadius_tendsto.eventually_ge_atTop ‖r‖] with n hn
  exact (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)).one_of_mem_closedBall
    (mem_closedBall_zero_iff.mpr hn)

/-- The shift correction tends to zero in L¹ for an exterior-weighted test
direction and a shift that tends to zero at spatial infinity. -/
theorem shiftCutoff_integral_tendsto_of_exterior {A T : SliceData} {R₀ C : ℝ}
    (h : MovedSliceExterior A T R₀ C) (hC : 0 ≤ C) {V : Vector3}
    (hV : ∀ i, Tendsto (V i) (cocompact Space3) (𝓝 0)) :
    Tendsto (fun n => ∫ r, ‖shiftCutoffDensity A T
      (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)) V r‖) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := shiftCutoff_integral_bound h hC
  apply tendsto_order.2
  constructor
  · intro a ha
    exact .of_forall fun _ => ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
  · intro a ha
    let e := a/(B+1)
    have hBp : 0 < B+1 := by positivity
    have he : 0 < e := div_pos ha hBp
    have htail : ∀ᶠ r : Space3 in cocompact Space3, ∀ i, ‖V i r‖ ≤ e :=
      eventually_all.mpr fun i => ((hV i).norm.eventually (gt_mem_nhds (by simpa using he))).mono
        fun r hr => hr.le
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at htail
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp htail
    filter_upwards [shiftEndRadius_tendsto.eventually_gt_atTop R₀, shiftEndRadius_tendsto.eventually_ge_atTop s₀] with n hn hsn
    apply (hbound V (shiftEndRadius_pos n) hn he.le
      (fun r hr _ => hs₀ ‖r‖ (hsn.trans hr) r rfl)).trans_lt
    dsimp [e]
    rw [← mul_div_assoc, div_lt_iff₀ hBp]
    nlinarith

/-- The norm integral of the correction tends to zero when the spatial
shift tends to zero on the end. The exterior bounds are those of the
actual moved slice and its parameter tangent. -/
theorem shiftCutoff_integral_tendsto (F : ConstrainedFamily c Z u old new p) {V : Vector3}
    (hV : ∀ i, Tendsto (V i) (cocompact Space3) (𝓝 0)) :
    Tendsto (fun n => ∫ r, ‖shiftCutoffDensity (F.movedSlice 0) F.movedTangent
      (shiftEndCutoff (shiftEndRadius n) (shiftEndRadius_pos n)) V r‖) atTop (𝓝 0) := by
  obtain ⟨R₀, _, C, hC, h⟩ := movedSlice_exterior F
  exact shiftCutoff_integral_tendsto_of_exterior h hC.le hV

/-- The same correction compares the compact tested pairing directly
with the two actual moved tangents, using the canonical gauge alignment. -/
theorem aligned_shiftCutoff_pairing {G F : ConstrainedFamily c Z u old new p}
    (hA : GaugeGeneratorAlignment G) (h0 : G.smearing.u = 0)
    (χ : Function3) (r : Space3) (hχ : DifferentiableAt ℝ χ r)
    (hV : ∀ i, DifferentiableAt ℝ (G.smearing.Y i) r)
    (hπ : DifferentiableAt ℝ (F.movedSlice 0).2.2.2 r) :
    pairingDensity (sliceGenerator c (F.movedSlice 0) (cutSpatialShift χ G.smearing.Y))
        F.movedTangent r =
      χ r * pairingDensity G.movedTangent F.movedTangent r +
        shiftCutoffDensity (F.movedSlice 0) F.movedTangent χ G.smearing.Y r := by
  unfold GaugeGeneratorAlignment at hA
  rw [G.movedSlice_zero, ← F.movedSlice_zero] at hA
  have hm : (⟨0, G.smearing.Y⟩ : Potentials) = G.smearing :=
    congrArg (fun n => (⟨n, G.smearing.Y⟩ : Potentials)) h0.symm
  rw [shiftCutoff_pairing c _ _ χ _ r hχ hV hπ, hm, ← hA]

end QG.Scalar.Integration
