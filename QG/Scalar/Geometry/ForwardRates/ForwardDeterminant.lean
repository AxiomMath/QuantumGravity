import QG.Geometry.Constraints.LocalGenerator
import QG.Geometry.Constraints.MatrixVariation
import Mathlib.Analysis.Matrix.Normed

/-! Determinant time derivative with no inverse volume factor. -/

noncomputable section
open Matrix Set
open scoped Matrix.Norms.Elementwise
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry
open private det_rows det_row from QG.Geometry.Constraints.MatrixVariation

private theorem trace_speed_mul_inv (H P : Mat3) (hS : H.IsSymm) {γ : ℝ}
    (hD : 0 < H.det) :
    (Hamiltonian.speed γ H P * H⁻¹).trace * H.det =
      -γ * Real.sqrt H.det * dot3 H P := by
  have hInv := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hD.ne')
  have hTrace : (H * P).trace = dot3 H P := by
    rw [dot3_trace, hS.eq]
  have hDimension : (1 : Mat3).trace = 3 := by simp [Axis]
  rw [Hamiltonian.speed, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_assoc (H * P) H H⁻¹, hInv, Matrix.mul_one, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, hTrace, hDimension]
  simp only [smul_eq_mul]
  have hv := Real.sqrt_pos.mpr hD
  have hv₂ := Real.sq_sqrt hD.le
  field_simp [hv.ne']
  rw [hv₂]
  ring

/-- For the literal ADM metric rate, the normal part of the determinant
derivative has a positive half power of the determinant. The Lie part
is a finite polynomial in the metric and its Lie velocity. -/
theorem radial_adm_metric_determinant_rate {A : ℝ → Mat3} (P L : Mat3)
    (N γ : ℝ) (hS : (A 0).IsSymm) (hD : 0 < (A 0).det)
    (hA : MatVariation A (N • Hamiltonian.speed γ (A 0) P + L)) :
    HasDerivAt (fun t => (A t).det)
      (-N * γ * Real.sqrt (A 0).det * dot3 (A 0) P +
        ∑ i, ((A 0).updateRow i (L i)).det) 0 := by
  have hRows := det_rows hA
  have hSplit (i : Axis) :
      ((A 0).updateRow i ((N • Hamiltonian.speed γ (A 0) P + L) i)).det =
        N * ((A 0).updateRow i ((Hamiltonian.speed γ (A 0) P) i)).det +
          ((A 0).updateRow i (L i)).det := by
    rw [show (N • Hamiltonian.speed γ (A 0) P + L) i =
        N • (Hamiltonian.speed γ (A 0) P) i + L i from rfl,
      Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum] at hRows
  refine hRows.congr_deriv (congrArg (fun x => x + ∑ i, ((A 0).updateRow i (L i)).det) ?_)
  simp_rw [det_row _ _ (isUnit_iff_ne_zero.mpr hD.ne')]
  rw [← Finset.sum_mul]
  change N * ((Hamiltonian.speed γ (A 0) P * (A 0)⁻¹).trace * (A 0).det) = _
  rw [trace_speed_mul_inv (A 0) P hS hD]
  ring

/-- Slice floors and a rate bound uniform over space imply a common
floor on the compact signed date interval. -/
theorem radial_positive_floor_of_bounded_time_rate
    {X : Type*} [Nonempty X] {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K)
    {D R : ℝ → X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hSlice : ∀ t ∈ K, ∃ e > (0 : ℝ), ∀ x, e ≤ D t x)
    (hRate : ∀ t ∈ K, ∀ x, HasDerivAt (fun s => D s x) (R t x) t ∧ ‖R t x‖ ≤ C) :
    ∃ e > (0 : ℝ), ∀ t ∈ K, ∀ x, e ≤ D t x := by
  let d (t : ℝ) := sInf (range (D t))
  have hLower (t : ℝ) (ht : t ∈ K) : 0 < d t := by
    obtain ⟨e,he,h⟩ := hSlice t ht
    exact he.trans_le (le_csInf (range_nonempty _) (forall_mem_range.mpr h))
  have hBdd (t : ℝ) (ht : t ∈ K) : BddBelow (range (D t)) := by
    obtain ⟨e,_,h⟩ := hSlice t ht
    exact ⟨e, forall_mem_range.mpr h⟩
  have hd (t : ℝ) (ht : t ∈ K) (x : X) : d t ≤ D t x :=
    csInf_le (hBdd t ht) (mem_range_self x)
  have hDiff (t s : ℝ) (ht : t ∈ K) (hs : s ∈ K) :
      d t - d s ≤ C * ‖t-s‖ := by
    have hOne (x : X) : D t x ≤ D s x + C * ‖t-s‖ := by
      have hx := hc.norm_image_sub_le_of_norm_deriv_le
        (f := fun a => D a x) (fun a ha => (hRate a ha x).1.differentiableAt)
        (fun a ha => by rw [(hRate a ha x).1.deriv]; exact (hRate a ha x).2) hs ht
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans hx) |>.trans_eq (add_comm _ _)
    apply sub_le_iff_le_add'.mpr
    apply (sub_le_iff_le_add).mp
    apply le_csInf (range_nonempty _)
    exact forall_mem_range.mpr fun x => by linarith only [hd t ht x, hOne x]
  have hCont : ContinuousOn d K := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨C,hC⟩) (s := K) ?_).continuousOn
    intro t ht s hs
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    change -(C * |t-s|) ≤ d t - d s ∧ d t - d s ≤ C * |t-s|
    refine ⟨?_, hDiff t s ht hs⟩
    have h := hDiff s t hs ht
    rw [Real.norm_eq_abs, abs_sub_comm s t] at h
    linarith only [h]
  rcases K.eq_empty_or_nonempty with hEmpty | hNE
  · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    simp only [hEmpty, mem_empty_iff_false] at ht
  · obtain ⟨t,ht,hMin⟩ := hK.exists_isMinOn hNE hCont
    exact ⟨d t,hLower t ht,fun s hs x => (hMin hs).trans (hd s hs x)⟩

/-- The determinant floor follows from the literal metric equation
using only pointwise slice floors and bounded metric, momentum, lapse,
and metric Lie rate. No bound on the full metric rate is assumed. -/
theorem radial_metric_floor_of_adm_equation
    {X : Type*} [Nonempty X] {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K)
    {H P L : ℝ → X → Mat3} {N : ℝ → X → ℝ} (γ : ℝ) {B : ℝ}
    (hSize : ∀ t ∈ K, ∀ x, ‖(N t x, H t x, P t x, L t x)‖ ≤ B)
    (hSlice : ∀ t ∈ K, ∃ e > (0 : ℝ), ∀ x, e ≤ (H t x).det)
    (hSymm : ∀ t ∈ K, ∀ x, (H t x).IsSymm)
    (hMetric : ∀ t ∈ K, ∀ x i j, HasDerivAt (fun s => H s x i j)
      ((N t x • Hamiltonian.speed γ (H t x) (P t x) + L t x) i j) t) :
    ∃ e > (0 : ℝ), ∀ t ∈ K, ∀ x, e ≤ (H t x).det := by
  let R (z : ℝ × Mat3 × Mat3 × Mat3) :=
    -z.1 * γ * Real.sqrt z.2.1.det * dot3 z.2.1 z.2.2.1 +
      ∑ i, (z.2.1.updateRow i (z.2.2.2 i)).det
  have hRow (i : Axis) : Continuous (fun z : ℝ × Mat3 × Mat3 × Mat3 =>
      z.2.1.updateRow i (z.2.2.2 i)) := by
    apply continuous_pi fun j => continuous_pi fun k => ?_
    by_cases h : j = i
    · subst j
      simp only [Matrix.updateRow_self]
      fun_prop
    · simp only [Matrix.updateRow_ne h]
      fun_prop
  have hR : Continuous R := by
    have hNormal : Continuous (fun z : ℝ × Mat3 × Mat3 × Mat3 =>
        -z.1 * γ * Real.sqrt z.2.1.det * dot3 z.2.1 z.2.2.1) := by
      unfold dot3
      fun_prop
    exact hNormal.add (continuous_finsetSum _ fun i _ => (hRow i).matrix_det)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℝ × Mat3 × Mat3 × Mat3) B)
    |>.exists_bound_of_continuousOn hR.continuousOn
  apply radial_positive_floor_of_bounded_time_rate hK hc (le_max_left 0 M) hSlice
    (R := fun t x => R (N t x, H t x, P t x, L t x))
  intro t ht x
  obtain ⟨e,he,hFloor⟩ := hSlice t ht
  have hVar : MatVariation (fun s => H (t+s) x)
      (N t x • Hamiltonian.speed γ (H t x) (P t x) + L t x) := by
    intro i j
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hMetric t ht x i j).comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add t) (add_zero t).symm
  have hD := radial_adm_metric_determinant_rate (A := fun s => H (t+s) x) (P t x) (L t x) (N t x) γ
    (by simpa only [add_zero] using hSymm t ht x)
    (by simpa only [add_zero] using he.trans_le (hFloor x))
    (by simpa only [add_zero] using hVar)
  have hMem : (N t x, H t x, P t x, L t x) ∈ Metric.closedBall (0 : ℝ × Mat3 × Mat3 × Mat3) B :=
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hSize t ht x)
  have hBound := (hM _ hMem).trans (le_max_right 0 M)
  refine ⟨?_, hBound⟩
  have h := hD.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have hPath : (fun s => (H (t+s) x).det) ∘ (fun s => s-t) = fun s => (H s x).det := by
    funext s
    change (H (t+(s-t)) x).det = _
    rw [show t+(s-t) = s by ring]
  rw [hPath] at h
  simpa only [add_zero, mul_one, R] using h

end QG.Scalar.Geometry.Dirichlet
