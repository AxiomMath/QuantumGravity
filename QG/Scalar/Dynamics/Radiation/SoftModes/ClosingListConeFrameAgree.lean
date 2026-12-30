import QG.Scalar.Dynamics.Radiation.Counting.ConeFields
import QG.Scalar.Geometry.Dirichlet.Coefficients
import QG.Geometry.Constraints.MetricGerm
import Mathlib.Analysis.Matrix.Normed

/-! Squares determine the strong and weighted coframes near flat data. -/

noncomputable section

open Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private theorem frameCoefficient_decay {f : FieldInput → Function3} (hf : Coefficient f) :
    Decay 0 f := by
  obtain ⟨a, u, ha, hu, _, he⟩ := hf
  let P := scalarDerivativeBCF [] (by simp)
  have hP : AnalyticAt ℝ (fun p => P (u p)) 0 := (P.analyticAt _).comp hu
  refine ⟨fun p => a p • (1 : BoundedField) + P (u p),
    (ha.smul analyticAt_const).add hP, ?_⟩
  filter_upwards [he] with p hp x
  rw [hp x]
  change a p + scalarValue x (u p) = weight 0 x * (a p * 1 + P (u p) x)
  rw [weight_zero, one_mul, mul_one]
  rfl

private theorem frameGerm_near_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → Metric3} (hF : ∀ i j, Decay 0 (fun p x => F p x i j))
    (h0 : ∀ x, F 0 x = 1) : ∀ᶠ p in 𝓝 0, ∀ x, ‖F p x - 1‖ ≤ 1 / 8 := by
  have hEntry (i j : Axis) : ∀ᶠ p in 𝓝 (0 : X), ∀ x, ‖F p x i j - F 0 x i j‖ < 1 / 8 := by
    obtain ⟨U, hU, he⟩ := hF i j
    have hBall := hU.continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (U 0) (show (0 : ℝ) < 1 / 8 by norm_num))
    filter_upwards [he, hBall] with p hp hNear x
    have hSize : ‖U p - U 0‖ < 1 / 8 := by rwa [dist_eq_norm] at hNear
    have hAtZero : F 0 x i j = weight 0 x * U 0 x := he.self_of_nhds x
    rw [hp x, hAtZero, weight_zero, one_mul, one_mul]
    exact ((U p - U 0).norm_coe_le_norm x).trans_lt hSize
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hEntry i)] with p hp x
  apply (Matrix.norm_le_iff (by norm_num)).2
  intro i j
  change ‖F p x i j - (1 : Mat3) i j‖ ≤ 1 / 8
  rw [← h0 x]
  exact (hp i j x).le

private theorem frameMatrix_mul_bound (M N : Mat3) : ‖M * N‖ ≤ 3 * (‖M‖ * ‖N‖) := by
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Axis, ‖M i k * N k j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Axis, ‖M‖ * ‖N‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M)
        (Matrix.norm_entry_le_entrywise_sup_norm N) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Axis]

private theorem frameMatrix_eq_of_sq_eq {M N : Mat3}
    (hM : ‖M - 1‖ ≤ 1 / 8) (hN : ‖N - 1‖ ≤ 1 / 8) (hSquare : M * M = N * N) : M = N := by
  let D := M - N
  have hDiff : (2 : ℝ) • D = -((M - 1) * D) - D * (N - 1) := by
    calc
      _ = (M * M - N * N) - (M - 1) * D - D * (N - 1) := by
        rw [two_smul]
        dsimp only [D]
        noncomm_ring
      _ = _ := by rw [hSquare, sub_self, zero_sub]
  have hNorm : 2 * ‖D‖ ≤ 3 * (‖M - 1‖ * ‖D‖) + 3 * (‖D‖ * ‖N - 1‖) := by
    calc
      _ = ‖(2 : ℝ) • D‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖(M - 1) * D‖ + ‖D * (N - 1)‖ := by
        rw [hDiff]
        simpa only [norm_neg] using norm_sub_le (-((M - 1) * D)) (D * (N - 1))
      _ ≤ _ := add_le_add (frameMatrix_mul_bound (M - 1) D) (frameMatrix_mul_bound D (N - 1))
  have hLeft := mul_le_mul_of_nonneg_right hM (norm_nonneg D)
  have hRight := mul_le_mul_of_nonneg_left hN (norm_nonneg D)
  have hZero : ‖D‖ = 0 := by linarith [norm_nonneg D]
  exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

/-- Two coframes on the strong and weighted neighborhoods agree if their squares agree. -/
theorem cone_frame_agree {c : Constants} (A : ConeFrame c)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → Metric3} (hG : MetricGerm 5 G) :
    ∀ᶠ p : FieldInput × V in 𝓝 0, (∀ x, A.F p.1 x * A.F p.1 x = G p.2 x * G p.2 x) →
      A.F p.1 = G p.2 := by
  have hA := frameGerm_near_one (fun i j => frameCoefficient_decay (A.coefficient i j)) A.origin
  have hB := frameGerm_near_one (fun i j => (hG.entry i j).decay) hG.origin
  have hFst : Tendsto (Prod.fst : FieldInput × V → FieldInput) (𝓝 0) (𝓝 0) :=
    continuous_fst.continuousAt
  have hSnd : Tendsto (Prod.snd : FieldInput × V → V) (𝓝 0) (𝓝 0) :=
    continuous_snd.continuousAt
  filter_upwards [hFst.eventually hA, hSnd.eventually hB] with p hp hq hEqual
  exact funext fun x => frameMatrix_eq_of_sq_eq (hp x) (hq x) (hEqual x)

end QG.Scalar.Dynamics.Radiation
