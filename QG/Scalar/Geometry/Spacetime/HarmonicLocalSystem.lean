import QG.Scalar.Fields.Reconstruction.WavePointwiseSolve
import QG.Scalar.Fields.Reconstruction.WaveSmoothCompact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localizing a real symmetric wave system to a compact spacetime ball. -/

noncomputable section

open Filter MeasureTheory Matrix Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields

private theorem cutoff_coefficient_smooth {p : Four} {R : ℝ} (β : ContDiffBump p)
    (hβ : β.rOut < R) {f : Function4} (hf : ContDiffOn ℝ ∞ f (ball p R)) :
    ContDiff ℝ ∞ (fun q => β q * f q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ ball p R
  · exact β.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hq))
  · have hts : tsupport (β : Four → ℝ) ⊆ ball p R := by
      rw [β.tsupport_eq]
      exact closedBall_subset_ball hβ
    have hq' : q ∈ (tsupport (β : Four → ℝ))ᶜ := fun h => hq (hts h)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (β : Function4)).isOpen_compl.mem_nhds hq'] with q' h'
    simp only [image_eq_zero_of_notMem_tsupport h', zero_mul]

/-- Multiply all principal and lower coefficients by the same smooth cutoff.
It is identically one on the inner ball, and preserves symmetry even
where the cutoff varies or vanishes. -/
theorem exists_localizedWaveSystem {ι : Type*} {p : Four} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (A : Axis → ι → ι → Function4) (B : ι → ι → Function4)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (A k i j) (ball p R))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) (ball p R))
    (hSym : ∀ q ∈ ball p R, ∀ k, (Matrix.of fun i j => A k i j q).IsSymm) :
    ∃ s : WaveSmoothSystem ι,
      (∀ k i j, ContDiff ℝ ∞ (fun q : Four => (s.principal k i j).point [] q.1 q.2)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun q : Four => (s.lower i j).point [] q.1 q.2)) ∧
      (∀ q ∈ ball p r, ∀ k i j, (s.principal k i j).point [] q.1 q.2 = A k i j q) ∧
      ∀ q ∈ ball p r, ∀ i j, (s.lower i j).point [] q.1 q.2 = B i j q := by
  let β : ContDiffBump p := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hβ : β.rOut < R := by change (r + R) / 2 < R; linarith
  let G (f : Function4) (hf : ContDiffOn ℝ ∞ f (ball p R)) :=
    WaveSmoothMultiplier.ofCompact (fun q => β q * f q)
      (cutoff_coefficient_smooth β hβ hf) β.hasCompactSupport.mul_right
  let s : WaveSmoothSystem ι := {
    principal := fun k i j => G (A k i j) (hA k i j)
    lower := fun i j => G (B i j) (hB i j)
    symmetric := fun t k x => by
      ext i j
      change β (t,x) * A k j i (t,x) = β (t,x) * A k i j (t,x)
      by_cases hq : (t,x) ∈ ball p R
      · exact congrArg (β (t,x) * ·) ((hSym _ hq k).apply i j)
      · have houtside : (t,x) ∉ tsupport (β : Function4) := by
          rw [β.tsupport_eq]
          exact fun h => hq (closedBall_subset_ball hβ h)
        rw [image_eq_zero_of_notMem_tsupport houtside, zero_mul, zero_mul] }
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro k i j
    exact cutoff_coefficient_smooth β hβ (hA k i j)
  · intro i j
    exact cutoff_coefficient_smooth β hβ (hB i j)
  · intro q hq k i j
    change β q * A k i j q = _
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hq), one_mul]
  · intro q hq i j
    change β q * B i j q = _
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hq), one_mul]

/-- Local smooth slice data have a compact extension agreeing with all
spatial derivatives on the inner chart. -/
theorem exists_localizedWaveInitial {ι : Type*} {p : Space3} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (g : ι → Space3 → ℝ)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (ball p R)) :
    ∃ ĝ : ι → Space3 → ℝ, (∀ i, ContDiff ℝ ∞ (ĝ i)) ∧
      (∀ i, HasCompactSupport (ĝ i)) ∧ ∀ i, EqOn (ĝ i) (g i) (ball p r) := by
  let β : ContDiffBump p := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hβ : β.rOut < R := by change (r + R) / 2 < R; linarith
  refine ⟨fun i x => β x * g i x, ?_, fun _ => β.hasCompactSupport.mul_right, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ ball p R
    · exact β.contDiff.contDiffAt.mul ((hg i).contDiffAt (isOpen_ball.mem_nhds hq))
    · have hq' : q ∈ (tsupport (β : Space3 → ℝ))ᶜ := by
        rw [show tsupport (β : Space3 → ℝ) = closedBall p β.rOut from β.tsupport_eq]
        exact fun h => hq (closedBall_subset_ball hβ h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : Space3 → ℝ)).isOpen_compl.mem_nhds hq'] with x hx
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · intro i x hx
    change β x * g i x = g i x
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

end QG.Scalar.Geometry
