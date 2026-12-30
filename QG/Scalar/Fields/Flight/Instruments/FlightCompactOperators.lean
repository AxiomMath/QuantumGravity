import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

/-! Strongly precompact families of operators and their action on compact sets. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Witness Recognition
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

set_option autoImplicit false

def FlightCompactOperators {H : Hilbert} (D : Set (Op H)) : Prop :=
  (∃ M ≥ (0:ℝ), ∀ A ∈ D, ‖A‖ ≤ M) ∧
  ∀ f : ℕ → Op H, (∀ n, f n ∈ D) → ∃ A : Op H,
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ v, Tendsto (fun n => f (σ n) v) atTop (𝓝 (A v))

theorem FlightCompactOperators.idle {H K Y : Hilbert} (J : Split H K Y)
    {D : Set (Op H)} (h : FlightCompactOperators D) :
    FlightCompactOperators (J.left.pull '' D) := by
  obtain ⟨M, hM₀, hM⟩ := h.1
  refine ⟨⟨M, hM₀, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (pullNorm J.left.toOperation A).trans (hM A hA)
  · intro g hg
    choose f hf hEq using hg
    obtain ⟨A, σ, hσ, hStrong⟩ := h.2 f hf
    refine ⟨J.left.pull A, σ, hσ, fun v => ?_⟩
    exact (splitLeft_strong J (fun n => hM (f (σ n)) (hf (σ n))) hStrong v).congr
      fun n => congrArg (fun B : Op Y => B v) (hEq (σ n))

theorem FlightCompactOperators.image {H : Hilbert} {D : Set (Op H)}
    (h : FlightCompactOperators D) {V : Set H.E} (hv : IsCompact V) :
    ∃ W : Set H.E, IsCompact W ∧ ∀ A ∈ D, ∀ v ∈ V, A v ∈ W := by
  obtain ⟨M, _, hM⟩ := h.1
  let E : Set H.E := {z | ∃ A ∈ D, ∃ v ∈ V, A v = z}
  refine ⟨closure E, IsSeqCompact.isCompact ?_, fun A hA v hV => ?_⟩
  · intro z hz
    have hApprox (n : ℕ) : ∃ A ∈ D, ∃ v ∈ V, dist (z n) (A v) < 1 / ((n : ℝ) + 1) := by
      obtain ⟨_, ⟨A, hA, v, hV, rfl⟩, hDist⟩ :=
        Metric.mem_closure_iff.mp (hz n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨A, hA, v, hV, hDist⟩
    choose f hf u hu hNear using hApprox
    obtain ⟨A, σ, hσ, hStrong⟩ := h.2 f hf
    obtain ⟨v, _, τ, hτ, hLimit⟩ := hv.tendsto_subseq (fun n => hu (σ n))
    let ρ := σ ∘ τ
    have hρ : StrictMono ρ := hσ.comp hτ
    have hInput : Tendsto (fun n => dist v (u (ρ n))) atTop (𝓝 0) := by
      have huLimit : Tendsto (fun n => u (ρ n)) atTop (𝓝 v) := hLimit
      have hConst : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
      simpa only [dist_self] using hConst.dist huLimit
    have hMove : Tendsto (fun n => dist (f (ρ n) v) (f (ρ n) (u (ρ n)))) atTop (𝓝 0) := by
      have hUpper : Tendsto (fun n => M * dist v (u (ρ n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using hInput.const_mul M
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hUpper
      rw [dist_eq_norm, ← map_sub, dist_eq_norm]
      exact (f (ρ n)).le_of_opNorm_le (hM _ (hf (ρ n))) _
    have hFixed : Tendsto (fun n => f (ρ n) v) atTop (𝓝 (A v)) :=
      (hStrong v).comp hτ.tendsto_atTop
    have hOrbit := hFixed.congr_dist hMove
    refine ⟨A v, ?_, ρ, hρ, ?_⟩
    · exact isClosed_closure.mem_of_tendsto hOrbit
        (Eventually.of_forall fun n => subset_closure ⟨_, hf (ρ n), _, hu (ρ n), rfl⟩)
    · apply hOrbit.congr_dist
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hρ.tendsto_atTop)
      exact (dist_comm _ _).trans_le (hNear (ρ n)).le
  · exact subset_closure ⟨A, hA, v, hV, rfl⟩

end QG.Scalar.Fields
