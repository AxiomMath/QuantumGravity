import QG.Scalar.Geometry.Flow.EinsteinFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform weighted bounds on a common extended interval for locally
parametrized families of initial data. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

namespace EinsteinFlow
variable {c : Constants} (F : EinsteinFlow c)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem family_xNorm_continuousOn {z : P → Amp} {O : Set P}
    (hz : TangentBuffer.SmoothFamily z O) (m : ℕ) :
    ContinuousOn (fun p => xNorm m (z p)) O := by
  have hc : ContinuousOn (phaseXTwo ∘ coordinates m ∘ z) O :=
    phaseXTwo_continuous.comp_continuousOn (hz.2 m).continuousOn
  apply hc.congr
  intro p hp
  change xNorm m (z p) = phaseXTwo (coordinates m (z p))
  unfold phaseXTwo
  rw [← xNorm_sq (hz.1 p hp m), Real.sqrt_sq (xNorm_nonneg _ _)]

variable [FiniteDimensional ℝ P]

/-- On a sufficiently small closed ball about a smooth parameter, all
weighted flow bounds hold uniformly through the time corresponding to
twice the advertised initial order-six size. -/
theorem family_uniform {z : P → Amp} {O : Set P} {p : P} {δ : ℝ}
    (hO : IsOpen O) (hp : p ∈ O) (hz : TangentBuffer.SmoothFamily z O)
    (hsize : xNorm 6 (z p) ≤ δ) (hδ : δ ∈ Ioc 0 F.size) :
    ∃ ρ > 0, Metric.closedBall p ρ ⊆ O ∧ ∃ T > F.time / δ, ∃ L : ℕ → ℝ,
      ∀ u ∈ Metric.closedBall p ρ, xNorm 6 (z u) ≤ 2 * δ ∧
        solves F.radius F.gradient.grad (z u) (F.flow (z u)) T ∧
        ∀ t, |t| ≤ T → ∀ m, xNorm m (F.flow (z u) t) ≤ L m := by
  have hδ₀ := hδ.1
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨by positivity, mul_le_mul_of_nonneg_left hδ.2 (by norm_num)⟩
  have hc : ContinuousAt (fun u => xNorm 6 (z u)) p :=
    (family_xNorm_continuousOn hz 6).continuousAt (hO.mem_nhds hp)
  have hnear : ∀ᶠ u in 𝓝 p, xNorm 6 (z u) < 2 * δ :=
    hc.tendsto.eventually (Iio_mem_nhds (by linarith : xNorm 6 (z p) < 2 * δ))
  obtain ⟨a, ha, haball⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (hO.mem_nhds hp) hnear)
  let ρ := a / 2
  have hρ : 0 < ρ := half_pos ha
  have hball : Metric.closedBall p ρ ⊆ O ∩ {u | xNorm 6 (z u) < 2 * δ} :=
    (Metric.closedBall_subset_ball (half_lt_self ha)).trans haball
  have hsubset : Metric.closedBall p ρ ⊆ O := fun _ hu => (hball hu).1
  have hinit : ∀ m : ℕ, ∃ M : ℝ, ∀ u ∈ Metric.closedBall p ρ, xNorm m (z u) ≤ M := by
    intro m
    obtain ⟨M, hM⟩ := (isCompact_closedBall p ρ).exists_bound_of_continuousOn
      ((family_xNorm_continuousOn hz m).mono hsubset)
    exact ⟨M, fun u hu => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM u hu)⟩
  choose L₀ hL₀ using hinit
  obtain ⟨L, hL⟩ := F.uniform (2 * δ) hδ₂ L₀
  let T := 4 * F.time / (2 * δ)
  have hT : F.time / δ < T := by
    have hpT : 0 < F.time / δ := div_pos F.sizes.2.1 hδ₀
    have he : T = 2 * (F.time / δ) := by
      dsimp only [T]
      field_simp
      ring
    rw [he]
    linarith
  refine ⟨ρ, hρ, hsubset, T, hT, L, fun u hu => ?_⟩
  have huS := hz.1 u (hsubset hu)
  have husize : xNorm 6 (z u) ≤ 2 * δ := (hball hu).2.le
  exact ⟨husize, (F.solved (z u) huS (2 * δ) husize hδ₂).1,
    hL (z u) huS husize (fun m => hL₀ m u hu)⟩

end EinsteinFlow
end QG.Scalar.Geometry
