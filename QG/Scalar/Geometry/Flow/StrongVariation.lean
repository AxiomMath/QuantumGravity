import QG.Scalar.Geometry.Flow.ScaleTime
import QG.Scalar.Geometry.Flow.ScaleLinearization
import QG.Scalar.Geometry.Dirichlet.VariationTransport
import QG.Scalar.Geometry.Flow.SolvedSmooth

/-! Time smoothness and the linearized Hamilton equation of a strong
variation. The open interval is common to all orders. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

theorem small_step {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ ρ := by
  have h : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) ρ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hρ)
  exact h.mono fun a hh => (show |a| < ρ by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hh).le

theorem quotient_derivative {m : ℕ} {u : ℝ → Amp} {v : Amp}
    (hs : ∀ᶠ h in 𝓝 (0 : ℝ), X m (u h))
    (hl : Tendsto (fun h => coordinates m (variationQuotient h (u h) (u 0)))
      (𝓝[≠] 0) (𝓝 (coordinates m v))) :
    HasDerivAt (fun h => coordinates m (u h)) (coordinates m v) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply hl.congr'
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds] with h hh
  rw [zero_add, variationQuotient, coordinates_smul _ (x_sub hh hs.self_of_nhds),
    coordinates_sub hh hs.self_of_nhds]

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

theorem contDiffOn_linearized_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {l : ℕ∞ω} {y v : E → Amp}
    (hy : ∀ x ∈ U, inBall G.radius (y x) ∧ SmoothEnergy (y x))
    (hv : ∀ x ∈ U, SmoothEnergy (v x))
    (hd : ∀ m, ContDiffOn ℝ l (coordinates m ∘ y) U)
    (he : ∀ m, ContDiffOn ℝ l (coordinates m ∘ v) U) (m : ℕ) :
    ContDiffOn ℝ l (fun x => coordinates m (vectorField (G.linearization (y x) (v x)))) U := by
  apply (scaleHamiltonian.contDiff.comp_contDiffOn
    (G.contDiffOn_linearization hy hv hd he (m + 1))).congr
  exact fun x hx => coordinates_vectorField
    (G.linearization_smoothEnergy (hy x hx).1 (hy x hx).2 (hv x hx) (m + 1))

/-- A variation is strong in both variables. Its time equation holds in
every weighted space, and its time curve has derivatives of every order. -/
theorem strong_variation {T r ρ : ℝ} {u : ℝ → ℝ → Amp} {x : ℝ → Amp} {v : ℝ → Amp}
    (hr : r ≤ G.radius) (hρ : 0 < ρ)
    (hu : ∀ h : ℝ, |h| ≤ ρ → solves r G.grad (x h) (u h) T)
    (hv : ∀ t ∈ Icc (-T) T, SmoothEnergy (v t))
    (hlim : ∀ m, TendstoUniformlyOn
      (fun h t => coordinates m (variationQuotient h (u h t) (u 0 t))) (coordinates m ∘ v)
      (𝓝[≠] 0) (Icc (-T) T)) :
    ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ v) (Ioo (-T) T) ∧
      (∀ t ∈ Icc (-T) T, HasDerivAt (fun h => coordinates m (u h t)) (coordinates m (v t)) 0) ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt (coordinates m ∘ v)
        (coordinates m (vectorField (G.linearization (u 0 t) (v t)))) t := by
  let I := Ioo (-T) T
  let J := Icc (-T) T
  have h0 := hu 0 (abs_zero.le.trans hρ.le)
  have hy (t : ℝ) (ht : t ∈ I) : inBall G.radius (u 0 t) ∧ SmoothEnergy (u 0 t) := by
    obtain ⟨hb, hs, _⟩ := h0.2 t (Ioo_subset_Icc_self ht)
    exact ⟨⟨hb.1, hb.2.trans_le hr⟩, hs⟩
  have hv' (t : ℝ) (ht : t ∈ I) := hv t (Ioo_subset_Icc_self ht)
  have hcont (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ v) I := by
    rw [contDiffOn_zero]
    refine ((hlim m).continuousOn ?_).mono Ioo_subset_Icc_self
    apply Eventually.frequently
    filter_upwards [small_step hρ] with h hh
    have hc (a : ℝ) (ha : |a| ≤ ρ) : ContinuousOn (coordinates m ∘ u a) J :=
      fun t ht => (solves_coordinates_hasDerivAt (hu a ha) m t ht).continuousAt.continuousWithinAt
    apply ((continuousOn_const (c := h⁻¹)).smul ((hc h hh).sub (hc 0 (abs_zero.le.trans hρ.le)))).congr
    intro t ht
    have h₁ := ((hu h hh).2 t ht).2.1 m
    have h₂ := (h0.2 t ht).2.1 m
    change coordinates m (variationQuotient h (u h t) (u 0 t)) =
      h⁻¹ • (coordinates m (u h t) - coordinates m (u 0 t))
    rw [variationQuotient, coordinates_smul _ (x_sub h₁ h₂), coordinates_sub h₁ h₂]
  let b (t : ℝ) := vectorField (G.linearization (u 0 t) (v t))
  have hb (t : ℝ) (ht : t ∈ I) : SmoothEnergy (b t) := by
    have hg := G.linearization_smoothEnergy (hy t ht).1 (hy t ht).2 (hv' t ht)
    exact fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hg (m + 1))).1)).1
  have hreg {n : ℕ∞ω} (hn : n ≤ ∞) (h : ∀ m, ContDiffOn ℝ n (coordinates m ∘ v) I)
      (m : ℕ) : ContDiffOn ℝ n (coordinates m ∘ b) I :=
    G.contDiffOn_linearized_velocity hy hv' (fun k => (G.solves_smooth hr h0 k).of_le hn) h m
  have ht := time_derivative_all_orders hv' hb
    (fun m => (hreg (by simp) hcont m).continuousOn) (G.variation_transport hr hρ hu hv hlim)
  have htime (n : ℕ) : ∀ m, ContDiffOn ℝ n (coordinates m ∘ v) I := by
    induction n with
    | zero => exact hcont
    | succ n ih =>
      intro m
      have hI : UniqueDiffOn ℝ I := isOpen_Ioo.uniqueDiffOn
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hI]
      refine ⟨fun t h => (ht m t h).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (hreg (by simp) ih m).congr fun t h => (ht m t h).hasDerivWithinAt.derivWithin (hI t h)
  intro m
  refine ⟨contDiffOn_infty.mpr (fun n => htime n m), ?_, ht m⟩
  intro t h
  apply quotient_derivative (u := fun a => u a t) _ ((hlim m).tendsto_at h)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with a ha
  have ha' : |a| < ρ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ha
  exact ((hu a ha'.le).2 t h).2.1 m

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
