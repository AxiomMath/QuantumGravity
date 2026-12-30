import QG.Scalar.Geometry.Flow.EinsteinTransport
import QG.Scalar.Geometry.Flow.RayFlow
import QG.Scalar.Geometry.Flow.RayAmplitude
import QG.Scalar.Geometry.Flow.HistoryDifferential

/-! Differentiation of finite signed histories for the actual Einstein flow.
The same symplectic map works for all incoming perturbations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} (F : EinsteinFlow c)

/-- Strong and physical derivatives across a wait, including for the
nonaffine data arriving from a preceding wait. -/
theorem wait_derivative :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      WaitDerivative c F.flow d τ K := by
  obtain ⟨dA, hdA, hdAF, τ, hτ, hτF, K, hK, hA⟩ := F.amplitude_transport
  obtain ⟨dB, hdB, _, B, _, hb⟩ := F.tangent_intervals
  obtain ⟨dR, hdR, _, hray⟩ := F.ray_flow
  have hhalf := half_lt_self hτ
  refine ⟨min dA (min dB dR), lt_min hdA (lt_min hdB hdR), (min_le_left ..).trans hdAF,
    τ / 2, half_pos hτ, hhalf.le.trans hτF, K, hK, ?_⟩
  intro δ y t hδ hy hs ht
  have hδA : δ ∈ Ioc 0 dA := ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩
  have hδB : δ ∈ Ioc 0 dB := ⟨hδ.1, (hδ.2.trans (min_le_right ..)).trans (min_le_left ..)⟩
  have hδR : δ ∈ Ioc 0 dR := ⟨hδ.1, (hδ.2.trans (min_le_right ..)).trans (min_le_right ..)⟩
  have htτ := ht.trans_lt (div_lt_div_of_pos_right hhalf hδ.1)
  obtain ⟨R, hRK, hR, _⟩ := hA hδA hy hs htτ.le
  refine ⟨R, hRK, ?_⟩
  intro x w hxy hd
  subst y
  let T := F.time / δ
  let u (h : ℝ) := F.flow (x h)
  have htT : |t| < T := htτ.trans_le (div_le_div_of_nonneg_right hτF hδ.1.le)
  have ht₀ : (0 : ℝ) ∈ Icc (-T) T :=
    abs_le.mp (abs_zero.le.trans ((abs_nonneg t).trans htT.le))
  obtain ⟨ρ, hρ, hu, hctl, v, hv, hlim⟩ := hray hδR hd hs
  have hstrong := F.gradient.strong_variation (u := u) F.subset hρ hu hv hlim
  have hi : v 0 =ᵐ[volume] w := by
    apply SmallBranch.ae_eq_of_coordinates_eq (hv 0 ht₀ 2) (hd.core.1 2)
    apply ((hstrong 2).2.1 0 ht₀).unique
    apply (hd.strong 2).congr_of_eventuallyEq
    obtain ⟨ρ₀, hρ₀, _, _, _, hdata, _⟩ := hd.control
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ, Metric.ball_mem_nhds (0 : ℝ) hρ₀] with h hh hh₀
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hh hh₀
    exact SmallBranch.coordinates_congr ((hu h hh.le).2 0 ht₀).1.1
      ((hdata h hh₀.le).1 2) (hu h hh.le).1
  have hvt : F.gradient.Tangent (u 0) v |t| :=
    fun s hs' => ⟨hv s (abs_le.mp (hs'.trans htT.le)),
      fun m => (hstrong m).2.2 s (abs_lt.mp (hs'.trans_lt htT))⟩
  have hI := hb hδB hy hs
  have he := hI.unique htT.le (F.gradient.tangent_mono (hI.equation w hd.core.1) htT.le)
    hvt ((hI.initial w hd.core.1).trans hi.symm) t le_rfl
  have hpa : toAmp c (F.tangent (x 0) w t) =ᵐ[volume] toAmp c (v t) :=
    he.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
  have hsub := Icc_subset_Icc (neg_le_neg htT.le) htT.le
  have hu' (h : ℝ) (hh : |h| ≤ ρ) : solves F.radius F.gradient.grad (x h) (u h) |t| :=
    ⟨(hu h hh).1, fun s hs' => (hu h hh).2 s (hsub hs')⟩
  have hp := F.gradient.ray_amplitude F.subset hρ hu' hvt hd.core hi hd.physical
    ((hlim 2).mono hsub) t le_rfl
  exact ⟨v t, ⟨hctl t htT.le, ⟨hv t (abs_le.mp htT.le), hp.1⟩,
    fun m => (hstrong m).2.1 t (abs_le.mp htT.le), hp⟩, (hR w hd.core).trans hpa⟩

/-- Uniform constants for arbitrary finite regular histories. The bound
on both maps is exponential in the number of waits. -/
theorem history_differential :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∃ S : History → ScalarModel.Tangent, ∀ h, RegularFlowHistory c F.flow d τ h →
        TangentBound (K ^ h.length) (S h) ∧ ∀ z,
          L2Limit (𝓝[≠] (0 : ℝ))
            (fun t => toAmp c (t⁻¹ • (followFlow c F.flow h (t • energyData c z) -
              followFlow c F.flow h))) ((S h).direct (amplitude c.hbar z)) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, K, hK, h⟩ := F.wait_derivative
  exact ⟨d, hd, hdF, τ, hτ, hτF, K, hK, historyDifferential h hK⟩

/-- The canonical tangent and its restart neighbourhoods need only the
remaining evolution inputs for this flow on the indicated smaller slab. -/
theorem linearizes :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      TangentBuffer.Flow c F.radius d τ F.gradient.grad F.base.lift F.flow →
      (∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 d →
        ∀ t, |t| ≤ τ / δ → ∀ r,
          fieldEq c (metricPath c F.base.lift (F.flow y)) (scalarPath (F.flow y)) (t,r) = 0) →
      ∃ e : Canonical.Evolution (QG.Geometry.einsteinChart c),
        e.flow = F.flow ∧ e.lift = F.base.lift ∧ e.small = d ∧ e.time = τ ∧
        ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
          ∀ h, Canonical.Regular e h → TangentBound (K ^ h.length) (S h) := by
  obtain ⟨d, hd, hdF, τ, hτ, hτF, K, hK, h⟩ := F.wait_derivative
  refine ⟨d, hd, hdF, τ, hτ, hτF, K, hK, ?_⟩
  intro buffer equation
  have hg := zero_le_one.trans (F.bound_ge_one.trans F.sizes.2.2.1)
  have hcap := (mul_le_mul_of_nonneg_left hdF hg).trans_lt F.sizes.2.2.2
  let e := F.toHamiltonianBranch.evolution ⟨hd, hτ, F.sizes.2.2.1, hcap⟩ buffer
    (fun y δ hy hs hδ t ht =>
      ⟨((F.dynamics hy hs ⟨hδ.1, hδ.2.trans hdF⟩).2.2 t
        (ht.trans (div_le_div_of_nonneg_right hτF hδ.1.le))).1,
        equation y δ hy hs hδ t ht⟩)
  exact ⟨e, rfl, rfl, rfl, rfl, canonical_linearizes_of_waitDerivative e h hK⟩

end QG.Scalar.Geometry.EinsteinFlow
