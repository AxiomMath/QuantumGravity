import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceInterval

/-! `sp:II:dy:fit-theorem`. Fix the mass scale and the phase radius before the
registration. The caps precede the histories and the maps. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open QG.Scalar.Geometry.Dirichlet (einsteinStationary)
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The same flow gives a reference strictly beyond either endpoint,
even for a singleton history saturating the registered time bound. -/
theorem orbit_reference_registered (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ → ∀ {r : ℝ}, 0 < r →
    ∃ δ > (0:ℝ), ∃ τ > (0:ℝ), ∀ {r₀ cap horizon : ℝ}
      (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon), cap ≤ δ → horizon ≤ τ →
    ∀ {u : Amp} {t : ℝ}, SmoothEnergy u → 0 < xNorm 6 u → xNorm 6 u ≤ D.e.small →
      |t| * xNorm 6 u ≤ D.e.time →
    ∃ T > |t|, T * xNorm 6 u ≤ 2 * D.e.time ∧
      OrbitReference c a r T u (fun s => newtonStrongCentre c (D.e.flow u s)) := by
  let R := min (einsteinStationary c).radius (newton_scaled_gradient c).choose
  have hR : 0 < R := lt_min (einsteinStationary c).positive (newton_scaled_gradient c).choose_spec.1
  have hopen : ContinuousAt (fun a : ℝ => newtonOpeningBudget c * Real.sqrt a) 0 := by fun_prop
  have hscale : ContinuousAt (fun a : ℝ => 3 * Real.sqrt (c.mass*(2*a))) 0 := by fun_prop
  obtain ⟨A,hA,near⟩ := Metric.eventually_nhds_iff.mp
    ((hopen.eventually_lt_const (show newtonOpeningBudget c * Real.sqrt 0 < 1 by simp)).and
      (hscale.eventually_lt_const (by simpa using hR)))
  refine ⟨A/2,half_pos hA,?_⟩
  intro a ha r hr
  obtain ⟨hSmall,hCap⟩ := near (show dist a 0 < A by
    rw [Real.dist_eq,sub_zero,abs_of_pos ha.1]
    exact ha.2.trans_lt (half_lt_self hA))
  obtain ⟨D₁⟩ := QG.Scalar.Integration.exists_registeredSlab c zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨δ,hδ,reference⟩ := orbit_reference_interval D₁ ha.1 hr (le_min hSmall.le hSmall.le) hCap
  have hτ := D₁.e.positive.2.2.1
  refine ⟨δ,hδ,D₁.e.time/2,half_pos hτ,?_⟩
  intro r₀ cap horizon D hc hh u t hu hp hs ht
  have h₂ := D.time_le.trans hh
  have hlt : |t| < 2 * D.e.time / xNorm 6 u :=
    (lt_div_iff₀ hp).mpr (ht.trans_lt (by linarith only [D.e.positive.2.2.1]))
  obtain ⟨T,hT,hT'⟩ := exists_between hlt
  have hTime := (lt_div_iff₀ hp).mp hT'
  refine ⟨T,hT,hTime.le,?_⟩
  rw [D.flow.trans D₁.flow.symm]
  exact reference hu hp (hs.trans (D.size_le.trans hc)) ((abs_nonneg _).trans hT.le)
    ((lt_div_iff₀ hp).mpr (hTime.trans_le (by linarith only [h₂])))

end QG.Scalar.Dynamics.Einstein
