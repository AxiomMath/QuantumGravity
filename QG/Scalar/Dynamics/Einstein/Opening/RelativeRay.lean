import QG.Canonical.Evolution
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! Quadratic fitted energy error along a classical launch ray. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false

/-- A fitted derivative error of size `ε * b` along the launch segment
gives an energy error of size `ε * b ^ 2` at its endpoint. -/
theorem relative_fit_on_ray {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (z : Label) {b ε : ℝ} (hb : 0 < b) (_hε : 0 ≤ ε)
    (hSmall : smallData x.Q.cutoff.chart.radius (b • z))
    (hBall : inBall e.radius (energyData c (b • z)))
    (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hDeriv : ∀ t ∈ Icc (0 : ℝ) b, ∃ d, HasDerivAt f d t ∧
      |d - 2 * (pairAmp (e.grad (t • energyData c z)) (energyData c z)).re| ≤ ε * b) :
    |f b - x.Q.cutoff.chart.energy (b • z)| ≤ ε * b ^ 2 := by
  let u := energyData c z
  have hu : X 2 u := Canonical.CarrierLabels.smoothLabels c z 2
  have hEndpoint : inBall e.radius (b • u) := by
    simpa only [energyData_smul, u] using hBall
  have hRayBall (t : ℝ) (ht : t ∈ Icc 0 b) : inBall e.radius (t • u) := by
    refine ⟨x_smul t hu, ?_⟩
    have hEndpointNorm := hEndpoint.2
    rw [xNorm_smul b hu, abs_of_pos hb] at hEndpointNorm
    rw [xNorm_smul t hu, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (xNorm_nonneg 2 u)).trans_lt hEndpointNorm
  have hRayDeriv (t : ℝ) (ht : t ∈ Icc 0 b) :
      HasDerivAt (fun s : ℝ => e.E (s • u)) (2 * (pairAmp (e.grad (t • u)) u).re) t := by
    have hLocal := (e.slope (t • u) (hRayBall t ht) u hu).1
    have hShift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hRay (s : ℝ) : t • u + (s - t) • u = s • u := by
      rw [← add_smul, show t + (s - t) = s by ring]
    simpa only [Function.comp_def, hRay, mul_one] using
      hLocal.comp_of_eq t hShift (sub_self t).symm
  let F (t : ℝ) := f t - e.E (t • u)
  have hF (t : ℝ) (ht : t ∈ Icc 0 b) : ∃ d, HasDerivAt F d t ∧ |d| ≤ ε * b := by
    obtain ⟨d, hd, hError⟩ := hDeriv t ht
    exact ⟨_, hd.sub (hRayDeriv t ht), hError⟩
  have hBound (t : ℝ) (ht : t ∈ Icc 0 b) : ‖deriv F t‖ ≤ ε * b := by
    obtain ⟨d, hd, hError⟩ := hF t ht
    simpa only [hd.deriv, Real.norm_eq_abs] using hError
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le (f := F)
    (fun t ht => (hF t ht).choose_spec.1.differentiableAt)
    hBound (convex_Icc (0 : ℝ) b) ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩
  have hZeroBall : inBall e.radius (0 : Amp) := by
    simpa only [zero_smul] using hRayBall 0 ⟨le_rfl, hb.le⟩
  have hZeroEnergy : e.E 0 = 0 := by
    have h := (e.analytic 0 hZeroBall).2.1
    rw [xNorm_zero, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm
      ((le_add_of_nonneg_right (xNorm_nonneg 2 (e.grad 0))).trans h) (abs_nonneg _))
  have hAgrees : e.E (b • u) = x.Q.cutoff.chart.energy (b • z) := by
    simpa only [energyData_smul, u] using e.agrees _ hSmall hBall
  simpa only [F, zero_smul, hZeroEnergy, hf0, hAgrees, sub_zero, Real.norm_eq_abs,
    abs_of_pos hb, mul_assoc, pow_two] using hMean

end QG.Scalar.Dynamics.Einstein
