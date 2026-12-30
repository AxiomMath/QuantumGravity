import QG.Scalar.Geometry.Dirichlet.ConstraintTangentInverse
import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import QG.Scalar.Geometry.Dirichlet.Buffers

/-! The potential derivative of the stationary graph is determined by the
linearized scalar and momentum constraints. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

theorem coordinates_affine_ray {y v : Amp} (hy : X 2 y) (hv : X 2 v) (t : ℝ) :
    coordinates 2 (y + t • v) = coordinates 2 y + t • coordinates 2 v := by
  rw [coordinates_add hy (x_smul t hv), coordinates_smul t hv]

/-- There is a common strong ball on which the actual analytic residual
and its compact multiplier tests determine the potential velocities. -/
theorem StationaryEnergy.constraint_graph_velocity {c : Constants} (B : StationaryEnergy c) :
    ∃ R : FieldInput → Auxiliary 2 →L[ℝ] ℝ, ∃ r > 0,
      (∀ z : FieldInput, ‖z‖ < r → DifferentiableAt ℝ R z) ∧
      (∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < r → ∀ b : TestAux,
        R (coordinates 2 y, p) (includeAux 2 b) =
          weakVariation c y (realizeAux p) (testAux (ellipticAux b))) ∧
      ∀ {y v : Amp}, inBall B.radius y → SmoothEnergy y → SmoothEnergy v →
        xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r → ∀ u : Potential 2,
        (∀ b : TestAux, compactAux b → b.1 = 0 →
          fderiv ℝ R (coordinates 2 y, B.w (coordinates 2 y))
            (coordinates 2 v, u, (fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v)).2)
            (includeAux 2 b) = 0) →
        (fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v)).1 = u := by
  obtain ⟨R, ha, _, hform, ε, hε, hrep⟩ := representedResidual c
  obtain ⟨ρ, hρ, hi⟩ := constraintTangentInverse c R ha (residualLinearization c R hform)
  obtain ⟨s, hs, hRa⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  let r := min s (min ε ρ)
  have hs' : r ≤ s := min_le_left _ _
  have hε' : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hρ' : r ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  have hRd (z : FieldInput) (hz : ‖z‖ < r) : DifferentiableAt ℝ R z :=
    (hRa (by simpa only [dist_zero_right] using hz.trans_le hs')).differentiableAt
  refine ⟨R, r, lt_min hs (lt_min hε hρ), hRd,
    fun y p hy hsmall => hrep y p hy (hsmall.trans_le hε'), ?_⟩
  intro y v hy hys hv hsmall u hu
  let ξ := coordinates 2 y
  let ν := coordinates 2 v
  let p := B.w ξ
  let f (t : ℝ) := y + t • v
  let z (t : ℝ) := ξ + t • ν
  have hf (t : ℝ) : SmoothEnergy (f t) := fun m => x_add (hys m) (x_smul t (hv m))
  have he (t : ℝ) : coordinates 2 (f t) = z t := coordinates_affine_ray (hys 2) (hv 2) t
  have hξ : ξ ∈ Metric.ball 0 B.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (hys 2)).trans_lt hy.2
  have hW := (B.graph_analytic ξ hξ).differentiableAt.hasFDerivAt
  have hz : HasDerivAt z ν 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ν).const_add ξ
  have hz₀ : z 0 = ξ := by simp [z]
  have hW₀ : HasFDerivAt B.w (fderiv ℝ B.w ξ) (z 0) := by
    rw [hz₀]
    exact hW
  have hw : HasDerivAt (fun t => B.w (z t)) (fderiv ℝ B.w ξ ν) 0 :=
    hW₀.comp_hasDerivAt 0 hz
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), inBall B.radius (f t) := by
    have hcont : ContinuousAt (fun t : ℝ => xNorm 2 y + |t| * xNorm 2 v) 0 := by fun_prop
    have hlt := hcont.tendsto.eventually_lt_const (by simpa using hy.2)
    exact hlt.mono fun t ht => ⟨hf t 2, ((xNorm_add_le (hys 2) (x_smul t (hv 2))).trans_eq
      (by rw [xNorm_smul t (hv 2)])).trans_lt ht⟩
  have hSmall : ∀ᶠ t in 𝓝 (0 : ℝ), xNorm 2 (f t) + ‖B.w (z t)‖ < r := by
    have hcont :
        ContinuousAt (fun t : ℝ => xNorm 2 y + |t| * xNorm 2 v + ‖B.w (z t)‖) 0 :=
      (continuous_const.continuousAt.add (continuous_abs.continuousAt.mul
        continuous_const.continuousAt)).add hw.continuousAt.norm
    have hlt := hcont.tendsto.eventually_lt_const (by simpa only [abs_zero, zero_mul, add_zero, hz₀] using hsmall)
    exact hlt.mono fun t ht => (add_le_add ((xNorm_add_le (hys 2) (x_smul t (hv 2))).trans_eq
      (by rw [xNorm_smul t (hv 2)])) (le_rfl : ‖B.w (z t)‖ ≤ _)).trans_lt ht
  have hRoot : (fun t => R (z t, B.w (z t))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [hb, hSmall] with t ht hst
    have hzt := he t
    rw [← hzt] at hst ⊢
    obtain ⟨ha', _, _, _⟩ := B.constrained (f t) ht (hf t)
    exact (stationaryCritical_iff_zero c (f t) _ _
      (hrep _ _ (hf t) (hst.trans_le hε')) (Energy.regularPoint_of_stationary ha' (hf t))
      (hf t) (fun a ha₀ => (ha'.regular a ha₀).1) ha'.defined).2 ha'.critical
  have hnorm : ‖(ξ,p)‖ < r := by
    rw [Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hys 2)).trans
      (le_add_of_nonneg_right (norm_nonneg p))) (le_add_of_nonneg_left (xNorm_nonneg _ _))).trans_lt hsmall
  let W := fderiv ℝ B.w ξ ν
  let D := fderiv ℝ R (ξ,p)
  have hD : D (ν,W) = 0 := by
    have htime : HasDerivAt (fun t => (z t, B.w (z t))) (ν,W) 0 := hz.prodMk hw
    have hR₀ : HasFDerivAt R D (z 0,B.w (z 0)) := by
      rw [hz₀]
      exact (hRd (ξ,p) hnorm).hasFDerivAt
    exact (hR₀.comp_hasDerivAt 0 htime).unique
      ((hasDerivAt_const (0 : ℝ) (0 : Auxiliary 2 →L[ℝ] ℝ)).congr_of_eventuallyEq hRoot)
  have hdiff : ∀ b : TestAux, compactAux b → b.1 = 0 →
      D (0,W.1-u,0) (includeAux 2 b) = 0 := by
    intro b hb hb₀
    have hh := hu b hb hb₀
    have hsub : (0,W.1-u,0) = (ν,W) - (ν,u,W.2) := by apply Prod.ext <;> simp [Prod.ext_iff]
    rw [hsub, map_sub, sub_apply, hD, zero_apply, zero_sub, neg_eq_zero]
    exact hh
  exact sub_eq_zero.mp (hi (ξ,p) (hnorm.trans_le hρ') (W.1-u) hdiff)

end QG.Scalar.Geometry.Dirichlet
