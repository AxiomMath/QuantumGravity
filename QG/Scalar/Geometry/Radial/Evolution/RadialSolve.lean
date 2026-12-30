import QG.Scalar.Geometry.Radial.Evolution.RadialAngular
import QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian
import QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
import QG.Canonical.BlackHoles.RadialAgreement

/-! Assemble the regular radial solve using actual stationary constraints. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol

private theorem regularSolve_of_scalar_fields {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : SmoothEnergy (toEnergy units q))
    (h : Energy.Stationary units (toEnergy units q) 0 a) (hy : ScalarOnly (toEnergy units q))
    (hu : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hn : ∀ x : Space3, 0 ≤ ψ ‖x‖)
    (hφ : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      position (toEnergy units q) sc (U x) = position (toEnergy units q) sc x)
    (hπ : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      velocity (toEnergy units q) sc (U x) = velocity (toEnergy units q) sc x)
    (hend : Tendsto (fun x : Space3 => ψ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a x)
      (Bornology.cobounded Space3) (𝓝 0)) : regularSolve q a ψ := by
  obtain ⟨hm, hp, hsm, he⟩ := conformal_stationary_geometry h hy hu hn
  have ht x := scalar_momentum_trace units hy a x
  have hAtrace (x : Space3) :
      (ψ ‖x‖ ^ 4 • spatialMomentum units (toEnergy units q) a x).trace = 0 := by
    rw [Matrix.trace_smul, ht, smul_zero]
  have hP := conformal_momentum_covariance h hs hy hu hn hφ hπ
  exact ⟨hs, h, fun x => ⟨hp x, hu x, hAtrace x,
    fun i => conformal_shift_equation h hs hy hu hn i x, conformal_lapse_equation h hs hy hu hn x⟩,
    hsm, conformal_laplacian_integrable h hy hu hn, he, hend,
    fun ρ hρ p v hpr hv hpv => radial_angular_curvature hm hp ht hP hρ hpr hv hpv⟩

/-- Values of the auxiliary vector and its spatial derivatives on the
weighted end give the momentum limit required by the radial solve. -/
theorem conformal_momentum_limit {y : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : Energy.Stationary units y 0 a) (hy : ScalarOnly y)
    (hu : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1) (hn : ∀ x : Space3, 0 ≤ ψ ‖x‖)
    (he : PotentialEnd (Energy.potentials a)) :
    Tendsto (fun x : Space3 => ψ ‖x‖ ^ 4 • spatialMomentum units y a x)
      (Bornology.cobounded Space3) (𝓝 0) := by
  obtain ⟨_, _, _, hψ⟩ := conformal_stationary_geometry h hy hu hn
  have hd (i j : Axis) : Tendsto (partialD (a.1.2 i) j) (Bornology.cobounded Space3) (𝓝 0) :=
    ((he.vector i).gradient j).limit (by norm_num)
  have hsum : Tendsto (fun x => ∑ k, partialD (a.1.2 k) k x)
      (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hd k k)
  rw [scalar_momentum_longitudinal units hy]
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hentry : Tendsto (fun x => radialLongitudinal a.1.2 x i j)
      (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [radialLongitudinal, Matrix.of_apply, add_zero, mul_zero, sub_zero] using
      ((hd i j).add (hd j i)).sub (hsum.const_mul (2 / 3 * kr i j))
  have ht := hψ.pow 4 |>.mul hentry
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, mul_zero] using ht

/-- A smooth scalar datum and its stationary conformal lift satisfy
the radial solve on the weighted end. -/
theorem regularSolve_of_radial_stationary {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : SmoothEnergy (toEnergy units q))
    (h : Energy.Stationary units (toEnergy units q) 0 a) (hy : ScalarOnly (toEnergy units q))
    (hr : radialScalar q) (hu : ∀ x : Space3, a.1.1 x = ψ ‖x‖ ^ 4 - 1)
    (hn : ∀ x : Space3, 0 ≤ ψ ‖x‖) (he : PotentialEnd (Energy.potentials a)) :
    regularSolve q a ψ :=
  regularSolve_of_scalar_fields hs h hy hu hn
    (fun U x => (radial_scalar_fields hr U x).1)
    (fun U x => (radial_scalar_fields hr U x).2)
    (conformal_momentum_limit h hy hu hn he)

/-- The canonical radial representative already supplies the momentum end.
Its radial scalar fields identify the curvature at every angular direction. -/
theorem regularSolve_of_represents {P : ScalarModel.BH.Shape} {δ : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {D : ScalarModel.BH.Surface g} {q : Amp} {a : Aux}
    (h : QG.Canonical.BH.represents D (toEnergy units q) a) :
    regularSolve q a (conf D) := by
  obtain ⟨hy, hs, _, hu, hc, hstat, _⟩ := h
  have hn (x : Space3) : 0 ≤ conf D ‖x‖ := Real.sqrt_nonneg _
  have hφ (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      position (toEnergy units q) sc (U x) = position (toEnergy units q) sc x := by
    rw [(hu (U x)).2.1, (hu x).2.1, U.norm_map]
  have hπ (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      velocity (toEnergy units q) sc (U x) = velocity (toEnergy units q) sc x := by
    rw [(hu (U x)).2.2, (hu x).2.2]
    simp only [U.norm_map]
  exact regularSolve_of_scalar_fields hs hstat hy (fun x => (hu x).1) hn hφ hπ hc.2.2.2.1

/-- The spherical projection used by the native stage has exactly the scalar
symmetry required by the stationary radial solve. -/
theorem regularSolve_of_stage_radialData {s : Schedule} {j : ℕ} (S : Stage s j) (z : Amp)
    (hs : SmoothEnergy (toEnergy units (S.radialData z)))
    (h : Energy.Stationary units (toEnergy units (S.radialData z)) 0 (S.solve (S.radialData z)))
    (hu : ∀ x : Space3, (S.solve (S.radialData z)).1.1 x = S.conformal (S.radialData z) ‖x‖ ^ 4 - 1)
    (hn : ∀ x : Space3, 0 ≤ S.conformal (S.radialData z) ‖x‖)
    (he : PotentialEnd (Energy.potentials (S.solve (S.radialData z)))) :
    regularSolve (S.radialData z) (S.solve (S.radialData z)) (S.conformal (S.radialData z)) :=
  regularSolve_of_radial_stationary hs h (scalarOnly_spherical_energy _)
    (spherical_is_radial _) hu hn he

end QG.Scalar.Geometry
