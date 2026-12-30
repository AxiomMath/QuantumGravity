import QG.Geometry.Hamiltonian.RayMetric
import QG.Geometry.Hamiltonian.ShiftGerm
import QG.Geometry.Hamiltonian.ShiftVertex

/-! An integrable representative of the ray energy after removing the
linear surface term and changing connection to the pure TT metric.
All coefficient identities below keep the complete pure curvature. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

def vertexShift (C : Chart c) (z : Label) (t : ℝ) :=
  shiftCurv (solvedRayMetric C z t) (pureMetric z.1.1 (t * c.kappa))

def energyIntegrand (C : Chart c) (z : Label) (t : ℝ) (x : Space3) :=
  kinetic c (t • z) (C.solve (t • z)) x -
    (curvatureRemainder (pureMetric z.1.1 (t * c.kappa)) x + vertexShift C z t x) / c.gamma

theorem Decay.div_scalar {d : ℕ} {f : ℝ → Function3} (h : Decay d f) (r : ℝ) :
    Decay d (fun t x => f t x / r) := by
  have h' := Decay.mul (e := 0) h (Decay.const (E := ℝ) r⁻¹)
  simpa only [Nat.add_zero, div_eq_mul_inv] using h'

theorem vertex_decay (C : Chart c) (z : Label) : Decay 14 (energyIntegrand C z) := by
  have H := solved_metric_germ C z
  have G := pure_metric_germ c z.1.1
  have hK := ((plane_bounds C (rayLabel z)).kinetic_profile 0).bound
  exact hK.sub ((G.remainder.improved.add (shift_decay H G)).div_scalar c.gamma)

private theorem ray_symmetric (C : Chart c) (z : Label) (t : ℝ) (x : Space3) :
    (solvedRayMetric C z t x).IsSymm :=
  Matrix.IsSymm.ext fun i j => metric_symmetric c (t • z) _ x j i

private theorem pure_symmetric (c : Constants) (z : Label) (t : ℝ) (x : Space3) :
    (pureMetric z.1.1 (t * c.kappa) x).IsSymm := by
  rw [← metric_no_potential c z]
  exact Matrix.IsSymm.ext fun i j => metric_symmetric c (t • z) _ x j i

theorem energy_integrand_near (C : Chart c) (z : Label) :
    (fun t : ℝ => C.energy (t • z)) =ᶠ[𝓝 0] fun t => ∫ x, energyIntegrand C z t x := by
  have H := solved_metric_germ C z
  have G := pure_metric_germ c z.1.1
  have hK := ((plane_bounds C (rayLabel z)).kinetic_profile 0).bound
  have hΔ := shift_decay H G
  have he := shift_integral_near H G (ray_symmetric C z) (pure_symmetric c z)
  filter_upwards [smallData_plane (rayLabel z) C.radii.1, (hK.integral (by decide)).1,
    (H.remainder.improved.integral (by decide)).1, (G.remainder.improved.integral (by decide)).1,
    (hΔ.integral (by decide)).1, he] with t ht hi hR hG hD he'
  obtain ⟨hr, _, hc, _⟩ := C.branch (t • z) ht
  let K := kinetic c (t • z) (C.solve (t • z))
  let R := curvatureRemainder (solvedRayMetric C z t)
  let Q := curvatureRemainder (pureMetric z.1.1 (t * c.kappa))
  let D := vertexShift C z t
  have hi' : Integrable K := hi
  have hR' : Integrable R := hR
  have hG' : Integrable Q := hG
  have hD' : Integrable D := hD
  have he'' : (∫ x, R x) = (∫ x, Q x) + ∫ x, D x := he'
  rw [Chart.energy, adm_source hc (hr.1 2)]
  change 2 / c.gamma * (∫ x, c.gamma / 2 * K x - R x / 2) =
    ∫ x, K x - (Q x + D x) / c.gamma
  rw [integral_sub (hi'.const_mul _) (hR'.div_const _), integral_const_mul, integral_div,
    he'', integral_sub hi' ((hG'.fun_add hD').div_const _), integral_div, integral_add hG' hD']
  field_simp [(gamma_pos c).ne']

theorem energy_integrand_coeff (C : Chart c) (z : Label) (j : ℕ) :
    Integrable (rayField j (energyIntegrand C z)) ∧
      rayCoeff j (fun t : ℝ => C.energy (t • z)) = ∫ x, rayField j (energyIntegrand C z) x := by
  rw [rayCoeff_congr j (energy_integrand_near C z)]
  exact (vertex_decay C z).ray_integral (by decide) j

theorem integrand_terms (C : Chart c) (z : Label) (x : Space3) (j : ℕ) :
    rayField j (energyIntegrand C z) x =
      rayCoeff j (fun t : ℝ => kinetic c (t • z) (C.solve (t • z)) x) -
        (c.kappa^j * curvCoeff j z.1.1 x + rayField j (vertexShift C z) x) / c.gamma := by
  let K (t : ℝ) := kinetic c (t • z) (C.solve (t • z)) x
  let R (t : ℝ) := curvatureRemainder (pureMetric z.1.1 (t * c.kappa)) x
  let D (t : ℝ) := vertexShift C z t x
  have hk : AnalyticAt ℝ K 0 := ((plane_bounds C (rayLabel z)).kinetic_profile 0).bound.eval x
  have hG := pure_metric_germ c z.1.1
  have hr : AnalyticAt ℝ R 0 := hG.remainder.improved.eval x
  have hd : AnalyticAt ℝ D 0 := (shift_decay (solved_metric_germ C z) hG).eval x
  change rayCoeff j (fun t => K t - (R t + D t) / c.gamma) = _
  rw [rayCoeff_sub (g := fun t => (R t + D t) / c.gamma) j hk (hr.fun_add hd).div_const,
    rayCoeff_div, rayCoeff_add j hr hd, (show rayCoeff j R = _ from pure_coeff c z x j)]
  rfl

theorem vertex_shift_coeffs (C : Chart c) (z : Label) (x : Space3) :
    (∀ j < 4, rayField j (vertexShift C z) x = 0) ∧
    rayField 4 (vertexShift C z) x =
      (rayPot C z 2).u x / 2 * (c.kappa^2 * (curvCoeff 2 z.1.1 x - lapPair z.1.1 x)) +
        gradientSquare (rayPot C z 2).u x / 2 := by
  obtain ⟨ha, h0, h1, h2⟩ := pure_ricci_coeffs c z.1.1 x
  exact shift_curv_coeffs C z x ha h0 h1 h2

end QG.Geometry
