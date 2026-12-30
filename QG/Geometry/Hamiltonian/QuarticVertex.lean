import QG.Geometry.Hamiltonian.CubicVertex
import QG.Geometry.Hamiltonian.ExchangeDensity

/-! Fourth-order ADM energy on every real ray. The cubic potential
contributes only a zero TT pairing. The trace gradient square is
removed by the Dirichlet identity at the quadratic solution. -/

noncomputable section
open Matrix MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {c : Constants}

def contactDensity (z : Label) (x : Space3) : ℝ :=
  let q := tensorAt z.1.1 x
  let p := tensorAt z.2.1 x
  let a (i : Axis) := partialD z.1.2 i x
  (q * q).trace / 8 * ((p * p).trace + z.2.2 x ^ 2 - ∑ i, a i ^ 2) +
    (q * p * q * p).trace / 2 - (q * p).trace ^ 2 / 4 +
    gradPair (q * q) a / 2 - 2 * curvCoeff 4 z.1.1 x

def quarticDensity (C : Chart c) (z : Label) (x : Space3) :=
  exchangeDensity C z x + contactDensity z x

theorem quartic_density_eq (C : Chart c) (z : Label) (x : Space3) :
    quarticDensity C z x =
      localFourth z (vertexW C z x) x + vertexU C z x * vertexT z x -
      2 * curvCoeff 4 z.1.1 x := by
  unfold quarticDensity exchangeDensity contactDensity localFourth
  ring

private theorem fourth_algebra (c : Constants) (P T A R H B D F U W u : ℝ)
    (hu : u = c.kappa^2 * U) :
    let S := (P + T + A) / 8 - R / 2
    c.kappa * W + c.kappa^2 * (F + U * (P - 3 * T + A) / 4) -
      (c.kappa^4 * B + (u / 2 * (c.kappa^2 * (R - H)) + D / 2)) / c.gamma =
    c.kappa^2 * (F + U * (S - T + H) - 2 * B) +
      (c.kappa * W + (c.kappa^4 * (U * S) - D) / c.kappa^2) := by
  have he : c.gamma = c.kappa^2 / 2 := by rw [kappa_sq]; ring
  dsimp only
  rw [he, hu]
  field_simp [(kappa_pos c).ne']
  ring

def fourthCorrection (C : Chart c) (z : Label) (x : Space3) :=
  c.kappa * longitudinalPair C z 3 x +
    (c.kappa^4 * (vertexU C z x * quadraticSource z x) -
      gradientSquare (rayPot C z 2).u x) / c.kappa^2

theorem integrand_four (C : Chart c) (z : Label) (x : Space3) :
    rayField 4 (energyIntegrand C z) x =
      c.kappa^2 * quarticDensity C z x + fourthCorrection C z x := by
  rw [integrand_terms, (vertex_shift_coeffs C z x).2, (kinetic_coeffs C z x).2.2,
    quartic_density_eq]
  have hu : (rayPot C z 2).u x = c.kappa^2 * vertexU C z x := by
    rw [vertexU, mul_div_cancel₀ _ (pow_ne_zero 2 (kappa_pos c).ne')]
  exact fourth_algebra c (tensorSquare z.2.1 x) (z.2.2 x ^ 2) (gradientSquare z.1.2 x)
    (curvCoeff 2 z.1.1 x) (lapPair z.1.1 x) (curvCoeff 4 z.1.1 x)
    (gradientSquare (rayPot C z 2).u x) (localFourth z (vertexW C z x) x)
    (vertexU C z x) (longitudinalPair C z 3 x) _ hu

theorem fourth_correction (C : Chart c) (z : Label) :
    Integrable (fourthCorrection C z) ∧ (∫ x, fourthCorrection C z x) = 0 := by
  have hp : Integrable (longitudinalPair C z 3) := (vertex_pair C z 3).1
  have hz : (∫ x, longitudinalPair C z 3 x) = 0 := (vertex_pair C z 3).2
  obtain ⟨hg, hu, he⟩ := scalar_vertex_dirichlet C z
  have hi := hp.const_mul c.kappa
  have hs := hu.const_mul (c.kappa^4)
  have hd := (hs.sub' hg).div_const (c.kappa^2)
  refine ⟨hi.fun_add hd, ?_⟩
  unfold fourthCorrection
  rw [integral_add hi hd, integral_const_mul, hz, integral_div, integral_sub hs hg,
    integral_const_mul, he, sub_self, zero_div, mul_zero, zero_add]

theorem quartic_vertex (C : Chart c) (z : Label) :
    Integrable (quarticDensity C z) ∧
    rayCoeff 4 (fun t : ℝ => C.energy (t • z)) =
      c.kappa^2 * ∫ x, quarticDensity C z x := by
  obtain ⟨hi, he⟩ := energy_integrand_coeff C z 4
  obtain ⟨hd, hz⟩ := fourth_correction C z
  have hk : c.kappa ^ 2 ≠ 0 := pow_ne_zero 2 (kappa_pos c).ne'
  have h : quarticDensity C z = fun x => (c.kappa ^ 2)⁻¹ *
      (rayField 4 (energyIntegrand C z) x - fourthCorrection C z x) := by
    funext x
    rw [integrand_four, add_sub_cancel_right, inv_mul_cancel_left₀ hk]
  rw [h, integral_const_mul, integral_sub hi hd, hz, sub_zero, mul_inv_cancel_left₀ hk]
  exact ⟨(hi.sub' hd).const_mul _, he⟩

theorem quartic_split (C : Chart c) (z : Label) :
    Integrable (exchangeDensity C z) ∧ Integrable (contactDensity z) ∧
      rayCoeff 4 (fun t : ℝ => C.energy (t • z)) =
        c.kappa^2 * ((∫ x, exchangeDensity C z x) + ∫ x, contactDensity z x) := by
  obtain ⟨hi, he⟩ := quartic_vertex C z
  have hx := exchange_integrable C z (quadratic_falls C z)
  have hc : Integrable (contactDensity z) := by
    simpa only [quarticDensity, add_sub_cancel_left] using hi.sub' hx
  rw [← integral_add hx hc]
  exact ⟨hx, hc, he⟩

end QG.Geometry
