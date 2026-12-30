import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarConnection

/-! The equatorial Komar density in the two areal directions. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (matrixD)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private seedFluxSecond seedFlux_boundary from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxContraction
open private arealInverse from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private seedFlux_metric seedFlux_rate seedFlux_bondi_symm
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxContractionBondi
open private seedKomar_mixed seedKomar_covariant seedKomar_connection
  from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarConnection

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem seedKomar_density {g : Metric4} {p : Four} {k d Q : ℝ}
    (hk : 0 < k) (hQ : 0 < Q)
    (hI : (g p)⁻¹ = arealInverse (-k) (k*d) Q) (hρ : massElement (g p) = -(-k)*Q) :
    densityInv g p = !![0,-Q,0,0; -Q,d*Q,0,0; 0,0,k,0; 0,0,0,k] := by
  rw [densityInv,hρ,hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [arealInverse] <;> field_simp

/-- Combine the potential with the varied Komar term before evaluating
the mixed and traced connections. In particular, the derivatives of the
lapse and the two clock derivatives of the background drop out. -/
theorem seedFluxKomar_bondi (c : Constants) {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {p : Four} {k d Q S T R B C : ℝ}
    (hk : 0 < k) (hQ : 0 < Q)
    (hg : g p = !![-(k*d),-k,0,0; -k,0,0,0; 0,0,Q,0; 0,0,0,Q])
    (ht : matrixD g 0 p = !![-T,B,0,0; B,0,0,0; 0,0,0,0; 0,0,0,0])
    (hr : matrixD g 1 p = !![-R,C,0,0; C,0,0,0; 0,0,S,0; 0,0,0,S])
    (h₂ : matrixD g 2 p = 0) (h₃ : matrixD g 3 p = 0)
    (hgs : ContDiffAt ℝ 2 g p) (hus : ContDiffAt ℝ 2 u.1 p)
    (hm : u.1 =ᶠ[𝓝 p] seedRicciChartVariation u.1)
    (hX : d4 (fun q => at4 (X q) 0) 1 p = 0) :
    let m := u.1
    c.gamma * faceKomarCutDensity c g φ u X 0 1 p =
      (m p 0 2 * d4 (fun q => at4 (X q) 0) 2 p +
        m p 0 3 * d4 (fun q => at4 (X q) 0) 3 p) +
      at4 (X p) 0 * (S/k * (m p 0 0 - 2*d*m p 0 1) -
        (matrixD m 2 p 0 2 + matrixD m 3 p 0 3) +
        c.gamma * Q * (d4 φ 0 p - d * d4 φ 1 p) * u.2 p) +
      at4 (X p) 1 * (-(S/k * m p 0 1) - c.gamma * Q * d4 φ 1 p * u.2 p) +
      ((S/k * m p 0 2 - Q/k * matrixD m 1 p 0 2) * at4 (X p) 2 +
        (S/k * m p 0 3 - Q/k * matrixD m 1 p 0 3) * at4 (X p) 3) := by
  intro m
  have hγ := QG.Geometry.gamma_pos c
  obtain ⟨hI,hd,hρ⟩ := seedFlux_metric (neg_neg_of_pos hk) hQ hg
  obtain ⟨h₀',h₀,_⟩ := seedFlux_rate (neg_neg_of_pos hk) hQ hI hρ hm
  obtain ⟨h12,h13⟩ := seedKomar_mixed hk hQ hI hρ hm
  obtain ⟨hx₁,hx₂,hx₃⟩ := seedKomar_covariant hI ht hr h₂ h₃ hX
  obtain ⟨h01,h10,h20,h21,h11,h02,h03,hA,hB,hU,hV⟩ := seedKomar_connection hk hQ hI ht hr h₂ h₃ hm
  let A := connectionVariation g m p
  have h30 : A 3 3 0 = -A 2 2 0 := eq_neg_of_add_eq_zero_right h20
  have h31 : A 3 3 1 = -A 2 2 1 := eq_neg_of_add_eq_zero_right h21
  have h : c.gamma * faceKomarCutDensity c g φ u X 0 1 p =
      m p 0 2 * faceVectorDerivative g X 2 0 p + m p 0 3 * faceVectorDerivative g X 3 0 p +
      at4 (X p) 0 * (k * (A 1 2 2 + A 1 3 3) +
        c.gamma * Q * (d4 φ 0 p - d * d4 φ 1 p) * u.2 p) +
      at4 (X p) 1 * (-(k * (A 0 2 2 + A 0 3 3)) - c.gamma * Q * d4 φ 1 p * u.2 p) +
      Q * (A 1 1 2 - A 0 0 2) * at4 (X p) 2 + Q * (A 1 1 3 - A 0 0 3) * at4 (X p) 3 := by
    rw [faceKomarCutDensity_firstJet (u := u) (g := g)
      (fun i j => (contDiffAt_metric_iff.mp hgs i j).differentiableAt two_ne_zero)
      (fun i j => (contDiffAt_metric_iff.mp hus i j).differentiableAt two_ne_zero) (seedFlux_bondi_symm hm) hd]
    dsimp only [A,m] at h30 h31 ⊢
    have hW := seedKomar_density hk hQ hI hρ
    simp [faceKomarVectorDerivativeRate,seedFlux_boundary,seedFluxSecond,Fin.sum_univ_four,
      hW,h₀',h₀,h12,h13,hx₁,h01,h10,h30,h31,h11,h02,h03]
    field_simp [hγ.ne']
    ring
  change k * (A 0 2 2 + A 0 3 3) = _ at hA
  change k * (A 1 2 2 + A 1 3 3) = _ at hB
  change Q * (A 1 1 2 - A 0 0 2) = _ at hU
  change Q * (A 1 1 3 - A 0 0 3) = _ at hV
  rw [h,hx₂,hx₃,hA,hB,hU,hV]
  dsimp only [m]
  ring

end QG.Scalar.Laboratory
