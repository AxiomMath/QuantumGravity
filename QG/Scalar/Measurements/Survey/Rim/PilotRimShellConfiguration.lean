import QG.Scalar.Geometry.Dirichlet.PerturbDensity
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellTT

/-! The principal configuration coefficient in the actual action density. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry
open Matrix

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem connection_scaled (a b : ℝ) (G : Axis → Axis → Axis → ℝ) :
    connBulk (a • (1 : Mat3)) (fun k i j => b * G k i j) =
      a*b^2 * connBulk 1 G := by
  simp only [connBulk, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- In the canonical first-order density, the quadratic term in two
configuration derivatives has weight lapse divided by the sixth power
of the conformal factor. The crossed term is explicit. -/
theorem rimShell_configurationPrincipal (c : Constants) (q : TT) (x : Space3)
    (H : DensityValues) {ψ : ℝ} (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) :
    let D : DensityRates := ⟨fun k i j => c.kappa * partialD (q.val i j) k x,0,0,0,0,0⟩
    2 * densityRatePair c H D D =
      (1+H.lapseCorrection) / ψ^6 * (tensorGradient q x - 2 * tensorCrossGradient q x) := by
  intro D
  let G := connectionOfRates (1 : Mat3) D
  have hi : H.metric⁻¹ = (ψ^4)⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    rw [hH, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hψ.ne'), mul_one, one_smul]
  have hd : Real.sqrt H.metric.det = ψ^6 := by
    rw [hH, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      show (ψ ^ 4) ^ 3 = (ψ ^ 6) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hψ.le _)]
  have hc : Real.sqrt H.metric.det • H.metric⁻¹ = ψ^2 • (1 : Mat3) := by
    rw [hd,hi,smul_smul]
    congr 1
    field_simp [hψ.ne']
  have hg : connectionOfRates H.metric⁻¹ D = fun k i j => (ψ^4)⁻¹ * G k i j := by
    funext k i j
    rw [hi]
    simp only [connectionOfRates, Matrix.smul_apply, smul_eq_mul, G, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  let p : Potentials := ⟨0,0⟩
  let z : Label := ((q,0),0)
  have hf (a i j : Axis) : G a i j = flatGamma (QG.ScalarModel.metric c z p) a i j x := by
    simp only [flatGamma,entryD,metric_partial c z p x (by exact differentiableAt_const (0 : ℝ))]
    simp [G,connectionOfRates,Matrix.one_apply,D,z,p,partialD]
  have hb : connBulk 1 G =
      -(c.kappa ^ 2 / 4) * tensorGradient q x + (c.kappa ^ 2 / 2) * tensorCrossGradient q x := by
    rw [show G = _ from funext fun a => funext fun i => funext fun j => hf a i j]
    simpa [p,z,gradientSquare,partialD] using
      flatBulk_pointwise c z p x (show DifferentiableAt ℝ p.u x from differentiableAt_const 0)
  have hQ : densityRatePair c H D D =
      -((1+H.lapseCorrection) * (connBulk (Real.sqrt H.metric.det • H.metric⁻¹)
        (connectionOfRates H.metric⁻¹ D) / c.gamma)) := by
    simp [densityRatePair,D,dot3,connBulk,connectionPair]
  rw [hQ,hc,hg,connection_scaled,hb,kappa_sq]
  field_simp [(gamma_pos c).ne',hψ.ne']
  ring

/-!
### Uniform stationary configuration estimate

Integrated bound for `SeedBox.pilotRimShell`.

Use spatial Lebesgue measure in the original canonical chart. Let H and
D be the values and first rates of the time-zero stationary seed, and
write b(H) for the bilinear map densityRatePair c H. In a compact TT
configuration direction f, the increments U of H and V of D have only
metric and metric-gradient entries, c.kappa • tensorAt f and
c.kappa * partialD f. An independent compact auxiliary direction a
gives increments J and W that are linear in its values and first
spatial derivatives respectively. All four are affine directions of
the actual first-order action density. Differentiate the compact
difference from the density at zero configuration increment. Its
mixed second derivative at the seed is

    b''(H)[U,J](D,D)
      + b'(H)[U](W,D) + b'(H)[U](D,W)
      + b'(H)[J](V,D) + b'(H)[J](D,V)
      + b(H)(V,W) + b(H)(W,V).

For large N every closed launch ball of radius r = ρ/N lies in the
fixed compact annulus b/2 ≤ |x| ≤ 3b/2, since ||x| − b| ≤ (ρ+|C|)/N
on the launch ball. On its product with the closed seed box the
background entries and their required spatial derivatives are bounded,
with a strictly positive metric determinant. Indeed the joint seed
regularity gives smooth canonical metric entries. At time zero the
conformal factor is the positive fourth root of a spatial diagonal
entry and the lapse is a smooth function of the spacetime metric at
each seed point. Their spatial derivatives agree with those obtained
from these metric readings since the equality holds in a spatial
neighborhood of each point in the annulus. The scalar Cauchy rate is
the smooth signed seed profile. Consequently the coefficients of
b(H), b'(H), and b''(H), and the first rates D, have a common bound on
this set. This bound may depend on the fixed box and constants and
precedes N, the center, carrier and auxiliary test.

The last two terms of the mixed derivative sum to zero by
rimShell_configurationMixedRates, since the metric is conformal and
the time-zero shift vanishes. The other terms are bounded pointwise by
a fixed constant times

    |f| |a| + |f| |∇a| + |∇f| |a|.

Put Q = ‖f‖₂ and P = ‖∇f‖₂, using the sums of Cartesian component
squares. The auxiliary Dirichlet norm is ‖∇a‖₂. The compact-test
Sobolev inequality and the volume of the launch ball give
‖a‖ on L²(Bᵣ) ≤ C r ‖∇a‖₂. Cauchy–Schwarz therefore bounds the
mixed action Hessian by C[Q+r(Q+P)] ‖∇a‖₂. The weak inverse gives the
absolute bound B.bound · C²[Q+r(Q+P)]² on the exact reduced-action
correction.

For the fixed-auxiliary configuration diagonal set J = U and W = V
in the same differentiation formula. The coefficient-derivative terms
cost at most C(Q²+QP) after spatial integration. By
rimShell_configurationPrincipal the remaining term is the specified
gradient energy plus the crossed derivative pairing with weight
−2(lapse)/ψ⁶. Two integrations by parts using rimShell_tt_weightedCross
put both derivatives on the weight. Its second derivatives on the
compact annulus are bounded, giving another C Q².

The actual rim profiles have Q = 1 and P ≤ C K eventually and uniformly
by pilotRimGridEnergy and pilotRimGridEnergy_physical. The configuration
axis multiplies the direction used here by √(ℏ/K). After division by
ℏ K, the uniform error is bounded by

    C [(Q²+QP)/K² + (Q+r(Q+P))²/K²] ≤ C' (K⁻¹+r²).

The momentum axis multiplies its direction by √(ℏ K).
StationaryEnergy.rimShell_momentumRemainder gives the squared-radius
error after division by ℏ K. With K = k N^(25/24) and r = ρ/N these
are uniform errors O(N^(-25/24)+N^(-2)) and O(N^(-2)) on the two
actual stationary Hessian forms. The quadratic stationary graph
bound lets the small energy threshold precede the box. Compact
coefficient bounds and the final scale threshold may depend on the
fixed box and launch parameters.
-/


end QG.Scalar.Geometry.Dirichlet
