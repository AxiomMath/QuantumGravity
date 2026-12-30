import QG.Scalar.Fields.Newton.Angular.HighDirectionalMask
import QG.Scalar.Fields.Newton.Angular.HighShareFirst
import QG.Scalar.Fields.Newton.Angular.HighShareMaskWeight
import QG.Scalar.Fields.Newton.Angular.HighShareReading

/-! The soft share has a scalar limit and a vanishing first variation. -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (Profiles scale)
open Canonical.RadialDelay (Design UpperMesh)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private softAngle softLambda softDenominator_spec
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private newtonGuardDenominator newtonGuardDenominator_eq newtonGuardDenominator_lower
  from QG.Scalar.Fields.Newton.Activation.NewtonGuardSmooth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

private theorem mask_limit_comp {v : ℕ → E} {f : ℕ → E → ℝ} {b : ℝ} {g : E}
    (h : NewtonFirstLimit v f b g) {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) :
    NewtonFirstLimit v (fun m z => P (f m z)) (P b) (deriv P b • g) :=
  h.comp (p := fun _ => P) (fun _ => hP.differentiable one_ne_zero)
    ((hP.continuous.tendsto b).comp h.value)
    (((hP.continuous_deriv le_rfl).tendsto b).comp h.value)

private theorem mask_inverse_smooth {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ 1 (fun b => (newtonGuardDenominator a b)⁻¹) := by
  have hCut : ContDiff ℝ 1 (fun b : ℝ => Real.smoothTransition (64 * b / a + 2)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hFloor : ContDiff ℝ 1 (fun b : ℝ => Real.smoothTransition (16 * b / a - 1)) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hDen : ContDiff ℝ 1 (newtonGuardDenominator a) :=
    (contDiff_id.mul hCut).add (contDiff_const.mul (contDiff_const.sub hFloor))
  exact hDen.inv fun b => ((by positivity : 0 < a / 32).trans_le
    (newtonGuardDenominator_lower ha b)).ne'

private theorem mask_denominator_plateau {a b : ℝ} (ha : 0 < a) (hb : a / 8 ≤ b) :
    newtonGuardDenominator a b = b := by
  have hb₀ := (show 0 ≤ a / 8 by positivity).trans hb
  rw [newtonGuardDenominator_eq ha hb₀, (softDenominator_spec ha hb₀).2 hb]

/-- The scalar and angular readings have proportional first variations.
On the positive denominator plateau their quotient therefore has zero
limiting gradient, including at the lower endpoint of the sine mask. -/
theorem high_share_mask_limit {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    (i : ℕ → ℕ) {L ρ n : ℕ → ℝ} (hL : ∀ m, 0 < L m) {a u σ K : ℝ} {x : E}
    (ha : 0 < a) (hσ : 0 < σ) (hShell : c.mass * a / 2 ≤ σ * strongFree x)
    (hn : Tendsto n atTop atTop)
    (hj : ∀ᶠ m in atTop, n m ≤ (d.windows.stage (scale (i m)) : ℝ) ∧
      (d.windows.stage (scale (i m)) : ℝ) ≤ 2 * n m)
    (hs : ∀ᶠ m in atTop, 1 ≤ L m / scale (i m) ∧
      L m / scale (i m) ≤ K * (d.windows.stage (scale (i m)) : ℝ)^2)
    (hρ : ∀ᶠ m in atTop, ρ m ≠ 0)
    (hu : Tendsto (fun m => Real.log ((ρ m)^2) / Real.log (n m)) atTop (𝓝 u))
    (hScale : Tendsto (fun m => L m / scale (i m) * (ρ m)^2) atTop (𝓝 σ))
    {v : ℕ → E} (hv : Tendsto v atTop (𝓝 x)) :
    NewtonFirstLimit v (fun m z => highSoftMask a
      (fun k => highPhaseActivation d F (i m) (hL m) k.succ (ρ m • z)))
      (Real.sin (softAngle (Real.smoothTransition (4 * u + 2)))^2) 0 := by
  let R (k : Fin 6) (m : ℕ) (z : E) := highPhaseActivation d F (i m) (hL m) k.succ (ρ m • z)
  let p := Real.smoothTransition (4 * u + 2)
  let b := σ / c.mass * strongFree x
  let g := (σ / c.mass) • x
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hShell' : a / 2 ≤ b := calc
    _ ≤ (σ * strongFree x) / c.mass := (le_div_iff₀ hMass).mpr (calc
      a / 2 * c.mass = c.mass * a / 2 := by ring
      _ ≤ _ := hShell)
    _ = b := by unfold b; ring
  have hWeight {k : Space3} (hk : k ≠ 0) := high_share_mask_weight c F hσ hn hj hs hρ hu hScale hk
  have hScalar : NewtonFirstLimit v (R 1) b g := by
    simpa only [R, b, g, mul_one] using
      high_share_reading d F i hL 1 hScale (fun _ hk => (hWeight hk).1) hv
  have hAngular : NewtonFirstLimit v (R 2) (p * b) (p • g) := by
    have hValue : σ / c.mass * p * strongFree x = p * b := by unfold b; ring
    have hGrad : (σ / c.mass * p) • x = p • g := by
      dsimp only [g]
      rw [smul_smul, mul_comm p]
    simpa only [R, hValue, hGrad] using
      high_share_reading d F i hL 2 (p := p) hScale (fun _ hk => (hWeight hk).2.1) hv
  have hb : a / 8 < b := by linarith only [ha, hShell']
  have hb₀ : 0 < b := (by positivity : 0 < a / 8).trans hb
  let P (y : ℝ) := (newtonGuardDenominator a y)⁻¹
  have hP : HasDerivAt P (-(b^2)⁻¹) b := by
    apply (hasDerivAt_inv hb₀.ne').congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hb] with y hy
    dsimp only [P]
    rw [mask_denominator_plateau ha hy.le]
  have hInv := mask_limit_comp hScalar (mask_inverse_smooth ha)
  change NewtonFirstLimit v (fun m z => P (R 1 m z)) (P b) (deriv P b • g) at hInv
  rw [show P b = b⁻¹ by exact congrArg Inv.inv (mask_denominator_plateau ha hb.le), hP.deriv] at hInv
  have hValue : (p * b) * b⁻¹ = p := by rw [mul_assoc, mul_inv_cancel₀ hb₀.ne', mul_one]
  have hGrad : (p * b) • ((-(b^2)⁻¹) • g) + b⁻¹ • (p • g) = 0 := by
    rw [smul_smul (p * b) (-(b^2)⁻¹) g, smul_smul b⁻¹ p g, ← add_smul]
    have hZero : p * b * (-(b^2)⁻¹) + b⁻¹ * p = 0 := by
      field_simp [hb₀.ne']
      ring
    rw [hZero, zero_smul]
  let q (m : ℕ) (z : E) := R 2 m z / newtonGuardDenominator a (R 1 m z)
  have hRatio : NewtonFirstLimit v q p 0 := by
    simpa only [q, P, div_eq_mul_inv, hValue, hGrad] using hAngular.mul hInv
  let sineShare (y : ℝ) := Real.sin (softAngle y)^2
  have hAngle : ContDiff ℝ 1 softAngle := by
    unfold softAngle
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hSine := mask_limit_comp hRatio ((Real.contDiff_sin.comp hAngle).pow 2)
  change NewtonFirstLimit v (fun m z => sineShare (q m z)) (sineShare p)
    (deriv sineShare p • (0 : E)) at hSine
  rw [smul_zero] at hSine
  apply high_share_congr hSine
  by_cases hAbove : -1 / 2 < u
  · have hLambda : NewtonFirstLimit v (R 0) b g := by
      simpa only [R, b, g, mul_one] using
        high_share_reading d F i hL 0 hScale (fun _ hk => (hWeight hk).2.2 hAbove) hv
    have hb₁ : a / 4 < b := by linarith only [ha, hShell']
    filter_upwards [hLambda.derivative, hLambda.value.eventually (eventually_gt_nhds hb₁)]
      with m hD hAt
    filter_upwards [hD.continuousAt.eventually (eventually_gt_nhds hAt)] with z hz
    have hOne : 1 ≤ 8 * R 0 m z / a - 1 := by
      have h := (le_div_iff₀ ha).mpr (show 2 * a ≤ 8 * R 0 m z by linarith only [hz])
      linarith only [h]
    change sineShare (q m z) = softLambda a (R 0 m z)^2 * sineShare (q m z)
    rw [softLambda, Real.smoothTransition.one_of_one_le hOne, one_pow, one_mul]
  · have hp : p = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [le_of_not_gt hAbove])
    have hp₁ : p < 1 / 4 := by rw [hp]; norm_num
    filter_upwards [hRatio.derivative, hRatio.value.eventually (eventually_lt_nhds hp₁)]
      with m hD hAt
    filter_upwards [hD.continuousAt.eventually (eventually_lt_nhds hAt)] with z hz
    have hZero : softAngle (q m z) = 0 := by
      unfold softAngle
      rw [Real.smoothTransition.zero_of_nonpos (by linarith only [hz]), mul_zero]
    change sineShare (q m z) = softLambda a (R 0 m z)^2 * sineShare (q m z)
    dsimp only [sineShare]
    rw [hZero, Real.sin_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

end QG.Scalar.Fields
