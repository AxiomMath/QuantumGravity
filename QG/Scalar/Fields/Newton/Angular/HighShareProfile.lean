import QG.Scalar.Fields.Newton.Angular.HighShareMass
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair

/-! Rescale the two first variations together. The derivative of the
free mass profile contributes the radial part of the dyad gradient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private highStrongFree_smul from QG.Scalar.Fields.Newton.Angular.HighShareDensity
open private strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

private abbrev E := ↥freeSpace

private theorem share_profile_cut (c : Constants) (a : ℝ)
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    {s ρ : ℕ → ℝ} {σ : ℝ} (hσ : Tendsto (fun n => s n * ρ n^2) atTop (𝓝 σ)) :
    NewtonFirstLimit v (fun n z => newtonMassCut c a (s n * strongFree (ρ n • z)))
      (newtonMassCut c a (σ * strongFree x))
      (deriv (newtonMassCut c a) (σ * strongFree x) • (σ • x)) := by
  have h : NewtonFirstLimit v (fun _ => strongFree) (strongFree x) x := by
    refine ⟨(strongFree_hasFDerivAt x).continuousAt.tendsto.comp hv,?_,?_⟩
    · simp only [newton_gradient_eq (strongFree_hasFDerivAt _)]
      exact (weakHilbert.continuous.tendsto x).comp hv
    · refine Eventually.of_forall fun n => ?_
      rw [newton_gradient_eq (strongFree_hasFDerivAt (v n))]
      exact strongFree_hasFDerivAt _
  have hE := high_share_factor h hσ
  have hd := (newton_mass_cut_smooth c a 2).differentiable_deriv_two
  have hCut := hE.comp (p := fun _ => newtonMassCut c a)
    (fun _ => (newton_mass_cut_smooth c a 1).differentiable (by norm_num))
    ((newton_mass_cut_smooth c a 0).continuous.tendsto _ |>.comp hE.value)
    (hd.continuous.tendsto _ |>.comp hE.value)
  simpa only [highStrongFree_smul, mul_assoc, Function.comp_def] using hCut

/-- At either sign, the physical clock factor and the three normalized
powers of the strength give exactly the differentiated partition weight.
The angular term includes its signed prefactor. -/
theorem high_share_profile (c : Constants) (a : ℝ)
    {v : ℕ → E} {x : E} (hv : Tendsto v atTop (𝓝 x))
    {s ρ : ℕ → ℝ} {σ α : ℝ} (hσ₀ : 0 < σ)
    (hσ : Tendsto (fun n => s n * ρ n^2) atTop (𝓝 σ))
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0)
    {pair mask angular V : ℕ → E → ℝ}
    (hPair : NewtonFirstLimit v (fun n y => (ρ n)⁻¹ * pair n (ρ n • y))
      (c.mass⁻¹ ^ 2 * (σ^3 * (strongFree x ^ 2 * highCubic c x)))
      (c.mass⁻¹ ^ 2 • (σ^3 • highMassGradient c x)))
    (hMask : NewtonFirstLimit v (fun n y => mask n (ρ n • y)) α 0)
    (hAngular : NewtonFirstLimit v (fun n y => (ρ n)⁻¹ * angular n (ρ n • y)) 0 0)
    (hV : ∀ᶠ n in atTop, NewtonKernelPair (V n))
    (hSplit : ∀ᶠ n in atTop, V n =ᶠ[𝓝 (ρ n • v n)] fun z =>
      newtonMassCut c a (s n * strongFree z) *
        ((s n)⁻¹ * (mask n z * pair n z + angular n z))) :
    Tendsto (fun n => weakHilbert ((ρ n ^ 2)⁻¹ • newtonGradient (V n) (ρ n • v n)))
      atTop (𝓝 (weakHilbert (α • newtonDyadGradient c a σ (strongFree x)
        (highCubic c x) x (highQuadratic c x)))) := by
  have hCut := share_profile_cut c a hv hσ
  have hMid := (hMask.mul hPair).add hAngular
  simp only [smul_zero,add_zero] at hMid
  have hFull := high_share_factor (hCut.mul hMid) (hσ.inv₀ hσ₀.ne')
  have hGrad :
      σ⁻¹ • (newtonMassCut c a (σ * strongFree x) •
        (α • (c.mass⁻¹ ^ 2 • (σ^3 • highMassGradient c x))) +
        (α * (c.mass⁻¹ ^ 2 * (σ^3 * (strongFree x^2 * highCubic c x)))) •
          (deriv (newtonMassCut c a) (σ * strongFree x) • (σ • x))) =
        α • newtonDyadGradient c a σ (strongFree x) (highCubic c x) x (highQuadratic c x) := by
    rw [inv_smul_eq_iff₀ hσ₀.ne']
    simp only [highMassGradient,newtonDyadGradient]
    module
  rw [hGrad] at hFull
  have hScaled := high_share_congr (h := fun n y => (ρ n ^ 3)⁻¹ * V n (ρ n • y)) hFull
    (by
      filter_upwards [hSplit] with n he
      have hT : Tendsto (fun z : E => ρ n • z) (𝓝 (v n)) (𝓝 (ρ n • v n)) :=
        (continuous_const_smul (ρ n)).tendsto (v n)
      filter_upwards [hT.eventually he] with z hz
      rw [hz]
      simp only [mul_inv,← inv_pow]
      ring)
  apply hScaled.gradient.congr'
  filter_upwards [hV,hρ] with n hVn hn
  rw [newton_gradient_eq (high_share_scale (u := v n) hn 2 (hVn (ρ n • v n)))]

end QG.Scalar.Fields
