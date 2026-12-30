import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit

/-! Rescaling the weak physical derivative in the shrinking trial. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private NewtonFirstLimit.of_pair from QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

/-- A signed change of strength costs one inverse power less on the
weak gradient than on the value. -/
theorem high_share_scale {u g : E} {f : E → ℝ} {ρ : ℝ} (hρ : ρ ≠ 0) (m : ℕ)
    (hf : HasFDerivAt f (trialWeakPhasePair g) (ρ • u)) :
    HasFDerivAt (fun z => (ρ^(m+1))⁻¹ * f (ρ • z))
      (trialWeakPhasePair ((ρ^m)⁻¹ • g)) u := by
  let T : E →L[ℝ] E := ρ • ContinuousLinearMap.id ℝ E
  have h := (hf.comp u (T.hasFDerivAt (x := u))).const_mul ((ρ^(m+1))⁻¹)
  have hPair : (ρ^(m+1))⁻¹ • (trialWeakPhasePair g).comp T =
      trialWeakPhasePair ((ρ^m)⁻¹ • g) := by
    ext v : 1
    simp only [T,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_eq_mul,pow_succ]
    field_simp
  rw [← hPair]
  exact h

/-- The varying Jacobian and the reciprocal mass normalization
act as scalars on both components of the first variation. -/
theorem high_share_factor {u : ℕ → E} {f : ℕ → E → ℝ} {a b : ℝ}
    {g : E} {r : ℕ → ℝ} (hf : NewtonFirstLimit u f a g) (hr : Tendsto r atTop (𝓝 b)) :
    NewtonFirstLimit u (fun n z => r n * f n z) (b*a) (b • g) := by
  apply NewtonFirstLimit.of_pair (G := fun n => r n • newtonGradient (f n) (u n))
    (hr.mul hf.value)
  · simp only [map_smul]
    exact hr.smul hf.gradient
  filter_upwards [hf.derivative] with n hn
  rw [map_smul]
  exact hn.const_mul _

/-- Preserve both limits and the derivative representation under
exact agreement on a neighborhood of each late input. -/
theorem high_share_congr {u : ℕ → E} {f h : ℕ → E → ℝ} {a : ℝ} {g : E}
    (hf : NewtonFirstLimit u f a g) (he : ∀ᶠ n in atTop, f n =ᶠ[𝓝 (u n)] h n) :
    NewtonFirstLimit u h a g := by
  apply NewtonFirstLimit.of_pair (G := fun n => newtonGradient (f n) (u n))
    (hf.value.congr' (he.mono fun _ hn => hn.eq_of_nhds)) hf.gradient
  filter_upwards [hf.derivative,he] with n hd hn
  exact hd.congr_of_eventuallyEq hn.symm

end QG.Scalar.Fields
