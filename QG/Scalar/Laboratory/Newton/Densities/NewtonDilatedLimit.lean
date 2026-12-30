import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationPairing
import QG.Scalar.Laboratory.Newton.Flow.NewtonFirstLimit

/-! First variation limits under a convergent positive dilation. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- The rescaled value acquires the reciprocal limit ratio, and the
physical gradient is dilated by that reciprocal ratio. -/
theorem NewtonFirstLimit.dilation {s : ℕ → ℝ} {r : ℝ} (hs : ∀ n, 0 < s n) (hr : 0 < r)
    (hScale : Tendsto s atTop (𝓝 r)) {u : ℕ → E} {f : ℕ → E → ℝ} {a : ℝ} {g : E}
    (hf : NewtonFirstLimit (fun n => newtonPhaseDilation (hs n) (u n)) f a g) :
    NewtonFirstLimit u (fun n z => (s n)⁻¹ * f n (newtonPhaseDilation (hs n) z))
      (r⁻¹ * a) (newtonPhaseDilation (inv_pos.mpr hr) g) := by
  let F (n : ℕ) (z : E) := (s n)⁻¹ * f n (newtonPhaseDilation (hs n) z)
  let G (n : ℕ) := newtonPhaseDilation (inv_pos.mpr (hs n))
    (newtonGradient (f n) (newtonPhaseDilation (hs n) (u n)))
  have hInv : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 r⁻¹) := hScale.inv₀ hr.ne'
  have hPair : ∀ᶠ n in atTop, HasFDerivAt (F n) (trialWeakPhasePair (G n)) (u n) :=
    hf.derivative.mono fun n hn => newton_dilated_pair (hs n) hn
  have hGradient := newton_phase_limit_weak (fun n => inv_pos.mpr (hs n)) (inv_pos.mpr hr)
    hInv hf.gradient
  change NewtonFirstLimit u F (r⁻¹ * a) (newtonPhaseDilation (inv_pos.mpr hr) g)
  refine ⟨hInv.mul hf.value, hGradient.congr' ?_, ?_⟩
  · filter_upwards [hPair] with n hn
    rw [newton_gradient_eq hn]
  · filter_upwards [hPair] with n hn
    rwa [newton_gradient_eq hn]

end QG.Scalar.Laboratory
