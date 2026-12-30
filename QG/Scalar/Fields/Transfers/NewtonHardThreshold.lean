import QG.Scalar.Fields.Newton.Profiles.NewtonBandScaling
import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionTail
import QG.Spectral.Transport

/-! The physical collision projection is bounded by the comoving hard count. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Canonical.CellRegion Canonical.RadialDelay
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection

set_option autoImplicit false

/-- The hard count with its threshold pulled back through dilation bounds
the collision projection applied to the physically scaled input. -/
theorem newton_hard_threshold {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (F : Profiles) (a start : ℝ) (i : ℕ)
    (S : Sectors x.H) (hFree : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L) :
    let w := fun k : Space3 =>
      movingOrderedWait_hardWeight (c.hbar / c.mass) (scale i) (L⁻¹ • k)
    ∀ (hw : Measurable w) {z y : x.H.E},
      Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) z y →
        ‖movingOrderedWait_collisionProjection x d F a start i (S.scaling L z)‖ ≤ ‖y‖ := by
  intro w hw z y hz
  let w₀ := movingOrderedWait_hardWeight (c.hbar / c.mass) (scale i)
  let N := movingOrderedWait_hardCount (c := c) i
  let A := (sharpAdditiveObservable w hw).spectral S
  have hWeight : (fun k : Space3 => w (L • k)) = w₀ := by
    funext k
    change w₀ (L⁻¹ • (L • k)) = w₀ k
    rw [inv_smul_smul₀ hL.ne']
  have hObservable {p q : Space3 → ℝ} (h : p = q) (hp : Measurable p) (hq : Measurable q) :
      sharpAdditiveObservable p hp = sharpAdditiveObservable q hq := by
    subst q
    rfl
  have hN : sharpAdditiveObservable (fun k : Space3 => w (L • k)) (hw.comp (by fun_prop)) = N :=
    hObservable hWeight (hw.comp (by fun_prop)) (movingOrderedWait_hardWeight_measurable _ _)
  have hTransport : Transported A (N.spectral S) (S.scaling L) := by
    intro D hD v
    have h := newton_band_scaling S hw hL hD v
    rw [hN] at h
    exact h.symm
  have hS : realizedSectors x = S := by
    let sectors (G : Fock x.H c.hbar) : Sectors x.H := ⟨G.wave, G.valid, G.inner, G.full⟩
    exact congrArg sectors hFree
  have hScaled : Graph (Spectrum.operator (N.spectral (realizedSectors x)))
      (S.scaling L z) (S.scaling L y) := by
    rw [hS]
    exact (transportGraph hTransport freqMeas z y).mp hz
  exact (movingOrderedWait_collisionProjection_hardCount x d F a start i hScaled).trans_eq
    ((S.scaling L).norm_map y)

end QG.Scalar.Fields
