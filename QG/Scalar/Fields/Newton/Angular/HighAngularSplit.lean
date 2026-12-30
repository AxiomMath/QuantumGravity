import QG.Scalar.Fields.Newton.Angular.HighAngularPrice
import QG.Scalar.Fields.Newton.Readings.HighPhasePlateau

/-! Recover the full signed row from the ordinary two-copy expression
and the first-edge polynomial. The second copy disappears from the
angular error by the measured angle, without estimating its size. -/

noncomputable section

open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private trialOrderedHeight trialOrderedDamping from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private softGamma from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- The signed constant on the first-edge saturation when both gates
vanish. It is independent of the angular tolerance and width. -/
def highAngularFactor (c : Constants) (j : ℕ) : ℝ :=
  c.mass⁻¹ ^ 2 * (1 - trialOrderedDamping j) * (1 - 3 * Real.exp (-(j : ℝ)))

/-- Remove the angular mask from the full signed two-copy value on the
strong plateau and restore it on the first mass alone. -/
theorem high_angular_split {c : Constants} {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hε : 0 < ε) (h₁ : 64*ε ≤ a^2) (h₂ : trialOrderedHeight b * (4*ε) ≤ a^2)
    {M : UpperMesh} (d : Design c M) (F : Profiles) (i : ℕ) {L : ℝ} (hL : 0 < L)
    (p H : ℝ[X]) (x : ↥freeSpace) (w : ℝ × ℝ × ℝ) (q₂ : ℝ)
    (hx : ‖x‖ ≤ (high_phase_plateau c ha).choose)
    (hj : 3 ≤ d.windows.stage (scale i)) :
    let j := d.windows.stage (scale i)
    let h := trialOrderedHeight b
    let hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
    let r := scale i
    let v := fun k => highPhaseOrdered c F j 1
      (show 0 < r by unfold r scale; positivity) hL hh k x
    let z := newtonOrderedPoint v
    let f := fun k => highPhaseActivation d F i hL k x
    let g := newtonOrderedCopyValue c a j b p H z w
    let Q := g + 1/7 * trialOrderedSineSymbol a z ^ 2 * (g - q₂)
    let m := movingOrderedWaitTaylorMassProfile c a (L / r * strongFree x)
    m^2 * (newtonGuardSymbol a ε f ^ 2 * Q) =
      m^2 * (highSoftMask a (fun k => f k.succ) * Q +
        highAngularFactor c j * highAngularTerm a ε f (p.eval w.1)) := by
  intro j h hh r v z f g Q m
  by_cases hm : m = 0
  · simp only [hm,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have hStrong : movingOrderedWait_strongProfile (f 0 / a) = 1 :=
    ((high_phase_plateau c ha).choose_spec.2 d F i hj hL x hx).1 hm
  rw [high_soft_mask_guard,hStrong,one_pow,one_mul]
  let D := highAngularDefect f
  have hDef : v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) = D :=
    high_angular_copy_deficit d F i (by unfold scale; positivity) hL hh x
  change m^2 * (highSoftMask a (fun k => f k.succ) * softGamma (D / ε)^2 * Q) =
    m^2 * (highSoftMask a (fun k => f k.succ) * Q + highAngularFactor c j *
      (highSoftMask a (fun k => f k.succ) * (softGamma (D / ε)^2 - 1) * p.eval w.1))
  rcases le_total D (4 * ε) with hSmall | hLarge
  · have hQ : Q = highAngularFactor c j * p.eval w.1 := by
      apply high_angular_copy c ha hb j p H v w q₂
      · rw [hDef]
        linarith only [h₁,hSmall]
      · rw [hDef]
        exact (mul_le_mul_of_nonneg_left hSmall (zero_le_one.trans hh)).trans h₂
    rw [hQ]
    ring
  · have hOne : 1 ≤ D / ε / 2 - 1 := by
      have h := (le_div_iff₀ hε).mpr hLarge
      linarith only [h]
    rw [softGamma, Real.smoothTransition.one_of_one_le hOne]
    ring

end QG.Scalar.Fields
