import QG.Scalar.Fields.Newton.Angular.HighAngularSplit
import QG.Scalar.Fields.Newton.Angular.HighOrdinaryChart

/-! Local decomposition and support of the physical two-edge row. -/

noncomputable section

open Filter Set
open scoped Polynomial Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialOrderedHeight trialOrderedDamping from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Near a point strictly inside the strong plateau, the physical row
is the ordinary row plus the mass-cut angular term. It is locally
zero off the mass shell and above the soft activation scale. -/
theorem high_physical_split {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    {a : ℝ} (ha : 0 < a) (i : ℕ) {L : ℝ} (hL : 0 < L)
    (hj : 3 ≤ d.windows.stage (scale i)) {b ℓ : ℝ}
    (hb : 0 < b) (hbj : b ≤ (d.windows.stage (scale i) : ℝ) ^ 18)
    (hℓ : 0 < ℓ) (p H : ℝ[X]) (hε : 0 < F.epsilon (d.windows.stage (scale i)))
    (price : HighAngularPrice c a hj hb hbj hℓ p (F.epsilon (d.windows.stage (scale i))))
    (x : E) (hx : ‖x‖ < (high_phase_plateau c ha).choose) :
    let j := d.windows.stage (scale i)
    let V := highPhysicalRow d F a i hL hj hb hbj hℓ p H
    let V₀ := highOrdinaryRow d F a i hL hj hb hbj hℓ p H
    let g := highAngularRow d F a i hL hj hb hbj hℓ p
    let s := L / scale i
    let K := scale i / L * highAngularFactor c j
    (V =ᶠ[𝓝 x] fun z => V₀ z +
      movingOrderedWaitTaylorMassProfile c a (s * strongFree z) ^ 2 * (K * g z)) ∧
    ((s * weakNorm x ^ 2 ∉ Icc (c.mass * a / 2) (2 * (c.mass * a)) ∨
      (4 * c.length ^ 2 / c.mass / (a / 8)) * (j : ℝ) ^ 2 < s) → V =ᶠ[𝓝 x] 0) := by
  intro j V V₀ g s K
  have hr : 0 < scale i := by unfold scale; positivity
  have hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  constructor
  · have hNear : ∀ᶠ z : E in 𝓝 x, ‖z‖ < (high_phase_plateau c ha).choose :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const hx
    filter_upwards [hNear] with z hz
    let w := newtonPhysicalEdge c a hj hb hbj hℓ (newtonPhaseDilation (div_pos hL hr) z)
    let z₂ := newtonOrderedPoint (fun k => highPhaseOrdered c F j 2 hr hL hh k z)
    let q₂ := newtonOrderedCopyValue c a j b p H z₂ (w 2)
    let m := movingOrderedWaitTaylorMassProfile c a (s * strongFree z)
    let f := fun k => highPhaseActivation d F i hL k z
    let Q := highPhysicalPair d F a i hL hj hb hbj hℓ p H z
    have hSplit : m ^ 2 * (newtonGuardSymbol a (F.epsilon j) f ^ 2 * Q) =
        m ^ 2 * (highSoftMask a (fun k => f k.succ) * Q + highAngularFactor c j * g z) :=
      high_angular_split ha hb hε price.1 price.2.1 d F i hL p H z (w 1) q₂ hz.le hj
    calc
      V z = (scale i / L) * (m ^ 2 * (newtonGuardSymbol a (F.epsilon j) f ^ 2 * Q)) := by
        change m ^ 2 * (scale i / L * newtonGuardSymbol a (F.epsilon j) f ^ 2 * Q) = _
        ring
      _ = (scale i / L) * (m ^ 2 *
          (highSoftMask a (fun k => f k.succ) * Q + highAngularFactor c j * g z)) :=
        congrArg (fun t : ℝ => (scale i / L) * t) hSplit
      _ = V₀ z + m ^ 2 * (K * g z) := by
        change _ = m ^ 2 * (scale i / L * highSoftMask a (fun k => f k.succ) * Q) +
          m ^ 2 * ((scale i / L * highAngularFactor c j) * g z)
        ring
  · rintro (hShell | hScale)
    · rw [← strongFree_weakNorm] at hShell
      filter_upwards [high_directional_profile_zero c ha s x hShell] with z hz
      change movingOrderedWaitTaylorMassProfile c a (s * strongFree z) ^ 2 = 0 at hz
      simp only [V, highPhysicalRow, ← show s = L / scale i from rfl, hz, zero_mul, Pi.zero_apply]
    · filter_upwards [high_soft_mask_zero d F i hj hL ha x hx.le hScale] with z hz
      change highSoftMask a (fun k => highPhaseActivation d F i hL k.succ z) = 0 at hz
      simp only [V, highPhysicalRow, high_soft_mask_guard, hz, mul_zero, zero_mul, Pi.zero_apply]

/-- The reciprocal laboratory factors cancel, leaving a uniform bound
on the angular prefactor on every stage. -/
theorem high_physical_split_scale_bound (c : Constants) {a : ℝ} (ha : 0 < a) :
    ∃ B > (0 : ℝ), 2 * (c.mass * a) ≤ B ∧
      ∀ (j i : ℕ) {L : ℝ}, 0 < L →
        |(L / scale i) * ((scale i / L) * highAngularFactor c j)| ≤ B := by
  have hm : 0 < c.mass := planck_pos c
  let B := max (2 * (c.mass * a)) (4 * c.mass⁻¹ ^ 2)
  refine ⟨B, (by positivity : 0 < 2 * (c.mass * a)).trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro j i L hL
  have hr : 0 < scale i := by unfold scale; positivity
  have hCancel : (L / scale i) * ((scale i / L) * highAngularFactor c j) =
      highAngularFactor c j := by
    field_simp [hL.ne', hr.ne']
  have hBand : 1 ≤ bandScale j := by
    unfold bandScale
    simpa only [Real.exp_zero] using
      Real.exp_le_exp.mpr (Real.rpow_nonneg (Nat.cast_nonneg j) (3 / 4 : ℝ))
  have hDamp₀ : 0 ≤ trialOrderedDamping j := by unfold trialOrderedDamping bandScale; positivity
  have hDamp₁ : trialOrderedDamping j ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hBand)
  have hExp : Real.exp (-(j : ℝ)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (Nat.cast_nonneg j))
  have hBias : |1 - 3 * Real.exp (-(j : ℝ))| ≤ 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_nonneg (by positivity : 0 ≤ 3 * Real.exp (-(j : ℝ)))]
    linarith only [hExp]
  rw [hCancel, highAngularFactor, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr hDamp₁)]
  calc
    _ ≤ c.mass⁻¹ ^ 2 * 1 * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ hDamp₀) (sq_nonneg _))
        hBias (abs_nonneg _) (by positivity)
    _ = 4 * c.mass⁻¹ ^ 2 := by ring
    _ ≤ B := le_max_right _ _

end QG.Scalar.Fields
