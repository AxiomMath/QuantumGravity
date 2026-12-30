import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
import QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections
import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct
import QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

/-! Forward particle directions at vanishing centres on a moving free wait. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (TangentBound tangentId)
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option maxHeartbeats 950000

/-- Free evolution and its inverse preserve the amplitude norm. -/
theorem freeCutTangent_bound (t : ℝ) : TangentBound 1 (freeCutTangent t) := by
  refine ⟨le_rfl, fun f _ => ?_⟩
  change normAmp (freeFlight t f) ≤ 1 * normAmp f ∧
    normAmp (freeFlight (-t) f) ≤ 1 * normAmp f
  simp only [normAmp_flight, one_mul, le_refl, and_self]

private theorem kick_rotation_limit {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp}
    (A : Shear c) (hl : ∀ n, 0 < L n) (hy : FittedCentre c L y)
    (hZero : Tendsto (fun n => xNorm 2 (y n)) atTop (𝓝 0)) :
    RotationLimit (fun n => kickTangent A (hl n) (toAmp c (y n))) := by
  obtain ⟨D, hD, hBound⟩ := kick_tangent_bound A
  constructor
  · refine ⟨1 + D, ?_⟩
    filter_upwards [hZero.eventually_lt_const zero_lt_one] with n hn
    have hPrice := (hBound (hl n) (hy.smooth n 2) (hy.valid n)).1
    have hLe : 1 + D * xNorm 2 (y n) ≤ 1 + D := by
      simpa only [mul_one] using add_le_add (le_refl (1 : ℝ)) (mul_le_mul_of_nonneg_left hn.le hD)
    refine ⟨hPrice.1.trans hLe, fun f hf => ?_⟩
    have hNorm := mul_le_mul_of_nonneg_right hLe (Real.sqrt_nonneg _ : 0 ≤ normAmp f)
    exact ⟨(hPrice.2 f hf).1.trans hNorm, (hPrice.2 f hf).2.trans hNorm⟩
  · intro f hf
    have hError : Tendsto (fun n => D * xNorm 2 (y n) * normAmp f) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hZero.const_mul D).mul_const (normAmp f)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hError
    exact (hBound (hl n) (hy.smooth n 2) (hy.valid n)).2 f hf

/-- On the totally bounded suffixes, the kick tangents and the fitted rotations
preserve the forward comparison supplied by the freely transported labels. -/
theorem particle_directions_free {c : Constants} {L : ℕ → ℝ} {y z : ℕ → Amp}
    {R V : ℕ → Tangent} (A : Shear c) (hl : ∀ n, 0 < L n)
    (hy : FittedCentre c L y) (hz : FittedCentre c L z)
    (hY : Tendsto (fun n => xNorm 2 (y n)) atTop (𝓝 0))
    (hZ : Tendsto (fun n => xNorm 2 (z n)) atTop (𝓝 0))
    (hR : RotationLimit R) (hV : RotationLimit V)
    (h : ℕ → History) (T : History → Tangent) (i : ℕ) (t : ℕ → ℝ)
    (hFlight : ∀ f, Probe c f →
      TotallyBounded (Set.range fun n => ampLp (suffixLabel T h i n f)) ∧
      TotallyBounded (Set.range fun n => ampLp (suffixLabel T h (i + 1) n f)) ∧
      Tendsto (fun n => normAmp (freeFlight (t n) (suffixLabel T h i n f) -
        suffixLabel T h (i + 1) n f)) atTop (𝓝 0)) :
    ParticleDirections c T h i (particleTangent A hl y R) (fun n => freeCutTangent (t n))
      (particleTangent A hl z V) := by
  have hBare : ParticleDirections c T h i (fun _ => tangentId) (fun n => freeCutTangent (t n))
      (fun _ => tangentId) := fun f hf => (hFlight f hf).2.2
  have hEntry : RotationLimit (particleTangent A hl y R) :=
    (kick_rotation_limit A hl hy hY).trans hR
  have hExit : RotationLimit (particleTangent A hl z V) :=
    (kick_rotation_limit A hl hz hZ).trans hV
  have hFinal := hBare.rotation hEntry hExit
    ⟨1, Eventually.of_forall fun n => freeCutTangent_bound (t n)⟩
    (fun f hf => ⟨(hFlight f hf).1, (hFlight f hf).2.1⟩)
  exact hFinal

end QG.Scalar.Dynamics.Einstein
