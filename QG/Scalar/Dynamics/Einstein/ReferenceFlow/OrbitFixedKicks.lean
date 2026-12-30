import QG.Scalar.Dynamics.Einstein.Transport.OrbitKickLimit
import QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

/-! Fixed-centre kick comparisons extend to the two moving endpoints. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (AmpCore TangentBound xNorm_add_le)
open QG.Scalar.Geometry.DifferenceProof (mapValid)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private amplitude_dist tangent_direct_dist from QG.Scalar.Dynamics.Einstein.Rotations.RotationDirections

set_option autoImplicit false

/-- The fixed-centre comparison through a uniformly bounded wait transfers
to the moving centres and the converging exit direction. -/
theorem orbit_fixed_kicks {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    {y z : ℕ → Amp} {u v g a : Amp} {R W : ℕ → Tangent}
    (hy : FittedCentre c L y) (hz : FittedCentre c L z) (hu : AmpCore c u) (hv : AmpCore c v)
    (hY : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0))
    (hZ : Tendsto (fun n => xNorm 2 (z n - v)) atTop (𝓝 0))
    (hg : Amplitude g) (ha : Amplitude a)
    (hR : Tendsto (fun n => normAmp ((R n).direct g - a)) atTop (𝓝 0))
    (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    (hFixed : Tendsto (fun n => normAmp
      ((W n).direct ((kickTangent A (hl n) (toAmp c u)).direct g) -
        (kickTangent A (hl n) (toAmp c v)).direct a)) atTop (𝓝 0)) :
    Tendsto (fun n => normAmp
      ((W n).direct ((kickTangent A (hl n) (toAmp c (y n))).direct g) -
        (kickTangent A (hl n) (toAmp c (z n))).direct ((R n).direct g))) atTop (𝓝 0) := by
  let yKick (n : ℕ) := kickTangent A (hl n) (toAmp c (y n))
  let zKick (n : ℕ) := kickTangent A (hl n) (toAmp c (z n))
  let uKick (n : ℕ) := kickTangent A (hl n) (toAmp c u)
  let vKick (n : ℕ) := kickTangent A (hl n) (toAmp c v)
  have hSame : Tendsto (fun _ : ℕ => normAmp (g - g)) atTop (𝓝 0) := by
    rw [sub_self, normAmp_zero]
    exact tendsto_const_nhds
  have hEntry : Tendsto (fun n => normAmp ((yKick n).direct g - (uKick n).direct g)) atTop (𝓝 0) :=
    orbit_kick_limit A hl hy hu hY (fun _ => hg) hg hSame
  have hDirection (n : ℕ) : Amplitude ((R n).direct g) := mapValid (R n).continuous.1 hg
  have hExit : Tendsto (fun n => normAmp
      ((zKick n).direct ((R n).direct g) - (vKick n).direct a)) atTop (𝓝 0) :=
    orbit_kick_limit A hl hz hv hZ hDirection ha hR
  obtain ⟨K, hK⟩ := hW
  have hUpper : Tendsto (fun n => K * normAmp ((yKick n).direct g - (uKick n).direct g) +
      normAmp ((W n).direct ((uKick n).direct g) - (vKick n).direct a) +
      normAmp ((zKick n).direct ((R n).direct g) - (vKick n).direct a)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((hEntry.const_mul K).add hFixed).add hExit)
  change Tendsto (fun n => normAmp ((W n).direct ((yKick n).direct g) -
    (zKick n).direct ((R n).direct g))) atTop (𝓝 0)
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ hUpper
  filter_upwards [hK] with n hn
  have hyAmp := mapValid (yKick n).continuous.1 hg
  have huAmp := mapValid (uKick n).continuous.1 hg
  have hzAmp := mapValid (zKick n).continuous.1 (hDirection n)
  have hvAmp := mapValid (vKick n).continuous.1 ha
  have hWy := mapValid (W n).continuous.1 hyAmp
  have hWu := mapValid (W n).continuous.1 huAmp
  have hLip := tangent_direct_dist hn hyAmp huAmp
  rw [amplitude_dist hyAmp huAmp] at hLip
  have hTriangle := dist_triangle4_right (ampLp ((W n).direct ((yKick n).direct g)))
    (ampLp ((zKick n).direct ((R n).direct g))) (ampLp ((W n).direct ((uKick n).direct g)))
    (ampLp ((vKick n).direct a))
  rw [amplitude_dist hWy hzAmp, amplitude_dist hzAmp hvAmp, amplitude_dist hWu hvAmp] at hTriangle
  exact hTriangle.trans (by linarith only [hLip])

/-- Convergence in order two gives a common direct and inverse tangent bound
at all sufficiently late fitted centres. -/
theorem orbit_kick_bound {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    {y : ℕ → Amp} {u : Amp} (hy : FittedCentre c L y) (hu : X 2 u)
    (h : Tendsto (fun n => xNorm 2 (y n - u)) atTop (𝓝 0)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (kickTangent A (hl n) (toAmp c (y n))) := by
  obtain ⟨D, hD, hBound⟩ := kick_tangent_bound A
  refine ⟨1 + D * (1 + xNorm 2 u), ?_⟩
  filter_upwards [h.eventually_lt_const zero_lt_one] with n hn
  have hSize : xNorm 2 (y n) ≤ 1 + xNorm 2 u := calc
    _ ≤ xNorm 2 (y n - u) + xNorm 2 u := by
      simpa only [sub_add_cancel] using xNorm_add_le (x_sub (hy.smooth n 2) hu) hu
    _ ≤ _ := add_le_add hn.le le_rfl
  have hLe : 1 + D * xNorm 2 (y n) ≤ 1 + D * (1 + xNorm 2 u) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hSize hD)
  have hTangent := (hBound (hl n) (hy.smooth n 2) (hy.valid n)).1
  refine ⟨hTangent.1.trans hLe, fun f hf => ?_⟩
  have hPrice := mul_le_mul_of_nonneg_right hLe (show 0 ≤ normAmp f from Real.sqrt_nonneg _)
  exact ⟨(hTangent.2 f hf).1.trans hPrice, (hTangent.2 f hf).2.trans hPrice⟩

end QG.Scalar.Dynamics.Einstein
