import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuFlight

/-! Compact laboratory flight menus for bounded moving wait dates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The rounded-scale flight menu includes each bounded sequence of signed waits. -/
theorem orbit_menu_flight :
    ∃ F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
      (∀ n H, TotallyBounded H → TotallyBounded (F n H)) ∧
      ∀ {L : ℕ → ℝ} {x : ℕ → Amp} {b : ℕ → ℝ}, Tendsto L atTop atTop → MiddleInput b x →
        ∀ T : ℕ → ℝ, (∃ B : ℝ, ∀ᶠ n in atTop, |T n| ≤ B) →
          ∀ᶠ n in atTop, ∀ H : Set RealFrameAmbient,
            ampLp (weightAmp (labelWeight 2) (dilate (L n) (L n • x n))) ∈ H →
            ampLp (weightAmp (labelWeight 2) (dilate (L n) (L n • freeFlight (T n) (x n)))) ∈
              F ⌈L n⌉₊ H := by
  let F (n : ℕ) (H : Set RealFrameAmbient) : Set RealFrameAmbient :=
    {u | ∃ t ∈ Icc (-((n:ℝ)^2)) ((n:ℝ)^2), ∃ f : Amp,
      Amplitude f ∧ ampLp f ∈ H ∧ ampLp (freeFlight t f) = u}
  refine ⟨F, fun n _ hH => broad_compact_flight hH ((n:ℝ)^2), ?_⟩
  intro L x b hL hx T ⟨B,hBound⟩
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop B, hBound]
    with n hl hB hT
  intro H hMem
  let l := L n
  let W := weightAmp (labelWeight 2)
  let y := dilate l (l • x n)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hCeil : l ≤ (⌈l⌉₊:ℝ) := Nat.le_ceil l
  have hTime : |l*T n| ≤ (⌈l⌉₊:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg hl₀.le, pow_two]
    exact mul_le_mul hCeil (hT.trans (hB.trans hCeil)) (abs_nonneg (T n)) (hl₀.le.trans hCeil)
  have hScaledWeight : Amplitude (W (l • x n)) := by
    dsimp only [W]
    rw [weightAmp_real_smul]
    exact line_valid (hx.weighted n 2) l
  obtain ⟨_, _, hWeighted⟩ := broad_weight_dilate hl 2
  have hy : Amplitude (W y) := (hWeighted (line_valid (hx.valid n) l) hScaledWeight).1
  refine ⟨l*T n, abs_le.mp hTime, W y, hy, hMem, ?_⟩
  change ampLp (freeFlight (l*T n) (weightAmp (labelWeight 2) y)) =
    ampLp (weightAmp (labelWeight 2) (dilate l (l • freeFlight (T n) (x n))))
  rw [broad_lab_flight hl₀, softBall_weight_flight]

end QG.Scalar.Dynamics.Einstein
