import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadLabKick
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadCompactFlight
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadWeightDilate
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Compact extensions of weighted laboratory menus under flight and addition. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The weighted laboratory flight is covered by a compact time interval
whose radius is the square of the rounded scale. -/
theorem broad_menu_flight :
    ∃ F : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
      (∀ n H, TotallyBounded H → TotallyBounded (F n H)) ∧
      ∀ {L : ℕ → ℝ} {x : ℕ → Amp} {b : ℕ → ℝ}, Tendsto L atTop atTop → MiddleInput b x →
        ∀ T : ℝ, ∀ᶠ n in atTop, ∀ H : Set RealFrameAmbient,
          ampLp (weightAmp (labelWeight 2) (dilate (L n) (L n • x n))) ∈ H →
          ampLp (weightAmp (labelWeight 2) (dilate (L n) (L n • freeFlight T (x n)))) ∈ F ⌈L n⌉₊ H := by
  let F (n : ℕ) (H : Set RealFrameAmbient) : Set RealFrameAmbient :=
    {u | ∃ t ∈ Icc (-((n:ℝ)^2)) ((n:ℝ)^2), ∃ f : Amp,
      Amplitude f ∧ ampLp f ∈ H ∧ ampLp (freeFlight t f) = u}
  refine ⟨F, fun n _ hH => broad_compact_flight hH ((n:ℝ)^2), ?_⟩
  intro L x b hL hx T
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop |T|] with n hl hT
  intro H hMem
  let l := L n
  let W := weightAmp (labelWeight 2)
  let y := dilate l (l • x n)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hCeil : l ≤ (⌈l⌉₊:ℝ) := Nat.le_ceil l
  have hTime : |l*T| ≤ (⌈l⌉₊:ℝ)^2 := by
    rw [abs_mul, abs_of_nonneg hl₀.le, pow_two]
    exact mul_le_mul hCeil (hT.trans hCeil) (abs_nonneg T) (hl₀.le.trans hCeil)
  have hScaledWeight : Amplitude (W (l • x n)) := by
    dsimp only [W]
    rw [weightAmp_real_smul]
    exact line_valid (hx.weighted n 2) l
  obtain ⟨_, _, hWeighted⟩ := broad_weight_dilate hl 2
  have hy : Amplitude (W y) := (hWeighted (line_valid (hx.valid n) l) hScaledWeight).1
  refine ⟨l*T, abs_le.mp hTime, W y, hy, hMem, ?_⟩
  change ampLp (freeFlight (l*T) (weightAmp (labelWeight 2) y)) =
    ampLp (weightAmp (labelWeight 2) (dilate l (l • freeFlight T (x n))))
  rw [broad_lab_flight hl₀, softBall_weight_flight]

/-- Sums and differences from the same totally bounded menu remain totally
bounded. -/
theorem broad_menu_add {C : Set RealFrameAmbient} (hC : TotallyBounded C) :
    TotallyBounded {z : RealFrameAmbient | ∃ x ∈ C, ∃ y ∈ C, z = x + y ∨ z = x - y} := by
  have hCompact := hC.closure.isCompact_of_isClosed isClosed_closure
  have hProduct := hCompact.prod hCompact
  have hAdd : Continuous (fun p : RealFrameAmbient × RealFrameAmbient => p.1 + p.2) :=
    continuous_fst.add continuous_snd
  have hSub : Continuous (fun p : RealFrameAmbient × RealFrameAmbient => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  refine ((hProduct.image hAdd).totallyBounded.union (hProduct.image hSub).totallyBounded).subset ?_
  rintro z ⟨x, hx, y, hy, hEq⟩
  rcases hEq with rfl | rfl
  · exact Or.inl ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, rfl⟩
  · exact Or.inr ⟨(x, y), ⟨subset_closure hx, subset_closure hy⟩, rfl⟩

end QG.Scalar.Dynamics.Radiation
