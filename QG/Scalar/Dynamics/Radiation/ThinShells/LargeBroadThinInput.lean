import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcInput
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinDifference
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

/-! The physical thin-arc label inherits all fixed weighted input bounds. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein Canonical.BH.RegularFlow
open QG.Scalar.Laboratory (newton_label_norm_le_of_energy)
open private toEnergy_toAmp X_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

set_option autoImplicit false

theorem broad_thin_input {c : Constants} {b : ℕ → ℝ} {x z : ℕ → Amp}
    (hx : MiddleInput (fun n => |b n|) x)
    (hv : ∀ n, Amplitude (toAmp c (z n)))
    (hw : ∀ n m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n))))
    (hy : ∀ᶠ n in atTop, SmoothEnergy (z n))
    (hm : ∀ m, ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, xNorm m (z n) ≤ K * |b n|)
    (hir : ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∃ t : ℝ,
      let d := toAmp c (z n - freeFlight t (toEnergy c (x n)))
      Amplitude (weightAmp (labelWeight 1) d) ∧
      normAmp (weightAmp (labelWeight 1) d) ≤ K * |b n|) :
    MiddleInput (fun n => |b n|) (fun n => toAmp c (z n)) := by
  obtain ⟨A, hA, hInitial⟩ := hx.size 0
  obtain ⟨B, hB, hIncrement⟩ := hir
  have hZero : ∀ᶠ n in atTop,
      normAmp (weightAmp (labelWeight 0) (toAmp c (z n))) ≤ (A + B) * |b n| := by
    filter_upwards [hInitial, hIncrement] with n hInitial hIncrement
    obtain ⟨t, hStep⟩ := hIncrement
    let f := freeFlight t (x n)
    let d := toAmp c (z n) - f
    have hdNorm : normAmp (weightAmp (labelWeight 0) d) ≤ B * |b n| :=
      broad_thin_difference (hx.weighted n 0) (hw n 0) hStep
    have hf₀ : Amplitude (weightAmp (labelWeight 0) f) := by
      rw [show f = freeFlight t (x n) from rfl, softBall_weight_flight]
      exact freeFlight_valid t (hx.weighted n 0)
    have hd₀ : Amplitude (weightAmp (labelWeight 0) d) := by
      rw [show d = toAmp c (z n) - f from rfl, weightAmp_sub]
      exact amplitude_sub (hw n 0) hf₀
    have hFNorm : normAmp (weightAmp (labelWeight 0) f) ≤ A * |b n| := by
      rw [show f = freeFlight t (x n) from rfl, softBall_weight_flight, normAmp_flight]
      exact hInitial
    have hSum : weightAmp (labelWeight 0) d + weightAmp (labelWeight 0) f =
        weightAmp (labelWeight 0) (toAmp c (z n)) := by
      rw [show d = toAmp c (z n) - f from rfl, weightAmp_sub, sub_add_cancel]
    calc
      _ = normAmp (weightAmp (labelWeight 0) d + weightAmp (labelWeight 0) f) :=
        congrArg normAmp hSum.symm
      _ ≤ normAmp (weightAmp (labelWeight 0) d) + normAmp (weightAmp (labelWeight 0) f) := by
        rw [← ampLp_norm (amplitude_add hd₀ hf₀), ampLp_add hd₀ hf₀,
          ← ampLp_norm hd₀, ← ampLp_norm hf₀]
        exact norm_add_le _ _
      _ ≤ B * |b n| + A * |b n| := add_le_add hdNorm hFNorm
      _ = _ := by rw [add_comm, ← add_mul]
  refine ⟨hv, hw, fun m => ?_⟩
  obtain ⟨K, hK, hEnergy⟩ := hm m
  let P := (2 : ℝ)^m
  let Q := (2 : ℝ)^(m + 1) / Real.sqrt c.hbar
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨P * (A + B) + Q * K, add_nonneg (mul_nonneg hP (add_nonneg hA hB))
    (mul_nonneg hQ hK), ?_⟩
  filter_upwards [hy, hEnergy, hZero] with n hSmooth hEnergy hZero
  have hEq := toEnergy_toAmp c (z n)
  calc
    _ ≤ P * normAmp (weightAmp (labelWeight 0) (toAmp c (z n))) +
        Q * xNorm m (toEnergy c (toAmp c (z n))) :=
      newton_label_norm_le_of_energy c m (hw n 0) (hw n m) (X_ae (hSmooth m) hEq.symm)
    _ ≤ P * ((A + B) * |b n|) + Q * (K * |b n|) :=
      add_le_add (mul_le_mul_of_nonneg_left hZero hP)
        (mul_le_mul_of_nonneg_left ((xNorm_congr hEq).trans_le hEnergy) hQ)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
