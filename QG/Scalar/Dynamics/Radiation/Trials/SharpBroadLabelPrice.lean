import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist

/-! Closure properties of the fixed-order label prices. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

theorem broad_input_zero (D : ℕ → ℝ) : MiddleInput D 0 := by
  have hWeight (m : ℕ) : weightAmp (labelWeight m) (0 : Amp) = 0 := by
    funext k
    exact smul_zero _
  refine ⟨fun _ => zero_amplitude, ?_, ?_⟩
  · intro n m
    simpa only [Pi.zero_apply, hWeight] using (show Amplitude (0 : Amp) from zero_amplitude)
  · intro m
    exact ⟨0, le_rfl, .of_forall fun _ => by
      simp only [Pi.zero_apply, hWeight, normAmp_zero, zero_mul, le_refl]⟩

theorem broad_input_mono {D E : ℕ → ℝ} {x : ℕ → Amp} (h : MiddleInput D x)
    (hDE : ∀ᶠ n in atTop, D n ≤ E n) : MiddleInput E x := by
  refine ⟨h.valid, h.weighted, ?_⟩
  intro m
  obtain ⟨A, hA, hPrice⟩ := h.size m
  refine ⟨A, hA, ?_⟩
  filter_upwards [hPrice, hDE] with n hPrice hDE
  exact hPrice.trans (mul_le_mul_of_nonneg_left hDE hA)

theorem broad_input_smul {D : ℕ → ℝ} {x : ℕ → Amp} (h : MiddleInput D x) (t : ℕ → ℝ) :
    MiddleInput (fun n => |t n| * D n) (fun n => t n • x n) := by
  refine ⟨fun n => line_valid (h.valid n) (t n), ?_, ?_⟩
  · intro n m
    rw [weightAmp_real_smul]
    exact line_valid (h.weighted n m) (t n)
  · intro m
    obtain ⟨A, hA, hPrice⟩ := h.size m
    refine ⟨A, hA, hPrice.mono ?_⟩
    intro n hn
    rw [weightAmp_real_smul, normAmp_real_smul _ (h.weighted n m)]
    calc
      _ ≤ |t n| * (A * D n) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      _ = _ := by ring

theorem broad_input_flight {D : ℕ → ℝ} {x : ℕ → Amp} (h : MiddleInput D x) (T : ℝ) :
    MiddleInput D (fun n => freeFlight T (x n)) := by
  refine ⟨fun n => freeFlight_valid T (h.valid n), ?_, ?_⟩
  · intro n m
    rw [softBall_weight_flight]
    exact freeFlight_valid T (h.weighted n m)
  · intro m
    obtain ⟨A, hA, hPrice⟩ := h.size m
    refine ⟨A, hA, hPrice.mono ?_⟩
    intro n hn
    rwa [softBall_weight_flight, normAmp_flight]

theorem broad_input_annular {f : Amp} (hf : Annular f) (b : ℕ → ℝ) :
    MiddleInput (fun n => |b n|) (fun n => b n • f) := by
  have hConstant : MiddleInput (fun _ => 1) (fun _ => f) := by
    refine ⟨fun _ => hf.1, fun _ => response_annular_label_weight hf, ?_⟩
    intro m
    exact ⟨normAmp (weightAmp (labelWeight m) f), Real.sqrt_nonneg _,
      .of_forall fun _ => by rw [mul_one]⟩
  simpa only [mul_one] using broad_input_smul hConstant b

theorem broad_input_ae {D : ℕ → ℝ} {x y : ℕ → Amp} (h : MiddleInput D x)
    (he : ∀ n, x n =ᵐ[volume] y n) : MiddleInput D y := by
  have hWeight (n m : ℕ) : weightAmp (labelWeight m) (x n) =ᵐ[volume]
      weightAmp (labelWeight m) (y n) := (he n).mono fun k hk => by simp only [weightAmp, hk]
  refine ⟨fun n => (amplitude_congr (he n)).mp (h.valid n),
    fun n m => (amplitude_congr (hWeight n m)).mp (h.weighted n m), ?_⟩
  intro m
  obtain ⟨A, hA, hPrice⟩ := h.size m
  exact ⟨A, hA, hPrice.mono fun n hn => (normAmp_congr (hWeight n m)) ▸ hn⟩

end QG.Scalar.Dynamics.Radiation
