import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleInput
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Geometry.Flow.ForcedRelative

/-! Closure of weighted errors that are small relative to the quadratic scale. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open QG.Scalar.Geometry.Dirichlet (normAmp_sub_le_add)
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false

variable {b : ℕ → ℝ} {x y : ℕ → Amp}

theorem BroadSmall.add (h : BroadSmall b x) (g : BroadSmall b y) :
    BroadSmall b (fun n => x n + y n) := by
  refine ⟨fun n => amplitude_add (h.valid n) (g.valid n), ?_, ?_⟩
  · intro n m
    rw [weighted_amp_add]
    exact amplitude_add (h.weighted n m) (g.weighted n m)
  · intro m ε hε
    filter_upwards [h.small m (ε/2) (half_pos hε), g.small m (ε/2) (half_pos hε)]
      with n hx hy
    rw [weighted_amp_add]
    exact (normAmp_add_bound (h.weighted n m) (g.weighted n m)).trans
      ((add_le_add hx hy).trans_eq (by rw [← add_mul, add_halves]))

theorem BroadSmall.sub (h : BroadSmall b x) (g : BroadSmall b y) :
    BroadSmall b (fun n => x n - y n) := by
  refine ⟨fun n => amplitude_sub (h.valid n) (g.valid n), ?_, ?_⟩
  · intro n m
    rw [weightAmp_sub]
    exact amplitude_sub (h.weighted n m) (g.weighted n m)
  · intro m ε hε
    filter_upwards [h.small m (ε/2) (half_pos hε), g.small m (ε/2) (half_pos hε)]
      with n hx hy
    rw [weightAmp_sub]
    exact (normAmp_sub_le_add (h.weighted n m) (g.weighted n m)).trans
      ((add_le_add hx hy).trans_eq (by rw [← add_mul, add_halves]))

theorem BroadSmall.flight (h : BroadSmall b x) (T : ℝ) :
    BroadSmall b (fun n => freeFlight T (x n)) := by
  refine ⟨fun n => freeFlight_valid T (h.valid n), ?_, ?_⟩
  · intro n m
    rw [softBall_weight_flight]
    exact freeFlight_valid T (h.weighted n m)
  · intro m ε hε
    filter_upwards [h.small m ε hε] with n hn
    rwa [softBall_weight_flight, normAmp_flight]

theorem BroadSmall.zero (b : ℕ → ℝ) : BroadSmall b 0 := by
  have hWeight (m : ℕ) : weightAmp (labelWeight m) (0 : Amp) = 0 := by
    funext k
    exact smul_zero _
  refine ⟨fun _ => zero_amplitude, ?_, ?_⟩
  · intro n m
    rw [Pi.zero_apply, hWeight]
    exact zero_amplitude
  · intro m ε hε
    exact .of_forall fun n => by
      rw [Pi.zero_apply, hWeight, normAmp_zero]
      exact mul_nonneg hε.le (sq_nonneg (b n))

theorem BroadSmall.input (h : BroadSmall b x) : MiddleInput (fun n => (b n)^2) x :=
  ⟨h.valid, h.weighted, fun m => ⟨1, zero_le_one, h.small m 1 one_pos⟩⟩

theorem broad_small_of_input {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (h : MiddleInput (fun n => (b n)^2 * ε n) x) : BroadSmall b x := by
  refine ⟨h.valid, h.weighted, ?_⟩
  intro m η hη
  obtain ⟨A, _, hSize⟩ := h.size m
  have hScale : Tendsto (fun n => A * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul A
  filter_upwards [hSize, hScale.eventually_le_const hη] with n hn hSmall
  calc
    _ ≤ A*((b n)^2*ε n) := hn
    _ = (A*ε n)*(b n)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (sq_nonneg (b n))

end QG.Scalar.Dynamics.Radiation
