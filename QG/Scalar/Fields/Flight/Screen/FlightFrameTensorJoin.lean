import QG.Scalar.Fields.Flight.Screen.FlightFrameWings
import QG.Scalar.Fields.Flight.Screen.FlightFramePairing

/-! In the odd branch the error on the two tensor slots suffices.
The two intermediate amplitudes may have different scalar entries. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private wing_norm_sq from QG.Scalar.Fields.Flight.Screen.FlightFrameWings

set_option autoImplicit false

private theorem frame_tensor_contract {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (h : ∀ᵐ k ∂volume, u k sc = 0 ∧ ∀ i j, u k (tt i j) = v k (tt i j)) :
    normAmp u ≤ normAmp v := by
  have hv₀ : 0 ≤ normAmp v := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ?_ hv₀
  rw [wing_norm_sq hu,wing_norm_sq hv]
  refine Finset.sum_le_sum fun a _ => ?_
  rcases a with ⟨i,j⟩ | ⟨⟩
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [h] with k hk
    rw [show Sum.inl (i,j) = tt i j from rfl,hk.2 i j]
  · have he : (∫ k, ‖u k sc‖^2) = (∫ _ : Space3, (0:ℝ)) := by
      apply integral_congr_ae
      filter_upwards [h] with k hk
      simp [hk.1]
    change (∫ k, ‖u k sc‖^2) ≤ _
    rw [he,integral_zero]
    exact integral_nonneg fun _ => sq_nonneg _

theorem flight_frame_tensor_join {x y u v : Amp}
    (hx : Amplitude x) (hy : Amplitude y) (hu : Amplitude u) (hv : Amplitude v)
    (hx₀ : ∀ᵐ k ∂volume, x k sc = 0) (hy₀ : ∀ k, y k sc = 0)
    (he : ∀ᵐ k ∂volume, ∀ i j, u k (tt i j) = v k (tt i j)) :
    normAmp (x-y) ≤ normAmp (x-u) + normAmp (v-y) := by
  have h₁ := amplitude_sub hx hu
  have h₂ := amplitude_sub hv hy
  refine (frame_tensor_contract (amplitude_sub hx hy) (amplitude_add h₁ h₂) ?_).trans ?_
  · filter_upwards [he,hx₀] with k hk hz
    refine ⟨by simp [hz,hy₀],fun i j => ?_⟩
    simp only [Pi.add_apply,Pi.sub_apply,hk i j,sub_add_sub_cancel]
  rw [← ampLp_norm (amplitude_add h₁ h₂),ampLp_add h₁ h₂,
    ← ampLp_norm h₁,← ampLp_norm h₂]
  exact norm_add_le _ _

end QG.Scalar.Fields
