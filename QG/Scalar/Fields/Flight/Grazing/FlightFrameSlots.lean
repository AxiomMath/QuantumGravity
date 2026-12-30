import QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingScreen

/-! Split and reassemble all Cartesian entries of a physical amplitude. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open private grazingPack grazingPack_ae grazingPack_norm_sq grazingPackLinear
  from QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Component evaluation followed by packing and physical projection
recovers every physical amplitude. -/
theorem flight_frame_slots :
    ∃ (U : amplitudeSpace →L[ℂ] (Component → FourierLp))
      (V : (Component → FourierLp) →L[ℂ] amplitudeSpace),
      (∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a) ∧
      (∀ v : Component → FourierLp, ∀ᵐ k ∂volume,
        frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) ∧
      ∀ u : amplitudeSpace, V (U u) = u := by
  obtain ⟨Q, _, hfixed, hscreen⟩ := flight_grazing_screen
  let coord (a : Component) := PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a
  let U : amplitudeSpace →L[ℂ] (Component → FourierLp) :=
    ContinuousLinearMap.pi fun a => ((coord a).compLpL 2 volume).comp amplitudeSpace.subtypeL
  have hU (u : amplitudeSpace) (a : Component) :
      ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a :=
    (coord a).coeFn_compLpL u.val
  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hbound (v : Component → FourierLp) : ‖grazingPackLinear v‖ ≤ C * ‖v‖ := by
    change ‖grazingPack v‖ ≤ C * ‖v‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [grazingPack_norm_sq, mul_pow, show C ^ 2 = Fintype.card Component from
      Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _ : Component, ‖v‖ ^ 2 := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v a) 2
      _ = _ := by simp [nsmul_eq_mul]
  let V := Q.comp (grazingPackLinear.mkContinuous C hbound)
  refine ⟨U, V, hU, ?_, ?_⟩
  · intro v
    filter_upwards [(hscreen (grazingPack v)).1, grazingPack_ae v] with k hk hv
    exact hk.trans (congrArg (radialMeshFibreProjection k) hv)
  · intro u
    have hcols : ∀ᵐ k ∂volume, ∀ a, U u a k = frameRep u.val k a :=
      ae_all_iff.2 (hU u)
    have hpack : grazingPack (U u) = u.val := by
      apply frameRep_ext
      exact (grazingPack_ae (U u)).trans (hcols.mono fun _ hk => funext hk)
    change Q (grazingPack (U u)) = u
    rw [hpack]
    exact hfixed u

end QG.Scalar.Fields
