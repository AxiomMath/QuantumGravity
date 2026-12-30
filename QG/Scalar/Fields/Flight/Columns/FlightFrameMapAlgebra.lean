import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

variable {f g : Space3 → ℂ} {C D : ℝ}

private theorem flightFrame_mul_norm_bound (hC : ∀ x, ‖f x‖ ≤ C)
    (hD : ∀ x, ‖g x‖ ≤ D) (x : Space3) : ‖(f * g) x‖ ≤ C * D := by
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

private theorem flightFrame_eq_of_fourierInv_ae {u v : FourierLp}
    (h : ∀ᵐ x ∂volume, (𝓕⁻ u) x = (𝓕⁻ v) x) : u = v :=
  (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective (Lp.ext h)

theorem flight_frame_momentum_mul (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hg : Measurable g) (hD : ∀ x, ‖g x‖ ≤ D) :
    flightFrameMomentumOp f ∘L flightFrameMomentumOp g = flightFrameMomentumOp (f*g) := by
  obtain ⟨_, hF⟩ := flight_frame_momentum_op hf hC
  obtain ⟨_, hG⟩ := flight_frame_momentum_op hg hD
  obtain ⟨_, hFG⟩ := flight_frame_momentum_op (hf.mul hg) (flightFrame_mul_norm_bound hC hD)
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [hF (flightFrameMomentumOp g u), hG u, hFG u] with k hfk hgk hfgk
  change flightFrameMomentumOp f (flightFrameMomentumOp g u) k = flightFrameMomentumOp (f*g) u k
  rw [hfk, hgk, hfgk, Pi.mul_apply, mul_assoc]

theorem flight_frame_position_mul (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hg : Measurable g) (hD : ∀ x, ‖g x‖ ≤ D) :
    flightFramePositionOp f ∘L flightFramePositionOp g = flightFramePositionOp (f*g) := by
  obtain ⟨_, hF⟩ := flight_frame_position_op hf hC
  obtain ⟨_, hG⟩ := flight_frame_position_op hg hD
  obtain ⟨_, hFG⟩ := flight_frame_position_op (hf.mul hg) (flightFrame_mul_norm_bound hC hD)
  apply ContinuousLinearMap.ext
  intro u
  rw [ContinuousLinearMap.comp_apply]
  apply flightFrame_eq_of_fourierInv_ae
  filter_upwards [hF (flightFramePositionOp g u), hG u, hFG u] with x hfx hgx hfgx
  rw [hfx, hgx, hfgx, Pi.mul_apply, mul_assoc]

theorem flight_frame_position_add (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    (hg : Measurable g) (hD : ∀ x, ‖g x‖ ≤ D) :
    flightFramePositionOp (f+g) = flightFramePositionOp f + flightFramePositionOp g := by
  have hSum (x : Space3) : ‖(f + g) x‖ ≤ C + D :=
    (norm_add_le (f x) (g x)).trans (add_le_add (hC x) (hD x))
  obtain ⟨_, hF⟩ := flight_frame_position_op hf hC
  obtain ⟨_, hG⟩ := flight_frame_position_op hg hD
  obtain ⟨_, hFG⟩ := flight_frame_position_op (hf.add hg) hSum
  apply ContinuousLinearMap.ext
  intro u
  apply flightFrame_eq_of_fourierInv_ae
  rw [add_apply, FourierTransform.fourierInv_add]
  filter_upwards [hFG u, hF u, hG u, Lp.coeFn_add
    (𝓕⁻ (flightFramePositionOp f u) : FourierLp) (𝓕⁻ (flightFramePositionOp g u) : FourierLp)]
    with x hfgx hfx hgx hadd
  simp only [hfgx, hadd, Pi.add_apply, hfx, hgx, add_mul]

theorem flight_frame_position_const (z : ℂ) :
    flightFramePositionOp (fun _ => z) = z • ContinuousLinearMap.id ℂ FourierLp := by
  obtain ⟨_, hRep⟩ := flight_frame_position_op
    (measurable_const : Measurable (fun _ : Space3 => z)) (fun _ => le_rfl)
  apply ContinuousLinearMap.ext
  intro u
  apply flightFrame_eq_of_fourierInv_ae
  rw [smul_apply, ContinuousLinearMap.id_apply, FourierTransform.fourierInv_smul]
  filter_upwards [hRep u, Lp.coeFn_smul z (𝓕⁻ u : FourierLp)] with x hzx hs
  rw [hzx, hs, Pi.smul_apply, smul_eq_mul]

theorem flight_frame_momentum_mate (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    {J : FourierLp →L[ℝ] FourierLp} (hJ : ∀ u : FourierLp, ⇑(J u) =ᵐ[volume] fun k => conj (u (-k)))
    (u : FourierLp) :
    J (flightFrameMomentumOp f u) = flightFrameMomentumOp (fun k => conj (f (-k))) (J u) := by
  have hMeas : Measurable (fun k => conj (f (-k))) :=
    Complex.continuous_conj.measurable.comp (hf.comp measurable_neg)
  have hBound (k : Space3) : ‖conj (f (-k))‖ ≤ C := by
    simpa only [Complex.norm_conj] using hC (-k)
  obtain ⟨_, hF⟩ := flight_frame_momentum_op hf hC
  obtain ⟨_, hConj⟩ := flight_frame_momentum_op hMeas hBound
  have hNeg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [hJ (flightFrameMomentumOp f u), hJ u, hNeg.ae (hF u), hConj (J u)]
    with k hleft hright hfneg hconj
  change flightFrameMomentumOp f u (-k) = f (-k) * u (-k) at hfneg
  rw [hleft, hfneg, map_mul, hconj, hright]

theorem flight_frame_position_mate (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C)
    {J : FourierLp →L[ℝ] FourierLp}
    (hJ : ∀ u : FourierLp, ∀ᵐ x ∂volume, (𝓕⁻ (J u)) x = conj ((𝓕⁻ u) x))
    (u : FourierLp) :
    J (flightFramePositionOp f u) = flightFramePositionOp (fun x => conj (f x)) (J u) := by
  have hMeas : Measurable (fun x => conj (f x)) := Complex.continuous_conj.measurable.comp hf
  have hBound (x : Space3) : ‖conj (f x)‖ ≤ C := by
    simpa only [Complex.norm_conj] using hC x
  obtain ⟨_, hF⟩ := flight_frame_position_op hf hC
  obtain ⟨_, hConj⟩ := flight_frame_position_op hMeas hBound
  apply flightFrame_eq_of_fourierInv_ae
  filter_upwards [hJ (flightFramePositionOp f u), hJ u, hF u, hConj (J u)]
    with x hleft hright hfx hconj
  rw [hleft, hfx, map_mul, hconj, hright]

end QG.Scalar.Fields
