import QG.Scalar.Fields.Newton.Cubic.NewtonCubicTranslation
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityBound

/-! The scalar of the translated cubic is controlled by its annular center. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Scattering Fields
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private idealColourPower_norm_one idealColourPower_norm_two from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem broad_scalar_local {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ (i : ℕ) {f : Amp}, Amplitude f →
      let s := idealColourCutRadius w i
      let u := wickVertexDyadicStageLength (w.J i)
      let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
      |newtonCubicScalar C w i L f| ≤ K*u^122/s*d^3 := by
  obtain ⟨B, hB, hPrice⟩ := idealColourContact_physical_norm C (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2 w completedSectors
  refine ⟨2*B, by positivity, ?_⟩
  intro L hL i f hf s u d
  let X := dilate L (L • f)
  let Z := idealColourLocalCenter w i X
  let A := newtonCubicBlock C w i
  have hX : Amplitude X := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
  have hZ : Amplitude Z := (idealColourLocalCenter_amplitude w i hX).1
  have hContact := newton_cubic_contacts C w i
  have hLocal : newtonCubicScalar C w i L f = (idealColourSymbol completedSectors A Z Z).re :=
    congrArg Complex.re (idealColourLocal_symbols C (ramp c) (profile c) (profile_edges c).1
      (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
      hContact hX zero_amplitude zero_amplitude).1.symm
  have hOp : ‖A‖ ≤ B*u^122/s := hPrice i (newtonCubicContact C w i) hContact
  let v₁ := datedGapPower completedSectors 1 Z
  let v₂ := datedGapPower completedSectors 2 Z
  have h₁ : ‖v₁‖ = d := idealColourPower_norm_one completedSectors hZ
  have h₂ : ‖v₂‖ ≤ d^2 := idealColourPower_norm_two completedSectors hZ
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hInner (x y : completedHilbert.E) : ‖⟪x, A y⟫_ℂ‖ ≤ ‖A‖*‖x‖*‖y‖ := calc
    _ ≤ ‖x‖*‖A y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖*(‖A‖*‖y‖) := mul_le_mul_of_nonneg_left (A.le_opNorm y) (norm_nonneg _)
    _ = _ := by ring
  calc
    _ = |(⟪v₂, A v₁⟫_ℂ + ⟪v₁, A v₂⟫_ℂ).re| :=
      congrArg (fun a : ℝ => |a|) hLocal
    _ ≤ ‖⟪v₂, A v₁⟫_ℂ + ⟪v₁, A v₂⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖⟪v₂, A v₁⟫_ℂ‖ + ‖⟪v₁, A v₂⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖A‖*‖v₂‖*‖v₁‖ + ‖A‖*‖v₁‖*‖v₂‖ := add_le_add (hInner v₂ v₁) (hInner v₁ v₂)
    _ = 2*‖A‖*‖v₂‖*d := by rw [h₁]; ring
    _ ≤ 2*‖A‖*d^2*d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) hd
    _ ≤ 2*(B*u^122/s)*d^2*d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hOp (by norm_num)) (sq_nonneg _)) hd
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
