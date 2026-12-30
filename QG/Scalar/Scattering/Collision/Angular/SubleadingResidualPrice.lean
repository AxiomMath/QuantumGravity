import QG.Scalar.Scattering.Collision.Angular.SubleadingExitBounds
import QG.Scalar.Scattering.Collision.Angular.SubleadingTransfer
import QG.Scalar.Scattering.Collision.Angular.SubleadingEndPrice
import QG.Scalar.Scattering.Collision.Angular.SubleadingCrossingPrice

/-! The full exit prices bound the angular residual of the subleading expansion. -/

noncomputable section

open Filter MeasureTheory NormedSpace
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private angularTest angularTest_ae pairing_operator
  from QG.Scalar.Scattering.Collision.Angular.SubleadingResidual

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
  {x : Realized c} {p : Packets x}

/-- Exit norm, middle displacement, and exit Gram bounds give the subleading
scalar expansion for the adjusted collision. -/
theorem subleading_of_exitBounds
    (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (g : GeneratorLaw p (adjusted A D.adjustment) true)
    (hb : D.SubleadingExitBounds) : Subleading p (adjusted A D.adjustment) := by
  obtain ⟨C₀, C, M, R, hC, hM, hR, hExit⟩ := hb
  obtain ⟨d, hd, hdlim, hend⟩ := exists_subleadingEndPrice c A
  let crossing (ξ : ℝ) := C ξ ^ 2 * d ξ * (1 + d ξ) + C ξ * (C ξ * d ξ + M ξ)
  have hlim : Tendsto crossing (𝓝[>] 0) (𝓝 0) := by
    have hone := (tendsto_const_nhds (x := (1 : ℝ))).add hdlim
    simpa only [crossing, mul_zero, zero_mul, add_zero] using
      (((hC.pow 2).mul hdlim).mul hone).add (hC.mul ((hC.mul hdlim).add hM))
  apply D.subleading_of_residual h g (fun ξ => crossing ξ + R ξ / 2)
  · intro ξ hξ
    obtain ⟨hC₀, hM₀, hR₀, _, _, _⟩ := hExit ξ hξ
    have hd₀ := hd ξ hξ
    dsimp only [crossing]
    positivity
  · simpa only [zero_div, add_zero] using hlim.add (hR.div_const 2)
  intro ξ hξ u v hu hv
  obtain ⟨hC₀, hM₀, _, hV, hmid, hGram⟩ := hExit ξ hξ
  let P := physicalRestCentre c ⟨ξ, hξ⟩
  let G := fixedTotalRestGroup P P.property (D.groups P)
  let V := D.subleadingExit hξ
  let K := subleadingElasticFibre c A hξ
  let B := K.operator phaseTwo
  let U := angularTest ⟨u, hu.1⟩
  let W := angularTest ⟨v, hv.1⟩
  have hU : ⇑U =ᵐ[phaseTwo] u := angularTest_ae _
  have hW : ⇑W =ᵐ[phaseTwo] v := angularTest_ae _
  have hU₁ : subleadingL1 U = ∫ a, ‖u a‖ ∂phaseTwo :=
    integral_congr_ae (hU.mono fun _ ha => congrArg norm ha)
  have hW₁ : subleadingL1 W = ∫ b, ‖v b‖ ∂phaseTwo :=
    integral_congr_ae (hW.mono fun _ hb => congrArg norm hb)
  have hDeriv (w : Lp ℂ 2 phaseTwo) :
      HasDerivAt (fun t => G.U t (subleadingInjection w))
        (Complex.I • (subleadingInjection (B w) + V w)) 0 := by
    have he : subleadingInjection (B w) + V w = D.subleadingGenerator P w := by
      change subleadingInjection (B w) +
        (D.subleadingGenerator P w - subleadingInjection (B w)) = _
      abel
    rw [he]
    exact D.subleadingGenerator_hasDerivAt P w
  have hOrth (w z : Lp ℂ 2 phaseTwo) : ⟪V w, subleadingInjection z⟫_ℂ = 0 :=
    D.subleadingGenerator_sub_elastic_inner_eq_zero hξ w z
  have hCross := subleading_crossing_price G B (subleadingElasticFibre_isSelfAdjoint c A hξ)
    subleadingInjection V hDeriv hOrth U W (inner_subleadingInjection_of_symmetric hu hU)
    subleadingL1 (fun w => integral_nonneg fun _ => norm_nonneg (w _))
    hξ hC₀ (hd ξ hξ) hM₀ hV hmid (fun s hs w => hend ξ hξ s hs w)
  let Q := (ξ : ℂ)^2 * subleadingPairing subleadingTensorTarget u v
  let Z := ⟪V W, V U⟫_ℂ
  let F := ⟪subleadingInjection W, G.U 1 (subleadingInjection U)⟫_ℂ
  let E := ⟪W, exp (Complex.I • B) U⟫_ℂ
  have hCross' : ‖F - E + (1/2 : ℂ) * Z‖ ≤
      ξ^2 * crossing ξ * subleadingL1 W * subleadingL1 U := hCross
  have hGram' : ‖Z - Q‖ ≤ ξ^2 * R ξ * subleadingL1 W * subleadingL1 U :=
    hGram U W u v hu hv hU hW
  have hElastic : subleadingPairing (subleadingElasticFibreSeries K).value u v =
      (E - ⟪W, U⟫_ℂ) / Complex.I := by
    have he : (exp (Complex.I • B) - 1) U = exp (Complex.I • B) U - U := by
      rw [sub_apply, one_apply_eq_self]
    rw [← inner_sub_right, ← he]
    change _ = ⟪W, (exp (Complex.I • K.operator phaseTwo) - 1) U⟫_ℂ / Complex.I
    rw [subleadingElasticFibreSeries_exp, smul_apply, inner_smul_right,
      mul_div_cancel_left₀ _ Complex.I_ne_zero]
    exact (pairing_operator (subleadingElasticFibreSeries K) ⟨u, hu.1⟩ ⟨v, hv.1⟩).symm
  have hTensor : subleadingPairing (subleadingTensorFibre ξ).value u v = Complex.I / 2 * Q := by
    have he : (subleadingTensorFibre ξ).value =
        fun b a => (Complex.I / 2 * (ξ : ℂ)^2) * subleadingTensorTarget b a := by
      funext b a
      change Complex.I * (↑(Real.pi * ξ^2 * subleadingTensorSquare (subleadingAngle b a)) : ℂ) = _
      unfold subleadingTensorTarget
      push_cast
      ring
    rw [he, subleadingPairing_smul, mul_assoc]
  have hApprox : subleadingPairing (subleadingApproximation c A ξ) u v =
      (E - ⟪W, U⟫_ℂ) / Complex.I + Complex.I / 2 * Q := by
    rw [← hElastic, ← hTensor]
    exact subleadingPairing_add (subleadingElasticFibreSeries K) (subleadingTensorFibre ξ) hu.1 hv.1
  have hResidual : D.subleadingResidual hξ u v =
      (F - E + (1/2 : ℂ) * Z) / Complex.I + Complex.I / 2 * (Z - Q) := by
    change (⟪subleadingRest v, G.U 1 (subleadingRest u)⟫_ℂ -
      ⟪subleadingRest v, subleadingRest u⟫_ℂ) / Complex.I - _ = _
    rw [← subleadingInjection_eq_rest hu hU, ← subleadingInjection_eq_rest hv hW,
      inner_subleadingInjection_of_symmetric hu hU, hApprox]
    change (F - ⟪W, U⟫_ℂ) / Complex.I - _ = _
    simp only [div_eq_mul_inv, Complex.inv_I]
    ring
  rw [← hW₁, ← hU₁, hResidual]
  calc
    _ ≤ ‖F - E + (1/2 : ℂ) * Z‖ / ‖Complex.I‖ +
        (‖Complex.I‖ / ‖(2 : ℂ)‖) * ‖Z - Q‖ := by
      simpa only [norm_div, norm_mul] using
        norm_add_le ((F - E + (1/2 : ℂ) * Z) / Complex.I) (Complex.I / 2 * (Z - Q))
    _ ≤ ξ^2 * (crossing ξ + R ξ / 2) * subleadingL1 W * subleadingL1 U := by
      norm_num only [Complex.norm_I, Complex.norm_ofNat, div_one]
      calc
        _ ≤ ξ^2 * crossing ξ * subleadingL1 W * subleadingL1 U +
            (1/2) * (ξ^2 * R ξ * subleadingL1 W * subleadingL1 U) :=
          add_le_add hCross' (mul_le_mul_of_nonneg_left hGram' (by norm_num))
        _ = _ := by ring

end SmoothMixedCollision
end QG.Scalar.Scattering
