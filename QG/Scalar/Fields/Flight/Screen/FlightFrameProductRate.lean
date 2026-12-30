import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! Time derivative of the ordered sequence of inverse adjustments. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

private theorem frame_inverse_differentiable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] {t : ℝ} {A : ℝ → E} (hA : DifferentiableAt ℝ A t) :
    DifferentiableAt ℝ (fun s => NormedSpace.exp (-A s)) t :=
  (NormedSpace.exp_analytic (𝕂 := ℝ) (-A t)).differentiableAt.comp t hA.neg

private theorem frame_inverse_insert {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    [CompleteSpace E] {t : ℝ} {A B C : ℝ → E} (J : E)
    (hA : DifferentiableAt ℝ A t) (hB : DifferentiableAt ℝ B t) (hC : DifferentiableAt ℝ C t) :
    DifferentiableAt ℝ (fun s => A s * NormedSpace.exp
      (-((1/4 : ℝ) • ((B s + C s) + J * ((B s + C s) * J))))) t := by
  have hSum := hB.add hC
  have hJ : DifferentiableAt ℝ (fun _ : ℝ => J) t := differentiableAt_const _
  exact hA.mul (frame_inverse_differentiable
    ((hSum.add (hJ.mul (hSum.mul hJ))).const_smul (1/4 : ℝ)))

theorem flight_frame_product_rate {t : ℝ} {Y : ℝ → FrameOp} (hY : DifferentiableAt ℝ Y t)
    (p : List (ℝ → Factor)) (hp : ∀ q ∈ p,
      DifferentiableAt ℝ (fun s => (q s).1) t ∧ DifferentiableAt ℝ (fun s => (q s).2) t) :
    let P := fun s => flightFrameInverse (Y s) (p.map (fun q => q s))
    HasDerivAt P (deriv P t) t := by
  intro P
  refine DifferentiableAt.hasDerivAt (F := FrameOp) (f := P) (x := t) ?_
  dsimp only [P]
  clear P
  induction p with
  | nil =>
    simp only [List.map_nil,flightFrameInverse]
    exact frame_inverse_differentiable (E := FrameOp) (A := Y) hY
  | cons q p ih =>
    obtain ⟨hq,hq'⟩ := hp q (List.mem_cons_self ..)
    let J := ContinuousLinearMap.lsmul ℝ ℂ (E := amplitudeSpace) Complex.I
    simp only [List.map_cons,flightFrameInverse]
    exact frame_inverse_insert (E := FrameOp)
      (A := fun s => flightFrameInverse (Y s) (p.map (fun q => q s)))
      (B := fun s => (q s).1) (C := fun s => (q s).2) J
      (ih (fun g hg => hp g (List.mem_cons_of_mem q hg))) hq hq'

end QG.Scalar.Fields
