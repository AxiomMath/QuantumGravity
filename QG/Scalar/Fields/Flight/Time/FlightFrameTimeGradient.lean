import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGraph
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAngularShift
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeNegativePrice
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOrbitPrice

/-! Negative Sobolev bounds for both free and constrained gradients.
Translate the background oppositely to the input before differentiating
the operator in the uniform norm. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

open private decaySymbol decaySymbol_moment decaySymbol_apply
  symbolOperator symbolMul_ae from QG.Scalar.Geometry.Flow.JointFields

def flightFrameTimeGradient (B : StationaryEnergy c) (i : Slot) (z : Amp) (a : Axis) :
    Phase →L[ℝ] FourierLp :=
  angularFourierL2 ∘L scalarDerivativeL2 [a] (by simp) (by simp) ∘L flightFrameTimeGraph B i z

private def timeGradient_weight (u : FourierSymbol) : FourierLp →L[ℝ] FourierLp :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component => FourierLp) sc ∘L
    symbolOperator u ∘L ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ FourierLp)

private theorem timeGradient_weight_ae (u : FourierSymbol) (g : FourierLp) :
    ⇑(timeGradient_weight u g) =ᵐ[volume] fun k => u k * g k :=
  symbolMul_ae u (fun _ => g) sc

theorem flight_frame_time_gradient_price (B : StationaryEnergy c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) (a : Axis) (j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ {v : Amp}, AmpCore c v →
      ∃ g : FourierLp, (⇑g =ᵐ[volume] fun k =>
        (((bracket k)^(2*(j+4)+2))⁻¹ : ℝ) *
          flightFrameTimeGradient B i (y q) a (coordinates 2 v) k) ∧
        ‖g‖ ≤ C * normAmp (weightedAmp (toAmp c v) (fun k => (bracket k)⁻¹ ^ (j+1))) := by
  let N := 2*(j+4)
  let w := decaySymbol (N+2)
  let L := fun q => timeGradient_weight w ∘L flightFrameTimeGradient B i (y q) a
  let T := fun p : E × Space3 => modulateSymbol w (-p.2)
  let R := fun p : E × Space3 =>
    flightFrameTimeGradient B i (DS.translate (-p.2) (y p.1)) a
  let U := fun p => timeGradient_weight (T p) ∘L R p
  have hT : ContDiff ℝ N T :=
    (modulateSymbol_contDiff N w (fun l hl =>
      ⟨1,zero_le_one,decaySymbol_moment _ _ hl⟩)).comp contDiff_snd.neg
  have hU : ContDiffOn ℝ N U (I ×ˢ univ) := by
    have hR : ContDiffOn ℝ N R (I ×ˢ univ) :=
      contDiffOn_const.clm_comp (contDiffOn_const.clm_comp
        ((flight_frame_time_graph B hy hc i).of_le (by simp : (N:ℕ∞ω) ≤ ∞)))
    have hW : ContDiff ℝ N (fun p => timeGradient_weight (T p)) :=
      contDiff_const.clm_comp ((symbolOperator.contDiff.comp hT).clm_comp contDiff_const)
    exact hW.contDiffOn.clm_comp hR
  have he (q : E) (hq : q ∈ K) (v : Amp) (hv : SmoothEnergy v) (x : Space3) :
      L q (coordinates 2 (DS.translate x v)) = U (q,x) (coordinates 2 v) := by
    let P := fun z v => flightFrameTimeGraph B i z (coordinates 2 v)
    let D := scalarDerivativeL2 [a] (by simp) (by simp)
    let f := D (P (DS.translate (-x) (y q)) v)
    have eq : D (P (y q) (DS.translate x v)) = realL2Shift (-x) f :=
      flight_frame_time_scalar_shift B (hy _ (hKI hq)).1 hv i a x
    change timeGradient_weight w (angularFourierL2 (D (P (y q) (DS.translate x v)))) =
      timeGradient_weight (modulateSymbol w (-x)) (angularFourierL2 f)
    rw [eq]
    apply Lp.ext
    filter_upwards [timeGradient_weight_ae w (angularFourierL2 (realL2Shift (-x) f)),
        flight_frame_time_angular_shift (-x) f,
        timeGradient_weight_ae (modulateSymbol w (-x)) (angularFourierL2 f)]
      with k h₁ h₂ h₃
    rw [h₁,h₂,h₃,modulateSymbol_apply,mul_assoc,mul_left_comm]
  obtain ⟨C,hC,words⟩ := flight_frame_time_orbit_price hK L U
    (fun q hq => hU.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨hKI hq,mem_univ _⟩)) he
  obtain ⟨D,hD,price⟩ := flight_frame_time_negative_price c j
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro q hq v hv
  exact ⟨L q (coordinates 2 v),timeGradient_weight_ae w _,price _ hC (words q hq) hv⟩

end QG.Scalar.Fields
