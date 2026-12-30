import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGradient
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScalarWords
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScalarSpectrum

/-! A common integrable spectrum with eleven moments for the
observation and its spatial jets. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

open private decaySymbol decaySymbol_moment symbolOperator coordinates_joint_translate
  from QG.Scalar.Geometry.Flow.JointFields

theorem flight_frame_time_upper (B : StationaryEnergy c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) :
    ∃ C ≥ (0:ℝ), ∀ q ∈ K, ∀ {v : Amp}, SmoothEnergy v →
      ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
        (∀ x, radialAngularInverse d x = (flightFrameTimeValue B i (y q) v x : ℂ)) ∧
        (∀ a, derivWeight a d =ᵐ[volume] ⇑(flightFrameTimeGradient B i (y q) a (coordinates 2 v))) ∧
        Integrable (fun k => (1+‖k‖)^11 * ‖d k‖) ∧
        (∫ k, (1+‖k‖)^11 * ‖d k‖) ≤ C * xNorm 17 v := by
  let P (x : Space3) := symbolOperator (modulateSymbol (decaySymbol 15) x)
  let U (p : E × Space3) := flightFrameTimeGraph B i (DS.translate (-p.2) (y p.1)) ∘L P p.2
  have hp : ContDiff ℝ 13 P :=
    symbolOperator.contDiff.comp (modulateSymbol_contDiff 13 _
      (fun j hj => ⟨1,zero_le_one,decaySymbol_moment 15 j hj⟩))
  have hu : ContDiffOn ℝ 13 U (I ×ˢ univ) :=
    ((flight_frame_time_graph B hy hc i).of_le (by simp : (13:ℕ∞ω) ≤ ∞)).clm_comp
      (hp.comp contDiff_snd).contDiffOn
  obtain ⟨C,hC,words⟩ := flight_frame_time_scalar_words hI hK hKI U hu
  obtain ⟨D,hD,spectrum⟩ := flight_frame_time_scalar_spectrum
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro q hq v hv
  obtain ⟨hz,hs⟩ := hy q (hKI hq)
  have hf := flight_frame_time_value_smooth B hz hs hv i
  have he (x r : Space3) :
      scalarDerivativeBCF [] (by simp) (U (q,x) (coordinates 17 v)) r =
        flightFrameTimeValue B i (y q) v (r+x) := by
    have shift := flight_frame_time_value_shift B hz hv i x r
    unfold flightFrameTimeValue at *
    rw [coordinates_joint_translate 2 15 (hv 17) (-x),neg_neg] at shift
    exact shift
  obtain ⟨jets,prices⟩ := words q hq (coordinates 17 v) _ hf he
  obtain ⟨d,hm,hi,hd,hg,hJ,bound⟩ := spectrum
    (flightFrameTimeGraph B i (y q) (coordinates 2 v)) _ hf (fun _ => rfl) jets
    (mul_nonneg hC (norm_nonneg _)) prices
  refine ⟨d,hm,hi,hd,hg,hJ,bound.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm (hv 17)) (mul_nonneg hD hC)

end QG.Scalar.Fields
