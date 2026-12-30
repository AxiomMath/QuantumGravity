import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDerivative
import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment

/-! Adjoint transport of a screened test through an arbitrary real
time parametrization. The sole error is the normalized velocity
defect in the infrared amplitude norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {F : EinsteinFlow c}
  {K T l s r : ℝ} {x v : Amp} {t : ℝ → ℝ} {A : Cut}
  {V : In} {W : ℝ → FrameOp}

def flightFrameTimeRow (F : EinsteinFlow c) (x v : Amp)
    (A : Cut) (V : In) (W : ℝ → FrameOp) (t : ℝ) : (Slots) →L[ℝ] ℝ :=
  (flightFrameTimeForm F x v A t).comp ((W t).comp (V.restrictScalars ℝ))

theorem flight_frame_time_row {D : ℝ} (hA : ‖A‖ ≤ 1) (hw : ‖W s‖ ≤ D)
    (hv : AmpCore c v) (hb : CoreOperator c K (fun v => F.tangent x v s)) :
    ‖flightFrameTimeRow F x v A V W s‖ ≤ K * normAmp (toAmp c v) * D * ‖V‖ := by
  let a := ampLp (toAmp c (F.tangent x v s))
  have ha : ‖a‖ ≤ K * normAmp (toAmp c v) :=
    (ampLp_norm (hb.maps _ hv).2).trans_le (hb.bound _ hv)
  have hK := (norm_nonneg a).trans ha
  have hD := (norm_nonneg (W s)).trans hw
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖(⟪a,A (W s (V u))⟫_ℂ).im‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have hc : ‖A (W s (V u))‖ ≤ D * (‖V‖ * ‖u‖) :=
    (A.le_of_opNorm_le hA _).trans (by
      rw [one_mul]
      exact ((W s).le_of_opNorm_le hw _).trans (mul_le_mul_of_nonneg_left (V.le_opNorm _) hD))
  simpa only [mul_assoc] using mul_le_mul ha hc (norm_nonneg _) hK

theorem flight_frame_time_adjoint
    {z : ℝ → (Slots)} {z' G : Slots} {w : amplitudeSpace × amplitudeSpace}
    (hF : F.TangentInterval K x T) (hv : AmpCore c v)
    (hb : CoreOperator c K (fun v => F.tangent x v (t s)))
    (ht : |t s| < T) (ht' : HasDerivAt t r s) (hl : 1 ≤ l)
    (hA : ∀ u, let f := toAmp c (flightFrameRestore c l u)
      Amplitude f ∧ A u = ampLp f)
    (hW : DifferentiableAt ℝ W (t s))
    (hz : HasDerivAt z z' s)
    (hw : w = (W (t s) (V (z s)), deriv W (t s) (V (z s)) + W (t s) (-Complex.I • V G))) :
    let y := F.flow x (t s)
    let d := flightFrameRestore c l w.2 -
      vectorField (F.gradient.linearization y (flightFrameRestore c l w.1))
    let f := flightFrameTimeRow F x v A V W
    Amplitude (toAmp c d) →
      ∃ e : ℝ, |e| ≤ K * normAmp (toAmp c v) * normAmp (toAmp c d) ∧
        HasDerivAt (fun b => f (t b) (z b))
          (f (t s) (z' + r • (Complex.I • G)) + r * e) s := by
  intro y d f hd
  let a := ampLp (toAmp c (F.tangent x v (t s)))
  have ha : ‖a‖ ≤ K * normAmp (toAmp c v) :=
    (ampLp_norm (hb.maps _ hv).2).trans_le (hb.bound _ hv)
  refine ⟨(⟪a,ampLp (toAmp c d)⟫_ℂ).im,(Complex.abs_im_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul ha (ampLp_norm hd).le (norm_nonneg _)
      ((norm_nonneg _).trans ha))),?_⟩
  have hu : HasDerivAt (fun b => W (t b) (V (z b)))
      (r • w.2 + W (t s) (V (z' + r • (Complex.I • G)))) s := by
    have hV : HasDerivAt (fun b => V (z b)) (V z') s :=
      (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hz
    have hdW : HasDerivAt W (deriv W (t s)) (t s) :=
      DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := FrameOp) (f := W) (x := t s) hW
    have hCW : HasDerivAt (fun b => W (t b)) (r • deriv W (t s)) s :=
      HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (F := FrameOp)
        (g₁ := W) (g₁' := deriv W (t s)) (h := t) s hdW ht'
    have hD := hCW.clm_apply hV
    convert hD using 1
    have hn : -Complex.I • V G = -(Complex.I • V G) := neg_smul Complex.I (V G)
    rw [hw,hn,map_neg]
    simp only [smul_apply,map_add,V.map_smul_of_tower r,map_smul,smul_add,smul_neg]
    abel
  have h := flight_frame_time_derivative hF hv ht ht' hl hA hu
  have hpos : w.1 = W (t s) (V (z s)) := (congrArg Prod.fst hw)
  dsimp only [d]
  rw [hpos]
  exact h

end QG.Scalar.Fields
