import QG.Scalar.Laboratory.Communication.Probes.LegWave
import QG.Scalar.Laboratory.Communication.Probes.PlaneWave

/-! Contract one variable in each quadratic term. The internal
leg uses the projected component at the opposite momentum. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private riesz_apply from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit
open private planes_frame planes_add_smul_left planes_add_smul_right
  from QG.Scalar.Laboratory.Communication.Probes.ProbePlane

variable {P : WickForm} {L : Spins 3 → MomentumPair → ℂ}

theorem Represents.contract (h : Represents P L) (a b : Amp) (z : ℂ) :
    let F := frameRep (shift a) + z • frameRep (shift b)
    double P a b z = planes L F (planeLeg L F) := by
  intro F
  let u := shift a
  let v := shift b
  let r := leg P u
  let s := leg P v
  have hU := (frameRep_real u).1
  have hV := (frameRep_real v).1
  have hR := (frameRep_real r).1
  have hS := (frameRep_real s).1
  have he : planeLeg L F =ᵐ[volume] frameRep r + z • frameRep s := by
    refine (planeLeg_add_smul h.1 hU hV z).trans ?_
    filter_upwards [h.leg_frame u, h.leg_frame v] with k hu hv
    exact congrArg₂ (· + ·) hu.symm (congrArg (z • ·) hv.symm)
  have hPair (x y : realFrameSpace) :
      planes L (frameRep x) (frameRep y) = (⟪leg P x, y⟫_ℝ : ℂ) := by
    rw [planes_frame h, show ⟪leg P x, y⟫_ℝ = P.B x y from riesz_apply (P.B x) y]
  rw [planes_congr L EventuallyEq.rfl he, planes_add_smul_left h.1 hU hV
    (amplitude_add hR (amplitude_smul z hS)) z, planes_add_smul_right h.1 hU hR hS z,
    planes_add_smul_right h.1 hV hR hS z, hPair, hPair, hPair, hPair,
    show ⟪leg P v, r⟫_ℝ = ⟪leg P u, s⟫_ℝ from real_inner_comm _ _]
  dsimp only [double, r, s, u, v]
  ring

theorem Represents.two {f g : Amp} (h : Represents P L) (hf : Amplitude f) (hg : Amplitude g) :
    wickContraction P f g = planes L (polarShift f g) (planeLeg L (polarShift f g)) := by
  rw [wickContraction, h.contract, planeLeg_congr L (polarShift_eq hf hg)]
  exact planes_congr L (polarShift_eq hf hg) EventuallyEq.rfl

end QG.Scalar.Measurements.Laboratory.ProbeTerm
