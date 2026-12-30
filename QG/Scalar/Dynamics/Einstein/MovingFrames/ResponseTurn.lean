import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingPlacement
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleBridge

/-! Moving scale estimates for signed turns between displaced labels. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

variable {c : Constants}

/-- The motion of a turn after displacing by its incoming and outgoing labels. -/
def ResponseTurn (x : Realized c) (S : Sectors x.H) (U : Unitary x.H x.H)
    (L : ℕ → ℝ) (a g : ℕ → ℝ → Amp) : Prop :=
  ∀ (R : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hR : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ L n ^ (2/3 : ℝ)),
    ScaleMoving x.F.energy ⟨L,R,hL,hR⟩
      (fun n t => ((scaleDisplacement S (L n) (a n t)).trans U).trans
        (scaleDisplacement S (L n) (g n t)).symm)

variable {x : Realized c} {S : Sectors x.H} {U V : Unitary x.H x.H}
    {L : ℕ → ℝ} {a g d a' g' : ℕ → ℝ → Amp}

theorem ResponseTurn.trans (h₁ : ResponseTurn x S U L a g) (h₂ : ResponseTurn x S V L g d) :
    ResponseTurn x S (U.trans V) L a d := by
  intro R hL hR
  apply ((h₁ R hL hR).trans (h₂ R hL hR)).congr
  refine .of_forall fun n => .of_forall fun t => ?_
  ext v
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]

theorem ResponseTurn.inverse (h : ResponseTurn x S U L a g) :
    ResponseTurn x S U.symm L g a := by
  intro R hL hR
  apply (h R hL hR).inverse.congr
  refine .of_forall fun n => .of_forall fun t => ?_
  ext v
  simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply]

theorem ResponseTurn.congr (h : ResponseTurn x S U L a g)
    (hValid : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (a n t) ∧ Amplitude (g n t))
    (ha : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), a n t =ᵐ[volume] a' n t)
    (hg : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0 : ℝ), g n t =ᵐ[volume] g' n t) :
    ResponseTurn x S U L a' g' := by
  intro R hL hR
  apply (h R hL hR).congr
  filter_upwards [hValid, ha, hg] with n hv ha hg
  filter_upwards [hv, ha, hg] with t hv ha hg
  have ha' := (amplitude_congr ha).mp hv.1
  have hg' := (amplitude_congr hg).mp hv.2
  have hIn := S.displacement_congr (line_valid hv.1 (L n)) (line_valid ha' (L n))
    (ha.const_smul (L n))
  have hOut := S.displacement_congr (line_valid hv.2 (L n)) (line_valid hg' (L n))
    (hg.const_smul (L n))
  simp only [scaleDisplacement, hIn, hOut]

end QG.Scalar.Fields
