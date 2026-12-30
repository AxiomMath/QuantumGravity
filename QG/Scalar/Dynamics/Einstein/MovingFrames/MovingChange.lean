import QG.Scalar.Dynamics.Einstein.MovingFrames.ChangeFactors
import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingPlacement
import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreJet
import QG.Scalar.Dynamics.Einstein.MovingFrames.SmallCentre
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickMotion

/-! `sp:II:dy:ideal`. Remove the common scalar exactly on each moving cut. Only the inner
rotation requires a local comparison. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem ScaleMoving.of_phase {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U V : ℕ → ℝ → Unitary H H} (h : ScaleMoving E s U)
    (he : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0:ℝ), ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ v, V n t v = z • U n t v) : ScaleMoving E s V := by
  let P := fun n t => (V n t).trans (U n t).symm
  have hP : ScaleMoving E s P := by
    apply ScaleMoving.phase
    filter_upwards [he] with n hn
    filter_upwards [hn] with t ht
    obtain ⟨z,hz,hzv⟩ := ht
    exact ⟨z,hz,fun v => by simp only [P,LinearIsometryEquiv.trans_apply,hzv,
      map_smul,LinearIsometryEquiv.symm_apply_apply]⟩
  apply (hP.trans h).congr
  refine .of_forall fun n => .of_forall fun t => ?_
  ext v
  exact (U n t).apply_symm_apply _

variable {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {A : Shear c} {B : WhiteBasis} {s : ResponseScale} {y p : ℕ → ℝ → Amp}
    {U V : Unitary x.H x.H}

/-- Inner two-colour rotation between the displaced post-shear centre
and the displaced particle centre. -/
def responseInner (A : Shear c) (S : Sectors x.H) (U : Unitary x.H x.H)
    (l : ℝ) (y p : Amp) : Unitary x.H x.H :=
  let g := scaleKickCentre A l (toAmp c y)
  ((scaleDisplacement S l g).trans U).trans (scaleDisplacement S l (toAmp c p)).symm

theorem response_moving_change (w : Field x)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (hB : Canonical.FactorBounds f)
    {J₀ : ℝ} (hJ : 0 < J₀) (hLow : NewtonLowSquare f S J₀)
    (hReg : f.regular = U.trans V)
    (hy : ScaleLabelJet s.L (fun n t => toAmp c (y n t)))
    (hSmall : ∀ j, Tendsto (fun n =>
      normAmp (weightAmp (labelWeight j) (toAmp c (y n 0)))) atTop (𝓝 0))
    (hIn : ScaleMoving x.F.energy s
      (fun n t => responseInner A S U (s.L n) (y n t) (p n t)))
    (hOut : let D := fun n t => scaleDisplacement S (s.L n) (toAmp c (p n t))
      ScaleMoving x.F.energy s (fun n t => ((D n t).trans V).trans (D n t).symm)) :
    ScaleMoving x.F.energy s
      (fun n t => responseChange w f S (s.L n) (y n t) (p n t)) := by
  have hKick := hy.kick A S B (-1/c.hbar)
  rw [← hF] at hKick
  have hPlaced := (hy.centre s.large A).newton w hF hB hJ hLow
    (hy.1.kick_small s.large hSmall A)
  apply (((hKick.trans hPlaced).trans hIn).trans hOut).of_phase
  filter_upwards [hy.valid,s.large.eventually_gt_atTop 0] with n hn hl
  filter_upwards [hn] with t ht
  obtain ⟨z,hz,hExact⟩ := response_change_factors w h hx hF hl ht (p n t)
  refine ⟨z,hz,fun v => ?_⟩
  rw [hExact]
  simp only [responseInner,regularChange,newtonRegularFrame,hReg,scaleDisplacement,
    fittedDisplacement_eq_soft S one_ne_zero,scaleKickForm,scaleKickCentre,dite_eq_left hl,
    LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Fields
