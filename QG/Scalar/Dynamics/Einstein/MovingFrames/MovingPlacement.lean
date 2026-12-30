import QG.Scalar.Dynamics.Einstein.MovingFrames.LabelPlaced
import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedLines
import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedPolynomial
import QG.Scalar.Dynamics.Einstein.MovingFrames.PlacementCaps
import QG.Scalar.Dynamics.Einstein.MovingFrames.ConjugateDefect
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMoving

/-! `sp:II:dy:medium`. Both orientations of a placement have the required first and second
variations at the incident energy scale. The two differentiated displacements spend the
price of one defect. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {s : ResponseScale}
    {g : ℕ → ℝ → Amp} {U : Unitary x.H x.H}

private theorem placed_motion (w : Field x) (hF : x.F = S.fock c.hbar)
    (hg : ScaleLabelJet s.L g)
    (hU : let D := fun n => scaleDisplacement S (s.L n) (g n 0)
      ∀ {p v}, ScaleColumn x.F.energy s p v →
        ScaleColumn x.F.energy s ((s.L * s.L)⁻¹ * p)
          (fun n => (D n).symm (U (D n (v n))) - v n)) :
    let D := fun n t => scaleDisplacement S (s.L n) (g n t)
    ScaleMotion x.F.energy s (fun n t => unitaryOp (((D n t).trans U).trans (D n t).symm)) := by
  intro D
  have hValid := hg.valid
  obtain ⟨hBase,d,e,r,hd,he,hr⟩ := hg
  let V := fun n (t : ℝ) => ((S.displacement (t^3 • (s.L n • r n t))).trans
    (S.displacement (t^2 • (s.L n • e n)))).trans (S.displacement (t • (s.L n • d n)))
  have hRest : ∀ᶠ n in atTop, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (r n t) ∧
      Amplitude (weightAmp (labelWeight 1) (r n t)) ∧
      normAmp (weightAmp (labelWeight 1) (r n t)) ≤ M := by
    filter_upwards [hr] with n hn
    obtain ⟨M,hM,hBound⟩ := hn.2 1
    exact ⟨M,hM,(hn.1.and hBound).mono fun _ ht => ⟨ht.1.1,ht.1.2.1 1,ht.2⟩⟩
  obtain ⟨hV,hInv⟩ := scale_displaced_lines w hF hd he hRest
  let T := fun n => unitaryOp (((D n 0).trans U).trans (D n 0).symm) - 1
  apply (scale_motion_of_conjugation hInv hV (U := T) (fun {_ _} hv => hU hv)).congr
  filter_upwards [hValid,hBase.valid,hd.valid,he.valid,hr] with n hG h₀ h₁ h₂ h₃
  filter_upwards [hG,h₃.1] with t ht ht'
  apply ContinuousLinearMap.ext
  intro u
  change u + (V n t).symm ((D n 0).symm (U (D n 0 (V n t u))) - V n t u) =
    (D n t).symm (U (D n t u))
  have hEq : (D n t).symm (U (D n t u)) =
      (V n t).symm ((D n 0).symm (U (D n 0 (V n t u)))) :=
    displaced_polynomial S U _ t h₀.1 ht h₁.1 h₂.1 ht'.1 ht'.2.2 u
  rw [hEq,map_sub,LinearIsometryEquiv.symm_apply_apply,add_comm,sub_add_cancel]

theorem ScaleLabelJet.placed (hg : ScaleLabelJet s.L g) (w : Field x)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ V ∈ [U,U.symm], let D := fun n => scaleDisplacement S (s.L n) (g n 0)
      ∀ {p v}, ScaleColumn x.F.energy s p v →
        ScaleColumn x.F.energy s ((s.L * s.L)⁻¹ * p)
          (fun n => (D n).symm (V (D n (v n))) - v n)) :
    let D := fun n t => scaleDisplacement S (s.L n) (g n t)
    ScaleMoving x.F.energy s (fun n t => ((D n t).trans U).trans (D n t).symm) := by
  intro D
  refine ⟨fun _ _ => 1,fun _ _ => norm_one,?_,?_⟩
  · simp only [one_smul]
    exact placed_motion (U := U) w hF hg (hU U (by simp))
  · simp only [map_one,one_smul,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.symm_symm]
    exact placed_motion (U := U.symm) w hF hg (hU U.symm (by simp))

theorem ScaleLabelJet.newton (hg : ScaleLabelJet s.L g) (w : Field x)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (h : Canonical.FactorBounds f)
    {J₀ : ℝ} (hJ : 0 < J₀) (hLow : NewtonLowSquare f S J₀)
    (hSmall : ∀ j, Tendsto (fun n => normAmp (weightAmp (labelWeight j) (g n 0))) atTop (𝓝 0)) :
    let D := fun n t => scaleDisplacement S (s.L n) (g n t)
    ScaleMoving x.F.energy s (fun n t =>
      ((D n t).trans (newtonPlacement f)).trans (D n t).symm) := by
  apply hg.placed w hF
  intro V hV D p v hv
  obtain ⟨hControl,hFix⟩ := newton_placement_caps hF h hJ hLow V hV
  exact hg.1.placed S hF V hControl (Real.sqrt_pos.mpr (half_pos hJ)) hFix hSmall hv

end QG.Scalar.Fields
