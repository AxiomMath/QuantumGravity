import QG.Scalar.Dynamics.Einstein.Opening.StagePlacement
import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingPlacement
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClock

/-! `sp:II:dy:medium`. The outer word is tested on the joint energy and stage-dependent
square cap in particle coordinates. The same threshold works for both directions and all
annuli. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {W : Canonical.RadialDelay.Windows}
    {U : Unitary x.H x.H}

private theorem outer_placed_column (hF : x.F = S.fock c.hbar)
    (hU : GraphControl x.F.energy U) (h : PowerPlacementFix x W U) :
    ∃ ε > (0:ℝ), ∀ (s : ResponseScale) (M : ℕ → ℝ) (p : ℕ → Amp),
      ResponseSoftPoint c W.stage ε M s p →
      let D := fun n => scaleDisplacement S (s.L n) (toAmp c (p n))
      ∀ {a v}, ScaleColumn x.F.energy s a v →
        ScaleColumn x.F.energy s ((s.L * s.L)⁻¹ * a)
          (fun n => (D n).symm (U (D n (v n))) - v n) := by
  obtain ⟨ε,hε,hRapid⟩ := h.rapid_stage S hF
  refine ⟨ε,hε,?_⟩
  intro s M p hp D a v hv
  have hGraph := movingPlacement_reached_graph_at S hF U hU M
    (fun l y => xNorm 1 y ^ 2 * (1 + (W.stage (l^5) : ℝ)) ≤ ε) (hRapid M)
  refine scale_placed_defect_of_graph (D := D) (U := U) ?_ hv
  intro j
  obtain ⟨k,_,hBound⟩ := hGraph j 2
  refine ⟨k,?_⟩
  filter_upwards [s.large.eventually hBound,hp,s.band,s.large.eventually_ge_atTop 1]
    with n hn hY hR hL u B hu hTop
  have hRange := hR.2.trans (Real.rpow_le_rpow_of_exponent_le hL
    (show (2/3:ℝ) ≤ 9/10 by norm_num))
  exact (hn hY.1 hY.2.1 hY.2.2.1 hY.2.2.2 hR.1 hRange hu hTop).1

theorem response_outer_motion (w : Field x) (hF : x.F = S.fock c.hbar)
    (hU : GraphControl x.F.energy U) (hU' : GraphControl x.F.energy U.symm)
    (h : PowerPlacementFix x W U) :
    ∃ ε > (0:ℝ), ∀ (s : ResponseScale) (M : ℕ → ℝ) (p : ℕ → ℝ → Amp),
      ResponseSoftPoint c W.stage ε M s (fun n => p n 0) →
      ScaleLabelJet s.L (fun n t => toAmp c (p n t)) →
      let D := fun n t => scaleDisplacement S (s.L n) (toAmp c (p n t))
      ScaleMoving x.F.energy s (fun n t => ((D n t).trans U).trans (D n t).symm) := by
  obtain ⟨ε,hε,hOut⟩ := outer_placed_column hF hU h
  obtain ⟨δ,hδ,hInv⟩ := outer_placed_column hF hU' h.symm
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro s M p hp hj
  apply hj.placed w hF
  intro V hV
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hV
  rcases hV with rfl | rfl
  · exact hOut s M _ (hp.mono (min_le_left ..))
  · exact hInv s M _ (hp.mono (min_le_right ..))

end QG.Scalar.Fields
