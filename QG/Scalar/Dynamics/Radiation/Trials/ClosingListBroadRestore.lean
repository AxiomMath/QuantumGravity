import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointEvolution
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardPhase

/-! The phased vacuum expansion from the two-date joint flow. -/

noncomputable section

open Filter Set
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein

set_option autoImplicit false

/-- The endpoint flow supplies both directions of joint transport, with the
same fitted tangent after multiplication by unit scalar phases. -/
theorem BroadJointFlow.vacuum {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ → ℝ}
    {t κ : ℝ} {A : ℕ → ℝ → Module.End ℂ (movingEnergyCore (S.jointEnergy c.hbar 1))}
    {V : ℕ → ℝ → ℝ → Unitary x.H x.H} {U : ℕ → Unitary x.H x.H}
    (h : BroadJointFlow (S.jointEnergy c.hbar 1) L t κ A V)
    (hT : FittedTangentAt S (fun n => V n 0 t) atTop)
    (hF : ForwardExpansion (S.jointEnergy c.hbar 1) L U (fun n => V n 0 t))
    {ω : ℕ → ℂ} (hω : ∀ n, ‖ω n‖ = 1) :
    BroadVacuum x S L (fun n => phasedCut (U n) (ω n) (hω n)) := by
  refine ⟨fun n => phasedCut (V n 0 t) (ω n) (hω n), ?_, ?_, ?_, hF.phase hω⟩
  · obtain ⟨T,F,B,hSym,hInv,hBound,hWeyl⟩ := hT
    refine ⟨T,F,B,hSym,hInv,hBound,?_⟩
    filter_upwards [hWeyl] with n hn
    intro f g hf hg hfg v
    rw [phasedCut_apply, phasedCut_apply, map_smul, hn hf hg hfg v]
  · intro v hv
    have hForward := h.columns (fun _ => 0) (fun _ => t)
      (fun _ => left_mem_uIcc) (fun _ => right_mem_uIcc) v hv
    simpa only [phasedCut_apply] using hForward.smul (q := ω) zero_le_one
      (Eventually.of_forall fun n => (hω n).le)
  · intro v hv
    have hBack := h.columns (fun _ => t) (fun _ => 0)
      (fun _ => right_mem_uIcc) (fun _ => left_mem_uIcc) v hv
    have hInverse : JointColumn (S.jointEnergy c.hbar 1) L (fun n => (V n 0 t).symm (v n)) := by
      intro m ξ hξ
      obtain ⟨C,hC,hGraph⟩ := hBack m ξ hξ
      refine ⟨C,hC,?_⟩
      filter_upwards [hGraph, h.orbit] with n hGraph hn
      have hEq : V n t 0 (v n) = (V n 0 t).symm (v n) := by
        apply (V n 0 t).injective
        rw [LinearIsometryEquiv.apply_symm_apply, hn.2.1 t 0 t, hn.1 t]
      rwa [← hEq]
    simpa only [phasedCut_symm_apply] using hInverse.smul (q := fun n => conj (ω n)) zero_le_one
      (Eventually.of_forall fun n => (Complex.norm_conj _).trans_le (hω n).le)

end QG.Scalar.Dynamics.Radiation
