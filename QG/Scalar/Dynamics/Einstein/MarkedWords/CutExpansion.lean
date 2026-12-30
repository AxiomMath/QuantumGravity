import QG.Scalar.Dynamics.Einstein.MarkedWords.CutImplementer
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardCompose
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardInverse
import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardPhase
import QG.Scalar.Dynamics.Einstein.MarkedWords.FreeCutTangent
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointFree

/-! `sp:II:dy:moving`. The leading unitary is fixed before the precision and the incident
column. The scalar action is retained in the norm comparison and cancels in the Weyl
intertwining relation. -/

noncomputable section
open Filter
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (tangentComp tangentInv)
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false
set_option maxHeartbeats 950000

variable {H : Hilbert} {S : Sectors H} {h : ℝ} {L : ℕ → ℝ}
    {U W : ℕ → Unitary H H} {R Q : ℕ → Tangent}

def CutExpansion (S : Sectors H) (h : ℝ) (L : ℕ → ℝ) (U : ℕ → Unitary H H)
    (R : ℕ → Tangent) : Prop :=
  let E := S.jointEnergy h 1
  ∃ V : ℕ → Unitary H H, (∀ n, ImplementsCut S (V n) (R n)) ∧
    (∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))) ∧
    (∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))) ∧
    ForwardExpansion E L U V

theorem CutExpansion.exact (hImpl : ∀ n, ImplementsCut S (U n) (R n))
    (hU : ∀ v, JointColumn (S.jointEnergy h 1) L v →
      JointColumn (S.jointEnergy h 1) L (fun n => U n (v n)))
    (hInv : ∀ v, JointColumn (S.jointEnergy h 1) L v →
      JointColumn (S.jointEnergy h 1) L (fun n => (U n).symm (v n)))
    (hL : Tendsto L atTop atTop) : CutExpansion S h L U R := by
  refine ⟨U,hImpl,hU,hInv,fun v hv a _ => ?_⟩
  refine ⟨fun n => v n - v n,hv.sub hv,?_⟩
  filter_upwards [hL.eventually_ge_atTop 0] with n hn
  simp only [sub_self,smul_zero,sub_zero,norm_zero]
  exact Real.rpow_nonneg hn _

theorem CutExpansion.trans (a : CutExpansion S h L U R) (b : CutExpansion S h L W Q)
    (hL : Tendsto L atTop atTop) :
    CutExpansion S h L (fun n => (U n).trans (W n)) (fun n => tangentComp (R n) (Q n)) := by
  obtain ⟨X,hX,forward,backward,f⟩ := a
  obtain ⟨Y,hY,forward',backward',g⟩ := b
  exact ⟨fun n => (X n).trans (Y n),fun n => (hX n).trans (hY n),
    fun v hv => forward' _ (forward v hv),fun v hv => backward _ (backward' v hv),
    f.trans g hL forward forward'⟩

theorem CutExpansion.symm (a : CutExpansion S h L U R) (hL : Tendsto L atTop atTop) :
    CutExpansion S h L (fun n => (U n).symm) (fun n => tangentInv (R n)) := by
  obtain ⟨V,hV,forward,backward,f⟩ := a
  exact ⟨fun n => (V n).symm,fun n => (hV n).symm,backward,forward,f.symm hL backward⟩

theorem CutExpansion.phase (a : CutExpansion S h L U R) {ω : ℕ → ℂ}
    (hω : ∀ n, ‖ω n‖ = 1) (he : ∀ n v, W n v = ω n • U n v) : CutExpansion S h L W R := by
  have hW : W = fun n => phasedCut (U n) (ω n) (hω n) := by
    funext n
    exact LinearIsometryEquiv.ext (he n)
  rw [hW]
  obtain ⟨V,hV,forward,backward,f⟩ := a
  refine ⟨fun n => phasedCut (V n) (ω n) (hω n),
    fun n => (hV n).phase (phasedCut_apply _ _ _),?_,?_,f.phase hω⟩
  · exact fun v hv => (forward v hv).smul zero_le_one (.of_forall fun n => (hω n).le)
  · intro v hv
    simp only [phasedCut_symm_apply]
    exact (backward v hv).smul zero_le_one
      (.of_forall fun n => (Complex.norm_conj _).trans_le (hω n).le)

/-- A polynomial graph bound suffices on the actual return. Each
interpolation order uses its own precision on the forward comparison. -/
theorem CutExpansion.joint (a : CutExpansion S h L U R) (hh : 0 < h)
    (hL : Tendsto L atTop atTop) {v : ℕ → H.E}
    (hv : JointColumn (S.jointEnergy h 1) L v)
    (hPoly : PolynomialColumn (S.jointEnergy h 1) L (fun n => U n (v n))) :
    JointColumn (S.jointEnergy h 1) L (fun n => U n (v n)) := by
  obtain ⟨V,_,forward,_,f⟩ := a
  apply jointColumn_of_rapid _ (S.joint_nonnegative hh zero_le_one) hL hPoly
  intro p hp
  obtain ⟨u,hu,hError⟩ := f v hv p hp
  exact ⟨_,(forward v hv).sub (inverse_scale_column hL hu),hError⟩

theorem freeCut_expansion {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop)
    (t : ℕ → ℝ) :
    CutExpansion S c.hbar L (fun n => responseFree x (t n))
      (fun n => freeCutTangent (t n)) := by
  refine CutExpansion.exact (fun n => freeCut_implements S hF (t n))
    (fun _ hv => hv.responseFree hF t) ?_ hL
  intro v hv
  simp only [responseFree_symm]
  exact hv.responseFree hF (fun n => -t n)

end QG.Scalar.Dynamics.Einstein
