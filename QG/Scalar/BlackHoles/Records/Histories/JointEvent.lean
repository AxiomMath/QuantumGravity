import QG.Canonical.BlackHoles.Powered
import QG.Scalar.BlackHoles.Records.Histories.Events
import QG.Scalar.BlackHoles.Records.Histories.Smoothing
import QG.Scalar.BlackHoles.Records.Outgoing.Controls

/-! One uniform finite draw, with the same preselected window on every run of a route. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.RecordTape Witness Recognition
open ScalarModel.BH.Driven (Mesh)
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}
open ScalarModel.BH.Driven (Draw Smooth probabilityOf wordCost)
open Canonical.MaterialDomain

theorem draw_nonempty {s : ℕ} (t : Driven.Schedule F d R s) : Nonempty (Draw t) := by
  obtain ⟨_,_,hl,_⟩ := t.layers
  exact ⟨fun _ => (fun _ _ => ⟨0,(Nat.zero_le _).trans_lt hl⟩,0)⟩

def refinement (K : ℝ) (hK : 1 < K) (control : Controls) (margin : ℕ → ℝ)
    (hm : ∀ j ≥ 2, 0 < margin j) : Refinement where
  bound := K
  large := hK
  delayDensity := control.debitReturn
  delayUnit := by
    obtain ⟨hs,hp,hi,ht⟩ := control.debit.2
    refine ⟨hs,hp,hi,fun t h => ?_⟩
    have hv := ht h
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  margin := margin
  positive := hm

theorem delayKernel_unit (U : Refinement) {R : ℝ} (hR : 0 < R) :
    smoothDensity (Canonical.AppliedControls.delayKernel U.delayDensity R) 0 (R^(5/2:ℝ)) := by
  have hs := smoothDensity_scaled U.delayUnit (Real.rpow_pos_of_pos hR (5/2))
  rw [zero_mul,one_mul] at hs
  exact hs

variable (Q₂ : JointPlans M A h d ε C δ)
variable (make : ∀ i, ∀ z : (Q₂ i).Settings, Run (Q₂ i) z)
variable (profile : ℝ → Canonical.BH.Late.Profile F) (product : Canonical.MovingProduct.Product M)

theorem joint_request (U : Refinement)
    (uniform : ∀ i, (Q₂ i).uniform U)
    (cost : ∀ i, (wordCost (Q₂ i).timing:ℝ) ≤ R^(4+ε)/2)
    (build : ∀ i, ∀ z : (Q₂ i).Settings, Nonempty (Run (Q₂ i) z)) :
    oneRequest Q₂ ε U := by
  let : ∀ i, Nonempty (Q₂ i).Settings := fun i => draw_nonempty (Q₂ i).timing
  refine ⟨uniform,Fintype.card_pos,?_,build⟩
  rw [Fintype.sum_bool]
  linarith [cost true,cost false]

/-- The event supplied by a pulse can depend on its whole draw, including
all loss tolerances and failure flags. The events share one probability budget. -/
theorem joint_success {ξ γ : ℝ} {U : Refinement} {k n : ℕ} {rule : Canonical.Admission.Rule x}
    (grants : ∀ i z, grantedRun (make i z) rule k n γ)
    (request : oneRequest Q₂ ε U) (good : ∀ i, (Q₂ i).Settings → Prop)
    (bound : Bool → ℝ)
    (budget : (∑ i, bound i) ≤ ε)
    (small : ∀ i, probabilityOf (fun z => ¬ good i z) ≤ bound i)
    (runs : ∀ i z, good i z →
      let V := make i z
      V.peaks U k ∧ V.success ε ξ γ ∧
        extra V profile (routeSmooth (Q₂ i).route) ε γ ∧ V.productAdmission product) :
    simultaneous rule n profile product Q₂ ε ξ γ U k := by
  let : ∀ i, Nonempty (Q₂ i).Settings := fun i => draw_nonempty (Q₂ i).timing
  have hfail (i : Bool) : probabilityOf (fun z : Settings Q₂ => ¬ good i (z i)) ≤ bound i :=
    (probabilityOf_bool_settings (S := fun j => (Q₂ j).Settings) i
      (fun z => ¬ good i z)).trans_le (small i)
  have hl := probabilityOf_forall_fintype_lower
    (fun i (z : Settings Q₂) => good i (z i)) bound hfail budget
  exact ⟨request,fun i => routeSmooth (Q₂ i).route,make,grants,
    hl.trans (probabilityOf_mono (fun z hz i => runs i (z i) (hz i)))⟩

end QG.Scalar.Records
