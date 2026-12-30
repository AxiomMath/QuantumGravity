import QG.Scalar.Integration.Shapes.RegisteredShapeRawSeed
import QG.Scalar.Integration.Shapes.RegisteredShapeRawMoving
import QG.Scalar.Integration.Shapes.RegisteredShapeFrameAction

/-! At one original orientation, join the flown old wave to the
selected new leg and restore the coherently placed field. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Witness (pairWith pairNorm)
open Canonical.BH.IdleLaw (RecoilSpace)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes)
open QG.Scalar.Microscopic.PhysicalOpeningContinuation (axes_stronglyMeasurable join_continuous)
open private op_le_apply free_le restore_le lifted_action pair_aestronglyMeasurable
  forward_continuous restore_continuous from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H)
    (Z : Op x.H) (z : ScalarModel.BH.IdleLaw.Slot) (a : PartnerFrame.Signs)
    (l : Option D.Index) (j : Fin n)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)
local notation "W" => physicalHistoryAxes P

local instance : IsProbabilityMeasure L.μ := L.uniform.1

/-- The new leg at age u, including the signed entrance and both turns. -/
def rawNew (g : Mat3) (u : ℝ) : x.H.E :=
  (W).rotate g a (rawMoving T exit z (u - opens s) l (PartnerEntry.seed A T g a (ket j)))

/-- The operator seen by one old component at a frame, age and centre.
Z is the chosen slot placement, common to all orientations. -/
def rawKernel (q : Mat3 × Four) : Op x.H :=
  let b := q.2.1 - opens s
  let r := rawNew A T exit z a l j q.1 q.2.1
  (restore x 0 q.2.2).comp (Z.comp (((J).mix b).comp
    ((pairWith (J).joint r).comp (x.F.free (c.length * q.2.1)))))

private theorem rawKernel_measurable (u : RecoilSpace x.H) :
    AEStronglyMeasurable (fun q : Mat3 × Four => rawKernel A T exit Z z a l j q (u q.2)) ν := by
  let b (q : Mat3 × Four) := q.2.1 - opens s
  have hb : Measurable b := measurable_snd.fst.sub measurable_const
  have old : AEStronglyMeasurable (fun q : Mat3 × Four => x.F.free (c.length * q.2.1) (u q.2)) ν :=
    lifted_action (T := fun v t => x.F.free (c.length * t) v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => ((forward_continuous x.F.energy c.hbar v).comp
        (continuous_const.mul continuous_id)).stronglyMeasurable)
      measurable_snd.fst (Lp.aestronglyMeasurable _).comp_snd
  have new : AEStronglyMeasurable (fun q : Mat3 × Four => rawNew A T exit z a l j q.1 q.2.1) ν :=
    lifted_action (T := fun v g => (W).rotate g a v)
      (fun g => ((W).rotate g a).continuous) (axes_stronglyMeasurable x P a) measurable_fst
      (rawMoving_measurable T exit z l hb (rawSeed_measurable A T a j).comp_fst)
  have mix := lifted_action (T := fun v t => (J).mix t v)
    (fun _ => ContinuousLinearMap.continuous _)
    (fun v => (join_continuous x H s v).stronglyMeasurable) hb
    (pair_aestronglyMeasurable (J).joint old new)
  exact lifted_action (T := fun v X => restore x 0 X v)
    (fun _ => ContinuousLinearMap.continuous _)
    (fun v => (restore_continuous v).stronglyMeasurable) measurable_snd.snd
    (Z.continuous.comp_aestronglyMeasurable mix)

variable (hexit : ∀ i, Body.project (exit i))

include hexit in
private theorem rawKernel_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ q ∂ν, ‖rawKernel A T exit Z z a l j q‖ ≤ C := by
  obtain ⟨C, hC, hseed⟩ := rawSeed_bound A T a j
  refine ⟨‖Z‖ * (2 * C), by positivity, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae L.uniform.2.1] with q hg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  let b := q.2.1 - opens s
  let r := rawNew A T exit z a l j q.1 q.2.1
  let y := (J).joint.pair (x.F.free (c.length * q.2.1) u) r
  have hr : ‖r‖ ≤ 2 * C := by
    unfold r rawNew
    rw [LinearIsometryEquiv.norm_map]
    exact (rawMoving_le T exit hexit z b l _).trans (by gcongr; exact hseed q.1 hg)
  have hy : ‖y‖ ≤ 2 * C * ‖u‖ := by
    unfold y
    rw [pairNorm, mul_comm]
    exact mul_le_mul hr (free_le _ _) (norm_nonneg _) (by positivity)
  change ‖restore x 0 q.2.2 (Z ((J).mix b y))‖ ≤ _
  rw [mul_assoc]
  exact (restore_le _ _).trans ((Z.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((op_le_apply _ ((J).Γ b).1 _).trans hy) (norm_nonneg _)))

/-- A bounded map on recoil L² before any registration is chosen. -/
def rawTerm : RecoilSpace x.H →L[ℂ] Lp x.H.E 2 ν :=
  frameAction x.H L.μ (rawKernel A T exit Z z a l j)
    (rawKernel_bound A T exit Z z a l j hexit) (rawKernel_measurable A T exit Z z a l j)

theorem rawTerm_ae (u : RecoilSpace x.H) :
    ⇑(rawTerm A T exit Z z a l j hexit u) =ᵐ[ν] fun q =>
      rawKernel A T exit Z z a l j q (u q.2) :=
  frameAction_ae _ _ _ _ _ u

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
