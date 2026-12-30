import QG.Scalar.Integration.Shapes.RegisteredShapeRawResponse
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilSpatialCut
import Mathlib.MeasureTheory.Measure.Count

/-! Spatial Fourier support of the original response before restoration. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (RecoilSpace RecoilTransform)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes)
open QG.Scalar.Microscopic.PhysicalOpeningContinuation (join_continuous)
open QG.Scalar.Microscopic.PhysicalRecoilSpatialCut (timeFibre timeFibre_ae timeFibre_fourier_support)
open QG.Witness (pairWith pairNorm)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open private op_le_apply free_le forward_continuous lifted_action pair_aestronglyMeasurable
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : QG.Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {sections : QG.Canonical.BH.OldSource.Sections x L} {Y : Walk x H gates}
    (A : PartnerEntry.Admission (physicalHistoryAxes P) sections) (T : PartnerWalk.Data Y P)
    (exit : Option ℕ → Op x.H) (hexit : ∀ i, Body.project (exit i))

local notation "J" => openingWaveCombine x H s

section Term

variable (Z : Op x.H) (z : Slot) (a : PartnerFrame.Signs) (l : Option D.Index) (j : Fin n)
    (g : Mat3)

private def rawBareTerm (t : ℝ) : Op x.H :=
  let b := t - opens s
  let new := rawNew A T exit z a l j g t
  Z.comp (((J).mix b).comp ((pairWith (J).joint new).comp (x.F.free (c.length * t))))

include hexit in
private theorem rawBareTerm_norm (t : ℝ) :
    ‖rawBareTerm A T exit Z z a l j g t‖ ≤
      ‖Z‖ * (2 * ‖PartnerEntry.seed A T g a (ket j)‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let b := t - opens s
  let new := rawNew A T exit z a l j g t
  let input := (J).joint.pair (x.F.free (c.length * t) w) new
  change ‖Z ((J).mix b input)‖ ≤ _
  have hNew : ‖new‖ ≤ 2 * ‖PartnerEntry.seed A T g a (ket j)‖ := by
    unfold new rawNew
    rw [LinearIsometryEquiv.norm_map]
    exact rawMoving_le T exit hexit z b l _
  have hInput : ‖(J).mix b input‖ ≤ (2 * ‖PartnerEntry.seed A T g a (ket j)‖) * ‖w‖ := by
    calc
      _ ≤ ‖input‖ := op_le_apply _ ((J).Γ b).1 _
      _ ≤ _ := by
        unfold input
        rw [pairNorm, mul_comm]
        exact mul_le_mul hNew (free_le _ _) (norm_nonneg _) (by positivity)
  exact (Z.le_opNorm _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hInput (norm_nonneg _))

private theorem rawBareTerm_measurable (w : x.H.E) :
    StronglyMeasurable (fun t => rawBareTerm A T exit Z z a l j g t w) := by
  let age (t : ℝ) := t - opens s
  have ha : Measurable age := measurable_id.sub measurable_const
  have hOld : AEStronglyMeasurable (fun t => x.F.free (c.length * t) w) Measure.count :=
    ((forward_continuous x.F.energy c.hbar w).comp
      (continuous_const.mul continuous_id)).stronglyMeasurable.aestronglyMeasurable
  have hNew : AEStronglyMeasurable (fun t => rawNew A T exit z a l j g t) Measure.count :=
    ((physicalHistoryAxes P).rotate g a).continuous.comp_aestronglyMeasurable
      (rawMoving_measurable T exit z l ha aestronglyMeasurable_const)
  have hMixed := lifted_action (T := fun y t => (J).mix t y)
    (fun _ => ContinuousLinearMap.continuous _)
    (fun y => (join_continuous x H s y).stronglyMeasurable)
    ha (pair_aestronglyMeasurable (J).joint hOld hNew)
  have hA : AEStronglyMeasurable (fun t => rawBareTerm A T exit Z z a l j g t w) Measure.count :=
    Z.continuous.comp_aestronglyMeasurable hMixed
  rw [funext (Measure.ae_count_iff.mp hA.ae_eq_mk)]
  exact hA.stronglyMeasurable_mk

include hexit in
/-- The age-dependent bare term preserves any measurable spatial
Fourier support and restores to the original kernel at this frame. -/
theorem exists_rawBareTerm (u : RecoilSpace x.H) (R : RecoilTransform x.H)
    (S : Set Space3) (hS : MeasurableSet S)
    (hu : ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → R.fourier u q = 0) :
    ∃ v : RecoilSpace x.H,
      (∀ᵐ q ∂(volume : Measure Four),
        restore x 0 q.2 (v q) = rawKernel A T exit Z z a l j (g, q) (u q)) ∧
      (∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → R.fourier v q = 0) := by
  let B := ‖Z‖ * (2 * ‖PartnerEntry.seed A T g a (ket j)‖)
  let K := rawBareTerm A T exit Z z a l j g
  have hn : ∀ t, ‖K t‖ ≤ B := rawBareTerm_norm A T exit hexit Z z a l j g
  have hm : ∀ w, StronglyMeasurable (fun t => K t w) := rawBareTerm_measurable A T exit Z z a l j g
  refine ⟨timeFibre B K hn hm u, ?_, timeFibre_fourier_support R B K hn hm u hS hu⟩
  filter_upwards [timeFibre_ae B K hn hm u] with q hq
  rw [hq]
  rfl

end Term

variable (C : ℝ) (axis : ∀ m, Fin (dimension d m) → x.H.E)
    (partner : ∀ m, Fin (dimension d m) → D.Index → x.H.E)

include hexit in
/-- The finite sum over carried labels preserves the same bare Fourier
support and restores to the original response kernel. -/
theorem exists_rawBareResponse (z : Slot) (a : PartnerFrame.Signs) (j : Fin n) (g : Mat3)
    (u : RecoilSpace x.H) (R : RecoilTransform x.H) (S : Set Space3) (hS : MeasurableSet S)
    (hu : ∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → R.fourier u q = 0) :
    ∃ v : RecoilSpace x.H,
      (∀ᵐ q ∂(volume : Measure Four),
        restore x 0 q.2 (v q) = responseKernel A T exit C axis partner z a j (g, q) (u q)) ∧
      (∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → R.fourier v q = 0) := by
  have terms (l : Option D.Index) :=
    exists_rawBareTerm A T exit hexit (rawPlace x d C axis partner z l) z a l j g u R S hS hu
  choose v hrestore hsupport using terms
  refine ⟨∑ l, v l, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.mpr hrestore] with q hsum hq
    rw [hsum, map_sum, responseKernel, sum_apply]
    exact Finset.sum_congr rfl fun l _ => hq l
  · rw [map_sum]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun l => R.fourier (v l)),
      ae_all_iff.mpr hsupport] with q hsum hq hOut
    rw [hsum]
    exact Finset.sum_eq_zero fun l _ => hq l hOut

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
