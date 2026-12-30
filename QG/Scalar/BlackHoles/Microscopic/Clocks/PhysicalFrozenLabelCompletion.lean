import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenMeasurable
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowBodyRotation
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenLabels
import QG.Registration.Complement

/-! Extend the labelled old entrance onto the full label space while
keeping the complementary split and the physical entrance columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical QG.Canonical.BH.OldSource
open QG.Canonical.BH.IdleLaw (Live Placement Chart Table activeKey activated)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J R : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : IdleLaw.Setting} {hR : 0 < R}
  {n m : ℕ} {frames : QG.Canonical.BH.IdleLaw.Frames s n m} {S : Sections x frames}

section Completion

variable [IsSeparable (a.released.placement R).labelMeasure]

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-- Complete the fixed complementary read to the entire label space.
The finite old entrance span keeps exactly its given labelled vectors. -/
theorem exists_onto_labels (E : Labelled a R hR S) :
    ∃ L : Labelled a R hR S, L.split = E.split ∧ Function.Surjective L.labels ∧
      ∀ v, L.labels (S.pre v) = E.labels (S.pre v) := by
  let V := S.pre.toLinearMap.range
  let W := V.map E.labels.toLinearMap
  let hV : FiniteDimensional ℂ V := LinearMap.finiteDimensional_range _
  let hW : FiniteDimensional ℂ W := by
    change FiniteDimensional ℂ (V.map E.labels.toLinearMap)
    infer_instance
  have hH : ¬FiniteDimensional ℂ x.H.E := by
    intro hf
    let L := PhysicalLowBodyRotation.lowAxes B.H s x
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) L.vector
      L.orthonormal.linearIndependent
  have hF : ¬FiniteDimensional ℂ (Lp x.H.E 2 (a.released.placement R).labelMeasure) := by
    intro hf
    exact hH (FiniteDimensional.of_injective E.labels.toLinearMap E.labels.injective)
  let V₀ := E.labels.submoduleMap V
  have hv : Function.Surjective V₀ := by
    rintro ⟨y, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, Subtype.ext rfl⟩
  obtain ⟨U, hU⟩ := QG.Registration.extendSubspaces hH hF
    (LinearIsometryEquiv.ofSurjective V₀ hv)
  exact ⟨⟨E.split, U.toLinearIsometry⟩, rfl, U.surjective,
    fun v => hU ⟨S.pre v, ⟨v,rfl⟩⟩⟩

end Completion

section Induced

variable {d : IdleLaw.Mesh s}
  {frames' : QG.Canonical.BH.IdleLaw.Frames s n (IdleLaw.dimension d m)}
  {P : PartnerFrame.Data s frames'.μ} {Q : PartnerPorts.Data x B.H F d P}
  {W : PartnerSplit.Data Q} {S' : Sections x frames'}
  {A : PartnerEntry.Admission W S'} {E L : Labelled a R hR S'}

/-- The completed read keeps the physical induced-frame identities. This
includes the reversed fine label in the signed equation. -/
theorem induced_of_same_sections (hE : EntryFrame.Induced A E)
    (hs : L.split = E.split) (hL : ∀ v, L.labels (S'.pre v) = E.labels (S'.pre v)) :
    EntryFrame.Induced A L := by
  refine ⟨hE.invariant, fun g hg i => ?_⟩
  obtain ⟨M, hOutput, hActual, hSections⟩ := hE.coordinates g hg i
  refine ⟨M, hOutput, hActual, fun v u => ?_⟩
  simpa only [hs, hL] using hSections v u

/-- Common-measure transport keeps the same sections at every radius
when replacing the old label chart by its onto completion. -/
theorem induced_labelsAt_of_same_sections
    {h₀ : 0 < r s.1} {E₀ L₀ : Labelled a (r s.1) h₀ S'}
    (H : IncidentCalibration.OnInputs a) (Ephysical : EntryFrame.Induced A (labelsAt E₀ H R hR))
    (hs : L₀.split = E₀.split) (hL : ∀ v, L₀.labels (S'.pre v) = E₀.labels (S'.pre v)) :
    EntryFrame.Induced A (labelsAt L₀ H R hR) := by
  apply induced_of_same_sections Ephysical hs
  intro v
  apply Lp.ext
  exact ae_of_all _ fun q => (labelsAt_apply L₀ H R hR (S'.pre v) q).trans
    ((congrArg (fun u => u q) (hL v)).trans (labelsAt_apply E₀ H R hR (S'.pre v) q).symm)

end Induced

section Opening

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {K : Chart D}
  (A : OpeningAngle.Data a (activeKey B) (activated B T) K.positive D.cosine D.sine D.sigma)
  (l : Live B) {hr : 0 < r l.val.1} {S₀ : Sections x (T.atKey l).frame}
  (E : Labelled a (r l.val.1) hr S₀) (G : Split x.H x.H x.H)

variable [IsSeparable (a.released.placement (r l.val.1)).labelMeasure]
  [SFinite (a.released.placement (r l.val.1)).labelMeasure]

include A in
/-- The actual frozen optical field has a whole recoil read after
completing the given labelled entrance on its orthogonal complement. -/
theorem exists_frozen_label_completion (hj : B.clock.s.floor ≤ l.val.1) :
    ∃ L : Labelled a (r l.val.1) hr S₀, L.split = E.split ∧
      (∀ v, L.labels (S₀.pre v) = E.labels (S₀.pre v)) ∧
      RepresentsWhole (D := D) (K := K) l L G hj := by
  obtain ⟨L, hs, hSurj, he⟩ := exists_onto_labels E
  exact ⟨L, hs, he, representsWhole_of_onto_labels l hr A L G hj hSurj⟩

end Opening

end QG.Scalar.Microscopic.PhysicalFrozenChart
