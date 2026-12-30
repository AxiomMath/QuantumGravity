import QG.Scalar.Measurements.Stations.Readout.StationMarkMasks
import QG.Scalar.Geometry.Flow.Composition
import QG.Boson.LegActions

/-! Return the writer's ideal axes and reapply the tangent at the marked date. -/

noncomputable section
open MeasureTheory
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.Stations
open QG.Canonical.MarkRead QG.Boson QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : QG.Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {A : Slots P k} {C₅ : Encoder} {E : Code k C₅} {θ : P.box} {L C : ℝ}

/-- The held axes at any date agree almost everywhere with the axes
transported from the central writer mark. -/
theorem writer_idealAt_eq_held (W : Writer w S P A E θ L C) (hL : 0 < L)
    (t : ℝ) (i : k.Ports) (s : Bool) :
    W.idealAt t i s =ᵐ[volume] held S P θ L t (A.sample θ i s) := by
  let f := (P.right θ.val θ.property).f (A.sample θ i s)
  have hf : Amplitude f := ((P.right θ.val θ.property).norm _ (A.shape θ i s).1.1).1
  let T := S [(P.z θ.val, 2 * W.σ)]
  let T' := S [(P.z θ.val, t)]
  have hUndo : dilate L⁻¹ (dilate L (T.direct f)) = T.direct f := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (T.direct f)
  have hReturn := (T.onto f hf).2
  have hDirect : Amplitude (T.direct f) := by
    obtain ⟨_, h⟩ := T.continuous.1
    exact (h f hf).1
  have hReturned : Amplitude (T.inverse (T.direct f)) := by
    obtain ⟨_, h⟩ := T.continuous.2
    exact (h _ hDirect).1
  have hCentral := W.central i s
  change W.ideal (i, s) = dilate L (T.direct f) at hCentral
  change dilate L (T'.direct (T.inverse (dilate L⁻¹ (W.ideal (i, s))))) =ᵐ[volume]
    dilate L (T'.direct f)
  rw [hCentral, hUndo]
  have he := boundedReal_congr T'.continuous.1 hReturned hf hReturn
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae he]
    with p hp
  funext j
  simp only [dilate, hp]

/-- One literal frame and tested decoders for all triples at each marked date
give the complete canonical mark-access statement for the writer. -/
theorem station_markAccess (W : Writer w S P A E θ L C) {δ : ℝ}
    (hL : 0 < L) (hc : PatchCommutation w (P.right θ.val θ.property) S)
    (hσ : 0 ≤ W.σ)
    (tested : ∀ t ∈ Set.Icc (3 * W.σ) P.time,
      ∃ F : Frame w k L (fun i s => held S P θ L t (A.sample θ i s))
        (atMarkDisk (w := w) (S := S) (θ := θ) (L := L) t),
        ∀ Q : Mask, Q.card = 3 →
          ∃ D : Read F W.lab E Q (markAlgebra W t Q), Tested D (W.readAt t) δ) :
    MarkAccess W δ := by
  intro t ht
  obtain ⟨F, hF⟩ := tested t ht
  refine ⟨F, fun i s => ?_, station_mark_masks W hL hc hσ ht F hF⟩
  cases s
  · exact Filter.EventuallyEq.of_eq (F.ideal i).1 |>.trans (writer_idealAt_eq_held W hL t i false).symm
  · exact Filter.EventuallyEq.of_eq (F.ideal i).2 |>.trans (writer_idealAt_eq_held W hL t i true).symm

end QG.Scalar.Measurements.Stations
