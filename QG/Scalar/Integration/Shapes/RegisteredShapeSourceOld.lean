import QG.Scalar.Integration.Shapes.RegisteredShapeOldCoefficients
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

/-! The old recoil read on the stationary source reduces to its original
ordered sections. The choice of the onto completion drops out. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (Live)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationaryLink (FeedInputs source)
open QG.Scalar.Microscopic.PhysicalFrozenChart (lift_fibre read read_onPair)
open QG.Scalar.Microscopic.PhysicalRecoilEventCovariance (frozenNativeColumn)
open QG.Scalar.Microscopic.PhysicalFrozenOpticalActions (source_lift_eq_frozenNativeColumn)
open private completed completed_spec from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryLink

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F} {a : Canonical.BH.Inputs B}
    {b : Radius} {p : Body.Calibration b} {A : Family B}
    {cal : Canonical.IncidentCalibration.OnInputs a}
    [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
    [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]
    (s : Live B) (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
    (inputs : ∀ t : Live B, FeedInputs (p := p) cal A t)

local notation "E" => completed inputs s
local notation "G" => source reads inputs s
local notation "K" => a.released.placement (r s.val.1)
local notation "R" => (inputs s).original.split
local notation "rows" => (inputs s).original.labels.comp (inputs s).sections.pre

/-- The ordered labelled columns alone determine the complementary
coefficient of the installed feed, on every input. -/
theorem sectionOld_source (v : x.H.E) (j : Fin (A.table.atKey s).orient) :
    sectionOld R rows j (frozenNativeColumn reads s A.table v) = (G).old j v := by
  let L := read E (inputs s).divide
  let col := frozenNativeColumn reads s A.table v
  have hk (z : x.H.E) : sectionKernel R rows j z =
      L ((G).divide.pair ((G).sections.pre (ket j)) z) := by
    apply Lp.ext
    refine (sectionKernel_ae R rows j z).trans ?_
    refine EventuallyEq.trans ?_ (read_onPair E (inputs s).divide
      ((inputs s).sections.pre (ket j)) z).symm
    rw [(completed_spec inputs s).1, (completed_spec inputs s).2.2]
    rfl
  have hf : ∀ᵐ q : Four ∂volume,
      recoilSections x.H (K).labelMeasure col q = L ((G).whole v q) := by
    have lift := lift_fibre E (inputs s).divide ((G).whole v)
    rw [source_lift_eq_frozenNativeColumn s reads inputs v] at lift
    filter_upwards [recoilSections_ae col, lift] with q hq he
    exact Lp.ext (hq.trans he)
  obtain ⟨S, count, dense⟩ := TopologicalSpace.exists_countable_dense x.H.E
  let : Countable S := count.to_subtype
  apply Lp.ext
  filter_upwards [sectionOld_ae R rows j col, hf,
    ae_all_iff.mpr (fun z : S => (G).complementary j v z)] with q ho hf hc
  apply dense.eq_of_inner_right ℂ
  intro z hz
  rw [ho, hf, ContinuousLinearMap.adjoint_inner_right, hc ⟨z,hz⟩]
  exact (congrArg (fun y => ⟪y, L ((G).whole v q)⟫_ℂ) (hk z)).trans (L.inner_map_map _ _)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
