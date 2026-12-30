import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCopyShift
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedAllowed
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

/-! The actual admitted and radial copies use one shift in the emission
factor, the second columns and the terminal link. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
open QG.Scalar.Binding

namespace QG.Scalar.Microscopic.PhysicalSelectedEmissionCopies

open PhysicalPolygonResidualSupport (Windows)
open PhysicalStationaryOpening (Family)
open RadialEmissionBank (PhysicalSources physicalLevels)
open PhysicalAdmittedDepths (Apart Transport mixedLevels copiesForMixedShift)
open private zero_wave from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedSource
open private physicalLevel_mem from QG.Scalar.BlackHoles.Microscopic.Emission.RadialPhysicalChains

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, Windows s.val (G s).bodies.C)
  (S : PhysicalSources x)

local notation "admittedCopies" => PhysicalPolygonCopyShift.copies A G windows
local notation "admittedApart" => PhysicalPolygonCopyShift.admitted_apart A G windows
local notation "admittedTransport" => PhysicalPolygonCopyShift.admitted_transport A G windows

/-- Use the actual polygon successor and fixed radial successor on their
orthogonal banks, before forming the common emission factor. -/
def source : ShiftLevels x.H (ℕ × Bool) :=
  mixedLevels admittedCopies S admittedApart admittedTransport

/-- The same polygon placements satisfy the copy contract for the
literal mixed shift. -/
def copies (s : Live B) :
    EmissionSpace.Copies p (A.table.atKey s).initial (G s).bodies.τ (G s).bodies.C
      (A.table.atKey s).d (A.table.atKey s).polygonShapes (source A G windows S).shift :=
  copiesForMixedShift admittedCopies S admittedApart admittedTransport s

theorem apart : Apart (copies A G windows S) :=
  admittedApart

theorem transport : Transport (copies A G windows S) := by
  intro d j
  change (source A G windows S).shift '' (PhysicalAdmittedDepths.space admittedCopies d j : Set x.H.E) =
    (PhysicalAdmittedDepths.space admittedCopies (d + 1) j : Set x.H.E)
  rw [← admittedTransport d j]
  exact Set.image_congr (fun _ hv =>
    PhysicalAdmittedDepths.mixed_shift_on_admitted admittedCopies S admittedApart admittedTransport d j hv)

/-- Re-expressing the polygon copies with the common shift gives the
same source at every depth, including its successor isometries. -/
theorem source_eq :
    source A G windows S = mixedLevels (copies A G windows S) S (apart A G windows S) (transport A G windows S) := by
  have extLevels {L M : ShiftLevels x.H (ℕ × Bool)}
      (hl : L.level = M.level) (hs : HEq L.successor M.successor) : L = M := by
    cases L
    cases M
    cases hl
    cases hs
    rfl
  refine extLevels ?_ ?_
  · rfl
  apply heq_of_eq
  funext d i
  rcases i with ⟨j, _ | _⟩
  · rfl
  · apply LinearIsometryEquiv.ext
    intro u
    apply Subtype.ext
    change (PhysicalPolygonCopyShift.levels A G windows).shift u.val = (source A G windows S).shift u.val
    symm
    exact PhysicalAdmittedDepths.mixed_shift_on_admitted admittedCopies S admittedApart admittedTransport d j
      (PhysicalAdmittedDepths.level_range admittedCopies d j ▸ u.property)

/-- Every physical source copy has zero projection to the zero-, one-
and two-particle sectors. -/
theorem source_lowNumber (d j : ℕ) (side : Bool) (v : x.H.E) :
    BindingChainAssembly.lowNumber x ((source A G windows S).level d (j, side) v) = 0 := by
  cases side
  · exact BindingChainAssembly.vacancy_lowNumber_zero _
      (RadialEmissionBank.physicalLevel_reads S false d j v)
  · exact PhysicalAdmittedDepths.level_lowNumber admittedCopies d j v

/-- The complete admitted-plus-reserve head fits the number domain
required by the actual 16r radial carrier. -/
theorem dyad_positiveNumber (j : ℕ) :
    (PhysicalSecondColumns.dyadLevel (source A G windows S) 0 j).range ≤
      BindingFixedSource.source x := by
  rintro v ⟨u, rfl⟩
  let y := PhysicalSecondColumns.dyadLevel (source A G windows S) 0 j u
  have hlow : BindingChainAssembly.lowNumber x y = 0 := by
    change BindingChainAssembly.lowNumber x
      ((source A G windows S).level 0 (j, true) u + (source A G windows S).level 0 (j, false) u) = 0
    rw [map_add, source_lowNumber, source_lowNumber, add_zero]
  apply (BindingFixedSource.mem_source_iff x y).mpr
  intro n hn
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
  change x.F.number.P (Iic (2 : ℝ)) y = 0 at hlow
  filter_upwards [x.F.count (Iic (2 : ℝ)) measurableSet_Iic n y, zero_wave x n] with k hk hz
  simpa only [hlow, mem_Iic, hn', ite_true, hz] using hk.symm

private theorem admitted_recoil (d j : ℕ) (v : x.H.E) :
    RowMomentum.cut x (Metric.closedBall 0 (r j / 50))
        (PhysicalAdmittedDepths.level admittedCopies d j v) =
      PhysicalAdmittedDepths.level admittedCopies d j v := by
  let u := PhysicalAdmittedDepths.level admittedCopies d j v
  have hu : u ∈ PhysicalAdmittedDepths.space admittedCopies d j :=
    Submodule.starProjection_apply_mem _ _
  have h := (PhysicalAllowedSamples.allowed_iff_supported _ _).mp
    (PhysicalAdmittedAllowed.space_allowed hu)
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro n
  filter_upwards [RowMomentum.cut_wave x Metric.isClosed_closedBall.measurableSet n u, h n]
    with k hcut hs
  rw [hcut]
  split_ifs with hBall
  · rfl
  · funext σ
    symm
    by_contra hn
    apply hBall
    rw [Metric.mem_closedBall, dist_zero_right]
    convert (hs σ hn).2.1 using 1
    ring

private theorem reserve_recoil (d j : ℕ) (v : x.H.E) :
    RowMomentum.cut x (Metric.ball 0 (EmissionBanks.radius (true, j)))
        ((physicalLevels S false).level d j v) = (physicalLevels S false).level d j v := by
  obtain ⟨u, hu⟩ := physicalLevel_mem S false d j v
  let U := Metric.ball (0 : Space3) (EmissionBanks.radius (true, j))
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hSub : Metric.ball (0 : Space3) (EmissionBanks.radius (false, j)) ⊆ U := by
    apply Metric.ball_subset_ball
    unfold EmissionBanks.radius QG.Canonical.BindingRanges.emissionPrice
    simp only [Bool.false_eq_true, ite_false, ite_true]
    have hr : 0 < r j := by unfold r; positivity
    linarith
  have h := momentumCut_of_subset Metric.isOpen_ball.measurableSet hU hSub
    ((S.source (false, j)).recoil u)
  rw [hu, RadialEmissionBank.embedSource_momentum x (false, j) d (S.source (false, j)) hU u]
  exact congrArg (RadialEmissionBank.physicalEmbed S false d j) (Subtype.ext h)

/-- The physical momentum support on both head projections fits the
literal recoil radius of their joint 16r bank. -/
theorem dyad_recoil (j : ℕ) (v : (PhysicalSecondColumns.dyadLevel (source A G windows S) 0 j).range) :
    RowMomentum.cut x (Metric.ball 0 (EmissionBanks.radius (true, j))) v.val = v.val := by
  obtain ⟨z, hz⟩ := v.property
  rw [← hz]
  change RowMomentum.cut x (Metric.ball 0 (EmissionBanks.radius (true, j)))
    (PhysicalAdmittedDepths.level admittedCopies 0 j z + (physicalLevels S false).level 0 j z) = _
  rw [map_add, reserve_recoil]
  rw [momentumCut_of_subset Metric.isClosed_closedBall.measurableSet Metric.isOpen_ball.measurableSet
    (EmissionBanks.closedClockBall_subset (true, j)) (admitted_recoil A G windows 0 j z)]
  rfl

open PhysicalEmissionHeads (physicalSources)
open RadialEmissionBank (FactorInputs)

/-- Form the 16r bank from the actual mixed head. The 8r bank retains
its physical source. -/
def bank (actions : (source A G windows S).PhysicalIntertwining) : PhysicalSources x :=
  physicalSources (source A G windows S) actions (fun j => S.source (false, j))
    (fun j => S.closed (false, j)) (dyad_positiveNumber A G windows S) (dyad_recoil A G windows S)

/-- The head transfer is fixed by the chosen mixed source and its
ordinary 16r bank, through that bank's own insertion. -/
def factorInputs (actions : (source A G windows S).PhysicalIntertwining) :
    FactorInputs (bank A G windows S actions) :=
  PhysicalEmissionHeads.factorInputs (source A G windows S) (bank A G windows S actions)
    (fun _ => rfl) actions (fun _ _ => rfl)

theorem factorInputs_source (actions : (source A G windows S).PhysicalIntertwining) :
    (factorInputs A G windows S actions).source =
      mixedLevels (copies A G windows S) (bank A G windows S actions)
        (apart A G windows S) (transport A G windows S) :=
  source_eq A G windows S

end QG.Scalar.Microscopic.PhysicalSelectedEmissionCopies
