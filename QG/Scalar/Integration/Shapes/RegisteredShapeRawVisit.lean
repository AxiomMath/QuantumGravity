import QG.Scalar.Integration.Shapes.RegisteredShapeRawBudget
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedDetectorUpperCut

/-! The original exterior contact and its price atom pay the visit
budget and exclude all resident rows above the entrance. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open Canonical.BH.IdleLaw (RecoilSpace)
open Canonical.PartnerFrame (Signs)
open QG.Scalar.Microscopic (openingWaveCombine physicalHistoryAxes openingTurn)

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option quotPrecheck false

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s}
    {m n : ℕ} {L : Canonical.BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}
    {S : Canonical.BH.OldSource.Sections x L}
    (A : PartnerEntry.Admission (QG.Scalar.Microscopic.physicalHistoryAxes P) S)
    (exit : Option ℕ → Op x.H)

local notation "J" => openingWaveCombine x H s
local notation "ν" => L.μ.prod (volume : Measure Four)

open QG.Scalar.Microscopic
open scoped Topology Matrix.Norms.L2Operator

variable (G : StationaryContactData d) (M : Allocation d)
    (Z : StationaryPartnerDesign P) (E : ExteriorFallbackMargins d)
    (clearance : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
    (decay : ∀ j > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G M F) j ^ n‖) atTop (𝓝 0))

local notation "T" => QG.Scalar.Microscopic.StationaryExterior.data G M Z E clearance decay

open private partnerGridAtom_adjoint_zero from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedDetectorUpperCut
open private pair_zero_right from QG.Canonical.BlackHoles.KineticCut

private theorem rawSeed_initial (g : Mat3) (a : Signs) (j : Fin n) :
    PartnerEntry.seed A T g a (ket j) ∈ PartnerComparison.initial T m := by
  dsimp only [PartnerEntry.seed]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k,l), rfl⟩)

/-- Every component on a spurious resident row vanishes, even before
placing the corresponding body. -/
theorem rawJoined_resident_zero (i : Fin 2) {m' k : ℕ}
    (invalid : ¬ (0 < m' ∧ k < dimension d m' ∧ m' ≤ m))
    (g : Mat3) (a : Signs) (l : Option D.Index) (t : ℝ) (v : Fin n → x.H.E) :
    rawJoined A T exit g a (.resident i m' k) l t v = 0 := by
  have hz (j : Fin n) : rawMoving T exit (.resident i m' k) (t - opens s) l
      (PartnerEntry.seed A T g a (ket j)) = 0 := by
    by_cases h : 0 < m' ∧ k < dimension d m'
    · rw [rawMoving, dite_eq_left h]
      have hgt : m < m' := lt_of_not_ge fun he => invalid ⟨h.1, h.2, he⟩
      have hv := StationaryExterior.ongoing_gridAtom G M Z E clearance decay
        openingTurn_shape m (rawSeed_initial A G M Z E clearance decay g a j) (t - opens s) i
      exact partnerGridAtom_adjoint_zero G.spacing_pos hgt ⟨k,h.2⟩ l hv
    · rw [rawMoving, dite_eq_right h]
  simp only [rawJoined, rawNew, hz, map_zero, pair_zero_right, Finset.sum_const_zero]

variable {b : Radius} {p : Body.Calibration b} {τ C : ℝ}
    {axis : ∀ j, Fin (dimension d j) → x.H.E}
    {large : ∀ j, 0 < j → threshold s < mass s j →
      BodyPlacement.Large x p s d.partner (mass s j) τ C (axis j)}
    (W : PartnerBody.Data x p d D τ C axis large)
    (unit : ∀ j, 0 < j → ∀ k, ‖axis j k‖ ≤ 1)

variable (hexit : ∀ i, Body.project (exit i))
    (apart : Pairwise fun i j => exit i * exit j = 0)
    (high : threshold s < mass s m)

variable {s₀ : Schedule} (B : RegisteredClockBlocks.LineFlights x s₀)
    {μ : Measure Front.Fine} [SFinite μ] [IsSeparable μ] (h : B.openingMeasurable s μ)
    (rows : (Dits n).E →ₗᵢ[ℂ] Lp x.H.E 2 μ)

local notation "release" => μ.prod (volume : Measure Four)
local notation "old" => B.openingComponent s h rows
local notation "signal" =>
  B.openingSignal s h rows (rawResponse A T exit hexit C axis W.axis)

include unit apart high in
/-- The pre-field visit estimate on the physical stationary walk.
It uses the entire flight and includes every old orientation. -/
theorem openingSignal_exterior_budget (u : Lp x.H.E 2 release) (U : Finset Slot) :
    (∑ z ∈ U, ∑ a, ‖signal z a u‖ ^ 2) ≤ ‖u‖ ^ 2 :=
  openingSignal_budget A T exit W unit hexit apart high
    (PhysicalVisitNorm.exterior_joint_norm_sq Z E clearance decay openingTurn
      (openingTurn_shape.2.1 0).continuous.measurable) B h rows u U

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
