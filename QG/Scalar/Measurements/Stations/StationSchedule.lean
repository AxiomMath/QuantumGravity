import QG.Scalar.Measurements.Stations.StationSelectedLevels

/-! Choose one installation per public design before choosing command
availability. A design fixes the prior, the vacuum inverse and the
entire sequence of experiments, including the common survey tail. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.Null Geometry.Dirichlet QG.Scalar.Laboratory
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {S : History → Tangent}

/-- The physical witnesses at one key shared by all writes, pilots
and receives. The zero comparison uses the same C as every mark. -/
structure StationSelection (w : Field x) (e : Canonical.Background x) (S : History → Tangent)
    (χ : Test) (a b η : ℝ) where
  P : Prior e χ b modes
  center : P.center = (Real.pi*c.G*η^2,a)
  injective : Function.Injective (fun β : P.box => P.z β.val)
  faces : BothFaces w S P
  D : Diamond e b 0
  V : Inverse modes D false P.C
  vacuum : AtFace w S V
  flat : ∀ L > (0:ℝ), FlatWardData V S L ∧ FlatAccess w V S L
  readings : ∀ β : P.box, StationWaveReading (P.right β.val β.property)
    (stationProbeFace (P.D β.val))
  rotation : ∃ K ≥ (1:ℝ), StationAngularTransport S P K
  U : Network w S P
  five : U.C₅ = fiveEncoder
  level : ∀ i, 14 ≤ (U.k i).level
  survey : Survey U
  levels : StationSurveyLevels U
  prices : StationNetworkPrices U

/-- The domain of designs covers the prescribed filters. The selected
experiment depends only on χ, a, b and η. In particular there is a
single decision table before the mark, message, input and mask. -/
structure StationSchedule (w : Field x) (e : Canonical.Background x) (S : History → Tangent) where
  active : Test → ℝ → ℝ → ℝ → Prop
  covered : ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), active χ a b η
  selected : ∀ χ a b η, active χ a b η → StationSelection w e S χ a b η

/-- Use the frequent b once, take an available radius, and keep the
first admissible cap and its surveyed system for every later use. -/
theorem StationNetworkFamily.schedule {τ : ℝ} {hτ : 0 < τ}
    (family : StationNetworkFamily w e S hτ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    Nonempty (StationSchedule w e S) := by
  let active (χ : Test) (a b η : ℝ) := Nonempty (StationSelection w e S χ a b η)
  refine ⟨⟨active,?_,fun _ _ _ _ h => Classical.choice h⟩⟩
  intro χ hχ
  filter_upwards [family.pricedLevels E hLift hRadius χ hχ] with a ha
  refine ha.mono fun b hb => hb.mono fun η hη => ?_
  obtain ⟨_,P,center,_,injective,faces,⟨D,V,vacuum,flat⟩,readings,rotation,C,_,n,hn,atCap⟩ :=
    hη.exists
  obtain ⟨U,_,five,level,survey,levels,⟨prices⟩⟩ := atCap C le_rfl
  exact ⟨⟨P,center,injective,⟨⟨D,V,vacuum⟩,faces.2⟩,D,V,vacuum,flat,readings,rotation,
    U,five,fun i => hn.trans_eq (level i).symm,survey,levels,prices⟩⟩

theorem StationSchedule.pilot (A : StationSchedule w e S) : Canonical.Pilot w e S := by
  refine ⟨modes,?_⟩
  intro χ hχ
  filter_upwards [A.covered χ hχ] with a ha
  refine ha.mono fun b hb => hb.mono fun η hη => ?_
  let X := A.selected χ a b η hη
  exact ⟨X.P,X.center,X.faces,X.U,X.survey⟩

end QG.Scalar.Measurements.Stations
