import QG.Scalar.Measurements.Stations.StationCanonicalTransport
import QG.Scalar.Measurements.Stations.StationPriorLabel
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyLevels

/-! The retained installation on each member of the prescribed family. -/

noncomputable section

open Filter Metric QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations Canonical.Null Geometry.Dirichlet QG.Scalar.Laboratory
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- Keep the actual surveyed installation at every retained level and
all sufficiently large caps. The vacuum inverse is available before
the cap, with the same price as the positive inverses of the prior. -/
theorem StationNetworkFamily.pricedLevels {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {S : History → Tangent} {τ : ℝ} {hτ : 0 < τ}
    (family : StationNetworkFamily w e S hτ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ P : Prior e χ b modes, P.center = (Real.pi*c.G*η^2,a) ∧ P.radius = r ∧
        Function.Injective (fun β : P.box => P.z β.val) ∧ BothFaces w S P ∧
        (∃ D : Diamond e b 0, ∃ V : Inverse modes D false P.C, AtFace w S V ∧
          ∀ L > (0:ℝ), FlatWardData V S L ∧ FlatAccess w V S L) ∧
        (∀ β : P.box, StationWaveReading (P.right β.val β.property)
          (stationProbeFace (P.D β.val))) ∧
        (∃ K ≥ (1:ℝ), StationAngularTransport S P K) ∧
        ∃ C₀ ≥ (1:ℝ), ∃ n : ℕ, 14 ≤ n ∧ ∀ C ≥ C₀,
          ∃ U : Network w S P, U.C = C ∧ U.C₅ = fiveEncoder ∧
            (∀ i, (U.k i).level = n) ∧ Survey U ∧ StationSurveyLevels U ∧
            Nonempty (StationNetworkPrices U) := by
  intro χ hχ
  filter_upwards [family χ hχ] with a ha
  refine ha.mono fun b hb => hb.mono fun η hη => hη.mono fun r hr => ?_
  obtain ⟨B,hB,_,_,_,I,hI,_,V,center,faces,flat,reads,_,rotation,C₀,hC₀,n,hn,atCap⟩ := hr
  let P := B.prior hτ V I hI
  refine ⟨P,center,hB,stationPriorLabel P hχ,faces,flat,fun β => reads β.val β.property,
    rotation,C₀,hC₀,n,hn,?_⟩
  intro C hC
  obtain ⟨U,price,five,level,survey,⟨charges⟩⟩ := atCap C hC
  obtain ⟨q,active,levels⟩ := B.surveyLevels E hLift hRadius survey
  exact ⟨stationNetworkTail U q,price,five,fun i => level (i+q),active,levels,
    ⟨fun i => charges (i+q)⟩⟩

/-- The survey and all its occupied estimates at each retained level. -/
theorem StationNetworkFamily.levels {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {S : History → Tangent} {τ : ℝ} {hτ : 0 < τ}
    (family : StationNetworkFamily w e S hτ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ P : Prior e χ b modes, P.center = (Real.pi*c.G*η^2,a) ∧ P.radius = r ∧
        Function.Injective (fun β : P.box => P.z β.val) ∧ BothFaces w S P ∧
        (∃ D : Diamond e b 0, ∃ V : Inverse modes D false P.C, AtFace w S V ∧
          ∀ L > (0:ℝ), FlatWardData V S L ∧ FlatAccess w V S L) ∧
        (∀ β : P.box, StationWaveReading (P.right β.val β.property)
          (stationProbeFace (P.D β.val))) ∧
        (∃ K ≥ (1:ℝ), StationAngularTransport S P K) ∧
        ∃ C₀ ≥ (1:ℝ), ∃ n : ℕ, 14 ≤ n ∧ ∀ C ≥ C₀,
          ∃ U : Network w S P, U.C = C ∧ U.C₅ = fiveEncoder ∧
            (∀ i, (U.k i).level = n) ∧ Survey U ∧ StationSurveyLevels U := by
  intro χ hχ
  filter_upwards [family.pricedLevels E hLift hRadius χ hχ] with a ha
  refine ha.mono fun b hb => hb.mono fun η hη => hη.mono fun r hr => ?_
  obtain ⟨P,center,radius,inj,faces,flat,reads,rotation,C₀,hC₀,n,hn,atCap⟩ := hr
  refine ⟨P,center,radius,inj,faces,flat,reads,rotation,C₀,hC₀,n,hn,?_⟩
  intro C hC
  obtain ⟨U,price,five,level,survey,levels,_⟩ := atCap C hC
  exact ⟨U,price,five,level,survey,levels⟩

end QG.Scalar.Measurements.Stations
