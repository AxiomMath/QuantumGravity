import QG.Canonical.Stations

/-! Retain a network's original installations after dropping finitely many levels. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Canonical.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {χ : Test} {b : ℝ} {H : Harmonics}
  {P : Prior e χ b H}

/-- At each retained index use the original scale, code, installation,
and error at that index. -/
def stationNetworkTail (U : Network w S P) (q : ℕ) : Network w S P :=
  let shift : Tendsto (fun i : ℕ => i+q) atTop atTop := tendsto_add_atTop_nat q
  { C := U.C
    N := fun i => U.N (i+q)
    k := fun i => U.k (i+q)
    C₅ := U.C₅
    fiveSites := U.fiveSites
    large := ⟨U.large.1, U.large.2.1.comp shift, U.large.2.2.comp shift⟩
    count := fun i => U.count (i+q)
    level := fun i => (U.level (i+q)).trans (U.level (0+q)).symm
    E := fun i => U.E (i+q)
    scale := fun i => U.scale (i+q)
    threshold := fun i => U.threshold (i+q)
    system := fun i L h => U.system (i+q) L h
    δ := fun i => U.δ (i+q)
    errors := ⟨fun p hp => by
      obtain ⟨A, hA, hError⟩ := U.errors.1 p hp
      exact ⟨A, hA, shift.eventually hError⟩, fun i => U.errors.2 (i+q)⟩
    approximations := shift.eventually U.approximations
    delivery := shift.eventually U.delivery }

theorem stationNetworkTail_survey {U : Network w S P} (survey : Survey U) (q : ℕ) :
    Survey (stationNetworkTail U q) := by
  have shift : Tendsto (fun i : ℕ => i+q) atTop atTop := tendsto_add_atTop_nat q
  obtain ⟨⟨ε, hε, h, m, K, design, hSurvey⟩, hInterior⟩ := survey
  refine ⟨⟨fun i => ε (i+q), hε.comp shift, h, m, K, design, shift.eventually hSurvey⟩, ?_⟩
  intro region hRegion j
  obtain ⟨B, hB, hFit⟩ := hInterior region hRegion j
  exact ⟨B, hB, shift.eventually hFit⟩

end QG.Scalar.Measurements.Stations
