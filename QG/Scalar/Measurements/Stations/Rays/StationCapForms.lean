import QG.Scalar.Measurements.Stations.Ward.StationWardPairing

/-! Canonical pairing on unrestricted affine traces, including both high channels. -/

noncomputable section

open Metric Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}


variable {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H} {G W : Profile}

/-- Skew form of the trace pair, with the test in the second slot. -/
def stationCapForm (d : ℝ) (W G : Profile) (S : Finset ModeIndex) (P : Finset StationPolarIndex) : ℝ :=
  (∑ j ∈ S, stationCapSkew d (G j) (W j)) + ∑ m ∈ P, ∑ i,
    let j := seedMasterHighPair m.1.property m.2 i
    stationCapSkew d (G j) (W j)

/-- The equatorial form of any two solutions is the full skew form of their affine traces. -/
theorem StationCapField.skew (Y : StationCapField C W) (T : StationCapField C G)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    Y.form T S P = stationCapForm (C.P.realize hχ C.hz).B W G S P := by
  unfold StationCapField.form stationCapForm
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hT,hg⟩ := T.ordinary j (ho j hj)
    obtain ⟨hY,hw⟩ := Y.ordinary j (ho j hj)
    rw [stationWaveAdvancedForm,sub_zero]
    exact stationCapSkew_scalar C.cone C.P.radius_pos hT hY hg hw
  · refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨hT,hg⟩ := T.coupled m
    obtain ⟨hY,hw⟩ := Y.coupled m
    exact C.chart.polarSkew hχ C.hz C.cone m.six hT.axis hY.axis hg hw hT.wave hY.wave

end QG.Scalar.Measurements.Stations
