import QG.Scalar.Measurements.Stations.Rays.StationCutMatch
import QG.Scalar.Measurements.Stations.Rays.StationCutRead

/-! Both probe comparisons from the physical fields on the matched cuts. -/

noncomputable section

open Metric Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

/-- The two prices precede the harmonic cutoff. Each annular reading uses
the same Cauchy field against every compact affine profile. -/
theorem StationRankBox.cutEnergy (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (I : Band) {K M N : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (flat : ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
      ∃ X : Amp → StationCutJoined C.cone.length false S P, StationCutBounds c M X ∧
        ∀ f, Annular f → StationFlatCutRead c I f (X f).val.1.val)
    (ward : ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
      ∃ Y : Amp → StationCutJoined C.P.radius_pos true S P, StationCutBounds c N Y ∧
        ∀ f, Annular f → C.CutRead f (Y f).val.1.val) :
    FlightConeEnergy c I (M*N*Real.sqrt (45*K)) (B.D θ).regular.2.2.2.2.2.2.1 H := by
  apply (C.energy I _).mp
  intro G s hG hs
  obtain ⟨S,P,ho,T,z,hIn,hOut,read⟩ := R.cutPairings hθ C I G s hG hs
  obtain ⟨L,hl,hr,hSkew,hKeep,hMatch⟩ := R.joinedTransport C S P hθ ho hK h
  obtain ⟨X,hX,rX⟩ := flat S P ho
  obtain ⟨Y,hY,rY⟩ := ward S P ho
  have hExt : (L z).val.2 = 0 := (hKeep z).trans hOut
  have hRead := read (L z) (hMatch T z hIn) hExt
  exact stationCutMatch (zero_le_one.trans hM) (zero_le_one.trans hN)
    (by linarith only [hK] : 0 ≤ 45*K) hX hY L hl hr hSkew z hOut hExt
    (stationFlatSum_amplitude c I s G)
    (fun f hf => (hRead f hf).1 (X f) (rX f hf))
    (fun f hf => (hRead f hf).2 (Y f) (rY f hf))

end QG.Scalar.Measurements.Stations
