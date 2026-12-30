import QG.Scalar.Measurements.Stations.Rays.StationRayReading
import QG.Scalar.Measurements.Stations.Rays.StationRayCompact
import QG.Scalar.Measurements.Stations.Rays.StationRayRestrict
import QG.Scalar.Measurements.Stations.Rays.StationCauchyRestriction
import QG.Scalar.Measurements.Stations.Rays.StationCauchyBoxes

/-! Uniform flat Cauchy comparison at every marked radius. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Interval Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000


/-- Choose one price before the band, the two radii, and the list. Compact
data and the annular restriction share the same affine Fourier synthesis. -/
theorem stationFlatCauchy (c : Constants) :
    ∃ M ≥ (1:ℝ), ∀ (I : Band) {t d : ℝ}, 0 < t → 0 < d →
      ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
      StationCauchy c false t M (b := d) (S := S) (P := P) (StationFlatCutRead c I) ∧
      StationCauchyWeights c false t (M * max (1+t) (Real.sqrt 5))
        (b := d) (S := S) (P := P) (StationFlatCutRead c I) := by
  classical
  let M := max 1 (max (Real.sqrt 5 * Real.sqrt (2 / c.hbar)) (Real.sqrt (c.hbar / 2)))
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨M,hM,?_⟩
  intro I t d ht hd S P ho
  choose! h q p hh hq link pair read using fun (f : Amp) (hf : Annular f) =>
    stationRayReading c I ht hd S P hf
  obtain ⟨u,hu,ccr⟩ := stationRayCompact c I ht d (P := P) ho
  refine stationCauchyOfRestriction c ht hM q p ?_ u ?_ ccr
  · intro f hf
    have bound := stationRayRestrict c I ht d ho hf (h f) (q f) (p f)
      (hh f hf) (hq f hf) (link f hf) (pair f hf)
    have hL : Real.sqrt 5 * Real.sqrt (2 / c.hbar) ≤ M :=
      (le_max_left ..).trans (le_max_right ..)
    exact ⟨hq f hf,bound.trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)),read f hf⟩
  · intro z hz
    obtain ⟨hv,hE,hA,bound,eq⟩ := hu z hz
    have hR : Real.sqrt (c.hbar / 2) ≤ M := (le_max_right ..).trans (le_max_right ..)
    exact ⟨hv,hE,hA,bound.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)),
      fun f hf => eq f hf (h f) (q f) (p f) (hh f hf) (hq f hf) (link f hf) (pair f hf)⟩

open Metric QG.Canonical.Null Fields

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

/-- Only physical compact tests on one enlargement of the experimental ball. -/
def StationRankBox.curvedWeights (R : StationRankBox D B)
    (T : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B) : Prop :=
  ∃ r > b, ∃ N ≥ (1:ℝ),
    ∀ θ hθ, ∃ C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (T θ hθ),
      ∀ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
        (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) →
        StationCauchyWeights c true r N (b := b) (S := S) (P := P) C.CutRead

theorem StationRankBox.curvedWeights.weights {R : StationRankBox D B}
    {T : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B}
    (h : R.curvedWeights T) {t : ℝ} (ht : 1 ≤ t) (I : Band) : R.weights t I T := by
  obtain ⟨r,hr,N,hN,inputs⟩ := h
  obtain ⟨M,hM,flat⟩ := stationFlatCauchy c
  have ht₀ := zero_lt_one.trans_le ht
  have hL : 1 ≤ max (1+t) (Real.sqrt 5) := (le_add_of_nonneg_right ht₀.le).trans (le_max_left ..)
  refine ⟨r,hr,_,one_le_mul_of_one_le_of_one_le hM hL,N,hN,?_⟩
  intro θ hθ
  obtain ⟨C,tests⟩ := inputs θ hθ
  exact ⟨C,fun S P ho => ⟨(flat I ht₀ C.cone.length S P ho).2,tests S P ho⟩⟩

end QG.Scalar.Measurements.Stations
