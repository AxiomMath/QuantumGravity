import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves

/-! One optical Ward family reads both prescribed boxes at the same seed. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationOptical_reading_of_label_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {d τ C : ℝ} {z z' : Label} (h : z' = z)
    {χ : Test} {hχ : Completion χ} {θ : Param} (hz : Seed c χ θ z)
    (D' : Diamond e d z') (V' : Inverse modes D' true C)
    (hRaw : ∃ (P : SeedDiamondRawInputs e z' τ d) (hz' : Seed c χ θ z'),
      P.realize hχ hz' = D')
    (hArc : ∀ r ∈ Icc 0 D'.rim, D'.q (0,r) ∈ Icc 0 (2*d) ×ˢ Icc 0 d)
    (hRead : StationWaveReading V' (stationProbeFace D')) :
    ∃ (D : Diamond e d z) (V : Inverse modes D true C),
      HEq D D' ∧ HEq V V' ∧
      (∃ P : SeedDiamondRawInputs e z τ d, P.realize hχ hz = D) ∧
      (∀ r ∈ Icc 0 D.rim, D.q (0,r) ∈ Icc 0 (2*d) ×ˢ Icc 0 d) ∧
      StationWaveReading V (stationProbeFace D) := by
  subst z'
  obtain ⟨P,_,hP⟩ := hRaw
  exact ⟨D',V',HEq.rfl,HEq.rfl,⟨P,hP⟩,hArc,hRead⟩

theorem StationOpticalPair.readings {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p} (A : StationOpticalPair B d ε cap O F)
    {θ : Param} (hθ : θ ∈ closedBall p B.r) {C C₁ : ℝ}
    (V : Inverse modes (B.D θ) true C) (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {u v : QuotientPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v (stationOpticalSquare ε))
    (hUV : stationOpticalEquation e (B.z θ) ε (fun a => F (θ,a)) u v) :
    ∃ (W : Label → ModeIndex → QuotientPoint → ℝ) (X X₁ : ℝ → ℝ)
      (D₁ : Diamond e d (B.z θ)) (J : Inverse modes D₁ true C₁),
      HEq D₁ (A.large.D θ) ∧ HEq J V₁ ∧ StationWaveWard d (-b) u v W ∧
      StationOpticalWard e hχ θ (B.z θ) τ d (-b) (fun p => F (θ,p)) u v W ∧
      StationWaveCone 0 b (B.D θ).B X u v ∧ StationWaveCone 0 d D₁.B X₁ u v ∧
      StationWaveReading V (stationWaveFace b X W) ∧
      StationWaveReading J (stationWaveFace d X₁ W) ∧
      ∀ s ∈ Icc 0 b, X ((B.D θ).affine
        (stationOpticalRadius e (B.z θ) (fun a => F (θ,a)) (b-s,s))) = s := by
  have hSmall := B.covers hθ
  have hLarge : θ ∈ A.large.V := A.large.covers (by simpa only [A.same] using hθ)
  have hLabel := B.label θ hSmall
  have hLabels := (A.large.label θ hLarge).trans hLabel.symm
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← hLabel] at hSlice
  obtain ⟨S⟩ := hSlice
  obtain ⟨P,hSeed,hP⟩ := B.raw θ hSmall
  obtain ⟨hFields,_⟩ := B.spherical θ
  have hb := P.radius_pos
  have hd : 0 < d := hb.trans A.lengths.1
  have hWide : d - -b < ε := by linarith only [A.lengths.1,A.lengths.2]
  obtain ⟨W,hWard,hCurl,hRead⟩ := S.waves hχ hSeed P.regular hFields (B.slab θ)
    (A.incoming θ hθ) hd (neg_nonpos.mpr hb.le) hWide A.lengths.2 hu hv hUV
  obtain ⟨X,hCone,hSmallRead,hBack⟩ :=
    hRead (B.D θ) A.lengths.1.le ⟨P,hP⟩ (B.stationOpticalArc hSmall) V hV
  obtain ⟨D₁,J,hD₁,hJ,hRaw₁,hArc₁,hRead₁⟩ :=
    stationOptical_reading_of_label_eq hLabels hSeed (A.large.D θ) V₁
      (A.large.raw θ hLarge) (A.large.stationOpticalArc hLarge) hV₁
  obtain ⟨X₁,hCone₁,hLargeRead,_⟩ := hRead D₁ le_rfl hRaw₁ hArc₁ J hRead₁
  exact ⟨W,X,X₁,D₁,J,hD₁,hJ,hWard,hCurl,hCone,hCone₁,hSmallRead,hLargeRead,hBack⟩

end QG.Scalar.Measurements.Stations
