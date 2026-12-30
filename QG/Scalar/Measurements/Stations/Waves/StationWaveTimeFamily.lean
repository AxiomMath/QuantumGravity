import QG.Scalar.Measurements.Stations.Optics.StationOpticalUniform
import QG.Scalar.Measurements.Stations.Optics.StationOpticalWaves

/-! A controlled optical Ward family before the inverse readings are imposed. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p}

theorem StationOpticalPair.timeFamily (A : StationOpticalPair B (2*b) ε cap O F) :
    ∃ R ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r,
    ∃ (u v : QuotientPoint → ℝ) (W : Label → ModeIndex → QuotientPoint → ℝ),
      StationWaveControl (2*b) 0 R 0 u v ∧
      StationWaveWard (2*b) (-b) u v W ∧
      StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => F (θ,s)) u v W := by
  obtain ⟨u,v,R,hR,_,_,hCoefficients⟩ := A.coefficients
  refine ⟨R,hR,?_⟩
  intro θ hθ
  obtain ⟨hu,hv,hUV,hControl⟩ := hCoefficients θ hθ
  have hSmall := B.covers hθ
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ hSmall] at hSlice
  obtain ⟨S⟩ := hSlice
  obtain ⟨P,hSeed,_⟩ := B.raw θ hSmall
  obtain ⟨hFields,_⟩ := B.spherical θ
  have hb := P.radius_pos
  have hd : 0 < 2*b := hb.trans A.lengths.1
  have hWide : 2*b - -b < ε := by linarith only [A.lengths.1,A.lengths.2]
  obtain ⟨W,hWard,hOptical,_⟩ := S.waves hχ hSeed P.regular hFields (B.slab θ)
    (A.incoming θ hθ) hd (neg_nonpos.mpr hb.le) hWide A.lengths.2 hu hv hUV
  exact ⟨(fun s => u (θ,s)),(fun s => v (θ,s)),W,(hControl R le_rfl).2,hWard,hOptical⟩

end QG.Scalar.Measurements.Stations
