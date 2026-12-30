import QG.Scalar.Measurements.Stations.Optics.StationOpticalData
import QG.Scalar.Measurements.Stations.Optics.StationOpticalBox
import QG.Scalar.Measurements.Stations.Optics.StationOpticalControl

/-! One compact bound for the optical coefficients on both cones. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem StationOpticalPair.coefficients {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b d τ ε cap : ℝ} {p : Param}
    {O : Set Param} {F : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ p} (A : StationOpticalPair B d ε cap O F) :
    ∃ (u v : Param × QuotientPoint → ℝ) (R : ℝ), 1 ≤ R ∧
      ContDiffOn ℝ ∞ u ((O ∩ B.V) ×ˢ stationOpticalSquare ε) ∧
      ContDiffOn ℝ ∞ v ((O ∩ B.V) ×ˢ stationOpticalSquare ε) ∧
      ∀ θ ∈ closedBall p B.r, let u₀ := fun a => u (θ,a)
        let v₀ := fun a => v (θ,a)
        ContDiffOn ℝ ∞ u₀ (stationOpticalSquare ε) ∧
        ContDiffOn ℝ ∞ v₀ (stationOpticalSquare ε) ∧
        stationOpticalEquation e (B.z θ) ε (fun a => F (θ,a)) u₀ v₀ ∧
        ∀ C ≥ R, StationWaveControl b (-b) C 9 u₀ v₀ ∧ StationWaveControl d 0 C 0 u₀ v₀ := by
  obtain ⟨u,v,hu,hv,hPos,hEq⟩ := A.patch.coefficients B
  obtain ⟨hbd,hWide⟩ := A.lengths
  have hd := B.spans.1.trans hbd
  have hCover (θ : Param) (hθ : θ ∈ closedBall p B.r) : θ ∈ O ∩ B.V :=
    ⟨A.covers hθ,B.covers hθ⟩
  have hOpen : IsOpen ((O ∩ B.V) ×ˢ stationOpticalSquare ε) :=
    (A.patch.opened.inter B.opened).prod (isOpen_Ioo.prod isOpen_Ioo)
  have hIn (θ : Param) (hθ : θ ∈ closedBall p B.r) (a : QuotientPoint)
      (hDate : -d ≤ a.1) (hCut : a.1+a.2 ≤ d) (hRadius : 0 ≤ a.2) :
      (θ,a) ∈ (O ∩ B.V) ×ˢ stationOpticalSquare ε :=
    ⟨hCover θ hθ,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  obtain ⟨R,hR,hControl⟩ := stationOpticalControl hOpen (isCompact_closedBall p B.r)
    (a := -d) (d := d) (by linarith) hIn hu hv hPos 9
  refine ⟨u,v,R,hR,hu,hv,?_⟩
  intro θ hθ
  have hMaps : MapsTo (fun a : QuotientPoint => (θ,a)) (stationOpticalSquare ε)
      ((O ∩ B.V) ×ˢ stationOpticalSquare ε) := fun _ ha => ⟨hCover θ hθ,ha⟩
  have hSmooth : ContDiffOn ℝ ∞ (fun a : QuotientPoint => (θ,a)) (stationOpticalSquare ε) :=
    contDiffOn_const.prodMk contDiffOn_id
  refine ⟨hu.comp hSmooth hMaps,hv.comp hSmooth hMaps,hEq θ (hCover θ hθ),?_⟩
  intro C hC
  exact ⟨hControl C hC θ hθ hbd.le (neg_le_neg hbd.le) 9 le_rfl,
    hControl C hC θ hθ le_rfl (neg_nonpos.mpr hd.le) 0 (Nat.zero_le 9)⟩

end QG.Scalar.Measurements.Stations
