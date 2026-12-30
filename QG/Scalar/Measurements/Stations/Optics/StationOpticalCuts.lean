import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinate
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTranslate
import QG.Scalar.Measurements.Stations.Optics.StationOpticalTransport

/-! A single odd Ward solution gives the affine reading on every smaller cut. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

theorem StationOpticalSlice.cuts {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε : ℝ} {F : QuotientPoint → QuotientPoint}
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {d t : ℝ} (ht : t ≤ 0) (he : 2*d < ε)
    {u v : QuotientPoint → ℝ} (hu : ContDiffOn ℝ ∞ u (stationOpticalSquare ε))
    (hv : ContDiffOn ℝ ∞ v (stationOpticalSquare ε))
    {P : SeedDiamondRawInputs e z τ d} (hq : P.q = A.raw d)
    (E : StationEquatorFamily (P.realize hχ hz)) :
    let r := fun p => singletonPsi e z (F p)^2*(F p).2
    let Q := fun p : QuotientPoint => (A.K (p.1+p.2)-A.K d,r p)
    StationProbeChart P d t Q u v →
    ∃ W : Label → ModeIndex → QuotientPoint → ℝ, StationWaveWard d t u v W ∧
      (∀ w m, m.type = .odd → ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
        let D := P.realize hχ hz
        W w m p = stationProbeCurl D modes m (faceWardVariation D w).1 (Q p)) ∧
      ∀ {b : ℝ} (P₀ : SeedDiamondRawInputs e z τ b), b ≤ d →
        let D₀ := P₀.realize hχ hz
        (∀ a ∈ Icc 0 D₀.rim, D₀.q (0,a) ∈ Icc 0 (2*b) ×ˢ Icc 0 b) →
        StationEquatorFamily D₀ → ∀ {C : ℝ} (V : Inverse modes D₀ true C),
          StationWaveReading V (stationProbeFace D₀) →
          ∃ X : ℝ → ℝ, StationWaveCone 0 b D₀.B X u v ∧
            StationWaveReading V (stationWaveFace b X W) ∧
            ∀ x ∈ Icc 0 b, X (D₀.affine (r (b-x,x))) = x := by
  intro r Q h
  obtain ⟨W,hWard,hCurl,hTransport⟩ := h.transport hχ hz ht E
  refine ⟨W,hWard,hCurl,?_⟩
  intro b P₀ hb D₀ hArc E₀ C V hRead
  have hbWide : 2*b < ε := (by linarith only [hb] : 2*b ≤ 2*d).trans_lt he
  have hbSmall : b < ε := by linarith only [P₀.radius_pos,hbWide]
  obtain ⟨X,hMono,hSmooth,hTip,hRim,hRadius,hLeft⟩ := A.affine hχ hz P₀ hbSmall
  have hCone : StationWaveCone 0 b D₀.B X u v := by
    refine ⟨D₀.regular.2.2.2.2.2.2.1,hMono,hSmooth,hTip,by simpa only [sub_zero] using hRim,?_⟩
    refine ⟨stationOpticalSquare ε,isOpen_Ioo.prod isOpen_Ioo,?_,hu,hv⟩
    intro p hp hSum hPos
    have hDate : p.1 ≤ b := by linarith only [hSum,hPos]
    have hRad : p.2 ≤ b := by linarith only [hSum,hp]
    exact ⟨⟨(neg_lt_zero.mpr A.width).trans_le hp,hDate.trans_lt hbSmall⟩,
      ⟨(neg_lt_zero.mpr A.width).trans_le hPos,hRad.trans_lt hbSmall⟩⟩
  refine ⟨X,hCone,hTransport P₀ hb E₀ V X (A.K b-A.K d) hRead ?_,hLeft⟩
  intro a ha
  let x := X (D₀.affine a)
  obtain ⟨hx,hr⟩ := hRadius a ha
  refine ⟨Ioo_subset_Ioc_self hx,?_,?_⟩
  · change r (b-x,x) = a at hr
    change (A.K (b-x+x)-A.K d,r (b-x,x)) = (A.K b-A.K d,a)
    rw [sub_add_cancel,hr]
  · rw [hq]
    exact A.translate hχ hz P₀ hbWide hArc d a (Ioo_subset_Ioc_self ha)

end QG.Scalar.Measurements.Stations
