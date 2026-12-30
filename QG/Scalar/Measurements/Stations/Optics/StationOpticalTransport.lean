import QG.Scalar.Measurements.NullFaces.Flux.StationProbeWard

/-! One auxiliary Ward solution supplies the affine reading on every
cut whose chart germ agrees up to translation of the proper clock. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory
open Barriers (modes)
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ q d t : ℝ} {χ : Test} {θ : Param}

theorem StationProbeChart.transport {P : SeedDiamondRawInputs e z τ q}
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) (ht : t ≤ 0)
    (E : StationEquatorFamily (P.realize hχ hz)) :
    ∃ W : Label → ModeIndex → QuotientPoint → ℝ, StationWaveWard d t u v W ∧
      (∀ w m, m.type = .odd → ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
        let D := P.realize hχ hz
        W w m p = stationProbeCurl D modes m (faceWardVariation D w).1 (Q p)) ∧
      ∀ {b : ℝ} (P₀ : SeedDiamondRawInputs e z τ b), b ≤ d →
        let D₀ := P₀.realize hχ hz
        StationEquatorFamily D₀ → ∀ {C : ℝ} (V : Inverse modes D₀ true C)
          (X : ℝ → ℝ) (s : ℝ),
          StationWaveReading V (stationProbeFace D₀) →
          (∀ r ∈ Ioo 0 D₀.rim, let x := X (D₀.affine r)
            x ∈ Ioc 0 b ∧ Q (b-x,x) = (s,r) ∧
              D₀.q =ᶠ[𝓝 (0,r)] fun p => P.q (p.1+s,p.2)) →
          StationWaveReading V (stationWaveFace b X W) := by
  obtain ⟨W,hW,hCurl⟩ := h.ward hχ hz E
  refine ⟨W,hW,hCurl,?_⟩
  intro b P₀ hb D₀ E₀ C V X s hRead hMatch
  apply hRead.congr
  intro w m hm a ha
  rw [← stationFluxAffine_image D₀] at ha
  obtain ⟨r,hr,rfl⟩ := ha
  let x := X (D₀.affine r)
  obtain ⟨hx,hQ,hq⟩ := hMatch r hr
  have ht' : t ≤ b-x := ht.trans (sub_nonneg.mpr hx.2)
  have hd : b-x+x ≤ d := (sub_add_cancel b x).le.trans hb
  obtain ⟨_,hAt,hPos,_⟩ := h.interior (b-x,x) ht' hd hx.1
  have hAux : (s,r) ∈ (P.realize hχ hz).patch :=
    hQ ▸ (show Q (b-x,x) ∈ (P.realize hχ hz).patch from ⟨hAt.1,hAt.2,hPos⟩)
  have hCut : (0,r) ∈ D₀.patch := ⟨P₀.zero_u,P₀.arc (Ioo_subset_Icc_self hr),hr.1⟩
  change _ = W w m (b-x,x)
  rw [hCurl w m hm (b-x,x) ht' hd hx.1, show Q (b-x,x) = (s,r) from hQ]
  exact (stationProbeCut P₀ hχ hz E₀ w m hm r (Ioo_subset_Ioc_self hr)).trans
    (stationProbeCurl_translate D₀ (P.realize hχ hz) hCut hAux hq modes m
      (faceWardVariation D₀ w).1)

end QG.Scalar.Measurements.Stations
