import QG.Scalar.Measurements.NullFaces.Flux.StationProbeChart
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeTranslate
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeReading

/-! A single physical homogeneous solution gives both affine Ward readings. -/

noncomputable section

open Filter Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory
open Barriers (modes)
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem stationProbeCut (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∀ (w : Label) (m : ModeIndex), m.type = .odd →
      ∀ r ∈ Ioc 0 D.rim,
        stationProbeFace D w m (D.affine r) =
          stationProbeCurl D modes m (faceWardVariation D w).1 (0,r) := by
  intro D E w m hm r hr
  obtain ⟨J,R,A,hR,hA,hW⟩ := E.probeGreen w
  obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
  have hLeaf := P.stationProbeLeaf hχ hz hR hA V modes m hm
  have hFace := (P.signedGreen_seedMasterOddField hχ hz hR hA V.gauge V.bondi
    V.metricSmooth V.metric modes m hm).2.2.2
  have hAt : (0,r) ∈ D.patch := ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr),hr.1⟩
  rw [stationProbeFace_eval D w m (Ioc_subset_Icc_self hr),← hW]
  exact ((hLeaf hAt).trans (hFace r hr)).symm

variable {d t q : ℝ} {P : SeedDiamondRawInputs e z τ q}
  {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}

/-- The spacetime metric derivative is read in the original
gauge, with no displacements in the identification on the open cone. -/
theorem StationProbeChart.ward (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D → ∃ W : Label → ModeIndex → QuotientPoint → ℝ,
      StationWaveWard d t u v W ∧ ∀ w m, m.type = .odd →
        ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
          W w m p = stationProbeCurl D modes m (faceWardVariation D w).1 (Q p) := by
  intro D E
  have hOne (w : Label) (m : ModeIndex) (hm : m.type = .odd) :
      ∃ Y : QuotientPoint → ℝ,
        StationWaveField d t 0 (stationWavePotential id u v m) Y (fun _ r => Y (d-r,r)) ∧
        ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 →
          Y p = stationProbeCurl D modes m (faceWardVariation D w).1 (Q p) := by
    obtain ⟨J,R,A,hR,hA,hW⟩ := E.probeGreen w
    obtain ⟨V⟩ := P.signedGreen_masterMove hχ hz hR hA
    obtain ⟨Y,hY,hZ⟩ := h.wave hχ hz hR hA V modes m hm
    refine ⟨Y,hY,?_⟩
    intro p ht hd hr
    obtain ⟨_,ha,hPos,_⟩ := h.interior p ht hd hr
    have hAt : Q p ∈ D.patch := ⟨ha.1,ha.2,hPos⟩
    rw [← hW]
    exact (hZ p ht hd hr).trans ((P.stationProbeLeaf hχ hz hR hA V modes m hm) hAt).symm
  choose Y hY hZ using hOne
  let W (w : Label) (m : ModeIndex) := if hm : m.type = .odd then Y w m hm else 0
  refine ⟨W,fun w m hm => ?_,fun w m hm => ?_⟩
  · simpa only [W,dite_eq_left hm] using hY w m hm
  · simpa only [W,dite_eq_left hm] using hZ w m hm

/-- The large chart restricts to the marked small chart by a translation
of the central proper clock. Only the restriction to the working band is
needed on the small cone. -/
theorem StationProbeChart.readings (h : StationProbeChart P d t Q u v)
    (hχ : Completion χ) (hz : Seed c χ θ z) (P₀ : SeedDiamondRawInputs e z τ b)
    {C C₀ : ℝ} (ht : t ≤ 0) (hb : b ≤ d) :
    let D := P.realize hχ hz
    let D₀ := P₀.realize hχ hz
    StationEquatorFamily D → StationEquatorFamily D₀ →
    ∀ (V : Inverse modes D true C) (V₀ : Inverse modes D₀ true C₀)
      (I : Band) (X X₀ : ℝ → ℝ) (s : ℝ),
      StationWaveReading V (stationProbeFace D) → StationWaveReading V₀ (stationProbeFace D₀) →
      StationWaveCone 0 d D.B X u v → I.B ≤ D₀.B →
      (∀ r ∈ Ioo 0 D.rim, let x := X (D.affine r)
        Q (d-x,x) = (0,r)) →
      (∀ r ∈ Ioo 0 D₀.rim, D₀.affine r ∈ I.range →
        let x := X₀ (D₀.affine r)
        x ∈ Ioc 0 b ∧ Q (b-x,x) = (s,r) ∧
          D₀.q =ᶠ[𝓝 (0,r)] fun p => D.q (p.1+s,p.2)) →
      ∃ W : Label → ModeIndex → QuotientPoint → ℝ, StationWaveWard d t u v W ∧
        StationWaveReading V (stationWaveFace d X W) ∧
        StationOddReading V₀ I (stationWaveFace b X₀ W) := by
  intro D D₀ E E₀ V V₀ I X X₀ s hRead hRead₀ hCone hB hBig hSmall
  obtain ⟨W,hW,hCurl⟩ := h.ward hχ hz E
  refine ⟨W,hW,hRead.congr ?_,(hRead₀.band (sub_nonneg.mpr I.inside.2.le) hB).congr ?_⟩
  · intro w m hm a ha
    rw [← stationFluxAffine_image D] at ha
    obtain ⟨r,hr,rfl⟩ := ha
    let x := X (D.affine r)
    have har : D.affine r ∈ Ioo 0 D.B := by rw [← stationFluxAffine_image D]; exact ⟨r,hr,rfl⟩
    have hx : 0 < x := hCone.tip.ge.trans_lt
      (hCone.coord (left_mem_Icc.mpr hCone.length.le) (Ioo_subset_Icc_self har) har.1)
    have hxd : x ≤ d := by simpa only [sub_zero] using (hCone.maps (Ioo_subset_Icc_self har)).2
    change _ = W w m (d-x,x)
    rw [hCurl w m hm (d-x,x) (ht.trans (sub_nonneg.mpr hxd)) (by simp) hx,
      show Q (d-x,x) = (0,r) from hBig r hr]
    exact stationProbeCut P hχ hz E w m hm r (Ioo_subset_Ioc_self hr)
  · intro w m hm a ha
    have ha' : a ∈ Ioo 0 D₀.B := Ioo_subset_Ioo (sub_nonneg.mpr I.inside.2.le) hB ha
    rw [← stationFluxAffine_image D₀] at ha'
    obtain ⟨r,hr,rfl⟩ := ha'
    let x := X₀ (D₀.affine r)
    obtain ⟨hx,hQ,hq⟩ := hSmall r hr ha
    have ht' : t ≤ b-x := ht.trans (sub_nonneg.mpr hx.2)
    have hd : b-x+x ≤ d := by rw [sub_add_cancel]; exact hb
    obtain ⟨_,hAt,hp,_⟩ := h.interior (b-x,x) ht' hd hx.1
    have hD : (s,r) ∈ D.patch := hQ ▸ (show Q (b-x,x) ∈ D.patch from ⟨hAt.1,hAt.2,hp⟩)
    have hD₀ : (0,r) ∈ D₀.patch := ⟨P₀.zero_u,P₀.arc (Ioo_subset_Icc_self hr),hr.1⟩
    change _ = W w m (b-x,x)
    rw [hCurl w m hm (b-x,x) ht' hd hx.1,show Q (b-x,x) = (s,r) from hQ]
    exact (stationProbeCut P₀ hχ hz E₀ w m hm r (Ioo_subset_Ioc_self hr)).trans
      (stationProbeCurl_translate D₀ D hD₀ hD hq modes m (faceWardVariation D₀ w).1)

end QG.Scalar.Measurements.Stations
