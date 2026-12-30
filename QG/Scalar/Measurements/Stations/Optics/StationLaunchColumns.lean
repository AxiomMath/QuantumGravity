import QG.Scalar.Fields.Flight.Optics.FlightOpticalColumns
import QG.Scalar.Measurements.Stations.Waves.StationWaveSigned

/-! Physical monochromatic columns and signed comparison on a compact launch window. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Fields
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {b d l : ℝ} {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}

/-- The compact set of launch times is chosen before the tolerance. The
same physical probe sees the full cone there, up to the characteristic. -/
theorem StationWaveWard.launchWindow (h : StationWaveWard d (-b) u v W)
    (hb : 0 < b) (hd : b < d) (hl : l < b)
    {J : Set ℝ} (hc : IsCompact J) (hJ : J ⊆ Ioo 0 l) (I : Band) (X : ℝ → ℝ) :
    ∃ (g : ℝ → ℝ) (χ₀ : QuotientPoint → ℝ) (P : StationWaveProbes I X b (-b) 0 l u v g),
      StationWaveWindow 0 l d χ₀ ∧
      (∀ z : QuotientPoint, z.1 ∈ J → 0 ≤ z.2 → z.1+z.2 ≤ b → χ₀ z = 1) ∧
      P.trace = stationWaveFace b X W ∧
      (∀ w m, m.type = .odd → ∀ s,
        ⇑(P.path w m s) =ᵐ[volume] fun x => stationWaveLoad χ₀ (W w m) (s,x)) := by
  obtain ⟨K,hK,hJK,hSub⟩ := exists_compact_between hc isOpen_Ioo hJ
  obtain ⟨g,_,_,hs,hg⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hc.isClosed hJK
  have hk : tsupport g ⊆ K := by
    change closure (Function.support g) ⊆ K
    rw [hs]
    exact closure_minimal interior_subset hK.isClosed
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport _) hk
  obtain ⟨χ₀,hχ,hOne⟩ := stationWaveWindow hd hgc (hk.trans hSub)
  obtain ⟨P,hP,hRead⟩ := h.probes hd.le (neg_nonpos.mpr hb.le) (hl.trans hd) hχ X I hOne
  refine ⟨g,χ₀,P,hχ,?_,hP,hRead⟩
  intro z hz hx hu
  have hsg : z.1 ∈ tsupport g := subset_tsupport g (show g z.1 ≠ 0 from
    ((hg z.1).mp hz).trans_ne one_ne_zero)
  exact (hOne z hsg hx hu).eq_of_nhds

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {τ ε cap : ℝ} {p θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- A single signed comparison bound works across the closed prior, the two inverse levels,
and all launch windows. -/
theorem StationOpticalPair.launchUniform (A : StationOpticalPair B d ε cap O Q) :
    ∃ L > (0:ℝ), ∀ {θ : Param}, θ ∈ closedBall p B.r →
    ∀ {C C₁ : ℝ} (V : Inverse modes (B.D θ) true C)
      (V₁ : Inverse modes (A.large.D θ) true C₁),
    StationWaveReading V (stationProbeFace (B.D θ)) →
    StationWaveReading V₁ (stationProbeFace (A.large.D θ)) →
    ∀ {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ},
    StationOpticalWard e hχ θ (B.z θ) τ d (-b) (fun s => Q (θ,s)) u v W →
    ∀ {l : ℝ} (hl : 0 < l), l < d →
    ∀ {χ₀ : QuotientPoint → ℝ}, StationWaveWindow 0 l d χ₀ →
    ∀ {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g),
    (∀ w m, m.type = .odd → ∀ s,
      ⇑(P.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r)) →
    ∀ T : Tangent,
      (∀ K, P.tests c T hl K → StationWaveSigned L K) ∧
      ∃ K : StationWaveColumns, P.tests c T hl K ∧
        ∀ i (y : flightRadialCore), ∃ U Z,
          FlightWavePair c T (fun w => ⟪stationWaveCoeff hl (P.path w) i,y.val⟫_ℂ) U Z ∧
          K i y.val = U + Complex.I • Z := by
  obtain ⟨_,_,R,hR,_,_,hCoeff⟩ := A.coefficients
  obtain ⟨L,hL,hSigned⟩ := stationWaveSigned_of_ward hR
  refine ⟨L,hL,?_⟩
  intro θ hθ C C₁ V V₁ hV hV₁ u v W hWard
  obtain ⟨hu,hv,hUV,hBound⟩ := hCoeff θ hθ
  obtain ⟨W',_,_,_,J,_,_,hW',hWard',_,hCone,_,hRead,_⟩ :=
    A.readings hθ V V₁ hV hV₁ hu hv hUV
  have ht : -b < 0 := neg_lt_zero.mpr B.spans.1
  have hε : d < ε := by linarith only [A.lengths.1,A.lengths.2,B.spans.1]
  obtain ⟨S⟩ := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at S
  intro l hl hd χ₀ hWindow I X g P hPath T
  refine ⟨?_,flight_optical_columns A hθ V V₁ hV hV₁ hl hd hWindow hWard P hPath T⟩
  intro K hTest
  obtain ⟨P',_,hPath'⟩ := hW'.probes (g := 0) A.lengths.1.le ht.le hd hWindow X I
    (by simp [tsupport_zero])
  have hEq : P'.path = P.path := by
    funext w m
    by_cases hm : m.type = .odd
    · funext s
      have hLoad := hPath w m hm s
      rw [flight_optical_load S ht hε hWard hWard' hWindow w hm] at hLoad
      exact Lp.ext ((hPath' w m hm s).trans hLoad.symm)
    · rw [P'.odd w m hm,P.odd w m hm]
  refine hSigned J hl hd hCone (hBound R le_rfl).2 hWindow
    (hW'.restrict le_rfl ht.le) hRead T K P' ?_ hPath'
  unfold StationWaveProbes.tests
  rw [hEq]
  exact hTest

/-- The outer physical inverse controls the sum over negative frequencies
for every test window. The actual two readings fix the columns on the
smooth radial core, including their complex polarizations. -/
theorem StationOpticalPair.launchColumns (A : StationOpticalPair B d ε cap O Q)
    (hθ : θ ∈ closedBall p B.r)
    {C C₁ : ℝ} (V : Inverse modes (B.D θ) true C)
    (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ d (-b) (fun s => Q (θ,s)) u v W) :
    ∃ L > (0:ℝ), ∀ {l : ℝ} (hl : 0 < l), l < d →
    ∀ {χ₀ : QuotientPoint → ℝ}, StationWaveWindow 0 l d χ₀ →
    ∀ {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g),
    (∀ w m, m.type = .odd → ∀ s,
      ⇑(P.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r)) →
    ∀ T : Tangent,
      (∀ K, P.tests c T hl K → StationWaveSigned L K) ∧
      ∃ K : StationWaveColumns, P.tests c T hl K ∧
        ∀ i (y : flightRadialCore), ∃ U Z,
          FlightWavePair c T (fun w => ⟪stationWaveCoeff hl (P.path w) i,y.val⟫_ℂ) U Z ∧
          K i y.val = U + Complex.I • Z := by
  obtain ⟨L,hL,launch⟩ := A.launchUniform
  exact ⟨L,hL,launch hθ V V₁ hV hV₁ hWard⟩

end QG.Scalar.Measurements.Stations
