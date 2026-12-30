import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferSource

/-! The glued development has the same offer readout on every comparison cone. -/

noncomputable section
open Filter Set QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open private d4_eventuallyEq_of_germ from QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy

/-- Shift elapsed time to the canonical clock with initial date -1. -/
def carrierCanonicalDevelopment (F : Development) : Development :=
  (fun p => F.1 (p.1+1,p.2), fun p => F.2 (p.1+1,p.2))

theorem offerDensity_of_germs {c : Constants} {F G : Development} {p : Four}
    (hg : F.1 =ᶠ[𝓝 p] G.1) (hφ : F.2 =ᶠ[𝓝 p] G.2) :
    offerDensityValues F p = offerDensityValues G p ∧
    offerDensityRates c F p = offerDensityRates c G p := by
  have hG := hg.eq_of_nhds
  have hMetric (k i j : Index) :
      d4 (fun q => F.1 q i j) k p = d4 (fun q => G.1 q i j) k p :=
    (d4_eventuallyEq_of_germ (hg.fun_comp fun g => g i j) k).eq_of_nhds
  have hScalar (k : Index) : d4 F.2 k p = d4 G.2 k p :=
    (d4_eventuallyEq_of_germ hφ k).eq_of_nhds
  have hN (k : Index) :
      d4 (fun q => lapseOf (F.1 q)) k p = d4 (fun q => lapseOf (G.1 q)) k p :=
    (d4_eventuallyEq_of_germ (hg.fun_comp lapseOf) k).eq_of_nhds
  have hV (k : Index) (i : Axis) :
      d4 (fun q => shiftOf (F.1 q) i) k p = d4 (fun q => shiftOf (G.1 q) i) k p :=
    (d4_eventuallyEq_of_germ (hg.fun_comp fun g => shiftOf g i) k).eq_of_nhds
  have hK : Kslice F.1 p = Kslice G.1 p := by
    simp only [Kslice, hG, hMetric, hV]
  exact ⟨by simp only [offerDensityValues, hG],
    by simp only [offerDensityRates, densitized, scalarPi, hG, hK, hMetric, hScalar, hN, hV]⟩

theorem CarrierDevelopedOfferSources.of_elapsed_germs
    {c : Constants} {Q S η t : ℝ} {K : ℝ≥0∞}
    {F G : ℝ → Development} {D : Set Space3}
    (h : CarrierDevelopedOfferSources c Q S η K (fun θ => carrierCanonicalDevelopment (F θ)) t univ)
    (hGerm : ∀ θ x, x ∈ D →
      (F θ).1 =ᶠ[𝓝 (t+1,x)] (G θ).1 ∧ (F θ).2 =ᶠ[𝓝 (t+1,x)] (G θ).2) :
    CarrierDevelopedOfferSources c Q S η K (fun θ => carrierCanonicalDevelopment (G θ)) t D := by
  obtain ⟨H,W,hHm,hWm,hHr,hWr,hV,hW₁,hW₂,hHv,hWv⟩ := h
  have hMove (x : Space3) : Tendsto (fun p : Four => (p.1+1,p.2)) (𝓝 (t,x)) (𝓝 (t+1,x)) :=
    ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousAt
  have hRead (θ : ℝ) (x : Space3) (hx : x ∈ D) :=
    offerDensity_of_germs (c := c)
      (F := carrierCanonicalDevelopment (F θ)) (G := carrierCanonicalDevelopment (G θ))
      ((hGerm θ x hx).1.comp_tendsto (hMove x)) ((hGerm θ x hx).2.comp_tendsto (hMove x))
  refine ⟨H,W,hHm,hWm,hHr,hWr,hV,hW₁,hW₂,?_,?_⟩
  · intro θ x hx i
    rw [hHv θ x (mem_univ _) i, (hRead θ x hx).1]
  · intro θ x hx i
    rw [hWv θ x (mem_univ _) i, (hRead θ x hx).2]

end QG.Scalar.Geometry.AuxiliaryPrice
