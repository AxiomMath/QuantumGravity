import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockCentreCut

/-! The canonical crop-limit law is the exact centre Fourier support test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.ReleasedColumn (ReleaseIndex completedMomentum momentumFourier)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open private cropped from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

local instance literalMomentumMeasurableSpace : MeasurableSpace x.H.E := borel _
local instance literalMomentumBorelSpace : BorelSpace x.H.E := ⟨rfl⟩

private abbrev rebracket : ((Front.Fine × ℝ) × Space3) ≃ᵐ ReleaseIndex :=
  MeasurableEquiv.prodAssoc

private abbrev releaseMeasure (μ : Measure Front.Fine) :=
  μ.prod (volume : Measure (ℝ × Space3))

private abbrev groupedMeasure (μ : Measure Front.Fine) :=
  (μ.prod (volume : Measure ℝ)).prod (volume : Measure Space3)

private theorem rebracket_measurePreserving (μ : Measure Front.Fine) :
    MeasurePreserving rebracket (groupedMeasure μ) (releaseMeasure μ) :=
  measurePreserving_prodAssoc μ volume volume

private def groupedSource (μ : Measure Front.Fine) (g : Lp x.H.E 2 (releaseMeasure μ)) :
    Lp x.H.E 2 (groupedMeasure μ) :=
  Lp.compMeasurePreserving rebracket (rebracket_measurePreserving μ) g

/-- The completed input's centre transform on the original fine-label, age, and centre carrier. -/
def literalCentreMomentum (μ : Measure Front.Fine) (g : Lp x.H.E 2 (releaseMeasure μ)) :
    Lp x.H.E 2 (releaseMeasure μ) :=
  Lp.compMeasurePreserving rebracket.symm ((rebracket_measurePreserving μ).symm rebracket)
    (productCentreMomentum (H := x.H) (groupedSource μ g))

private theorem momentumFourier_congr {H : Hilbert} {f g : Space3 → H.E}
    (h : f =ᵐ[volume] g) (p : Space3) :
    momentumFourier (H := H) f p = momentumFourier (H := H) g p := by
  unfold momentumFourier
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with y hy using congrArg (fun z => cis (-⟪y,p⟫_ℝ) • z) hy

private def literalCrops (μ : Measure Front.Fine) (g : Lp x.H.E 2 (releaseMeasure μ))
    (n : ℕ) (p : ReleaseIndex) : x.H.E :=
  momentumFourier (H := x.H) (cropped (fun y => g (p.1,p.2.1,y)) n) p.2.2

private theorem groupedCrops_ae (μ : Measure Front.Fine) (g : Lp x.H.E 2 (releaseMeasure μ))
    (n : ℕ) :
    (fun p : (Front.Fine × ℝ) × Space3 =>
      momentumFourier (H := x.H)
        (cropped (fun y => groupedSource μ g (p.1,y)) n) p.2) =ᵐ[groupedMeasure μ]
      literalCrops μ g n ∘ rebracket := by
  have h := Measure.ae_ae_eq_curry_of_prod
    (Lp.coeFn_compMeasurePreserving g (rebracket_measurePreserving μ))
  have h' : ∀ᵐ u ∂μ.prod (volume : Measure ℝ),
      ∀ p : Space3, momentumFourier (H := x.H) (cropped (fun y => groupedSource μ g (u,y)) n) p =
        literalCrops μ g n (u.1,u.2,p) := by
    filter_upwards [h] with u hu p
    apply momentumFourier_congr
    filter_upwards [hu] with y hy
    change groupedSource μ g (u,y) = g (u.1,u.2,y) at hy
    simp only [cropped, hy]
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  exact h'.mono fun u hu => ae_of_all _ hu
  exact measurableSet_eq_fun
    (croppedMomentum_measurable (Lp.stronglyMeasurable (groupedSource μ g)).measurable n)
    (croppedMomentum_measurable ((Lp.stronglyMeasurable g).measurable.comp rebracket.measurable) n)

private theorem literalCentreMomentum_rebracket (μ : Measure Front.Fine)
    (g : Lp x.H.E 2 (releaseMeasure μ)) :
    (literalCentreMomentum μ g : ReleaseIndex → x.H.E) ∘ rebracket
      =ᵐ[groupedMeasure μ] productCentreMomentum (H := x.H) (groupedSource μ g) := by
  let hm := rebracket_measurePreserving μ
  have hcoe := Lp.coeFn_compMeasurePreserving
    (productCentreMomentum (H := x.H) (groupedSource μ g)) (hm.symm rebracket)
  filter_upwards [hm.quasiMeasurePreserving.ae hcoe] with p hp
  change literalCentreMomentum μ g (rebracket p) =
    productCentreMomentum (H := x.H) (groupedSource μ g) (rebracket.symm (rebracket p)) at hp
  rwa [MeasurableEquiv.symm_apply_apply] at hp

/-- Across the unmodified fine labels and ages, the input and its momentum
image share the same Plancherel section. -/
theorem literalCentreMomentum_sections (μ : Measure Front.Fine) (g : Lp x.H.E 2 (releaseMeasure μ)) :
    ∀ᵐ u : Front.Fine × ℝ ∂μ.prod (volume : Measure ℝ), ∃ v : CentreL2 x.H,
      v =ᵐ[volume] (fun y => g (u.1,u.2,y)) ∧
      centreMomentum v =ᵐ[volume] (fun p => literalCentreMomentum μ g (u.1,u.2,p)) := by
  let C := QG.Scalar.Microscopic.ClockFibreL2.hilbertProductFubini (H := x.H.E)
    (μ := μ.prod (volume : Measure ℝ)) (ν := (volume : Measure Space3))
  have hg := Measure.ae_ae_eq_curry_of_prod
    (Lp.coeFn_compMeasurePreserving g (rebracket_measurePreserving μ))
  have hm := Measure.ae_ae_eq_curry_of_prod (literalCentreMomentum_rebracket μ g)
  filter_upwards [hg, hm, QG.Scalar.Microscopic.ClockFibreL2.hilbertProductFubini_ae (groupedSource μ g),
    productCentreMomentum_sections (H := x.H) (groupedSource μ g)] with u hinput houtput hsrc htr
  exact ⟨C (groupedSource μ g) u, hsrc.trans hinput, htr.symm.trans houtput.symm⟩

/-- The cutoff prescribed as a limit of centre truncations converges on the
physical coefficient measure to the centre transform. -/
theorem literalCentreMomentum_tendsto (μ : Measure Front.Fine)
    (g : Lp x.H.E 2 (releaseMeasure μ)) :
    Tendsto (fun n : ℕ => eLpNorm (literalCrops μ g n - (literalCentreMomentum μ g : ReleaseIndex → x.H.E))
      2 (releaseMeasure μ)) atTop (𝓝 0) := by
  have h := productCentreMomentum_tendsto (H := x.H) (groupedSource μ g)
  have hm := rebracket_measurePreserving μ
  have hread := literalCentreMomentum_rebracket μ g
  have hNorm (f : ReleaseIndex → x.H.E) :
      eLpNorm (f ∘ rebracket) 2 (groupedMeasure μ) = eLpNorm f 2 (releaseMeasure μ) := by
    rw [← hm.map_eq, rebracket.measurableEmbedding.eLpNorm_map_measure]
  refine h.congr fun n => ?_
  exact (eLpNorm_congr_ae ((groupedCrops_ae μ g n).sub hread.symm)).trans
    (hNorm (literalCrops μ g n - (literalCentreMomentum μ g : ReleaseIndex → x.H.E)))

/-- The exact momentum hypothesis in the completed input has its literal support
on the dyad and centre momentum ball tested by the lifted transform. -/
theorem completedMomentum_iff_literalCentreMomentum (μ : Measure Front.Fine)
    (j : ℕ) (g : Lp x.H.E 2 (releaseMeasure μ)) :
    completedMomentum μ j g ↔ ∀ᵐ p : ReleaseIndex ∂releaseMeasure μ,
      literalCentreMomentum μ g p ≠ 0 → p.1.1.1 = j ∧ ‖p.2.2‖ ≤ (r j) / 50 := by
  have h := literalCentreMomentum_tendsto μ g
  constructor
  · rintro ⟨f, _, hf, hlim⟩
    have hlim' : Tendsto (fun n => eLpNorm (literalCrops μ g n - f) 2 (releaseMeasure μ))
        atTop (𝓝 0) := hlim
    have heq : (literalCentreMomentum μ g : ReleaseIndex → x.H.E) =ᵐ[releaseMeasure μ] f :=
      tendstoInMeasure_ae_unique
        (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h)
        (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hlim')
    filter_upwards [heq, hf] with p hp hs hn
    exact hs (fun hz => hn (hp.trans hz))
  · exact fun hs => ⟨literalCentreMomentum μ g, Lp.memLp _, hs, h⟩

end QG.Scalar.Microscopic.ReleasedClockResolution
