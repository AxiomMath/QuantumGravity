import QG.Scalar.Geometry.Dirichlet.DualForm
import QG.Scalar.Geometry.Dirichlet.DensityCoefficients
import QG.Scalar.Geometry.Dirichlet.RateContraction
import QG.Scalar.Geometry.Dirichlet.VariationOrbit

/-! The analytic strong residual and its canonical weak and flat test formulas. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

theorem fieldValueFamily (c : Constants) : ValueFamily (fieldValues c) := by
  constructor
  · intro i j
    exact (Coefficient.const (kr i j)).add
      (Coefficient.potential ((metricInput c i j).analyticAt 0) (map_zero _))
  · exact Coefficient.potential (lapseInput.analyticAt 0) (map_zero _)
  · intro i
    exact Coefficient.potential ((shiftInput i).analyticAt 0) (map_zero _)

theorem fieldValues_origin_det (c : Constants) : 0 < (fieldValues c 0 0).metric.det := by
  simp [fieldValues_zero, flatValues]

/-- Every coefficient of the canonical quadratic rate density is analytic
in the strong coefficient algebra near the vacuum. -/
theorem fieldRateCoefficient (c : Constants) (i j : RateIndex) :
    Coefficient (fun (z : FieldInput) x => rateEntry c (fieldValues c z x) i j) :=
  (fieldValueFamily c).pair (fieldValues_origin_det c) c (rateBasis i) (rateBasis j)

private theorem fieldRateVariationCoefficient (c : Constants) (l : AuxiliarySlot) (i j : RateIndex) :
    Coefficient (fun (z : FieldInput) x => rateEntryVariation c (fieldValues c z x) l i j) :=
  (fieldValueFamily c).rateEntryVariation (fieldValues_origin_det c)
    (fun _ => (fieldValues_zero c _).trans (fieldValues_zero c 0).symm) c l i j

private def representedRates (c : Constants) (z : FieldInput) (x : Space3) : DensityRates :=
  DensityRates.ofEntry (fun i => rateValue (fieldRate c i z) x)

private theorem gradientMonomial (c : Constants) (l : AuxiliarySlot × Axis) (i j : RateIndex) :
    DualForm (fun z b x => rateEntry c (fieldValues c z x) i j *
      (rateGradientEntry l i * (representedRates c z x).entry j +
        (representedRates c z x).entry i * rateGradientEntry l j) *
      auxiliaryJetAt (testAux (ellipticAux b)) x (.inr l))
      (fun z b x => rateEntry c flatValues i j *
        (rateGradientEntry l i * (representedRates c z x).entry j +
          (representedRates c z x).entry i * rateGradientEntry l j) *
        auxiliaryJetAt (testAux (ellipticAux b)) x (.inr l)) := by
  have h := fieldRateCoefficient c i j
  have h₁ := DualForm.gradient (h.mul (.const (rateGradientEntry l i))) (fieldRate c j) l.1 l.2
  have h₂ := DualForm.gradient (h.mul (.const (rateGradientEntry l j))) (fieldRate c i) l.1 l.2
  refine (h₁.add h₂).congr (.of_forall fun z b => .of_forall fun x => ?_)
    (fun z b => .of_forall fun x => ?_)
  · simp only [representedRates, DensityRates.entry_ofEntry]
    ring
  · simp only [fieldValues_zero, representedRates, DensityRates.entry_ofEntry]
    ring

private theorem fieldResidual_dual (c : Constants) :
    DualForm
      (fun z b x => fderiv ℝ (densityAtJet c (fieldValues c z x) (representedRates c z x)) 0
        (auxiliaryJetAt (testAux (ellipticAux b)) x))
      (fun z b x => flatRateForm c (representedRates c z x)
        (ratesOfJet (auxiliaryJetAt (testAux (ellipticAux b)) x))) := by
  have hvalue := DualForm.total fun l : AuxiliarySlot => DualForm.total fun i : RateIndex =>
    DualForm.total fun j : RateIndex => DualForm.value (fieldRateVariationCoefficient c l i j)
      (fieldRate c i) (fieldRate c j) l
  have hgradient := DualForm.total fun l : AuxiliarySlot × Axis => DualForm.total fun i : RateIndex =>
    DualForm.total fun j : RateIndex => gradientMonomial c l i j
  obtain ⟨r, hr, hmetric⟩ := fieldValues_det_pos_small c
  have hpos : ∀ᶠ z in 𝓝 (0 : FieldInput), ∀ x, 0 < (fieldValues c z x).metric.det :=
    Metric.eventually_nhds_iff.mpr ⟨r, hr, fun z hz => hmetric z (by simpa only [dist_zero_right] using hz)⟩
  refine (hvalue.add hgradient).congr ?_ (fun z b => .of_forall fun x => ?_)
  · filter_upwards [hpos] with z hz b
    refine .of_forall fun x => ?_
    simpa only [representedRates, DensityRates.entry_ofEntry] using
      (densityJet_first_expand c (fieldValues c z x) (representedRates c z x)
        (auxiliaryJetAt (testAux (ellipticAux b)) x) (hz x)).symm
  · simp only [Finset.sum_const_zero, zero_add, flatRateForm_expand]

/-- The first auxiliary variation on elliptic Schwartz tests extends to an
analytic dual load. Its derivative at the vacuum is the flat rate pairing. -/
theorem representedResidual (c : Constants) :
    ∃ F : FieldInput → (Auxiliary 2 →L[ℝ] ℝ), AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
      (∀ z b, fderiv ℝ F 0 z (includeAux 2 b) = ∫ x, flatRateForm c
        (DensityRates.ofEntry (fun i => rateValue (fieldRate c i z) x))
        (ratesOfJet (auxiliaryJetAt (testAux (ellipticAux b)) x))) ∧
      (∃ ε > 0, ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε → ∀ b : TestAux,
        F (coordinates 2 y, p) (includeAux 2 b) = weakVariation c y (realizeAux p) (testAux (ellipticAux b))) := by
  obtain ⟨F, hF, hF₀, hrep, hderiv⟩ := fieldResidual_dual c
  refine ⟨F, hF, hF₀, fun z b => (hderiv z b).2, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hrep
  refine ⟨ε, hε, fun y p hy hp b => ?_⟩
  let z : FieldInput := (coordinates 2 y, p)
  have hz : dist z 0 < ε := by
    rw [dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm (hy 2)).trans
      (le_add_of_nonneg_right (norm_nonneg p))) (le_add_of_nonneg_left (Real.sqrt_nonneg _))).trans_lt hp
  change F z (includeAux 2 b) = _
  rw [(hball hz b).2, weakVariation]
  apply integral_congr_ae
  have he : ∀ᵐ x ∂volume, ∀ i, rateValue (fieldRate c i z) x =
      (baseDensityRates c y (realizeAux p) x).entry i :=
    ae_all_iff.mpr fun i => fieldRate_ae c hy p i
  filter_upwards [he] with x hx
  have hD : representedRates c z x = baseDensityRates c y (realizeAux p) x :=
    DensityRates.entry_injective (funext fun i => (DensityRates.entry_ofEntry _ i).trans (hx i))
  rw [hD, fieldValues_eq_baseDensityValues c hy p x]

end QG.Scalar.Geometry.Dirichlet
