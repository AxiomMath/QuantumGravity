import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.FieldMargins
import QG.Scalar.Geometry.Dirichlet.RateCoefficient
import QG.Canonical.EnergyForm

/-! The canonical zero-source action extends analytically in the strong chart. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The coefficient germs give an analytic action on the completed phase and
auxiliary pair. On smooth free data its integral density identity holds before
imposing smoothness or stationarity of the realized auxiliary. -/
theorem strongAction_of_coefficients (c : Constants)
    (h : ∀ i j, Coefficient (fun (z : FieldInput) x => rateEntry c (fieldValues c z x) i j)) :
    ∃ A : FieldInput → ℝ, AnalyticAt ℝ A 0 ∧ A 0 = 0 ∧
      ∃ r > (0 : ℝ),
        (∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < r →
          (∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) →
          A (coordinates 2 y, p) = Energy.action c y 0 (realizeAux p)) ∧
        ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < r →
          A (coordinates 2 y, p) = ∫ x, densityRatePair c (baseDensityValues c y (realizeAux p) x)
            (baseDensityRates c y (realizeAux p) x) (baseDensityRates c y (realizeAux p) x) := by
  have hmul (i j : RateIndex) := (h i j).times_rate (fieldRate c i)
  choose P hP hP₀ _ hP_ae using hmul
  let A : FieldInput → ℝ := fun z => ∑ i, ∑ j,
    ⟪rateValue (P i j z), rateValue (fieldRate c j z)⟫_ℝ
  have hA : AnalyticAt ℝ A 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact ((innerSL ℝ : RealL2 →L[ℝ] RealL2 →L[ℝ] ℝ).analyticAt_bilinear _).comp
      (((rateValue.analyticAt _).comp (hP i j)).prod ((rateValue ∘L fieldRate c j).analyticAt 0))
  have hA₀ : A 0 = 0 := by simp [A, hP₀]
  have hall : ∀ᶠ z in 𝓝 (0 : FieldInput), ∀ i j,
      ⇑(rateValue (P i j z)) =ᵐ[volume] fun x =>
        rateEntry c (fieldValues c z x) i j * rateValue (fieldRate c i z) x :=
    eventually_all.mpr fun i => eventually_all.mpr (hP_ae i)
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hIntegral (y : Amp) (p : Auxiliary 2) (hy : SmoothEnergy y) (hsmall : xNorm 2 y + ‖p‖ < s) :
      A (coordinates 2 y, p) = ∫ x, densityRatePair c (baseDensityValues c y (realizeAux p) x)
        (baseDensityRates c y (realizeAux p) x) (baseDensityRates c y (realizeAux p) x) := by
    let z : FieldInput := (coordinates 2 y, p)
    let H := baseDensityValues c y (realizeAux p)
    let D := baseDensityRates c y (realizeAux p)
    have hz : dist z 0 < s := by
      rw [dist_zero_right, Prod.norm_def]
      exact (max_le ((coordinates_norm_le_xNorm (hy 2)).trans
        (le_add_of_nonneg_right (norm_nonneg p))) (le_add_of_nonneg_left (Real.sqrt_nonneg _))).trans_lt hsmall
    let T (i j : RateIndex) (x : Space3) := rateEntry c (H x) i j * (D x).entry i * (D x).entry j
    have hprod (i j : RateIndex) : (fun x => rateValue (P i j z) x * rateValue (fieldRate c j z) x)
        =ᵐ[volume] T i j := by
      filter_upwards [hball hz i j, fieldRate_ae c hy p i, fieldRate_ae c hy p j] with x h₁ h₂ h₃
      rw [h₁, h₂, h₃, fieldValues_eq_baseDensityValues c hy p x]
    have hterm (i j : RateIndex) : Integrable (T i j) :=
      ((Lp.memLp (rateValue (P i j z))).integrable_mul (Lp.memLp (rateValue (fieldRate c j z)))).congr
        (hprod i j)
    simp_rw [densityRatePair_expand]
    change (∑ i, ∑ j, ⟪rateValue (P i j z), rateValue (fieldRate c j z)⟫_ℝ) =
      ∫ x, ∑ i, ∑ j, T i j x
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => hterm i j]
    apply Finset.sum_congr rfl
    intro j _
    rw [L2.inner_def]
    exact integral_congr_ae (by simpa only [Real.inner_apply] using hprod i j)
  obtain ⟨m, hm, hreg⟩ := realizeAux_regularPoint c
  obtain ⟨f, hf, hfin⟩ := realizeAux_finite c
  refine ⟨A, hA, hA₀, min s (min m f), lt_min hs (lt_min hm hf), ?_, ?_⟩
  · intro y p hy hsmall hp
    have hs' := hsmall.trans_le (min_le_left _ _)
    have hm' := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hf' := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hregular := hreg y p hy hm' hp
    rw [hIntegral y p hy hs', Energy.action_eq_first hregular (hfin y p hy hf')]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [Energy.source_off c y 0 (realizeAux p) x rfl, add_zero, firstDensity_eq_ratePair]
    rfl
  · exact fun y p hy hsmall => hIntegral y p hy (hsmall.trans_le (min_le_left _ _))

end QG.Scalar.Geometry.Dirichlet
