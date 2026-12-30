import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialValues
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowRate

/-! Uniform first-rate prices of the full harmonic Cauchy slice. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option maxRecDepth 2048

private def scalarTimeRateCoeff : RateIndex → (ValueIndex → ℝ) → ℝ
  | .inr (.inr (.inl _)) => scalarCauchyCoefficient none
  | .inr (.inr (.inr (.inl i))) => scalarCauchyCoefficient (some i)
  | _ => 0

private theorem analyticAt_scalarTimeRateCoeff (i : RateIndex) :
    AnalyticAt ℝ (scalarTimeRateCoeff i) 0 := by
  rcases i with ⟨k,a,b⟩ | ⟨a,b⟩ | ⟨⟩ | a | a | ⟨a,b⟩
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_scalarCauchyCoefficient none
  · exact analyticAt_scalarCauchyCoefficient (some a)
  · exact analyticAt_const
  · exact analyticAt_const

private theorem scalarTimeRateCoeff_sum (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    let H := baseDensityValues c y a x
    let D := baseDensityRates c y a x
    (∑ i, scalarTimeRateCoeff i (densityValueOffset H) * D.entry i) = scalarGradient c y a x 0 := by
  simp only [Fintype.sum_sum_type, scalarTimeRateCoeff, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Fintype.sum_unique, PUnit.default_eq_unit, zero_add, add_zero]
  exact scalarCauchyCoefficient_reads c y a x

private def initialRateBudget (c : Constants) (B L S : ℝ) : ℝ≥0∞ :=
  freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
    affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)

theorem initialRateBudget_lt_top (c : Constants) (B L S : ℝ) :
    initialRateBudget c B L S < ∞ :=
  ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩

/-- Every first rate, including the time rate of the scalar, has the same
carrier-independent order-45 envelope price. The ordinary cylindrical L²
rate through order 44 uses counting times spatial Lebesgue measure. -/
theorem eventually_carrierReducedRates (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∃ G : ReducedRate → ModeDensity, (∀ k l, Measurable (G k l)) ∧
        (∀ k p, p = 1 ∨ p = 2 → modeSourceNorm 45 p (G k) ≤ C *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        (∀ k, MemLp (cylinderWeightedMode 22 (G k)) 2 phaseFrequencyMeasure) ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            let H := baseDensityValues c y a x
            let D := baseDensityRates c y a x
            (∀ k i j, evalMode Q (G (k, .inl (i,j))) t x =
              (harmonicCauchyJet (liftMetric c y a x)⁻¹ (rawMetricCauchyJet c H D) k i j : ℂ)) ∧
            (∀ k, evalMode Q (G (k, .inr ())) t x = (scalarGradient c y a x k : ℂ)) := by
  obtain ⟨C₁, hC₁, hG⟩ := eventually_metricCauchyJet_cylinderL2 c B L
  obtain ⟨C₂, hC₂, hΦ⟩ := eventually_initialCarrier_cauchyRateFamily
    (fun _ : Unit => scalarTimeRateCoeff) (fun _ => analyticAt_scalarTimeRateCoeff) c B L
  let C := 1 + C₁ + C₂
  have hC : C < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC₁⟩, hC₂⟩
  have h₁ : C₁ ≤ C := (le_add_left le_rfl).trans le_self_add
  have h₂ : C₂ ≤ C := le_add_left le_rfl
  have hOne : (1 : ℝ≥0∞) ≤ C := le_self_add.trans le_self_add
  refine ⟨C, hC, ?_⟩
  filter_upwards [hG, hΦ] with S hGS hΦS
  intro Q u hu z hz hPrice
  choose G hGM hGN _ hGR using hGS Q u hu z hz hPrice
  obtain ⟨Φ, hΦM, hΦN, _, hΦR⟩ := hΦS Q u hu z hz hPrice ()
  let j : Axis → RateIndex := fun i => .inr (.inr (.inr (.inl i)))
  let M := initialRateBudget c B L S
  let G' : ReducedRate → ModeDensity := fun k =>
    k.2.elim (fun ij => G k.1 ij.1 ij.2)
      (fun _ => Fin.cases Φ (fun i => carrierFreeRates c Q u (j i)) k.1)
  have hFree (i : Axis) (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 45 p (carrierFreeRates c Q u (j i)) ≤ M := by
    obtain ⟨_, hI, hII⟩ := CarrierInput_freeBudgets (s := 45) le_rfl c hu
    rcases hp with rfl | rfl
    · exact (hI (j i)).trans le_self_add
    · exact (hII (j i)).trans le_self_add
  have hMeas : ∀ k l, Measurable (G' k l) := by
    rintro ⟨k, ⟨i,j'⟩ | ⟨⟩⟩ l
    · exact hGM k i j' l
    · induction k using Fin.cases with
      | zero => exact hΦM l
      | succ i => exact carrierFreeRates_measurable c Q u (j i) l
  have hNorm (k : ReducedRate) (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 45 p (G' k) ≤ C * M := by
    rcases k with ⟨k, ⟨i,j'⟩ | ⟨⟩⟩
    · exact (hGN k i j' p hp).trans (mul_le_mul' h₁ le_rfl)
    · induction k using Fin.cases with
      | zero => exact (hΦN p hp).trans (mul_le_mul' h₂ le_rfl)
      | succ i => exact (hFree i p hp).trans (le_mul_of_one_le_left bot_le hOne)
  refine ⟨G', hMeas, hNorm, fun k => cylinderL2_of_modeSourceNorm_two 22 (hMeas k)
    ((modeSourceNorm_order_mono (by decide : 44 ≤ 45) 2 _).trans_lt
      ((hNorm k 2 (Or.inr rfl)).trans_lt (ENNReal.mul_lt_top hC
        (initialRateBudget_lt_top c B L S)))), ?_⟩
  intro t y hy hyRead x
  dsimp only
  refine ⟨fun k i j => hGR k i j t y hy hyRead x, ?_⟩
  intro k
  induction k using Fin.cases with
  | zero =>
    change evalMode Q Φ t x = _
    rw [hΦR t y hy hyRead x, scalarTimeRateCoeff_sum]
  | succ i =>
    change evalMode Q (carrierFreeRates c Q u (j i)) t x = _
    rw [(evalMode_carrierFree_physical (s := 45) le_rfl c hu t x hyRead).2 (j i)]
    rfl

/-- The actual harmonic entrance velocity inherits both slow prices, on
any phasewise reconstruction of the same auxiliary graph. -/
theorem eventually_carrierReducedVelocitySlowBound (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ (G : ReducedRate → ModeDensity),
        (∀ j l, Measurable (G (0,j) l)) →
        (∀ j, modeSourceNorm 45 1 (G (0,j)) < ∞) →
        (∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            let H := baseDensityValues c y a x
            let D := baseDensityRates c y a x
            (∀ i j, evalMode Q (G (0, .inl (i,j))) t x =
              (harmonicCauchyJet (liftMetric c y a x)⁻¹ (rawMetricCauchyJet c H D) 0 i j : ℂ)) ∧
            evalMode Q (G (0,.inr ())) t x = (scalarGradient c y a x 0 : ℂ)) →
        ∀ j p, p = 1 ∨ p = 2 → CarrierSlowBound Q p (G (0,j)) (C * initialCarrierSlowPrice c B L S) := by
  let g (j : ReducedComponent) : RateIndex → (ValueIndex → ℝ) → ℝ :=
    j.elim (fun ij => metricCauchyCoefficient c (0,ij.1,ij.2)) (fun _ => scalarTimeRateCoeff)
  have hg (i : ReducedComponent) (j : RateIndex) : AnalyticAt ℝ (g i j) 0 := by
    rcases i with ⟨a,b⟩ | ⟨⟩
    · exact analyticAt_metricCauchyCoefficient c _ j
    · exact analyticAt_scalarTimeRateCoeff j
  obtain ⟨C, hC, h⟩ := eventually_initialCarrier_cauchySlowRateFamily g hg c B L
  refine ⟨C, hC, h.mono fun S hS Q u hu z hz hzPrice G hG hGN hGR j p hp => ?_⟩
  obtain ⟨v, hm, hn, hSlow, hRead⟩ := hS Q u hu z hz hzPrice j
  refine (hSlow p hp).congr (evalMode_injective_ae Q hm (hG j) hn (hGN j) (fun t x => ?_))
  obtain ⟨label, hy, ht⟩ := CarrierLabels.carrierEnergy c hu t
  have he := hRead t (energyData c label) hy ht x
  obtain ⟨hMetric, hScalar⟩ := hGR t (energyData c label) hy ht x
  rcases j with ⟨i,j⟩ | ⟨⟩
  · rw [hMetric i j, he]
    simp only [g, Sum.elim_inl, metricCauchyCoefficient_sum]
    rfl
  · rw [hScalar, he]
    simp only [g, Sum.elim_inr, scalarTimeRateCoeff_sum]

end QG.Scalar.Geometry.AuxiliaryPrice
