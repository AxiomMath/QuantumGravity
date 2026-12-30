import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPricedHarmonicCauchyBudget

/-! The covariant metric offset and scalar on the priced harmonic Cauchy slice. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry.Dirichlet

private abbrev CarrierValueSlot := ValueIndex ⊕ Unit

private def covariantValue (j : ReducedComponent) (v : CarrierValueSlot → ℝ) : ℝ :=
  let H := perturbValues (valueCoordinateMap (fun i => v (.inl i)))
  j.elim
    (fun ij => assemble H.metric (1 + H.lapseCorrection) H.shift ij.1 ij.2 -
      flat4 ij.1 ij.2)
    (fun u => v (.inr u))

private theorem covariantValue_zero (j : ReducedComponent) : covariantValue j 0 = 0 := by
  cases j with
  | inl ij =>
    let H := perturbValues (valueCoordinateMap 0)
    change assemble H.metric (1 + H.lapseCorrection) H.shift ij.1 ij.2 -
      flat4 ij.1 ij.2 = 0
    simp [H, flatValues, flat4]
  | inr u => rfl

private theorem analyticAt_covariantValue (j : ReducedComponent) :
    AnalyticAt ℝ (covariantValue j) 0 := by
  have h (i : CarrierValueSlot) : AnalyticAt ℝ (fun z : CarrierValueSlot → ℝ => z i) 0 :=
    (ContinuousLinearMap.proj i : (CarrierValueSlot → ℝ) →L[ℝ] ℝ).analyticAt _
  cases j with
  | inr u => exact h (.inr u)
  | inl ij =>
    have hm (i j : Axis) :
        AnalyticAt ℝ (fun v : CarrierValueSlot → ℝ => (1 : Mat3) i j + v (.inl (.inl (i,j)))) 0 :=
      analyticAt_const.fun_add (h _)
    have hn : AnalyticAt ℝ (fun v : CarrierValueSlot → ℝ => 1 + v (.inl (.inr (.inl ())))) 0 :=
      analyticAt_const.fun_add (h _)
    have hb (i : Axis) : AnalyticAt ℝ
        (fun v : CarrierValueSlot → ℝ => ∑ k, ((1 : Mat3) i k + v (.inl (.inl (i,k)))) *
          v (.inl (.inr (.inr k)))) 0 :=
      Finset.analyticAt_fun_sum _ fun k _ => (hm i k).fun_mul (h _)
    rcases ij with ⟨i,j⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        exact (((hn.fun_pow 2).fun_neg).fun_add (Finset.analyticAt_fun_sum _ fun i _ =>
          (hb i).fun_mul (h _))).fun_sub analyticAt_const
      | succ j => exact (hb j).fun_sub analyticAt_const
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hb i).fun_sub analyticAt_const
      | succ j => exact (hm i j).fun_sub analyticAt_const

private def initialValueBudget (c : Constants) (B L S : ℝ) : ℝ≥0∞ :=
  (freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)

theorem initialValueBudget_lt_top (c : Constants) (B L S : ℝ) :
    initialValueBudget c B L S < ∞ :=
  ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨freeCarrierConstant_lt_top c, ENNReal.one_lt_top⟩)
      ENNReal.ofReal_lt_top, ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩

private theorem initialValueBudget_tendsto (c : Constants) (B L : ℝ) :
    Tendsto (initialValueBudget c B L) atTop (𝓝 0) := by
  have hlim (d : ℝ) : Tendsto (fun S => ENNReal.ofReal (d * weakScale S ^ 2)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((weakScale_tendsto_zero.pow 2).const_mul d)
    change Tendsto (fun S => ENNReal.ofReal (d * weakScale S ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (d * (0 : ℝ) ^ 2))) at h
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, ENNReal.ofReal_zero] using h
  change Tendsto (fun S => (freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)) atTop (𝓝 0)
  simpa only [mul_zero, add_zero] using
    (ENNReal.Tendsto.const_mul (hlim B)
      (Or.inr (ENNReal.add_lt_top.mpr ⟨freeCarrierConstant_lt_top c, ENNReal.one_lt_top⟩).ne)).add
        (ENNReal.Tendsto.const_mul (hlim L) (Or.inr affineValueConstant_lt_top.ne))

/-- The metric offset and scalar are represented in weighted L¹ without
requiring a cylindrical L² norm of the metric or its Newton tail. The bound
is uniform over all phases, carrier frequencies and profiles in the original
order-45 input ball. -/
theorem eventually_carrierReducedValues (c : Constants) (B L : ℝ) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∃ V : ReducedComponent → ModeDensity,
        (∀ j l, Measurable (V j l)) ∧ (∀ j, ModeConjugateSymmetric (V j)) ∧
        (∀ j, modeSourceNorm 45 1 (V j) ≤ K *
          ((freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) +
            affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            (∀ i j, evalMode Q (V (.inl (i,j))) t x =
              ((liftMetric c y a x i j - flat4 i j : ℝ) : ℂ)) ∧
            evalMode Q (V (.inr ())) t x = (position y sc x : ℂ) := by
  obtain ⟨r, hr, K, hK, A, hA⟩ := finiteAnalyticMode_substitution 45 covariantValue analyticAt_covariantValue
  let b := initialValueBudget c B L
  have hb := initialValueBudget_tendsto c B L
  have hN : normalizedProductConstant 45 * (Fintype.card CarrierValueSlot : ℝ≥0∞) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (by simp)
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  have h₁ : Tendsto (fun S => ‖(auxFourierNormalization : ℂ)‖ₑ * b S) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb
      (Or.inr (show ‖(auxFourierNormalization : ℂ)‖ₑ < ∞ from enorm_lt_top).ne)
  have h₂ : Tendsto (fun S => normalizedProductConstant 45 *
      ((Fintype.card CarrierValueSlot : ℝ≥0∞) * b S)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using ENNReal.Tendsto.const_mul hb (Or.inr hN.ne)
  refine ⟨K, hK, ?_⟩
  filter_upwards [h₁.eventually_lt_const hr', h₂.eventually_lt_const hr'] with S hE hT
  intro Q u hu z hz hPrice
  let F : CarrierValueSlot → ModeDensity :=
    Sum.elim (affineCarrierValues 45 (carrierFreeValues c u) z) (fun _ => harmonic (u.q sc))
  obtain ⟨hScalar, hScalarRead⟩ := carrier_scalarConfiguration hu
  have hF : ∀ i l, Measurable (F i l) := by
    rintro (i|i) l
    · exact affineCarrierValues_measurable (carrierFreeValues_measurable c u) z i l
    · exact carrier_harmonic_measurable ((u.regular sc).1.2.1 0).continuous l
  have hReal : ∀ i, ModeConjugateSymmetric (F i) := by
    rintro (i|i)
    · exact affineCarrierValues_reality (carrierFreeValues_reality c u) hz i
    · exact carrier_harmonic_reality (u.q sc)
  have hzE : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hPrice
  have hFcost : ∀ i, modeSourceNorm 45 1 (F i) ≤ b S := by
    rintro (i|i)
    · exact (affineCarrierValues_bound z i).trans (add_le_add
        (((CarrierInput_freeBudgets (s := 45) le_rfl c hu).1 i).trans
          (mul_le_mul' le_self_add le_rfl)) (mul_le_mul_right hzE _))
    · exact hScalar.trans (calc
        _ = 1 * ENNReal.ofReal (B * weakScale S ^ 2) := (one_mul _).symm
        _ ≤ (freeCarrierConstant c + 1) * ENNReal.ofReal (B * weakScale S ^ 2) :=
          mul_le_mul' (le_add_left le_rfl) le_rfl
        _ ≤ b S := le_self_add)
  have hsubst (j : ReducedComponent) :=
    (hA j).1 F (b S) hF hFcost (initialValueBudget_lt_top c B L S) hE.le hT.le
  refine ⟨fun j => modeTaylorSeries (A j) F, fun j => (hsubst j).1,
    fun j => modeTaylorSeries_reality (A j) hReal, fun j => (hsubst j).2.1, ?_⟩
  intro t y hy hRead x
  let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
  let v : CarrierValueSlot → ℝ :=
    Sum.elim (densityValueOffset (baseDensityValues c y a x)) (fun _ => position y sc x)
  have hread : ∀ i, evalMode Q (F i) t x = (v i : ℂ) := by
    rintro (i|i)
    · exact (evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t hy hRead x).1 i
    · exact (hScalarRead t x).trans (congrArg Complex.ofReal (congrFun (hRead sc).1 x).symm)
  have hvalue (j : ReducedComponent) :
      evalMode Q (modeTaylorSeries (A j) F) t x = (covariantValue j v : ℂ) := by
    simpa only [covariantValue_zero, Complex.ofReal_zero, zero_add] using (hsubst j).2.2 Q t x v hread
  refine ⟨fun i j => ?_, hvalue (.inr ())⟩
  rw [hvalue]
  simp only [covariantValue, v, Sum.elim_inl, perturbValues_densityValueOffset]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
