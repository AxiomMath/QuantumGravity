import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedBootstrapChart
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenConfigurationFit
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierEnvelopeSobolev
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReducedSymmetry

/-! Fixed neighborhoods and pointwise bounds for the order-ten continuation. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderStateCut cylinderStateCut_apply from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

theorem configurationSources_cylinderStateCut (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) :
    configurationSources s n a (cylinderStateCut n u) = configurationSources s n a u := by
  funext j
  apply congrArg (a j + ·)
  apply source_eq_of_density_ae (s := s)
  intro l
  rw [cylinderStateCut_apply]
  refine (cylinderCutToSource_density s n (Or.inl rfl) (cylinderCut n (u (.inl j))) l).trans ?_
  rw [cylinderCut_idem]
  exact (cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l).symm

/-- Only the cutoff increment enters the source fit, even on the
unrestricted ambient state space used by the local ODE. -/
theorem eventually_carrierConfigurationSources_projected_orderTen_fits {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : s ≤ 3)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop,
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState),
      (∀ j, ‖a j‖ ≤ C * weakScale S) →
      carrierReachedConfigurationHigh (S ^ (-1/2000 : ℝ)) 5 n u ≤
        S ^ (1/100 : ℝ) * weakScale S ^ 2 →
      let Z := configurationSources s n a u
      ‖Z‖ < δ ∧ P.Fits s Z ∧ M.Fits s Z ∧ ‖cylinderMassSource M s Z‖ < 1/2 := by
  filter_upwards [eventually_carrierConfigurationSources_orderTen_fits P M hs
    (zero_le_one.trans hC) hδ, eventually_ge_atTop (1 : ℝ)] with S hFit hS
  intro n a u ha hH
  have hcap : 0 ≤ S ^ (1/100 : ℝ) * weakScale S ^ 2 := by positivity
  have hFit := hFit n a (cylinderStateCut n u) ha (fun j => by
    rw [cylinderStateCut_apply]
    exact (carrierReachedConfigurationHigh_bounds _ 5 n u j).trans
      (ENNReal.ofReal_le_ofReal (hH.trans (le_mul_of_one_le_left hcap hC))))
  simpa only [configurationSources_cylinderStateCut] using And.intro hFit.1 (And.intro hFit.2.1 (And.intro hFit.2.2.1 hFit.2.2.2.1))

private theorem massTaylor_readout_mem_eball_of_fits (M : ReducedMassTaylor) (s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (ha : M.Fits s a) (Q θ : ℝ) (x : Space3) :
    (fun j => (evalMode Q (sourceDensity s (a j)) θ x).re) ∈
      eball (0 : ReducedComponent → ℝ) M.radius := by
  let N := ‖(auxFourierNormalization : ℂ)‖ₑ
  have hFinite : N * ‖a‖ₑ ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top enorm_ne_top enorm_ne_top
  have hNorm : ‖(fun j => (evalMode Q (sourceDensity s (a j)) θ x).re)‖ₑ ≤ N * ‖a‖ₑ := by
    rw [← ENNReal.ofReal_toReal hFinite, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    apply (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).mpr
    intro j
    have h := evalMode_enorm_le (s := s) Q θ x
      (fun l => (sourceDensity_measurable s (a j) l).aestronglyMeasurable)
    rw [modeSourceNorm_sourceDensity] at h
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hFinite (h.trans (mul_le_mul_right
      (enorm_le_iff_norm_le.mpr (norm_le_pi_norm a j)) _))
  have hOne : (1 : ℝ≥0∞) ≤ (Fintype.card ReducedComponent : ℝ≥0∞) := by norm_num
  have hTwo : 1 ≤ ENNReal.ofReal ((2 : ℝ)^s) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
  have hPrice : N * ‖a‖ₑ ≤ normalizedProductConstant s * ((Fintype.card ReducedComponent : ℝ≥0∞) * ‖a‖ₑ) := by
    unfold normalizedProductConstant
    refine mul_le_mul' ?_ ?_
    · simpa only [N, mul_one] using mul_le_mul_right hTwo N
    · simpa only [one_mul] using mul_le_mul_left hOne ‖a‖ₑ
  rw [mem_eball, edist_zero_right]
  exact ((hNorm.trans hPrice).trans_lt ha).trans M.inner_lt

theorem reachedConfigurationReadout_mem_mass_eball (M : ReducedMassTaylor) (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (h : M.Fits s (configurationSources s n a u)) (Q θ : ℝ) (x : Space3) :
    reachedConfigurationReadout s n Q θ x a u ∈ eball (0 : ReducedComponent → ℝ) M.radius :=
  massTaylor_readout_mem_eball_of_fits M s _ h Q θ x

theorem reachedConfigurationReadout_reducedInverse_symm (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (ha : ∀ i j : Index, a (.inl (i,j)) = a (.inl (j,i))) (hu : u.MetricSymmetric)
    (Q θ : ℝ) (x : Space3) :
    (reducedInverse (reachedConfigurationReadout s n Q θ x a u)).IsSymm := by
  apply reducedInverse_symm_of_metricEntries
  intro i j
  simp only [reachedConfigurationReadout, configurationSources, ha i j, hu.1 i j]

/-- The full configuration has physical supremum at most the weak
scale as soon as its order-ten bootstrap cap holds. -/
theorem eventually_carrierReachedConfigurationReadout_orderTen_le :
    ∀ᶠ S : ℝ in atTop, ∀ (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState),
    (∀ j, carrierRescaledNorm (S ^ (-1/2000 : ℝ)) 5
      (sourceDensity s (configurationSources s n a u j)) ≤
      ENNReal.ofReal (S ^ (1/100 : ℝ) * weakScale S ^ 2)) →
    ∀ θ x, ‖reachedConfigurationReadout s n Q θ x a u‖ ≤ weakScale S := by
  obtain ⟨K,hK,hBound⟩ := exists_cylinderRescaled_sup_bound
  have hSmall := ((tendsto_weakScale_power (b := 43/4000) (by norm_num)).const_mul K.toReal)
  simp only [mul_zero] at hSmall
  filter_upwards [eventually_gt_atTop (1 : ℝ), hSmall.eventually_lt_const zero_lt_one]
    with S hS hSmall
  intro s n Q a u hu θ x
  let ε := S ^ (-1/2000 : ℝ)
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hμ := weakScale_nonneg hS.le
  have hPow : ε ^ (-3/2 : ℝ) * S ^ (1/100 : ℝ) = S ^ (43/4000 : ℝ) := by
    dsimp only [ε]
    rw [← Real.rpow_mul hS₀.le, ← Real.rpow_add hS₀]
    norm_num
  apply (pi_norm_le_iff_of_nonneg hμ).mpr
  intro j
  let f := sourceDensity s (configurationSources s n a u j)
  have hf := sourceDensity_measurable s (configurationSources s n a u j)
  have hBound' := (hBound hε hf Q θ x).trans
    (mul_le_mul_right (carrierRescaledNorm_order_mono_density ε (show 2 ≤ 5 by decide) hf |>.trans (hu j)) _)
  change ‖(evalMode Q f θ x).re‖ ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hBound'
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le _),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ S ^ (1/100 : ℝ) * weakScale S ^ 2)] at hReal
  refine hReal.trans ?_
  rw [show K.toReal * ε ^ (-3/2 : ℝ) * (S ^ (1/100 : ℝ) * weakScale S ^ 2) =
      (K.toReal * (ε ^ (-3/2 : ℝ) * S ^ (1/100 : ℝ) * weakScale S)) * weakScale S by ring, hPow]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hSmall.le hμ

end QG.Scalar.Geometry.AuxiliaryPrice
