import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedPostflightUncut
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedWholeSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

/-! The canonical weak slab on the same elapsed-time reopened gluing. -/

noncomputable section
open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped Topology ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Canonical.Energy QG.Scalar.Geometry.ADM

open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

/-- One coefficient works over all phases and centres of the actual
reopened gluing. The comparison value and ordinary first rates are
used at the cone centred at the spatial point of the readout. -/
theorem eventually_reopenedWholeSpace_globalSlab_of_uncut_prices
    {G CZ η δ : ℝ} (hG : 0 ≤ G) (hηδ : η < δ) (hδ : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ S : ℝ in atTop,
      S ^ (-1 + δ) < 1 ∧
      ∀ {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
        {Q ρ B₀ : ℝ} {E F : ℝ → Development}
        {A : Space3 → ReducedComponent → HarmonicLp 1}
        {D : Space3 → ReducedRate → CylinderL2}
        (U : ∀ o, CarrierUncutEvolution c P M Q ρ (A o) (D o))
        {u : Space3 → ℕ → ℝ → CylinderReducedState},
        (∀ o, CarrierUncutComparison S B₀ (U o) (u o)) →
        (∀ o (i : Axis) j l, (fun ξ => D o (i.succ,j) (l,ξ)) =ᵐ[volume]
          phaseModeDerivative Q i (sourceDensity 2 (A o j)) l) →
        CarrierWholeSpaceSlab c ρ E F →
        (∀ o θ p, p ∈ carrierConeRegion ρ (5 * (1 + ρ) + 1) o →
          (F θ).1 =ᶠ[𝓝 p] ((U o).development θ).1 ∧
          (F θ).2 =ᶠ[𝓝 p] ((U o).development θ).2) →
        (∀ o t, t ∈ Icc (-ρ) ρ → ∀ θ x,
          ‖fun j => (U o).configurationField θ j (t,x)‖ ≤ CZ*(S^η*weakScale S^2)) →
        (∀ o t, t ∈ Icc (-ρ) ρ → ∀ k θ x,
          ‖(evalMode 0 (fun l ξ => (U o).state t (.inr k) (l,ξ)) θ x).re‖ ≤ G*weakScale S) →
        ∀ θ, Lab.GlobalSlab c (F θ) (Ioo (-ρ) ρ) S B (S ^ (-1 + δ)) := by
  obtain ⟨r,C,hr,hC,hNear⟩ := exists_carrierLinearADM
  let K := max (100 : ℝ) C
  have hK : 0 < K := (show (0 : ℝ) < 100 by norm_num).trans_le (le_max_left _ _)
  let B := max G ((1+8*C^2)*G^2)
  have hBG : G ≤ B := le_max_left _ _
  have hBS : (1+8*C^2)*G^2 ≤ B := le_max_right _ _
  let e (S : ℝ) := S ^ (-1+δ)
  have heLim : Tendsto e atTop (𝓝 0) := by
    simpa only [e,show -1+δ = -(1-δ) by ring] using
      (tendsto_rpow_neg_atTop (show 0 < 1-δ by linarith))
  refine ⟨B,hG.trans hBG,?_⟩
  filter_upwards [eventually_reopenedConfiguration_lt_canonicalSpeed (C := K*CZ) hηδ,
    heLim.eventually_lt_const (mul_pos hK hr),eventually_gt_atTop (1 : ℝ)]
    with S hBound hSmall hS
  have he₀ : 0 < e S := Real.rpow_pos_of_pos (zero_lt_one.trans hS) _
  have he₁ : e S < 1 := Real.rpow_lt_one_of_one_lt_of_neg hS (by linarith)
  refine ⟨he₁,?_⟩
  intro c P M Q ρ B₀ E F A D U u hCompare hSpatial hF hGerms hConfig hRates θ p ht
  have hp : p ∈ carrierSignedSlab ρ := ⟨ht,mem_univ _⟩
  have ht' : p.1 ∈ Icc (-ρ) ρ := Ioo_subset_Icc_self ht
  obtain ⟨hg,hφ⟩ := hGerms p.2 θ p (carrierConeRegion_own_centre hp)
  let z (j : ReducedComponent) := (U p.2).configurationField θ j p
  have hz : ‖z‖ ≤ CZ*(S^η*weakScale S^2) := hConfig p.2 p.1 ht' θ p.2
  have hzK : K*‖z‖ < e S := by
    have hh := (mul_le_mul_of_nonneg_left hz hK.le)
    exact hh.trans_lt (by simpa only [e,mul_assoc] using hBound)
  have hzSmall : ‖z‖ < r := (mul_lt_mul_iff_right₀ hK).mp (hzK.trans hSmall)
  have hz100 : ‖z‖ ≤ e S / 100 := by
    apply (le_div_iff₀ (by norm_num : (100 : ℝ) > 0)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)).trans hzK.le
  have hEq : (F θ).1 p = reducedMetric z := hg.eq_of_nhds
  have hADM := hF.adm θ p hp
  have hSym : ((F θ).1 p).IsSymm :=
    hADM.2.2.1.symm ▸ assemble_symm _ _ _ (Matrix.isHermitian_iff_isSymm.mp hADM.1.1)
  have hFlat : flat4.IsSymm := assemble_symm _ _ _ Matrix.isSymm_one
  have hzSym (i j : Index) : z (.inl (i,j)) = z (.inl (j,i)) := by
    have hValue (i j : Index) : z (.inl (i,j)) = (F θ).1 p i j - flat4 i j := by
      rw [hEq]
      change z (.inl (i,j)) = flat4 i j + z (.inl (i,j)) - flat4 i j
      ring
    rw [hValue i j,hValue j i,hSym.apply i j,hFlat.apply i j]
  obtain ⟨hN,hShift,hMetric,hInverse⟩ := hNear z hzSmall hzSym
  have hCe : C*‖z‖ ≤ e S :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)).trans hzK.le
  have hze : ‖z‖ ≤ e S :=
    (le_mul_of_one_le_left (norm_nonneg z) ((by norm_num : (1 : ℝ) ≤ 100).trans
      (le_max_left _ _))).trans hzK.le
  have hμ : 0 ≤ weakScale S := weakScale_nonneg hS.le
  have hRate (k : Index) (j : ReducedComponent) : |d4 (carrierField (F θ) j) k p| ≤ G*weakScale S := by
    rw [(carrierField_readout_eq_of_development_germs hg hφ j).2 k,
      CarrierUncutEvolution.field_development (U p.2) θ j]
    unfold CarrierUncutEvolution.configurationField
    rw [((hCompare p.2).configuration_contDiffOn_two (hSpatial p.2) θ j).2.1 p hp k]
    change |(evalMode Q (fun l ξ => (U p.2).state p.1 (.inr (k,j)) (l,ξ)) θ p.2).re| ≤ G*weakScale S
    rw [← evalMode_change_carrier 0 Q,zero_mul,sub_zero]
    simpa only [Real.norm_eq_abs] using hRates p.2 p.1 ht' (k,j) (θ+Q*p.2 2) p.2
  have hStress (i j : Index) : |stress (F θ).1 (F θ).2 p i j| ≤ B*weakScale S^2 := by
    have h := carrier_stress_le (g := (F θ).1) (φ := (F θ).2) (p := p) hC.le
      (mul_nonneg hG hμ) (by rwa [hEq]) (fun k => hRate k (.inr ())) i j
    refine h.trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBS (sq_nonneg _)
  refine ⟨hF.equation θ p hp,hF.harmonic θ p hp,hADM.1,hADM.2.2.2.1,?_,?_,?_,?_⟩
  · exact (by rwa [hEq] : |lapseOf ((F θ).1 p) - 1| ≤ C*‖z‖) |>.trans hCe
  · intro i
    rw [hEq]
    exact (hShift i).trans hCe
  · intro i j
    refine ⟨?_,hStress i j,?_⟩
    · rw [hEq]
      exact (hMetric i j).trans hze
    · intro k
      have h := hRate k (.inl (i,j))
      change |d4 (fun q => (F θ).1 q i j - flat4 i j) k p| ≤ G*weakScale S at h
      simp only [d4,fderiv_sub_const] at h ⊢
      exact h.trans (mul_le_mul_of_nonneg_right hBG hμ)
  · intro v
    rw [hEq]
    exact reducedMetric_sharp_cones he₀ he₁ hz100 v

end QG.Scalar.Geometry.AuxiliaryPrice
