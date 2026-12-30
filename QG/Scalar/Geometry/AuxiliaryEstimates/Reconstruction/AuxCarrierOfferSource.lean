import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferFortyFour
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierDevelopedModeSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpace

/-! Order-20 developed Fourier prices and their physical first-jet readout. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-- The developed metric, lapse, and shift in the stationary source chart. -/
def offerDensityValues (Z : Development) (p : Four) : DensityValues :=
  ⟨spatialBlock (Z.1 p), lapseOf (Z.1 p) - 1, shiftOf (Z.1 p)⟩

/-- The canonical momenta and the spatial derivatives of the actual offer slice. -/
def offerDensityRates (c : Constants) (Z : Development) (p : Four) : DensityRates :=
  ⟨(fun k i j => d4 (fun q => Z.1 q i.succ j.succ) k.succ p),
    densitized c Z.1 p, scalarPi Z p, (fun i => d4 Z.2 i.succ p),
    (fun i => d4 (fun q => lapseOf (Z.1 q)) i.succ p),
    (fun i j => d4 (fun q => shiftOf (Z.1 q) j) i.succ p)⟩

/-- One fixed pair of Fourier representatives reads out the actual slice
on the specified domain at every phase, with order-20 mode prices. -/
def CarrierDevelopedOfferSources (c : Constants) (Q S η : ℝ) (K : ℝ≥0∞)
    (Z : ℝ → Development) (t : ℝ) (D : Set Space3) : Prop :=
  ∃ H : ValueIndex → ModeDensity, ∃ W : RateIndex → ModeDensity,
    (∀ i l, Measurable (H i l)) ∧ (∀ i l, Measurable (W i l)) ∧
    (∀ i, ModeConjugateSymmetric (H i)) ∧ (∀ i, ModeConjugateSymmetric (W i)) ∧
    (∀ i, modeSourceNorm 20 1 (H i) ≤ K * ENNReal.ofReal (S^η * weakScale S^2)) ∧
    (∀ i, modeSourceNorm 20 1 (W i) ≤ K * ENNReal.ofReal (S^η * weakScale S)) ∧
    (∀ i, modeSourceNorm 20 2 (W i) ≤ K * ENNReal.ofReal (S^η * weakScale S)) ∧
    (∀ θ x, x ∈ D → ∀ i, evalMode Q (H i) θ x =
      (densityValueOffset (offerDensityValues (Z θ) (t,x)) i : ℂ)) ∧
    (∀ θ x, x ∈ D → ∀ i, evalMode Q (W i) θ x =
      ((offerDensityRates c (Z θ) (t,x)).entry i : ℂ))

theorem tendsto_carrierOffer_quadratic {η : ℝ} (hη : η < 1) :
    Tendsto (fun S : ℝ => S^η * weakScale S^2) atTop (𝓝 0) := by
  have h := (tendsto_weakScale_power (b := η / 2) (by linarith)).pow 2
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [mul_pow, ← Real.rpow_mul_natCast hS.le]
  norm_num

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7500000 in
/-- At every canonical offer date in the open comparison slab, reconstruct
the actual ADM value and rate densities with the same uncut first jet. -/
theorem exists_eventually_carrierDevelopedOfferSources (c : Constants) {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 ≤ η) (hη₁ : η < 1) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ S : ℝ in atTop,
    ∀ {P : ReducedTaylorData c} {M : ReducedMassTaylor} {Q ρ : ℝ}
      {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      CarrierUncutComparison S B U u →
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
      (∀ j, ModeConjugateSymmetric (sourceDensity 2 (a j))) →
      (∀ j, modeSourceNorm 20 1 (sourceDensity 2 (a j)) ≤ ENNReal.ofReal (B * weakScale S^2)) →
      CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state →
      (∀ θ p, p ∈ carrierSignedSlab ρ → CarrierADMPrice ((U.development θ).1 p)) →
      ∀ t, t+1 ∈ Ioo (-ρ) ρ →
      CarrierDevelopedOfferSources c Q S η K U.canonicalDevelopment t univ := by
  obtain ⟨ε,L,hε,hL,hSource⟩ := exists_carrierUncut_developedModeSource c 20
  let J := ENNReal.ofReal B + L
  have hJ : J < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hL⟩
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have hef : e < ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have heR : 0 < e.toReal := ENNReal.toReal_pos he.ne' hef.ne
  have hSmall : Tendsto (fun S : ℝ => J.toReal * (S^η * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_carrierOffer_quadratic hη₁).const_mul J.toReal
  let K := max (L * J) (L * 2)
  have hK : K < ∞ := max_lt (ENNReal.mul_lt_top hL hJ) (ENNReal.mul_lt_top hL (by norm_num))
  refine ⟨K,hK,?_⟩
  filter_upwards [hSmall.eventually_le_const heR,eventually_ge_atTop (1 : ℝ)] with S hSmall hS
  intro P M Q ρ a v₀ U u C hGrad hReal hA hOrd hADM t ht
  let A := ENNReal.ofReal (B * weakScale S^2)
  let I := ENNReal.ofReal (S^η * weakScale S^2)
  let E := ENNReal.ofReal (2 * S^η * weakScale S)
  have hAI : A + L * I ≤ J * I := by
    have hSη : 1 ≤ S^η := Real.one_le_rpow hS hη
    unfold J
    rw [add_mul]
    apply add_le_add_left
    change ENNReal.ofReal (B * weakScale S^2) ≤ ENNReal.ofReal B * I
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (sq_nonneg (weakScale S)) hSη) hB)
  have hJI : J * I ≤ e := by
    rw [← ENNReal.ofReal_toReal hJ.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_toReal hef.ne]
    exact ENNReal.ofReal_le_ofReal hSmall
  have hSmall' : A + L * I ≤ ε := hAI.trans (hJI.trans (min_le_left _ _))
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨H,W,hHm,hWm,hHr,hWr,hHb,hW₁,hW₂,hHv,hWv⟩ :=
    hSource U t ht' A I E hReal hA (hOrd.increment _ ht') (hOrd.rate _ ht') hSmall' ENNReal.ofReal_lt_top
  have hV (i : ValueIndex) : modeSourceNorm 20 1 (H i) ≤ K * I :=
    (hHb i).trans ((mul_le_mul_right hAI L).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_left (le_max_left _ _) I))
  have hW : L * E ≤ K * ENNReal.ofReal (S^η * weakScale S) := by
    change L * ENNReal.ofReal (2 * S^η * weakScale S) ≤ _
    rw [mul_assoc (2 : ℝ), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul_left (le_max_right _ _) _
  have hRead (θ : ℝ) (x : Space3) :=
    let z := fun j => U.configurationField θ j (t+1,x)
    let h := hADM θ (t+1,x) ⟨ht, mem_univ _⟩
    have hd : (spatialBlock (reducedMetric z)).det ≠ 0 := h.1.det_pos.ne'
    have hN : 0 < ADM.blockLapseSq (reducedMetric z) := Real.sqrt_pos.mp h.2.1
    C.developedDensity_selects_actual hGrad θ t x ht
      (fun p hp => ⟨(hADM θ p hp).1,(hADM θ p hp).2.1,(hADM θ p hp).2.2.1⟩)
      (analyticAt_developedLapse z hd hN).differentiableAt
      (fun j => (analyticAt_developedShift z hd j).differentiableAt)
  refine ⟨H,W,hHm,hWm,hHr,hWr,hV,fun i => (hW₁ i).trans hW,fun i => (hW₂ i).trans hW,?_,?_⟩
  · intro θ x _ i
    exact (hHv θ x i).trans (congrArg (fun v => (densityValueOffset v i : ℂ)) (hRead θ x).1)
  · intro θ x _ i
    exact (hWv θ x i).trans (congrArg (fun v : DensityRates => (v.entry i : ℂ)) (hRead θ x).2)

end QG.Scalar.Geometry.AuxiliaryPrice
