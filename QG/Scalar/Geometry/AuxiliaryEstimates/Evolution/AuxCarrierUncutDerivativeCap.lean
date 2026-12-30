import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUncutSpacetime
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorJet

/-! The existing first-wait Fourier prices already bound the first two physical jets. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge
open private eLpNorm_weightedCylinder_mono from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGradientConvergence

private theorem norm_eval_cylinder_le {Q θ : ℝ} {x : Space3} {K H : ℝ≥0∞}
    (hK : K < ⊤) (hH : H < ⊤)
    (hCost : ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
      max (modeSourceNorm 0 1 f) (modeSourceNorm 0 2 f) ≤
        K * eLpNorm (cylinderWeightedMode 2 f) 2 phaseFrequencyMeasure)
    {v : CylinderL2}
    (hv : eLpNorm (cylinderWeightedMode 2 (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure ≤ H) :
    ‖(evalMode Q (fun l ξ => v (l,ξ)) θ x).re‖ ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * K * H).toReal := by
  let f : ModeDensity := fun l ξ => v (l,ξ)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)
  have hBound : ‖evalMode Q f θ x‖ₑ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * K * H := by
    rw [mul_assoc]
    exact (evalMode_enorm_le (s := 0) Q θ x (fun l => (hf l).aestronglyMeasurable)).trans
      (mul_le_mul_right ((le_max_left ..).trans ((hCost hf).trans (mul_le_mul_right hv K))) _)
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [Real.norm_eq_abs,toReal_enorm] using ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top hK) hH).ne hBound)

/-- Two common Fourier prices give one bound on the phasewise physical
first and second derivatives over all compatible comparisons. -/
theorem exists_carrierDevelopment_firstSecond_cap (Q ρ : ℝ) {H V : ℝ≥0∞}
    (hH : H < ∞) (hV : V < ∞) :
    ∃ D ≥ (0 : ℝ), ∀ {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
      {S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState},
      CarrierUncutComparison S B U u →
      (∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
        phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
      (∀ t ∈ Icc (-ρ) ρ, ∀ b,
        eLpNorm (cylinderWeightedMode 5 (fun l k => U.state t b (l,k))) 2 phaseFrequencyMeasure ≤ H) →
      (∀ t ∈ Icc (-ρ) ρ, ∀ b,
        eLpNorm (cylinderWeightedMode 2 (fun l k => U.derivative t b (l,k))) 2 phaseFrequencyMeasure ≤ V) →
      ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
        ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 2 →
          ‖exteriorD4Word L (carrierField (U.development θ) j) p‖ ≤ D := by
  obtain ⟨K,hK,hCost⟩ := exists_developedSource_cylinderL2_constant
  let Q₁ := ENNReal.ofReal (1+|Q|)
  let N := max H (max V (Q₁*H))
  have hN : N < ⊤ := max_lt hH (max_lt hV (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH))
  refine ⟨(‖(auxFourierNormalization : ℂ)‖ₑ * K * N).toReal,ENNReal.toReal_nonneg,?_⟩
  intro c P M S B a v₀ U u hU hEntrance hHigh hTime θ p hp j L hL hLen
  have hField : carrierField (U.development θ) j = U.configurationField θ j := by
    cases j with
    | inl ij =>
      funext q
      change flat4 ij.1 ij.2 + U.configurationField θ (.inl ij) q - flat4 ij.1 ij.2 = _
      ring
    | inr j => rfl
  have h₁ (k : ReducedState) : eLpNorm (cylinderWeightedMode 2
      (fun l ξ => U.state p.1 k (l,ξ))) 2 phaseFrequencyMeasure ≤ N :=
    ((eLpNorm_weightedCylinder_mono 2 5 (by decide) _).trans (hHigh _ (Ioo_subset_Icc_self hp) k)).trans
      (le_max_left ..)
  have h₂ (k : ReducedState) : eLpNorm (cylinderWeightedMode 2
      (fun l ξ => U.derivative p.1 k (l,ξ))) 2 phaseFrequencyMeasure ≤ N :=
    (hTime _ (Ioo_subset_Icc_self hp) k).trans ((le_max_left ..).trans (le_max_right ..))
  have h₃ (i : Axis) (k : ReducedState) : eLpNorm (cylinderWeightedMode 2
      (fun l ξ => U.gradient p.1 i k (l,ξ))) 2 phaseFrequencyMeasure ≤ N := by
    refine (eLpNorm_cylinderWeightedDerivative_le Q i 2 (U.gradient_density _ (Ioo_subset_Icc_self hp) i k)).trans ?_
    exact (mul_le_mul' le_rfl ((eLpNorm_weightedCylinder_mono 3 5 (by decide) _).trans
      (hHigh _ (Ioo_subset_Icc_self hp) k))).trans ((le_max_right ..).trans (le_max_right ..))
  have hRead := hU.configuration_contDiffOn_two hEntrance θ j
  have hBound {v : CylinderL2} (hv : eLpNorm (cylinderWeightedMode 2 (fun l ξ => v (l,ξ))) 2
      phaseFrequencyMeasure ≤ N) :
      ‖(evalMode Q (fun l ξ => v (l,ξ)) θ p.2).re‖ ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * K * N).toReal :=
    norm_eval_cylinder_le hK hN (fun hf => hCost 0 hf) hv
  rw [hField]
  unfold CarrierUncutEvolution.configurationField
  cases L with
  | nil => exact (hL rfl).elim
  | cons i L =>
    cases L with
    | nil =>
      rw [exteriorD4Word, exteriorD4Word, hRead.2.1 p ⟨hp,mem_univ _⟩ i]
      exact hBound (h₁ (.inr (i,j)))
    | cons k L =>
      have hNil : L = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hLen; omega)
      subst L
      rw [exteriorD4Word, exteriorD4Word, exteriorD4Word, hRead.2.2 p ⟨hp,mem_univ _⟩ i k]
      cases i using Fin.cases with
      | zero => exact hBound (h₂ (.inr (k,j)))
      | succ i => exact hBound (h₃ i (.inr (k,j)))

/-- The phasewise physical metric and scalar first and second derivatives
are bounded on the open wait by the actual closed-slab cutoff-limit
state and time-derivative prices. The constant is uniform in spacetime
and phase on each fixed comparison. -/
theorem CarrierUncutComparison.exists_development_firstSecond_cap
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S B : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (hU : CarrierUncutComparison S B U u)
    (hEntrance : ∀ (i : Axis) j l, (fun ξ => v₀ (i.succ,j) (l,ξ)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l) :
    ∃ D ≥ (0 : ℝ), ∀ θ : ℝ, ∀ p : Four, p.1 ∈ Ioo (-ρ) ρ →
      ∀ (j : ReducedComponent) (L : List Index), L ≠ [] → L.length ≤ 2 →
        ‖exteriorD4Word L (carrierField (U.development θ) j) p‖ ≤ D := by
  obtain ⟨H,hH,hHigh⟩ := U.state_high
  obtain ⟨V,hV,hTime⟩ := U.derivative_high
  obtain ⟨D,hD,hCap⟩ := exists_carrierDevelopment_firstSecond_cap Q ρ hH hV
  exact ⟨D,hD,hCap hU hEntrance hHigh hTime⟩

end QG.Scalar.Geometry.AuxiliaryPrice
