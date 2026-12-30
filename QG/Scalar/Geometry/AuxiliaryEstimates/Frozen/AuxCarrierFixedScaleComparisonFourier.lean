import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleLow
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEntrancePrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncut

/-! The original order-ten comparison prices supply the low Fourier
norms of the arbitrary-order energy. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

theorem exists_carrierFixedScale_low_fourier_of_comparison {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ δ > 0, ∀ {S B Q ρ : ℝ} {a : ReducedComponent → HarmonicLp 1}
      {v₀ : ReducedRate → CylinderL2} {U : CarrierUncutEvolution c P M Q ρ a v₀}
      {u : ℕ → ℝ → CylinderReducedState}, CarrierUncutComparison S B U u →
      (∀ j, carrierRescaledNorm 1 3 (sourceDensity 2 (a j)) < ∞) →
      ∃ L ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (-ρ) ρ,
        let A := configurationSources 2 n a (u n t)
        let C := cylinderUndividedCoefficient P M 2 A
        ‖A‖ < δ →
        (∀ k : ReducedRate, eLpNorm (carrierRootMode 1 1 (u n t (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (∀ k, ‖C k‖ₑ ≤ ENNReal.ofReal L) ∧
        (∀ k, eLpNorm (carrierRootMode 1 1 (C k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) ∧
        (∀ k : ReducedRate,
          eLpNorm (cylinderCompressedField P M 2 n Q a (u n t) (.inr k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) := by
  classical
  obtain ⟨δ,hδ,hCoeff⟩ := exists_cylinderUndividedCoefficient_fixed_scale P M 2
  obtain ⟨M₃,hM₃,hCoeff⟩ := hCoeff 3
  obtain ⟨K,hK,hHolder⟩ := exists_carrierRootMode_one_le_cylinderWeighted
  refine ⟨δ,hδ,?_⟩
  intro S B Q ρ a v₀ U u hComp ha
  obtain ⟨H,hH,hState⟩ := hComp.state_high
  obtain ⟨V,hV,hDerivative⟩ := hComp.derivative_high
  let Z := (∑ j, carrierRescaledNorm 1 3 (sourceDensity 2 (a j))) + H
  have hZ : Z < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun j _ => ha j), hH⟩
  let L := K * (H + V + M₃ * Z)
  have hL : L < ∞ := ENNReal.mul_lt_top hK
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hH,hV⟩, ENNReal.mul_lt_top hM₃ hZ⟩)
  refine ⟨L.toReal,ENNReal.toReal_nonneg,?_⟩
  filter_upwards [hState,hDerivative] with n hn hdn
  intro t ht A C hNear
  rw [ENNReal.ofReal_toReal hL.ne]
  have hLower (b : ReducedState) : carrierRescaledNorm 1 3 (fun l ξ => u n t b (l,ξ)) ≤ H := by
    rw [carrierRescaledNorm_one_eq_weighted, ← carrierRootMode_one_even]
    have h := eLpNorm_carrierRootMode_mono_order 1 (by decide : 2*3 ≤ 2*5)
      (Lp.stronglyMeasurable (u n t b)).measurable 2
    rw [carrierRootMode_one_even 5] at h
    exact h.trans (hn t ht b)
  have hSrc (j : ReducedComponent) : carrierRescaledNorm 1 3 (sourceDensity 2 (A j)) ≤ Z := by
    have hj := Finset.single_le_sum
      (f := fun j => carrierRescaledNorm 1 3 (sourceDensity 2 (a j)))
      (fun _ _ => zero_le) (Finset.mem_univ j)
    exact (carrierRescaledNorm_configurationSources_le 2 n a (u n t) 1 3 j).trans
      (add_le_add hj (hLower (.inl j)))
  have hHC (k : Option ReducedCoefficient) :
      eLpNorm (cylinderWeightedMode 3 (fun l ξ => C k (l,ξ))) 2 phaseFrequencyMeasure ≤ M₃ * Z :=
    ((carrierRescaledNorm_one_eq_weighted 3 _).symm.le.trans (hCoeff A hNear 1 hZ hSrc k))
  have hK (d : ℕ) (hd : d ≤ 1) (k : Option ReducedCoefficient) :
      eLpNorm (carrierRootMode 1 d (C k)) 1 phaseFrequencyMeasure ≤ L := by
    refine (hHolder d 3 (by omega) _ (Lp.stronglyMeasurable (C k)).measurable).trans ?_
    exact mul_le_mul' le_rfl ((hHC k).trans (le_add_of_nonneg_left bot_le))
  refine ⟨?_,?_,fun k => hK 1 le_rfl k,?_⟩
  · intro k
    refine (hHolder 1 5 (by decide) _ (Lp.stronglyMeasurable (u n t (.inr k))).measurable).trans ?_
    exact mul_le_mul' le_rfl ((hn t ht (.inr k)).trans
      (le_self_add.trans (le_self_add : H+V ≤ H+V+M₃*Z)))
  · intro k
    rw [Lp.enorm_def]
    have hz : carrierRootMode 1 0 (⇑(C k)) = ⇑(C k) := by
      funext p
      simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
    rw [← hz]
    exact hK 0 (by decide) k
  · intro k
    let w := cylinderCompressedField P M 2 n Q a (u n t) (.inr k)
    have hZero : carrierRootMode 1 0 (⇑w) = ⇑w := by
      funext p
      simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
    change eLpNorm (⇑w) 1 phaseFrequencyMeasure ≤ L
    rw [← hZero]
    refine (hHolder 0 2 (by decide) (⇑w) (Lp.stronglyMeasurable w).measurable).trans ?_
    exact mul_le_mul' le_rfl ((hdn t ht (.inr k)).trans
      ((le_add_of_nonneg_left bot_le : V ≤ H+V).trans (le_self_add : H+V ≤ H+V+M₃*Z)))

end QG.Scalar.Geometry.AuxiliaryPrice
