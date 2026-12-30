import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenReachedEnergy

/-! Continuity on the supplied orbit interval, independent of its high cap. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical Set
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierEnergyColumn from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget

theorem continuousOn_carrierReached_symmetric_energy {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n m : ℕ)
    (ε Q : ℝ) (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
    (I : Set ℝ)
    (hFlow : ∀ t ∈ I, HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t)
    (hFit : ∀ t ∈ I, P.Fits s (configurationSources s n a (u t)) ∧
      M.Fits s (configurationSources s n a (u t))) :
    ContinuousOn (fun t => Real.sqrt (carrierSymmetricEnergySq ε m n
      (cylinderUndividedTimeTail P M s (configurationSources s n a (u t)))
      (fun k => u t (.inr k)))) I := by
  let B t := cylinderUndividedTimeTail P M s (configurationSources s n a (u t))
  let w (t : ℝ) (k : ReducedRate) := u t (.inr k)
  apply Real.continuous_sqrt.comp_continuousOn
  intro t ht
  have hDeriv k := hasDerivAt_pi.mp (hFlow t ht) k
  have hBd (b k : Index) : DifferentiableAt ℝ (fun x => B x b k) t := by
    have hCoef (i : Option ReducedCoefficient) :
        DifferentiableAt ℝ (fun x => cylinderUndividedCoefficient P M s
          (configurationSources s n a (u x)) i) t := by
      obtain ⟨d,hd⟩ := hasDerivAt_cylinderUndividedCoefficient_density P M s n a u t
        (hFit t ht).1 (hFit t ht).2 (fun j => hDeriv (.inl j)) i
      exact hd.differentiableAt
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hCoef none
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact hCoef (some (.inl (_,_)))
  have hCd (j : ReducedComponent) (J : Fin (2*m) → Option Index) :
      DifferentiableAt ℝ (fun x => carrierEnergyColumn ε J n (B x) (w x) j) t := by
    let : InnerProductSpace ℝ CylinderL2 := InnerProductSpace.complexToReal
    let V x b := cylinderRescaledCutJet ε J n (w x (b,j))
    let M x b k := cylinderMatrixTimeBlock n (B x) b k
    have hVd b : DifferentiableAt ℝ (fun x => V x b) t :=
      ((cylinderRescaledCutJet ε J n).restrictScalars ℝ).differentiableAt.comp t (hDeriv (.inr (b,j))).differentiableAt
    have hMd b k : DifferentiableAt ℝ (fun x => (M x b k).restrictScalars ℝ) t :=
      ((ContinuousLinearMap.restrictScalarsL ℂ CylinderL2 CylinderL2 ℝ ℝ).differentiableAt.comp t
        (hasDerivAt_cylinderMatrixTimeBlock n B b k t _ (hBd b k).hasDerivAt).differentiableAt)
    exact (HasDerivAt.fun_sum (fun b (_ : b ∈ Finset.univ) =>
      HasDerivAt.fun_sum (fun k (_ : k ∈ Finset.univ) =>
        (hVd b).hasDerivAt.inner ℝ ((hMd b k).hasDerivAt.clm_apply (hVd k).hasDerivAt)))).differentiableAt
  exact (HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) =>
    HasDerivAt.fun_sum (fun J (_ : J ∈ Finset.univ) => (hCd j J).hasDerivAt))).continuousAt.continuousWithinAt

end QG.Scalar.Geometry.AuxiliaryPrice
