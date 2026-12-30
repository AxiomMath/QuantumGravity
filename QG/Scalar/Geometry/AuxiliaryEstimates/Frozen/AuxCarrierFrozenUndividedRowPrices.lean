import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenUndividedCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFullResidualPrice

/-! One coefficient radius and constant for the finite set of exact rows. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private zero_cylinderL1_reality from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalEnergy

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2500000 in
theorem exists_carrierUndividedRows_frozen_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (m : ℕ) :
    ∃ δ K : ℝ≥0∞, 0 < δ ∧ K < ∞ ∧
    ∀ {ε : ℝ}, |ε| ≤ 1 → ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) {h h₀ : ℝ≥0∞}, h ≤ δ → h₀ ≤ h →
    let Z := configurationSources s n a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let BF := cylinderUndividedTimeTail P M s a
    let AF := cylinderUndividedSpaceTail P M s a
    let C j k l := cylinderUndividedCoefficient P M s Z (some (.inr (j,k,l)))
    let CF j k l := cylinderUndividedCoefficient P M s a (some (.inr (j,k,l)))
    let Good (v v₀ : CylinderL1) :=
      ModeConjugateSymmetric (fun l ξ => (v-v₀) (l,ξ)) ∧
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => v₀ (l,ξ))) 1 phaseFrequencyMeasure ≤ K*h₀ ∧
      carrierRescaledNorm ε m (fun l ξ => (v-v₀) (l,ξ)) ≤
        K*ENNReal.ofReal (carrierReachedConfigurationHigh ε m n u)
    P.Fits s Z → M.Fits s Z → P.Fits s a → M.Fits s a →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (Z j))) →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ t x, let z j := (evalMode 0 (sourceDensity s (Z j)) t x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ t x, let z j := (evalMode 0 (sourceDensity s (a j)) t x).re
      (∀ k, z ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      z ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ j, modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ h) →
    (∀ j, modeSourceNorm (2*m) 1 (sourceDensity s (a j)) ≤ h₀) →
    (∀ b k, Good (B b k) (BF b k)) ∧ (∀ i b k, Good (A i b k) (AF i b k)) ∧
      (∀ j k l, Good (C j k l) (CF j k l)) := by
  classical
  choose d L hd hL hEach using fun q => exists_carrierUndividedCoefficient_frozen_split P M q m
  let δ := Finset.univ.inf' Finset.univ_nonempty d
  let K := ∑ q, L q
  have hδ : 0 < δ := (Finset.lt_inf'_iff _).2 fun q _ => hd q
  have hK : K < ∞ := ENNReal.sum_lt_top.mpr fun q _ => hL q
  refine ⟨δ,K,hδ,hK,?_⟩
  intro ε hε s n a u h h₀ hh hh₀ Z B A BF AF C CF Good hP hM hPa hMa hZr har hZball haball hLow hFixed
  have hGood (q : Option ReducedCoefficient) :
      Good (cylinderUndividedCoefficient P M s Z q) (cylinderUndividedCoefficient P M s a q) := by
    have hD : h ≤ d q := hh.trans (Finset.inf'_le _ (Finset.mem_univ q))
    have hKq : L q ≤ K := Finset.single_le_sum (f := L) (fun _ _ => zero_le) (Finset.mem_univ q)
    obtain ⟨hR,hF,hH⟩ := hEach q hε s n a u hD hh₀ hP hM hPa hMa hZr har hZball haball hLow hFixed
    exact ⟨hR,hF.trans (mul_le_mul' hKq le_rfl),hH.trans (mul_le_mul' hKq le_rfl)⟩
  have hZero : Good 0 0 := by
    simp only [Good,sub_zero]
    refine ⟨zero_cylinderL1_reality,?_,?_⟩
    all_goals
      have hae : cylinderRescaledMode ε m (fun l ξ => (0 : CylinderL1) (l,ξ)) =ᵐ[phaseFrequencyMeasure]
          (0 : PhaseFrequency → ℂ) := by
        filter_upwards [Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure] with p hp
        change (0 : CylinderL1) p = 0 at hp
        simp only [cylinderRescaledMode,hp,mul_zero,Pi.zero_apply,Prod.mk.eta]
      try unfold carrierRescaledNorm
      rw [eLpNorm_congr_ae hae,eLpNorm_zero]
      exact zero_le
  refine ⟨?_,?_,fun j k l => hGood (some (.inr (j,k,l)))⟩
  · intro b k
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hGood none
    · exact hZero
    · exact hZero
    · exact hGood (some (.inl (_, _)))
  · intro i b k
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hGood (some (.inl (i,0)))
    · exact hGood (some (.inl (i,_)))
    · exact hGood (some (.inl (i,_)))
    · exact hZero

end QG.Scalar.Geometry.AuxiliaryPrice
