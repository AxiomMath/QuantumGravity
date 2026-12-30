import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedEnvelopeRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighCoefficient

/-! Common prices for the original undivided time, space and quadratic rows. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private zero_cylinderL1_reality from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedPhysicalEnergy

set_option maxHeartbeats 2100000 in
/-- A single constant controls all reached undivided rows in the original
high norm and physical readout, and both matrices in the first envelope
derivative. The configuration norms include the unprojected entrance. -/
theorem exists_reached_carrierUndividedRow_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s) (m : ℕ) :
    ∃ δ₀ δ₁ K : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧ 0 ≤ K ∧
    ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (ε : ℝ) {H Z₀ Z₁ : ℝ}, 0 ≤ H → 0 ≤ Z₀ → 0 ≤ Z₁ →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n 0 θ x a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let C (j : ReducedComponent) (k l : ReducedRate) :=
      cylinderUndividedCoefficient P M s Z (some (.inr (j,k,l)))
    let E (f : ModeDensity) (d : Index) (θ : ℝ) (x : Space3) :=
      ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d) f) θ x).re‖
    let Good (f : CylinderL1) :=
      ModeConjugateSymmetric (fun l ξ => f (l,ξ)) ∧
      carrierRescaledNorm ε m (fun l ξ => f (l,ξ)) ≤ ENNReal.ofReal (K*H) ∧
      ∀ θ x, ‖(evalMode 0 (fun l ξ => f (l,ξ)) θ x).re‖ ≤ K*Z₀
    ‖Z‖ < δ₀ → u.FourierReal →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z → M.Fits s Z →
    (∀ θ x, ‖z θ x‖ < δ₁ ∧ ‖z θ x‖ ≤ Z₀) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ j, carrierRescaledNorm ε m (sourceDensity s (Z j)) ≤ ENNReal.ofReal H) →
    (∀ j d θ x, E (sourceDensity s (Z j)) d θ x ≤ Z₁) →
    (∀ b k, Good (B b k)) ∧ (∀ i b k, Good (A i b k)) ∧
    (∀ j k l, Good (C j k l)) ∧
    (∀ b k d θ x, E (fun l ξ => B b k (l,ξ)) d θ x ≤ K*Z₁) ∧
    (∀ i b k d θ x, E (fun l ξ => A i b k (l,ξ)) d θ x ≤ K*Z₁) := by
  classical
  obtain ⟨δ₀,hδ₀,F,hF,hHigh⟩ := exists_rescaled_cylinderUndividedCoefficient_le_nearFlat P M s m
  obtain ⟨δ₁,D,hδ₁,hD,hEnv⟩ := exists_reached_cylinderUndividedRows_envelope_price c
  choose δ L hδ hL hRead using exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound c
  let δmin := Finset.univ.inf' Finset.univ_nonempty δ
  let Lsum := ∑ k, L k
  let K := max F.toReal (max D Lsum)
  have hK : 0 ≤ K := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  refine ⟨δ₀,min δ₁ δmin,K,hδ₀,lt_min hδ₁ ((Finset.lt_inf'_iff _).2 fun k _ => hδ k),hK,?_⟩
  intro n a u ε H Z₀ Z₁ hH hZ₀ hZ₁ Z z B A C E Good hNear hu ha hP hM hz hRad hRadM hZHigh hZE
  have hLsum (k : Option ReducedCoefficient) : L k ≤ K :=
    (Finset.single_le_sum (f := L) (fun i _ => hL i) (Finset.mem_univ k)).trans
      ((le_max_right D Lsum).trans (le_max_right F.toReal _))
  have hGood (k : Option ReducedCoefficient) : Good (cylinderUndividedCoefficient P M s Z k) := by
    have hReal := modeConjugateSymmetric_configurationSources s n a ha u hu
    refine ⟨cylinderUndividedCoefficient_reality P M s 0 Z hP hM hReal hRad hRadM k,?_,?_⟩
    · refine (hHigh Z hNear ε ENNReal.ofReal_lt_top hZHigh k).trans ?_
      rw [← ENNReal.ofReal_toReal hF.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)
    · intro θ x
      have hδk := (min_le_right δ₁ δmin).trans (Finset.inf'_le _ (Finset.mem_univ k))
      have hAt := hRead k P M s 0 (fun _ => Z) (fun _ => θ) (fun _ => x)
        (fun _ => z θ x) 0 0 ((hz θ x).1.trans_le hδk) (hasDerivAt_const 0 (z θ x))
        (.of_forall fun _ => ⟨hP,hM,hRad θ x,hRadM θ x,
          fun j => evalMode_eq_ofReal_re (hReal j) θ x⟩)
      exact hAt.1.trans (mul_le_mul (hLsum k) (hz θ x).2 (norm_nonneg _) hK)
  have hZero : Good 0 := by
    refine ⟨zero_cylinderL1_reality,?_,?_⟩
    · have hAE : cylinderRescaledMode ε m (fun l ξ => (0 : CylinderL1) (l,ξ)) =ᵐ[phaseFrequencyMeasure]
          (0 : PhaseFrequency → ℂ) := by
        filter_upwards [Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure] with p hp
        change (0 : CylinderL1) p = 0 at hp
        simp only [cylinderRescaledMode, hp, mul_zero, Pi.zero_apply, Prod.mk.eta]
      change eLpNorm _ 2 phaseFrequencyMeasure ≤ _
      rw [eLpNorm_congr_ae hAE,eLpNorm_zero]
      exact zero_le
    · intro θ x
      rw [evalMode_congr_ae 0 θ x (g := fun _ _ => 0) (cylinder_ae_section (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure))]
      simpa [evalMode, auxFourierMode] using mul_nonneg hK hZ₀
  obtain ⟨hTime,hSpace⟩ := hEnv P M hs n a u ε hZ₁ hu ha hP hM
    (fun θ x => (hz θ x).1.trans_le (min_le_left _ _)) hRad hRadM hZE
  have hDK : D ≤ K := (le_max_left D Lsum).trans (le_max_right F.toReal _)
  refine ⟨?_,?_,fun j k l => hGood (some (.inr (j,k,l))),?_,?_⟩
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
  · exact fun b k d θ x => (hTime b k d θ x).trans (mul_le_mul_of_nonneg_right hDK hZ₁)
  · exact fun i b k d θ x => (hSpace i b k d θ x).trans (mul_le_mul_of_nonneg_right hDK hZ₁)

end QG.Scalar.Geometry.AuxiliaryPrice
