import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierEnvelopeMultiplierPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

/-! First rescaled derivative prices for the time and spatial coefficient
rows used in the exact reached commutators. -/

noncomputable section
open MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

private theorem evalMode_zero_envelope_zero (ε : ℝ) (d : Index) (θ : ℝ) (x : Space3) :
    evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => (0 : CylinderL1) (l,ξ))) θ x = 0 := by
  rw [evalMode_congr_ae 0 θ x (g := fun _ _ => 0) ?_]
  · simp [evalMode, auxFourierMode]
  · intro l
    filter_upwards [cylinder_ae_section (Lp.coeFn_zero ℂ 1 phaseFrequencyMeasure) l] with ξ hξ
    change (0 : CylinderL1) (l,ξ) = 0 at hξ
    simp only [cylinderEnvelopeDifferentiated, hξ, mul_zero]

/-- One common constant prices the first envelope derivatives of both
actual matrix tails. The price is the first envelope derivative of the
original reached configuration, including its unprojected entrance. -/
theorem exists_reached_cylinderUndividedRows_envelope_price (c : Constants) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (_hs : 0 < s) (n : ℕ)
        (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (ε : ℝ) {U : ℝ},
      0 ≤ U →
      let Z := configurationSources s n a u
      let z θ x := reachedConfigurationReadout s n 0 θ x a u
      let E (f : ModeDensity) (d : Index) (θ : ℝ) (x : Space3) :=
        ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d) f) θ x).re‖
      u.FourierReal →
      (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
      P.Fits s Z → M.Fits s Z →
      (∀ θ x, ‖z θ x‖ < δ) →
      (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
      (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
      (∀ j d θ x, E (sourceDensity s (Z j)) d θ x ≤ U) →
      (∀ b k d θ x, E (fun l ξ => cylinderUndividedTimeTail P M s Z b k (l,ξ)) d θ x ≤ K * U) ∧
      (∀ i b k d θ x, E (fun l ξ => cylinderUndividedSpaceTail P M s Z i b k (l,ξ)) d θ x ≤ K * U) := by
  classical
  choose D L hD hL hCoeff using exists_cylinderUndividedCoefficient_envelope_price c
  let K := ∑ k, L k
  have hK : 0 ≤ K := Finset.sum_nonneg fun k _ => hL k
  have hNear : ∀ᶠ z : (ReducedComponent → ℝ) in nhds 0, ∀ k, ‖z‖ < D k := by
    apply Filter.eventually_all.mpr
    intro k
    exact continuous_norm.continuousAt.eventually
      (gt_mem_nhds (by simpa only [norm_zero] using hD k))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨δ,K,hδ,hK,?_⟩
  intro P M s hs n a u ε U hU Z z E hu ha hP hM hz hRad hRadM hBound
  have hC (k : Option ReducedCoefficient) (d : Index) (θ : ℝ) (x : Space3) :
      E (fun l ξ => cylinderUndividedCoefficient P M s Z k (l,ξ)) d θ x ≤ K * U := by
    have hSmall : ‖z θ x‖ < D k :=
      hBall (by simpa only [mem_ball,dist_zero_right] using hz θ x) k
    have hCoeffAt := hCoeff k P M s Z hs hP hM
      (modeConjugateSymmetric_configurationSources s n a ha u hu) ε d θ x hSmall hRad hRadM
    have hV : ‖fun j => (evalMode 0 (cylinderEnvelopeDifferentiated ε
        (fun _ : Fin 1 => some d) (sourceDensity s (Z j))) θ x).re‖ ≤ U :=
      (pi_norm_le_iff_of_nonempty _).mpr fun j => hBound j d θ x
    have hLK : L k ≤ K :=
      Finset.single_le_sum (f := L) (fun k _ => hL k) (Finset.mem_univ k)
    exact hCoeffAt.trans (mul_le_mul hLK hV (norm_nonneg _) hK)
  have hZero (d : Index) (θ : ℝ) (x : Space3) : E (fun l ξ => (0 : CylinderL1) (l,ξ)) d θ x ≤ K * U := by
    change ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => (0 : CylinderL1) (l,ξ))) θ x).re‖ ≤ K * U
    rw [evalMode_zero_envelope_zero, Complex.zero_re, norm_zero]
    exact mul_nonneg hK hU
  constructor
  · intro b k d θ x
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hC none d θ x
    · exact hZero d θ x
    · exact hZero d θ x
    · rename_i b k
      exact hC (some (.inl (b,k.succ))) d θ x
  · intro i b k d θ x
    induction b using Fin.cases <;> induction k using Fin.cases
    · exact hC (some (.inl (i,0))) d θ x
    · rename_i k
      exact hC (some (.inl (i,k.succ))) d θ x
    · rename_i b
      exact hC (some (.inl (i,b.succ))) d θ x
    · exact hZero d θ x

end QG.Scalar.Geometry.AuxiliaryPrice
