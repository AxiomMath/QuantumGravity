import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcing

/-! The rescaled bound for the sum in the projected undivided velocity row. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_add_le from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTimeBlock

private theorem carrierRescaledNorm_sum_le {ι : Type*} (ε : ℝ) (r : ℕ)
    (S : Finset ι) (f : ι → CylinderL2) :
    carrierRescaledNorm ε r (fun l k => (∑ i ∈ S, f i) (l,k)) ≤
      ∑ i ∈ S, carrierRescaledNorm ε r (fun l k => f i (l,k)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, carrierRescaledNorm]
    have he : cylinderRescaledMode ε r (fun l k => (0 : CylinderL2) (l,k)) =ᵐ[phaseFrequencyMeasure] 0 :=
      (Lp.coeFn_zero ℂ 2 phaseFrequencyMeasure).mono fun p hp => by
        simp only [cylinderRescaledMode, hp, Pi.zero_apply, mul_zero]
    rw [eLpNorm_congr_ae he, eLpNorm_zero]
  | insert i S hi hS =>
    simp only [Finset.sum_insert hi]
    exact (carrierRescaledNorm_add_le ε r _ _).trans (add_le_add le_rfl hS)

set_option maxHeartbeats 1200000 in
/-- The cutoff on the complete quadratic velocity forcing costs no extra
factor in the order-`2*r` rescaled Fourier L² norm. A single constant
depending only on `r` multiplies the sum of the pairwise bounds. -/
theorem exists_eLpNorm_cylinderUndividedQuadraticCut_le (r : ℕ) (hr : 3 ≤ r) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
        (s n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
        (j : ReducedComponent) {B E : ℝ} (Ba Ha : ReducedRate → ReducedRate → ℝ),
      0 ≤ B → 0 ≤ E → (∀ k l, 0 ≤ Ba k l) → (∀ k l, 0 ≤ Ha k l) →
      let A := configurationSources s n a u
      let C (k l : ReducedRate) := normalizedCylinderCoefficient s (undividedCoefficientTail P M s A (.inr (j,k,l)))
      let v (k : ReducedRate) := u (.inr k)
      let T (k l : ReducedRate) := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
      let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
        ((reducedQuadratic c 0 j k l : ℂ) • T k l + cylinderConvolution (C k l) (T k l)))
      (∀ k t x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) t x).re‖ ≤ B) →
      (∀ k, ModeConjugateSymmetric (carrierCutJetDensity n (v k))) →
      (∀ k, (carrierRescaledNorm ε r (fun l ξ => cylinderCut n (v k) (l,ξ))).toReal ≤ E) →
      (∀ k l t x, ‖(evalMode 0 (fun j ξ => C k l (j,ξ)) t x).re‖ ≤ Ba k l) →
      (∀ k l, ModeConjugateSymmetric (fun j ξ => C k l (j,ξ))) →
      (∀ k l, carrierRescaledNorm ε r (fun j ξ => C k l (j,ξ)) ≤ ENNReal.ofReal (Ha k l)) →
      carrierRescaledNorm ε r (fun j ξ => F (j,ξ)) ≤
        K * ∑ k : ReducedRate, ∑ l : ReducedRate,
          ENNReal.ofReal ((‖reducedQuadratic c 0 j k l‖ + Ba k l) * B * E + Ha k l * B^2) := by
  obtain ⟨K, hK, hPair⟩ := exists_eLpNorm_cylinderUndividedQuadratic_le r hr
  refine ⟨K, hK, ?_⟩
  intro c P M s n ε hε hε₁ a u j B E Ba Ha hB hE hBa hHa A C v T F hSup hReal hHigh hCSup hCReal hCHigh
  let q (k l : ReducedRate) : CylinderL2 :=
    (reducedQuadratic c 0 j k l : ℂ) • T k l + cylinderConvolution (C k l) (T k l)
  let R (x : CylinderL2) := carrierRescaledNorm ε r (fun l ξ => x (l,ξ))
  let price (k l : ReducedRate) :=
    ENNReal.ofReal ((‖reducedQuadratic c 0 j k l‖ + Ba k l) * B * E + Ha k l * B^2)
  have hBound (k l : ReducedRate) : R (q k l) ≤ K * price k l :=
    hPair P M s n hε hε₁ a u j k l hB hE (hBa k l) (hHa k l)
      (hSup k) (hSup l) (hReal k) (hReal l) (hHigh k) (hHigh l)
      (hCSup k l) (hCReal k l) (hCHigh k l)
  change R (cylinderCut n (∑ k, ∑ l, q k l)) ≤ K * ∑ k, ∑ l, price k l
  calc
    _ ≤ R (∑ k, ∑ l, q k l) := carrierRescaledNorm_cut_le ε r n _
    _ ≤ ∑ k, R (∑ l, q k l) := carrierRescaledNorm_sum_le ε r _ _
    _ ≤ ∑ k, ∑ l, K * price k l := Finset.sum_le_sum fun k _ =>
      (carrierRescaledNorm_sum_le ε r _ (q k)).trans (Finset.sum_le_sum fun l _ => hBound k l)
    _ = _ := by simp only [Finset.mul_sum]

end QG.Scalar.Geometry.AuxiliaryPrice
