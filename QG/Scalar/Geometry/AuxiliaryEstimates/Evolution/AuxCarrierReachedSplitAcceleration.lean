import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierAccelerationTame

/-! Price the full unprojected divided acceleration with the three
actual Duhamel rows. This is the acceleration used by the inverse defect. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 1400000 in
theorem exists_carrierReached_dividedAcceleration_le_of_split_rows {c : Constants}
    (P : ReducedTaylorData c) {K : ℝ} (hK : 0 ≤ K) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ {s : ℕ} (hs : 0 < s) (n : ℕ) (ε Q : ℝ) (m : ℕ)
        (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
        {μ E H : ℝ}, 0 ≤ μ → μ ≤ 1 → 0 ≤ E → 0 ≤ H →
      let Z := configurationSources s n a u
      let dC (i : Axis) (b : Index) := normalizedCylinderCoefficientDerivative s hs Q i
        (coefficientTail P s Z (.inl (i,b)))
      let V (b : Index) := cylinderCut n (u (.inr (b,j)))
      let L (k l : ReducedRate) := accelerationToCylinder s
        (applyCoefficient P s Z (.inr (j,k,l))
          (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l)))
      let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => v (l,ξ))
      let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
      let p := K*(μ^2+μ*(E+H))
      (∀ b, N (V b) ≤ ENNReal.ofReal E) →
      (∀ i b, N (cylinderConfigurationFlux P s n a u j i b) ≤ ENNReal.ofReal p) →
      (∀ i b, N (cylinderConvolution (dC i b) (V b)) ≤ ENNReal.ofReal p) →
      (∀ k l, N (L k l) ≤ ENNReal.ofReal p) →
      carrierDividedRescaledNorm ε Q m f ≤ ENNReal.ofReal (J*(μ+E+H)) := by
  let J₀ := ∑ i : Axis, ∑ b : Index, (‖(reducedPrincipal 0 i b : ℂ)‖+K+K)
  let J₁ := ∑ _ : ReducedRate, ∑ _ : ReducedRate, K
  have hJ₀ : 0 ≤ J₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hJ₁ : 0 ≤ J₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hK
  refine ⟨J₀+J₁,add_nonneg hJ₀ hJ₁,?_⟩
  intro s hs n ε Q m a u j μ E H hμ hμ₁ hE hH Z dC V L N f p hRate hFlux hDeriv hQuad
  let T := μ+E+H
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hET : E ≤ T := by dsimp [T]; linarith
  have hpT : p ≤ K*T := by
    rw [show p = K*(μ*T) by dsimp [p,T]; ring]
    have hScale : μ*T ≤ T := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hμ₁ hT)
    exact mul_le_mul_of_nonneg_left hScale hK
  refine (carrierDividedRescaledNorm_reducedAcceleration_tame_le P s n hs ε Q m a u j).trans ?_
  have hP (i : Axis) (b : Index) :
      ‖(reducedPrincipal 0 i b : ℂ)‖ₑ * N (V b) +
        (N (cylinderConvolution (normalizedCylinderCoefficient s (coefficientTail P s Z (.inl (i,b)))) (V b)) +
          N (cylinderConvolution (dC i b) (V b))) ≤
        ENNReal.ofReal ((‖(reducedPrincipal 0 i b : ℂ)‖+K+K)*T) := by
    have hV : N (V b) ≤ ENNReal.ofReal T := (hRate b).trans (ENNReal.ofReal_le_ofReal hET)
    have hV' := mul_le_mul' (le_refl ‖(reducedPrincipal 0 i b : ℂ)‖ₑ) hV
    have hC : N (cylinderConvolution
        (normalizedCylinderCoefficient s (coefficientTail P s Z (.inl (i,b)))) (V b)) ≤
        ENNReal.ofReal (K*T) :=
      (hFlux i b).trans (ENNReal.ofReal_le_ofReal hpT)
    have hD := (hDeriv i b).trans (ENNReal.ofReal_le_ofReal hpT)
    refine (add_le_add hV' (add_le_add hC hD)).trans_eq ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hQ (k l : ReducedRate) : N (L k l) ≤ ENNReal.ofReal (K*T) :=
    (hQuad k l).trans (ENNReal.ofReal_le_ofReal hpT)
  refine (add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => hP i b)
    (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hQ k l)).trans_eq ?_
  let A (i : Axis) (b : Index) := (‖(reducedPrincipal 0 i b : ℂ)‖+K+K)*T
  let B (_ _ : ReducedRate) := K*T
  change (∑ i, ∑ b, ENNReal.ofReal (A i b)) + (∑ k, ∑ l, ENNReal.ofReal (B k l)) = _
  have hA (i : Axis) (b : Index) : 0 ≤ A i b := by dsimp only [A]; positivity
  have hB (k l : ReducedRate) : 0 ≤ B k l := by dsimp only [B]; positivity
  have ha (i : Axis) := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := A i) (fun b _ => hA i b)
  have hb (k : ReducedRate) := ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := B k) (fun l _ => hB k l)
  simp_rw [← ha, ← hb]
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i : Axis => ∑ b, A i b)
      (fun i _ => Finset.sum_nonneg fun b _ => hA i b),
    ← ENNReal.ofReal_sum_of_nonneg (f := fun k : ReducedRate => ∑ l, B k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hB k l)]
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => hA i b)
    (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hB k l)]
  congr 1
  dsimp only [J₀,J₁,A,B]
  simp_rw [← Finset.sum_mul]
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
