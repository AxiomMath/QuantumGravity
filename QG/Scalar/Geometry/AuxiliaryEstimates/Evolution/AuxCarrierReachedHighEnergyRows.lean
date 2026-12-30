import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTimeRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighSpatialRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedForcingSum

/-! Combined forcing bound for the exact order-44 reached energy column. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderRescaledCutJet_le_weight from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighShiftedJet

set_option maxHeartbeats 2500000 in
/-- The order-44 quadratic forcing, principal commutator and time
commutator give a common bound in each exact row. The time-rate high
endpoint is the order-43 projected jet of the actual compressed
vector field. -/
theorem exists_norm_carrierReachedEnergyForcing_atFortyFour_le
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    {E F₁₀ V₀ V₉ B₁ B₁₀ : ℝ} (A₁ A₁₀ W₀ : Axis → ℝ),
    0 ≤ E → 0 ≤ F₁₀ → 0 ≤ V₀ → 0 ≤ B₁ → 0 ≤ B₁₀ →
    (∀ i, 0 ≤ A₁ i) → (∀ i, 0 ≤ A₁₀ i) → (∀ i, 0 ≤ W₀ i) →
    let Z := configurationSources s n a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let R (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (R k l)))
    (∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
    eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => F (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal F₁₀ →
    cylinderRescaledCutJetMax ε n 43 v ≤ V₉ →
    (∀ b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => B b k (l,ξ))) θ x).re‖ ≤ B₁) →
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ V₀) →
    (∀ b k, ModeConjugateSymmetric (fun l ξ => B b k (l,ξ))) →
    (∀ k, ModeConjugateSymmetric (fun l ξ => cylinderCut n (v k) (l,ξ))) →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₁₀) →
    (∀ i b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => A i b k (l,ξ))) θ x).re‖ ≤ A₁ i) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ W₀ i) →
    (∀ i b k, ModeConjugateSymmetric (fun l ξ => A i b k (l,ξ))) →
    (∀ i k, ModeConjugateSymmetric (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ))) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => A i b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (A₁₀ i)) →
    ∀ (I : Fin 44 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤
      K * (F₁₀ + (∑ i, (A₁ i * ((ε⁻¹ + |Q|) * E) + A₁₀ i * W₀ i)) + (B₁*V₉+B₁₀*V₀)) := by
  obtain ⟨Kt,hKt,hTime⟩ := exists_norm_cylinderUndividedTimeCommSum_orderFortyFour_le
  obtain ⟨Ks,hKs,hSpace⟩ := exists_norm_cylinderUndividedSpaceCommSum_orderFortyFour_le
  let K := max 1 (max Kt Ks)
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro s n ε hε hε₁ Q a u j E F₁₀ V₀ V₉ B₁ B₁₀ A₁ A₁₀ W₀ hE hF₁₀ hV₀ hB₁ hB₁₀ hA₁ hA₁₀ hW₀
    Z B A w v R F hw hF hV₉ hBsup hVsup hBr hVr hBH hAsup hWsup hAr hWr hAH I b J comm
  have hT := hTime n B v hε hε₁ hB₁ hB₁₀ hV₀ hV₉ hBsup hVsup hBr hVr hBH I b
  have hS := hSpace Q n A w hε hε₁ A₁ A₁₀ W₀ hE hA₁ hA₁₀ hW₀ hw hAsup hWsup hAr hWr hAH I b
  have hFR : ‖J (if b = 0 then F else 0)‖ ≤ F₁₀ := by
    split
    · rw [← ENNReal.ofReal_le_ofReal_iff hF₁₀, ofReal_norm]
      refine (enorm_cylinderRescaledCutJet_le_weight ε n 22 I F).trans ?_
      have hProj : cylinderCut n F = F := cylinderCut_idem n _
      rwa [hProj]
    · simpa only [map_zero,norm_zero] using hF₁₀
  have hTpos : 0 ≤ B₁*V₉+B₁₀*V₀ := by
    have hV₉' : 0 ≤ V₉ := (norm_nonneg _).trans ((norm_cylinderRescaledCutJet_le_max ε n 43 v
      (fun _ => none) 0).trans hV₉)
    positivity
  have hSpos : 0 ≤ ∑ i, (A₁ i * ((ε⁻¹+|Q|)*E) + A₁₀ i * W₀ i) :=
    Finset.sum_nonneg fun i _ => add_nonneg
      (mul_nonneg (hA₁ i) (by positivity)) (mul_nonneg (hA₁₀ i) (hW₀ i))
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hFR hS)) hT)).trans ?_
  conv_rhs => rw [mul_add,mul_add]
  exact add_le_add (add_le_add
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (max Kt Ks)) hF₁₀)
    (mul_le_mul_of_nonneg_right ((le_max_right Kt Ks).trans (le_max_right 1 (max Kt Ks))) hSpos))
    (mul_le_mul_of_nonneg_right ((le_max_left Kt Ks).trans (le_max_right 1 (max Kt Ks))) hTpos)

set_option maxHeartbeats 3500000 in
/-- Uniform configuration derivative and time-rate scales turn the
three exact forcing prices into the symmetric energy integrand. -/
theorem exists_norm_carrierReachedEnergyForcing_atFortyFour_le_of_scaled_prices
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ), 0 ≤ Q → ∀
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    {E H μ F₁₀ V₀ V₉ B₁ B₁₀ : ℝ} (A₁ A₁₀ W₀ : Axis → ℝ),
    0 ≤ E → 0 ≤ H → 0 ≤ μ → 0 ≤ F₁₀ → 0 ≤ V₀ → 0 ≤ B₁ → 0 ≤ B₁₀ →
    (∀ i, 0 ≤ A₁ i) → (∀ i, 0 ≤ A₁₀ i) → (∀ i, 0 ≤ W₀ i) →
    F₁₀ ≤ C*(E+Q*μ*H) → V₀ ≤ C*Q*μ → V₉ ≤ C*((ε⁻¹+|Q|)*E+F₁₀) →
    B₁*(ε⁻¹+|Q|) ≤ C → B₁₀ ≤ C*H →
    (∀ i, A₁ i*(ε⁻¹+|Q|) ≤ C) → (∀ i, A₁₀ i ≤ C*H) → (∀ i, W₀ i ≤ C*Q*μ) →
    let Z := configurationSources s n a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let R (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (R k l)))
    (∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
    eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => F (l,ξ))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal F₁₀ →
    cylinderRescaledCutJetMax ε n 43 v ≤ V₉ →
    (∀ b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => B b k (l,ξ))) θ x).re‖ ≤ B₁) →
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ V₀) →
    (∀ b k, ModeConjugateSymmetric (fun l ξ => B b k (l,ξ))) →
    (∀ k, ModeConjugateSymmetric (fun l ξ => cylinderCut n (v k) (l,ξ))) →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₁₀) →
    (∀ i b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => A i b k (l,ξ))) θ x).re‖ ≤ A₁ i) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ W₀ i) →
    (∀ i b k, ModeConjugateSymmetric (fun l ξ => A i b k (l,ξ))) →
    (∀ i k, ModeConjugateSymmetric (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ))) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => A i b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (A₁₀ i)) →
    ∀ (I : Fin 44 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤
      K * (E+Q*μ*H) := by
  obtain ⟨K,hK,hRows⟩ := exists_norm_carrierReachedEnergyForcing_atFortyFour_le P M
  let D := (Fintype.card Axis : ℝ) + 1
  refine ⟨K*(C+D*(C+C^2+C^3)),by dsimp [D]; positivity,?_⟩
  intro s n ε hε hε₁ Q hQ a u j E H μ F₁₀ V₀ V₉ B₁ B₁₀ A₁ A₁₀ W₀
    hE hH hμ hF₁₀ hV₀ hB₁ hB₁₀ hA₁ hA₁₀ hW₀
    hFPrice hV₀Price hV₉Price hB₁Price hB₁₀Price hA₁Price hA₁₀Price hW₀Price
    Z B A w v R F hw hF hV₉ hBsup hVsup hBr hVr hBH hAsup hWsup hAr hWr hAH I b J comm
  have h := hRows s n hε hε₁ Q a u j A₁ A₁₀ W₀ hE hF₁₀ hV₀ hB₁ hB₁₀
    hA₁ hA₁₀ hW₀ hw hF hV₉ hBsup hVsup hBr hVr hBH hAsup hWsup hAr hWr hAH I b
  refine h.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  let X := E+Q*μ*H
  let q := ε⁻¹+|Q|
  have hQH : 0 ≤ Q*μ*H := by positivity
  have hX : 0 ≤ X := add_nonneg hE hQH
  have hq : 1 ≤ q :=
    (by simpa using (inv_le_inv₀ zero_lt_one hε).mpr hε₁ : 1 ≤ ε⁻¹).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  have hB₁C : B₁ ≤ C := (le_mul_of_one_le_right hB₁ hq).trans hB₁Price
  have hExtra : C^2*F₁₀ ≤ C^3*X := by
    calc
      _ ≤ C^2 * (C*X) := mul_le_mul_of_nonneg_left hFPrice (sq_nonneg _)
      _ = _ := by ring
  have hTime : B₁*V₉+B₁₀*V₀ ≤ (C+C^2+C^3)*X := by
    have hA := (mul_le_mul_of_nonneg_left hV₉Price hB₁).trans (show
        B₁*(C*(q*E+F₁₀)) ≤ C^2*E+C^2*F₁₀ by
      calc
        _ = C*((B₁*q)*E) + C*(B₁*F₁₀) := by ring
        _ ≤ C*(C*E) + C*(C*F₁₀) := add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB₁Price hE) hC)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB₁C hF₁₀) hC)
        _ = _ := by ring)
    have hB := mul_le_mul hB₁₀Price hV₀Price hV₀ (mul_nonneg hC hH)
    dsimp [X] at hExtra ⊢
    nlinarith only [hA,hB,hExtra,mul_nonneg hC hX]
  have hSpace (i : Axis) : A₁ i * (q * E) + A₁₀ i * W₀ i ≤ (C+C^2+C^3)*X := by
    have hA := mul_le_mul_of_nonneg_right (hA₁Price i) hE
    have hB := mul_le_mul (hA₁₀Price i) (hW₀Price i) (hW₀ i) (mul_nonneg hC hH)
    dsimp [X]
    nlinarith only [hA,hB,mul_nonneg hC hQH,mul_nonneg (sq_nonneg C) hE,
      mul_nonneg (pow_nonneg hC 3) hX]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset Axis)) (fun i _ => hSpace i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
  dsimp only [D,X,q] at hSum hTime ⊢
  nlinarith only [hFPrice,hSum,hTime]

end QG.Scalar.Geometry.AuxiliaryPrice
