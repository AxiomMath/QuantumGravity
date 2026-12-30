import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedUndividedPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedNinthRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedEnergyRows

/-! The exact commuted energy forcing from uniform reached profile bounds.
The ninth compressed time rate includes the full quadratic forcing. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxHeartbeats 5000000 in
theorem exists_carrierReachedEnergyForcing_of_profile {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s)
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ δ₀ δ₁ Kc K : ℝ, ∃ Ka : ℝ≥0∞, 0 < δ₀ ∧ 0 < δ₁ ∧ 0 ≤ Kc ∧ 0 ≤ K ∧ Ka < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (Q : ℝ), 1 ≤ Q →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    {μ E H U : ℝ}, 0 ≤ μ → μ ≤ 1 → 0 ≤ E → 0 ≤ H → 0 ≤ U →
    let Z := configurationSources s n a u
    let z θ x := reachedConfigurationReadout s n 0 θ x a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let R (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (R k l)))
    u.FourierReal → (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    P.Fits s Z → M.Fits s Z → ‖Z‖ < δ₀ → ‖cylinderMassSource M s Z‖ < 1 →
    (∀ θ x, ‖z θ x‖ < δ₁ ∧ ‖z θ x‖ ≤ 1) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, (reducedInverse (z θ x)).IsSymm) →
    (∀ b, (∑ k, ‖B b k‖) ≤ 1/4) → (∀ i b k, ‖A i b k‖ ≤ 1) →
    ε ^ (-3/2 : ℝ) * (Kc*H) ≤ 1 →
    (2 : ℝ≥0∞)^9 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
      ENNReal.ofReal (Kc*H) * (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) →
    U*(ε⁻¹+|Q|) ≤ A₀ →
    (∀ j, carrierRescaledNorm ε 5 (sourceDensity s (Z j)) ≤ ENNReal.ofReal H) →
    (∀ j d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (sourceDensity s (Z j))) θ x).re‖ ≤ U) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal E) →
    (∀ k : ReducedRate, ∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) θ x).re‖ ≤ A₀*μ) →
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ A₀*Q*μ) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ A₀*Q*μ) →
    ∀ (I : Fin 10 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤
      K * (E+Q*μ*H) := by
  obtain ⟨δ₀,δ₁,L,hδ₀,hδ₁,hL,hCoeff⟩ := exists_reached_carrierUndividedRow_prices P M hs 5
  obtain ⟨Ka,hKa,J,hJ,hNinth⟩ := exists_cylinderCompressedField_ninth_rate_le P M
  obtain ⟨Kf,hKf,hQuad⟩ := exists_eLpNorm_cylinderUndividedQuadraticCut_le 5 (by norm_num)
  let Lflat := ∑ j : ReducedComponent, ∑ k : ReducedRate, ∑ l : ReducedRate, ‖reducedQuadratic c 0 j k l‖
  let Lquad := Kf.toReal * (Fintype.card ReducedRate : ℝ)^2 * ((Lflat+L)*A₀+L*A₀^2)
  have hLflat : 0 ≤ Lflat := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hLquad : 0 ≤ Lquad := by dsimp [Lquad]; positivity
  let C := Lquad + A₀ + J + L + L*A₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨K,hK,hForce⟩ := exists_norm_carrierReachedEnergyForcing_le_of_scaled_prices P M hC
  refine ⟨δ₀,δ₁,L,K,Ka,hδ₀,hδ₁,hL,hK,hKa,?_⟩
  intro ε hε hε₁ n Q hQ a u j μ E H U hμ hμ₁ hE hH hU Z z B A w v R F
    hu ha hP hM hNear hMass hSize hRad hRadM hSymm hQuarter hSmallA hSmall hAbsorb
    hUPrice hZ hUread hRate hV hV₀ hW₀ I b
  obtain ⟨hB,hA,hCQuad,hBenv,hAenv⟩ := hCoeff n a u ε hH zero_le_one hU hNear hu ha hP hM
    hSize hRad hRadM hZ hUread
  have hReal k := (cylinderRealityReflection_eq_iff _).mp (hu (.inr k))
  let X := E+Q*μ*H
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hELe : E ≤ X := le_add_of_nonneg_right (by positivity)
  have hMulLe : μ^2*H ≤ X := by
    calc
      _ ≤ Q*μ*H := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hμ₁.trans hQ) hμ) hH
      _ ≤ _ := le_add_of_nonneg_left hE
  have hFlat (k l : ReducedRate) : ‖reducedQuadratic c 0 j k l‖ ≤ Lflat :=
    (Finset.single_le_sum (f := fun x => ‖reducedQuadratic c 0 j k x‖)
      (fun x _ => norm_nonneg _) (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (f := fun y => ∑ x, ‖reducedQuadratic c 0 j y x‖)
        (fun y _ => Finset.sum_nonneg fun x _ => norm_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun z => ∑ y, ∑ x, ‖reducedQuadratic c 0 z y x‖)
          (fun z _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => norm_nonneg _)
          (Finset.mem_univ j)))
  have hPair (k l : ReducedRate) :
      (‖reducedQuadratic c 0 j k l‖+L)*(A₀*μ)*E+(L*H)*(A₀*μ)^2 ≤ ((Lflat+L)*A₀+L*A₀^2)*X := by
    have hTerm : (‖reducedQuadratic c 0 j k l‖+L)*(A₀*μ)*E ≤ (Lflat+L)*A₀*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add (hFlat k l) le_rfl)
        (show A₀*μ ≤ A₀ by simpa using mul_le_mul_of_nonneg_left hμ₁ hA₀)
        (mul_nonneg hA₀ hμ) (add_nonneg hLflat hL)) hE
    have hTerm' := mul_le_mul_of_nonneg_left hELe (mul_nonneg (add_nonneg hLflat hL) hA₀)
    have hTerm'' := mul_le_mul_of_nonneg_left hMulLe (mul_nonneg hL (sq_nonneg A₀))
    nlinarith only [hTerm,hTerm',hTerm'']
  have hF : carrierRescaledNorm ε 5 (fun l ξ => F (l,ξ)) ≤ ENNReal.ofReal (Lquad*X) := by
    refine (hQuad P M s n hε hε₁ a u j (fun _ _ => L) (fun _ _ => L*H)
      (mul_nonneg hA₀ hμ) hE (fun _ _ => hL) (fun _ _ => mul_nonneg hL hH)
      hV (fun k => carrierCutJetDensity_reality n _ (hReal k))
      (fun k => ENNReal.toReal_le_of_le_ofReal hE (hRate k))
      (fun k l θ x => ((hCQuad j k l).2.2 θ x).trans_eq (mul_one _))
      (fun k l => (hCQuad j k l).1) (fun k l => (hCQuad j k l).2.1)).trans ?_
    refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      ENNReal.ofReal_le_ofReal (hPair k l))).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← ENNReal.ofReal_toReal hKf.ne, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ReducedRate : ℝ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ReducedRate : ℝ)),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp [Lquad]
    ring
  have hBsym (b k : Index) : B b k = B k b :=
    cylinderUndividedTimeTail_symm P M s hP hM z
      (fun θ x j => evalMode_eq_ofReal_re
        (modeConjugateSymmetric_configurationSources s n a ha u hu j) θ x) hRad hRadM hSymm b k
  have hN := hNinth hε hε₁ s n Q a u j hE (mul_nonneg hL hH) (mul_nonneg hLquad hX)
    hMass hBsym hQuarter hSmallA (fun b k => (hB b k).2.1) (fun i b k => (hA i b k).2.1)
    hSmall hAbsorb (fun k => hRate (k,j)) hF
  have hVreal (k : Index) : ModeConjugateSymmetric (fun l ξ => cylinderCut n (v k) (l,ξ)) := by
    have hRadQ θ x i : (fun j => (evalMode Q (sourceDensity s (Z j)) θ x).re) ∈
        eball (0 : ReducedComponent → ℝ) (P.radius i) := by
      simp_rw [← evalMode_change_carrier 0 Q]
      exact hRad _ _ i
    have hv := (cylinderCompressedField_real_and_metricSymmetric P M s n Q a u hu ha hP hM hMass hRadQ).1
    exact (cylinderRealityReflection_eq_iff _).mp
      ((cylinderRealityReflection_cut n _).trans (congrArg (cylinderCut n) (hv (.inr (k,j)))))
  have hWreal (i : Axis) (k : Index) :
      ModeConjugateSymmetric (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) :=
    (cylinderRealityReflection_eq_iff _).mp ((cylinderRealityReflection_cutDerivative Q n i _).trans
      (congrArg (cylinderCutDerivative Q n i) (hu (.inr (k,j)))))
  have hCA : A₀ ≤ C := by dsimp [C]; linarith only [hLquad,hJ,hL,mul_nonneg hL hA₀]
  have hCJ : J ≤ C := by dsimp [C]; linarith only [hLquad,hA₀,hL,mul_nonneg hL hA₀]
  have hCL : L ≤ C := by dsimp [C]; linarith only [hLquad,hA₀,hJ,mul_nonneg hL hA₀]
  have hCF : Lquad ≤ C := by dsimp [C]; linarith only [hA₀,hJ,hL,mul_nonneg hL hA₀]
  have hLU : L*U*(ε⁻¹+|Q|) ≤ C := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hUPrice hL).trans (by dsimp [C]; linarith)
  have hV₀' : A₀*Q*μ ≤ C*Q*μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hQ₀) hμ
  exact hForce s n hε hε₁ Q hQ₀ a u j (fun _ => L*U) (fun _ => L*H) (fun _ => A₀*Q*μ)
    hE hH hμ (mul_nonneg hLquad hX) (by positivity) (mul_nonneg hL hU) (mul_nonneg hL hH)
    (fun _ => mul_nonneg hL hU) (fun _ => mul_nonneg hL hH) (fun _ => by positivity)
    (mul_le_mul_of_nonneg_right hCF hX) hV₀'
    (mul_le_mul_of_nonneg_right hCJ (by positivity))
    hLU (mul_le_mul_of_nonneg_right hCL hH) (fun _ => hLU) (fun _ => mul_le_mul_of_nonneg_right hCL hH)
    (fun _ => hV₀') (fun k => hRate (k,j)) hF hN hBenv hV₀
    (fun k l => (hB k l).1) hVreal (fun k l => (hB k l).2.1) hAenv hW₀
    (fun i k l => (hA i k l).1) hWreal (fun i k l => (hA i k l).2.1) I b

end QG.Scalar.Geometry.AuxiliaryPrice
