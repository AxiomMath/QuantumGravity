import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedUndividedPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerCompressed
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenScaledEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenUndividedQuadratic
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenUndividedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenUndividedRowPrices

/-! The exact commuted energy forcing from uniform reached profile bounds.
The order-43 estimate for the compressed time rate includes the full
quadratic forcing. -/

noncomputable section
open Filter MeasureTheory Metric QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_configurationSources from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealField
open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private cylinderL1_readout_modeNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderL1Readout
open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout

set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
/-- Bound the order-44 forcing in the original compressed equation, with
weighted Fourier L¹ for the fixed entrance and rescaled Fourier L² for
the developed increment. The constants are uniform in the cutoff, the
carrier and the reached state under the stated profile bounds. -/
theorem exists_carrierReachedEnergyForcing_atFortyFour_of_frozen_profile {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) {s : ℕ} (hs : 0 < s)
    {A₀ L₀ : ℝ} (hA₀ : 0 ≤ A₀) (hL₀ : 0 ≤ L₀) :
    ∃ δ₁ Kc K : ℝ, ∃ Ka δ₀ : ℝ≥0∞, 0 < δ₀ ∧ 0 < δ₁ ∧ 0 ≤ Kc ∧ 0 ≤ K ∧ Ka < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (Q : ℝ), 1 ≤ Q → ε⁻¹ ≤ Q →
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
    P.Fits s Z → M.Fits s Z → P.Fits s a → M.Fits s a → ‖cylinderMassSource M s Z‖ < 1 →
    (∀ j, modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ δ₀) →
    ENNReal.ofReal (L₀*μ^2) ≤ δ₀ →
    (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (L₀*μ^2)) →
    (∀ θ x, let y j := (evalMode 0 (sourceDensity s (a j)) θ x).re
      (∀ k, y ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) ∧
      y ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, ‖z θ x‖ < δ₁ ∧ ‖z θ x‖ ≤ 1) →
    (∀ θ x k, z θ x ∈ eball (0 : ReducedComponent → ℝ) (P.radius k)) →
    (∀ θ x, z θ x ∈ eball (0 : ReducedComponent → ℝ) M.radius) →
    (∀ θ x, (reducedInverse (z θ x)).IsSymm) →
    (∀ b, (∑ k, ‖B b k‖) ≤ 1/4) → (∀ i b k, ‖A i b k‖ ≤ 1) →
    ε ^ (-3/2 : ℝ) * (Kc*H) ≤ 1 →
    2^43*(Kc*L₀*μ^2) ≤ 1/32 →
    (2 : ℝ≥0∞)^43 * (Ka * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
      ENNReal.ofReal (Kc*H) * (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/32) →
    U*(ε⁻¹+|Q|) ≤ A₀ →
    carrierReachedConfigurationHigh ε 22 n u ≤ H →
    (∀ j d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (sourceDensity s (Z j))) θ x).re‖ ≤ U) →
    (∀ k : ReducedRate, carrierRescaledNorm ε 22 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) ≤
      ENNReal.ofReal E) →
    (∀ k : ReducedRate, ∀ θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (u (.inr k)) (l,ξ)) θ x).re‖ ≤ A₀*μ) →
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ A₀*Q*μ) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ A₀*Q*μ) →
    ∀ (I : Fin 44 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤
      K * ((1+Q*μ^2)*E+Q*μ*H) := by
  obtain ⟨δ₀,Kc,hδ₀,hKc,hCoeff⟩ := exists_carrierUndividedRows_frozen_prices P M 22
  obtain ⟨δe,Ke,hδe,hKe,hEnv⟩ := exists_reached_cylinderUndividedRows_envelope_price c
  choose δ L hδ hL hRead using exists_hasDerivAt_cylinderUndividedCoefficient_readout_bound c
  let δmin := Finset.univ.inf' Finset.univ_nonempty δ
  let Lsum := ∑ k, L k
  have hLs : 0 ≤ Lsum := Finset.sum_nonneg fun _ _ => hL _
  obtain ⟨Ka,hKa,J,hJ,hNinth⟩ := exists_cylinderCompressedField_fortyThree_rate_frozen_le P M
  obtain ⟨Kf,Jf,hKf,hJf,hQuad⟩ := exists_eLpNorm_cylinderUndividedQuadraticCut_frozen_le 22 (by norm_num)
  let Lflat := ∑ j : ReducedComponent, ∑ k : ReducedRate, ∑ l : ReducedRate, ‖reducedQuadratic c 0 j k l‖
  let Ldev := Lsum + ‖auxFourierNormalization‖*Kc.toReal*L₀
  let Lquad := (Fintype.card ReducedRate : ℝ)^2 *
    (Jf*Kc.toReal*L₀*A₀+Kf*((Lflat+Ldev)*A₀+Kc.toReal*A₀^2))
  have hLflat : 0 ≤ Lflat := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => norm_nonneg _
  have hLdev : 0 ≤ Ldev := by dsimp [Ldev]; positivity
  have hLquad : 0 ≤ Lquad := by dsimp [Lquad]; positivity
  let C := Lquad+A₀+J+Kc.toReal+Ke*A₀+2*‖auxFourierNormalization‖*Kc.toReal*L₀+Kc.toReal*L₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨K,hK,hForce⟩ := exists_norm_carrierReachedEnergyForcing_atFortyFour_frozen_le_of_scaled_prices P M hC
  refine ⟨min δe δmin,Kc.toReal,K,Ka,δ₀,hδ₀,lt_min hδe ((Finset.lt_inf'_iff _).2 fun k _ => hδ k),
    ENNReal.toReal_nonneg,hK,hKa,?_⟩
  intro ε hε hε₁ n Q hQ hInv a u j μ E H U hμ hμ₁ hE hH hU Z z B A w v R F
    hu ha hP hM hPa hMa hMass hLowZ h₀ hAinitial haBall hSize hRad hRadM hSymm hQuarter hSmallA hSmall
    hFrozen hAbsorb hUPrice hHcut hUread hRate hV hV₀ hW₀ I b
  have hZreal := modeConjugateSymmetric_configurationSources s n a ha u hu
  obtain ⟨hB,hA,hCQuad⟩ := hCoeff (show |ε| ≤ 1 by rwa [abs_of_pos hε]) s n a u le_rfl h₀
    hP hM hPa hMa hZreal ha (fun θ x => ⟨hRad θ x,hRadM θ x⟩) haBall hLowZ hAinitial
  let HF := Kc.toReal * L₀ * μ^2
  have hHF : 0 ≤ HF := by dsimp [HF]; positivity
  have hFprod : Kc*ENNReal.ofReal (L₀*μ^2) = ENNReal.ofReal HF := by
    rw [← ENNReal.ofReal_toReal hKc.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp only [HF]
    ring
  have hHprod : Kc*ENNReal.ofReal (carrierReachedConfigurationHigh ε 22 n u) ≤ ENNReal.ofReal (Kc.toReal*H) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hKc.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hHcut ENNReal.toReal_nonneg)
  obtain ⟨hBenv,hAenv⟩ := hEnv P M hs n a u ε hU hu ha hP hM
    (fun θ x => ((hSize θ x).1.trans_le (min_le_left _ _))) hRad hRadM hUread
  let B₁ := Ke*U+‖auxFourierNormalization‖*HF
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hBenv' (b k d : Index) (θ : ℝ) (x : Space3) :=
    norm_evalMode_frozen_developed_envelope_le ε (d := 1) (by decide) (fun _ => d)
      (B b k) (cylinderUndividedTimeTail P M s a b k) hHF ((hB b k).2.1.trans_eq hFprod)
      (by
        have hCost := modeSourceNorm_rescaledJet_cylinderUndividedTimeTail_lt_top P M s Z
          (show |ε| ≤ 1 by rwa [abs_of_pos hε]) (fun _ : Fin 1 => d) Finset.univ
          (show (Finset.univ : Finset (Fin 1)).card ≤ s by simpa using (Nat.succ_le_iff.mpr hs)) b k
        exact hCost)
      θ x (hBenv b k d θ x)
  have hAenv' (i : Axis) (b k d : Index) (θ : ℝ) (x : Space3) :=
    norm_evalMode_frozen_developed_envelope_le ε (d := 1) (by decide) (fun _ => d)
      (A i b k) (cylinderUndividedSpaceTail P M s a i b k) hHF ((hA i b k).2.1.trans_eq hFprod)
      (by
        have hCost := modeSourceNorm_rescaledJet_cylinderUndividedSpaceTail_lt_top P M s Z
          (show |ε| ≤ 1 by rwa [abs_of_pos hε]) (fun _ : Fin 1 => d) Finset.univ
          (show (Finset.univ : Finset (Fin 1)).card ≤ s by simpa using (Nat.succ_le_iff.mpr hs)) i b k
        exact hCost)
      θ x (hAenv i b k d θ x)
  have hQuadSup (k l : ReducedRate) (θ : ℝ) (x : Space3) :
      let q : Option ReducedCoefficient := some (.inr (j,k,l))
      ‖(evalMode 0 (fun h ξ => (cylinderUndividedCoefficient P M s Z q -
        cylinderUndividedCoefficient P M s a q) (h,ξ)) θ x).re‖ ≤ Ldev := by
    intro q
    let d := cylinderUndividedCoefficient P M s Z q
    let d₀ := cylinderUndividedCoefficient P M s a q
    have hδq := (min_le_right δe δmin).trans (Finset.inf'_le _ (Finset.mem_univ q))
    have hLq := Finset.single_le_sum (f := L) (fun i _ => hL i) (Finset.mem_univ q)
    have hAt := hRead q P M s 0 (fun _ => Z) (fun _ => θ) (fun _ => x)
      (fun _ => z θ x) 0 0 ((hSize θ x).1.trans_le hδq) (hasDerivAt_const 0 (z θ x))
      (.of_forall fun _ => ⟨hP,hM,hRad θ x,hRadM θ x,
        fun i => evalMode_eq_ofReal_re (hZreal i) θ x⟩)
    have hval : ‖(evalMode 0 (fun h ξ => d (h,ξ)) θ x).re‖ ≤ Lsum := by
      exact hAt.1.trans ((mul_le_mul hLq (hSize θ x).2 (norm_nonneg _) hLs).trans_eq (mul_one _))
    have hfina : modeSourceNorm 0 1 (fun h ξ => d (h,ξ)) < ∞ := by
      exact (cylinderL1_readout_modeNorm d).trans_lt enorm_lt_top
    have hEmpty (f : ModeDensity) :
        cylinderEnvelopeDifferentiated ε (d := 0) (some ∘ fun _ => (0 : Index)) f = f := by
      funext h ξ
      simp only [cylinderEnvelopeDifferentiated, Fin.prod_univ_zero, one_mul]
    have hSup := norm_evalMode_frozen_developed_envelope_le ε (d := 0) (by decide) (fun _ => 0)
      d d₀ (U := Lsum) hHF ((hCQuad j k l).2.1.trans_eq hFprod)
      (by simpa only [hEmpty] using hfina) θ x (by simpa only [hEmpty] using hval)
    rw [hEmpty] at hSup
    exact hSup.trans (show Lsum+‖auxFourierNormalization‖*HF ≤ Ldev by
      have hμsq : μ^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right hμ₁ hμ,hμ₁]
      dsimp only [Ldev,HF]
      nlinarith only [mul_le_mul_of_nonneg_left hμsq (by positivity : 0 ≤ ‖auxFourierNormalization‖*Kc.toReal*L₀)])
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
      Jf*HF*(A₀*μ)*E+Kf*((‖reducedQuadratic c 0 j k l‖+Ldev)*(A₀*μ)*E+
        (Kc.toReal*H)*(A₀*μ)^2) ≤
      (Jf*Kc.toReal*L₀*A₀+Kf*((Lflat+Ldev)*A₀+Kc.toReal*A₀^2))*X := by
    have hHF₁ : HF ≤ Kc.toReal*L₀ := by
      dsimp [HF]
      have hμsq : μ^2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_right hμ₁ hμ,hμ₁]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hμsq (by positivity : 0 ≤ Kc.toReal*L₀)
    have hMar : A₀*μ ≤ A₀ := by simpa using mul_le_mul_of_nonneg_left hμ₁ hA₀
    have hTerm1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hHF₁ hJf)
      hMar (by positivity : 0 ≤ A₀*μ) (by positivity : 0 ≤ Jf*(Kc.toReal*L₀))) hE
    have hTerm2 := mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add (hFlat k l) le_rfl)
      hMar (by positivity : 0 ≤ A₀*μ) (by positivity : 0 ≤ Lflat+Ldev)) hE
    have hTerm3 := mul_le_mul_of_nonneg_left hMulLe (by positivity : 0 ≤ Kc.toReal*A₀^2)
    have hE1 := mul_le_mul_of_nonneg_left hELe (by positivity : 0 ≤ Jf*Kc.toReal*L₀*A₀)
    have hE2 := mul_le_mul_of_nonneg_left hELe (by positivity : 0 ≤ (Lflat+Ldev)*A₀)
    nlinarith only [hTerm1,mul_le_mul_of_nonneg_left hTerm2 hKf,mul_le_mul_of_nonneg_left hTerm3 hKf,
      hE1,mul_le_mul_of_nonneg_left hE2 hKf]
  have hF : carrierRescaledNorm ε 22 (fun l ξ => F (l,ξ)) ≤ ENNReal.ofReal (Lquad*X) := by
    refine (hQuad P M s n hε hε₁ a u j (fun _ _ => Ldev) (fun _ _ => Kc.toReal*H)
      (mul_nonneg hA₀ hμ) hE hHF (fun _ _ => hLdev) (fun _ _ => by positivity) hV
      (fun k => carrierCutJetDensity_reality n _ (hReal k)) hRate
      (fun k l => (hCQuad j k l).2.1.trans_eq hFprod)
      hQuadSup (fun k l => (hCQuad j k l).1) (fun k l => (hCQuad j k l).2.2.trans hHprod)).trans ?_
    refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ENNReal.ofReal_le_ofReal (hPair k l)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ReducedRate : ℝ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ReducedRate : ℝ))]
    congr 1
    dsimp [Lquad]
    ring
  have hBsym (b k : Index) : B b k = B k b :=
    cylinderUndividedTimeTail_symm P M s hP hM z
      (fun θ x j => evalMode_eq_ofReal_re
        (modeConjugateSymmetric_configurationSources s n a ha u hu j) θ x) hRad hRadM hSymm b k
  have hN := hNinth hε hε₁ s n Q a u j hE (mul_nonneg ENNReal.toReal_nonneg hH)
    (mul_nonneg hLquad hX) hHF hFrozen hMass hBsym hQuarter hSmallA
    (fun b k => (hB b k).2.1.trans_eq hFprod) (fun i b k => (hA i b k).2.1.trans_eq hFprod)
    (fun b k => (hB b k).2.2.trans hHprod) (fun i b k => (hA i b k).2.2.trans hHprod)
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
  have hConstants : A₀ ≤ C ∧ J ≤ C ∧ Kc.toReal ≤ C ∧ Lquad ≤ C ∧ Kc.toReal*L₀ ≤ C ∧
      Ke*A₀ ≤ C ∧ 2*‖auxFourierNormalization‖*Kc.toReal*L₀ ≤ C := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [C] <;>
      nlinarith only [hLquad,hA₀,hJ,ENNReal.toReal_nonneg (a := Kc),mul_nonneg hKe hA₀,
        (by positivity : 0 ≤ 2*‖auxFourierNormalization‖*Kc.toReal*L₀),
        (by positivity : 0 ≤ Kc.toReal*L₀)]
  obtain ⟨hCA,hCJ,hCL,hCF,hCFA,hL₁,hL₂⟩ := hConstants
  have hLU : Ke*U*(ε⁻¹+|Q|) ≤ Ke*A₀ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hUPrice hKe
  have hq : ε⁻¹+|Q| ≤ 2*Q := by rw [abs_of_nonneg hQ₀]; linarith
  have hB₁price : B₁*(ε⁻¹+|Q|) ≤ C*(1+Q*μ^2) := by
    have h := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ‖auxFourierNormalization‖*HF)
    have h' := mul_le_mul_of_nonneg_right hL₂ (by positivity : 0 ≤ Q*μ^2)
    dsimp [B₁,HF] at *
    nlinarith only [hLU,h,h',hL₁]
  have hV₀' : A₀*Q*μ ≤ C*Q*μ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hQ₀) hμ
  exact hForce s n hε hε₁ Q hQ₀ hInv a u j (fun _ => B₁) (fun _ => Kc.toReal*H) (fun _ => A₀*Q*μ)
    hE hH hμ hμ₁ (mul_nonneg hLquad hX) (by positivity) hB₁ (by positivity) hHF
    (fun _ => hB₁) (fun _ => by positivity) (fun _ => by positivity)
    (mul_le_mul_of_nonneg_right hCF hX) (mul_le_mul_of_nonneg_right hCFA (sq_nonneg _)) hV₀'
    (mul_le_mul_of_nonneg_right hCJ (by positivity))
    hB₁price (mul_le_mul_of_nonneg_right hCL hH) (fun _ => hB₁price)
    (fun _ => mul_le_mul_of_nonneg_right hCL hH) (fun _ => hV₀') (fun k => hRate (k,j)) hF hN
    (fun b k => (hB b k).2.1.trans_eq hFprod) (fun i b k => (hA i b k).2.1.trans_eq hFprod)
    hBenv' hV₀ (fun b k => (hB b k).1) hVreal (fun b k => (hB b k).2.2.trans hHprod)
    hAenv' hW₀ (fun i b k => (hA i b k).1) hWreal (fun i b k => (hA i b k).2.2.trans hHprod) I b

end QG.Scalar.Geometry.AuxiliaryPrice
