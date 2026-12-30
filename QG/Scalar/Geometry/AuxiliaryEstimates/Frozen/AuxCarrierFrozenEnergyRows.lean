import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenEnergyCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighEnergyRows

/-! The two principal rows, with fixed Fourier L¹ and developed Fourier L² costs. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderRescaledCutJet_le_weight from QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighShiftedJet
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

private theorem cylinderRescaledCutJet_projected_commutator (ε : ℝ) {d : ℕ}
    (I : Fin d → Option Index) (n : ℕ) (B : CylinderL1) (v : CylinderL2) :
    let J := cylinderRescaledCutJet ε I n
    J (cylinderCut n (cylinderConvolution B (cylinderCut n v))) -
      cylinderCut n (cylinderConvolution B (J (cylinderCut n v))) =
    J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v) := by
  intro J
  change J (cylinderCut n (cylinderConvolution B (cylinderCut n v))) -
    cylinderCut n (cylinderConvolution B (J (cylinderCut n v))) =
    J (cylinderCut n (cylinderConvolution B (cylinderCut n v))) -
    cylinderCut n (cylinderConvolution B (cylinderCut n (J v)))
  rw [cylinderRescaledCutJet_cut ε I n v]

theorem norm_cylinderUndividedTimeCommSum_frozen_le (n : ℕ)
    (B : Index → Index → CylinderL1) (v : Index → CylinderL2) (ε : ℝ)
    {F V : ℝ} (hF : 0 ≤ F) (hV : 0 ≤ V)
    (hB : ∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B b k (l,ξ)))
      1 phaseFrequencyMeasure ≤ ENNReal.ofReal F)
    (hv : cylinderRescaledCutJetMax ε n 43 v ≤ V)
    (I : Fin 44 → Option Index) (b : Index) :
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖∑ k, comm (B b k) (cylinderCut n (v k))‖ ≤ 4*(2^44*F*V) := by
  intro J comm
  have hTerm (k : Index) : ‖comm (B b k) (cylinderCut n (v k))‖ ≤ 2^44*F*V := by
    change ‖J (cylinderCut n (cylinderConvolution (B b k) (cylinderCut n (v k)))) -
        cylinderCut n (cylinderConvolution (B b k) (J (cylinderCut n (v k))))‖ ≤ _
    rw [cylinderRescaledCutJet_projected_commutator ε I n (B b k) (v k)]
    exact norm_cylinderRescaledCutJet_frozen_commutator_option_le ε le_rfl I n (B b k) (v k)
      hF hV (hB b k) (fun W => (norm_cylinderRescaledCutJet_le_max ε n 43 v W k).trans hv)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hTerm k)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

theorem norm_cylinderUndividedSpaceCommSum_frozen_le (Q : ℝ) (n : ℕ)
    (A : Axis → Index → Index → CylinderL1) (w : Index → CylinderL2) {ε : ℝ}
    (hε : 0 < ε) {F E : ℝ} (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hA : ∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => A i b k (l,ξ)))
      1 phaseFrequencyMeasure ≤ ENNReal.ofReal F)
    (hw : ∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ)))
      2 phaseFrequencyMeasure ≤ ENNReal.ofReal E)
    (I : Fin 44 → Option Index) (b : Index) :
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))‖ ≤
      12*(2^44*F*((ε⁻¹+|Q|)*E)) := by
  intro J comm
  let v (i : Axis) (k : Index) := cylinderCutDerivative Q n i (w k)
  have hProj (i : Axis) (k : Index) :
      cylinderCutDerivative Q n i (cylinderCut n (w k)) = cylinderCut n (v i k) := by
    rw [cylinderCutDerivative_cut_input, cylinderCut_cutDerivative]
  have hV (i : Axis) : cylinderRescaledCutJetMax ε n 43 (v i) ≤ (ε⁻¹+|Q|)*E :=
    Finset.sup'_le _ _ fun p _ => norm_cylinderRescaledCutJet_fortyThree_shifted_le hε Q n i p.2
      (w p.1) hE (hw p.1)
  have hD : 0 ≤ (ε⁻¹+|Q|)*E := by positivity
  simp only [hProj]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    norm_cylinderUndividedTimeCommSum_frozen_le n (A i) (v i) ε hF hD (hA i) (hV i) I b)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2500000 in
/-- The order-44 quadratic forcing, principal commutator and time
commutator give a common bound in each exact row. The time-rate high
endpoint is the order-43 projected jet of the actual compressed
vector field. -/
theorem exists_norm_carrierReachedEnergyForcing_atFortyFour_frozen_le
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (s n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    {E F₁₀ V₀ V₉ B₁ B₁₀ F₀ : ℝ} (A₁ A₁₀ W₀ : Axis → ℝ),
    0 ≤ E → 0 ≤ F₁₀ → 0 ≤ V₀ → 0 ≤ B₁ → 0 ≤ B₁₀ → 0 ≤ F₀ →
    (∀ i, 0 ≤ A₁ i) → (∀ i, 0 ≤ A₁₀ i) → (∀ i, 0 ≤ W₀ i) →
    let Z := configurationSources s n a u
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let BF := cylinderUndividedTimeTail P M s a
    let AF := cylinderUndividedSpaceTail P M s a
    let BD b k := B b k - BF b k
    let AD i b k := A i b k - AF i b k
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
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => BF b k (l,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal F₀) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => AF i b k (l,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal F₀) →
    (∀ b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => BD b k (l,ξ))) θ x).re‖ ≤ B₁) →
    (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ V₀) →
    (∀ b k, ModeConjugateSymmetric (fun l ξ => BD b k (l,ξ))) →
    (∀ k, ModeConjugateSymmetric (fun l ξ => cylinderCut n (v k) (l,ξ))) →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => BD b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal B₁₀) →
    (∀ i b k d θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some d)
      (fun l ξ => AD i b k (l,ξ))) θ x).re‖ ≤ A₁ i) →
    (∀ i k θ x, ‖(evalMode 0 (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ)) θ x).re‖ ≤ W₀ i) →
    (∀ i b k, ModeConjugateSymmetric (fun l ξ => AD i b k (l,ξ))) →
    (∀ i k, ModeConjugateSymmetric (fun l ξ => cylinderCutDerivative Q n i (w k) (l,ξ))) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => AD i b k (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (A₁₀ i)) →
    ∀ (I : Fin 44 → Option Index) (b : Index),
    let J := cylinderRescaledCutJet ε I n
    let comm (p : CylinderL1) (x : CylinderL2) :=
      J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
    ‖J (if b = 0 then F else 0) +
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
      (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤
      K * (F₁₀ + (∑ i, (A₁ i * ((ε⁻¹ + |Q|) * E) + A₁₀ i * W₀ i)) + (B₁*V₉+B₁₀*V₀) + F₀*((ε⁻¹+|Q|)*E+V₉)) := by
  obtain ⟨Kt,hKt,hTime⟩ := exists_norm_cylinderUndividedTimeCommSum_orderFortyFour_le
  obtain ⟨Ks,hKs,hSpace⟩ := exists_norm_cylinderUndividedSpaceCommSum_orderFortyFour_le
  let K := max (12*2^44 : ℝ) (max 1 (max Kt Ks))
  have hK : 0 ≤ K := (by positivity : 0 ≤ (12*2^44 : ℝ)).trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro s n ε hε hε₁ Q a u j E F₁₀ V₀ V₉ B₁ B₁₀ F₀ A₁ A₁₀ W₀ hE hF₁₀ hV₀ hB₁ hB₁₀ hF₀ hA₁ hA₁₀ hW₀
    Z B A BF AF BD AD w v R F hw hF hV₉ hBF hAF hBsup hVsup hBr hVr hBH hAsup hWsup hAr hWr hAH I b J comm
  have hT := hTime n BD v hε hε₁ hB₁ hB₁₀ hV₀ hV₉ hBsup hVsup hBr hVr hBH I b
  have hS := hSpace Q n AD w hε hε₁ A₁ A₁₀ W₀ hE hA₁ hA₁₀ hW₀ hw hAsup hWsup hAr hWr hAH I b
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
  have hSplit (p p₀ : CylinderL1) (x : CylinderL2) :
      comm p x = comm p₀ x + comm (p-p₀) x := by
    dsimp only [comm]
    simp only [map_sub,sub_apply]
    abel
  have hTimeSplit :
      (∑ k, comm (B b k) (cylinderCut n (v k))) =
        (∑ k, comm (BF b k) (cylinderCut n (v k))) +
        (∑ k, comm (BD b k) (cylinderCut n (v k))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hSplit _ _ _
  have hSpaceSplit :
      (∑ i, ∑ k, comm (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) =
        (∑ i, ∑ k, comm (AF i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) +
        (∑ i, ∑ k, comm (AD i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hSplit _ _ _
  have hV : 0 ≤ V₉ := (norm_nonneg _).trans ((norm_cylinderRescaledCutJet_le_max ε n 43 v
    (fun _ => none) 0).trans hV₉)
  have hTs := norm_cylinderUndividedTimeCommSum_frozen_le n BF v ε hF₀ hV hBF hV₉ I b
  have hSs := norm_cylinderUndividedSpaceCommSum_frozen_le Q n AF w hε hF₀ hE hAF hw I b
  have h₁ : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKt' : Kt ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKs' : Ks ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKf : (12*2^44 : ℝ) ≤ K := le_max_left _ _
  have hKft : (4*2^44 : ℝ) ≤ K := (by norm_num : (4*2^44 : ℝ) ≤ 12*2^44).trans hKf
  have hTS : 4*(2^44*F₀*V₉) ≤ K*(F₀*V₉) := by
    convert mul_le_mul_of_nonneg_right hKft (mul_nonneg hF₀ hV) using 1; ring
  have hSS : 12*(2^44*F₀*((ε⁻¹+|Q|)*E)) ≤ K*(F₀*((ε⁻¹+|Q|)*E)) := by
    convert mul_le_mul_of_nonneg_right hKf (by positivity : 0 ≤ F₀*((ε⁻¹+|Q|)*E)) using 1; ring
  have hFD : F₁₀ ≤ K*F₁₀ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ hF₁₀
  have hST := mul_le_mul_of_nonneg_right hKs' hSpos
  have hTT := mul_le_mul_of_nonneg_right hKt' hTpos
  rw [hTimeSplit,hSpaceSplit]
  refine ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hFR.trans hFD)
      ((norm_add_le _ _).trans (add_le_add (hSs.trans hSS) (hS.trans hST)))))
    ((norm_add_le _ _).trans (add_le_add (hTs.trans hTS) (hT.trans hTT))))).trans_eq ?_
  ring

end QG.Scalar.Geometry.AuxiliaryPrice
