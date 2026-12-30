import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapMixed
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedMateJets

/-! The two creation modes and one annihilation mode on the physical
splitting plane. Keep the ordered mixed contribution until the exchange
of the two daughter momenta. -/

noncomputable section
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Boson.TensorTests Fields
open private tensorSplitMomenta tensorSplitSigns tensorSplitNormalization tensorSplitRadialFactor
  tensorSplitJet signedMomentumJet from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private fibreVertex from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation
open private screen_conj from QG.Scalar.Fields.Occupation.OccupiedCreationReadback
open private tensorTest tensorTest_comm from QG.Scalar.Fields.Returns.Gap.RareReturnBareProjection
open private pulseMomentumRadius_permute from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedMateJets

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private def pulseSplit : Fin 3 → Bool := ![true,true,false]

private def pulseSplitMixed (f : Amp) (p : Space3 × Space3) (n : Fin 3) : ℂ :=
  pulseModeMixed f (tensorSplitMomenta p ∘ Equiv.addRight n) (pulseSplit ∘ Equiv.addRight n)

private def pulseSplitTensor (f : Amp) (p : Space3 × Space3) : ℂ :=
  let k := tensorSplitMomenta p
  let q := ((rareSplitGap p / momentumRadius k : ℝ) : ℂ)
  (momentumRadius k : ℂ)^2 * (pulseModeTensor f k pulseSplit + q * pulseModeWhite f k pulseSplit)

private theorem pulseFactor_permute (c : Constants) (k : Shell 3) (σ : Equiv.Perm (Fin 3)) :
    pulseModeFactor c (k ∘ σ) = pulseModeFactor c k :=
  congrArg (pulseAngular c * ·) (Equiv.prod_comp σ (fun j => (pulseLegScale c (k j) : ℂ)))

private theorem pulseSplit_fibre (c : Constants) (f : Amp) (p : Space3 × Space3) :
    let u := fun i => conj (f p.1 i)
    let v := fun i => conj (f p.2 i)
    let w := f (p.1+p.2)
    (c.hbar : ℂ) * fibreVertex c p ![u,v,w] =
      pulseModeFactor c (tensorSplitMomenta p) * pulseSplitTensor f p / 12 := by
  intro u v w
  let k := tensorSplitMomenta p
  let J (j : Fin 3) := normalizedLeg (momentumRadius k) (k j) (pulseLegMode f (k j) (pulseSplit j))
  have hf : ![u,v,w] = fun j => pulseLegMode f (k j) (pulseSplit j) := by
    funext j i
    fin_cases j <;> simp [pulseSplit,k,tensorSplitMomenta,pulseLegMode,realMate,u,v,w]
  have hs : tensorSplitSigns = fun j => (pulseLegSign (pulseSplit j) : ℂ) := by
    funext j
    fin_cases j <;> simp [tensorSplitSigns,pulseSplit,pulseLegSign]
  rw [hf]
  change (c.hbar : ℂ) * (((tensorSplitNormalization c * tensorSplitRadialFactor p : ℝ) : ℂ) *
    (tensorSplitJet (fun j => signedMomentumJet (tensorSplitSigns j) (J j)) +
      ((rareSplitGap p / momentumRadius k : ℝ) : ℂ) * tensorSplitJet J)) = _
  rw [← mul_assoc, pulseFactor_tensor,hs]
  change pulseModeFactor c k * (momentumRadius k : ℂ)^2 / 12 *
    (pulseModeTensor f k pulseSplit +
      ((rareSplitGap p / momentumRadius k : ℝ) : ℂ) * pulseModeWhite f k pulseSplit) = _
  dsimp only [pulseSplitTensor,k]
  ring

private theorem pulseSplit_mixed (f : Amp) (p : Space3 × Space3) (hf : ∀ k, Screen k (f k)) :
    let u := fun i => conj (f p.1 i)
    let v := fun i => conj (f p.2 i)
    let w := f (p.1+p.2)
    pulseSplitMixed f p 0 = -(tensorTest u p.2 (p.1+p.2) * v sc * w sc) ∧
    pulseSplitMixed f p 1 = -(tensorTest v p.1 (p.1+p.2) * u sc * w sc) ∧
    pulseSplitMixed f p 2 = tensorTest w p.1 p.2 * u sc * v sc := by
  intro u v w
  have h₀ : pulseLegMode f (-p.1) true = u := by funext i; simp [pulseLegMode,realMate,u]
  have h₁ : pulseLegMode f (-p.2) true = v := by funext i; simp [pulseLegMode,realMate,v]
  have hneg (x y : Space3) (z : Fibre) : tensorTest z (-x) y = -tensorTest z x y := by
    simp [tensorTest,PiLp.neg_apply,Finset.sum_neg_distrib]
  have hr (x y : Space3) (z : Fibre) : tensorTest z x (-y) = -tensorTest z x y := by
    simp [tensorTest,PiLp.neg_apply,Finset.sum_neg_distrib]
  refine ⟨?_,?_,?_⟩
  · change tensorTest (pulseLegMode f (-p.1) true) (-p.2) (p.1+p.2) *
      pulseLegMode f (-p.2) true sc * w sc = _
    rw [h₀,h₁,hneg,neg_mul,neg_mul]
  · change tensorTest (pulseLegMode f (-p.2) true) (p.1+p.2) (-p.1) *
      w sc * pulseLegMode f (-p.1) true sc = _
    rw [h₀,h₁,hr,tensorTest_comm (show Screen p.2 v from screen_conj (hf _))]
    ring
  · change tensorTest w (-p.1) (-p.2) *
      pulseLegMode f (-p.1) true sc * pulseLegMode f (-p.2) true sc = _
    rw [h₀,h₁,hneg,hr,neg_neg]

private theorem pulseGapVertex_modes (c : Constants) (f : Amp) (p : Space3 × Space3)
    (h₀ : p.1 ≠ 0) (h₁ : p.2 ≠ 0) (h₂ : p.1+p.2 ≠ 0) (hf : ∀ k, Screen k (f k)) :
    let k := tensorSplitMomenta p
    let q := ((rareSplitGap p / momentumRadius k : ℝ) : ℂ)
    pulseGapVertex c f p = pulseModeFactor c k *
      (pulseSplitTensor f p / 12 + (1-q) * pulseSplitMixed f p 0 + (1+q) * pulseSplitMixed f p 2 / 2) := by
  intro k q
  obtain ⟨hA,_,hC⟩ := pulseSplit_mixed f p hf
  rw [pulseGapVertex_screened c f p h₀ h₁ hf,pulseSplit_fibre,
    pulseScalarIncident_pair c p h₀ (screen_conj (hf _)),
    pulseTensorIncident_pair c p h₂ _ _ (hf _),hA,hC]
  dsimp only [q,k]
  ring

theorem pulseGapVertex_exchange (c : Constants) (f : Amp) (p : Space3 × Space3)
    (h₀ : p.1 ≠ 0) (h₁ : p.2 ≠ 0) (h₂ : p.1+p.2 ≠ 0) (hf : ∀ k, Screen k (f k)) :
    let k := tensorSplitMomenta p
    let q := ((rareSplitGap p / momentumRadius k : ℝ) : ℂ)
    (pulseGapVertex c f p + pulseGapVertex c f p.swap) / 2 =
      pulseModeFactor c k * (pulseSplitTensor f p / 12 +
        (1-q) * (pulseSplitMixed f p 0 + pulseSplitMixed f p 1) / 2 +
        (1+q) * pulseSplitMixed f p 2 / 2) := by
  intro k q
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hk : tensorSplitMomenta p.swap = k ∘ σ := by
    funext i
    fin_cases i <;> simp [tensorSplitMomenta,k,σ,Equiv.swap_apply_def,add_comm]
  have hb : pulseSplit ∘ σ = pulseSplit := by
    funext i
    fin_cases i <;> simp [pulseSplit,σ,Equiv.swap_apply_def]
  have hg : rareSplitGap p.swap = rareSplitGap p := by simp [rareSplitGap,add_comm]
  have ht : pulseSplitTensor f p.swap = pulseSplitTensor f p := by
    have hT := pulseModeTensor_permute f k pulseSplit σ
    have hW := pulseModeWhite_permute f k pulseSplit σ
    rw [hb] at hT hW
    dsimp only [pulseSplitTensor]
    rw [hk,pulseMomentumRadius_permute,hg,hT,hW]
  obtain ⟨_,hB,hC⟩ := pulseSplit_mixed f p hf
  obtain ⟨hA',_,hC'⟩ := pulseSplit_mixed f p.swap hf
  have hA : pulseSplitMixed f p.swap 0 = pulseSplitMixed f p 1 := by
    rw [hA',hB]
    simp only [Prod.fst_swap,Prod.snd_swap,add_comm p.2 p.1]
  have hCs : pulseSplitMixed f p.swap 2 = pulseSplitMixed f p 2 := by
    rw [hC',hC]
    simp only [Prod.fst_swap,Prod.snd_swap,add_comm p.2 p.1]
    rw [tensorTest_comm (hf _)]
    ring
  have h₂' : p.swap.1 + p.swap.2 ≠ 0 := by simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using h₂
  rw [pulseGapVertex_modes c f p h₀ h₁ h₂ hf, pulseGapVertex_modes c f p.swap h₁ h₀ h₂' hf,
    hA,hCs,ht,hk,pulseFactor_permute,pulseMomentumRadius_permute,hg]
  dsimp only [q,k]
  ring

end QG.Scalar.Dynamics.Radiation