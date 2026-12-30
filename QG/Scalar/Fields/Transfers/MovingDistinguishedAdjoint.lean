import QG.Scalar.Fields.Transfers.MovingDistinguishedOperator

/-! Exact reversal of a distinguished transfer on the original measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel
open private movingTransferMomentum movingTransferMomentum_preserving movingTransferOrder
  movingTransferOrder_preserving from QG.Scalar.Fields.Transfers.MovingDistinguishedTransfer

variable {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]

private def movingDistinguishedFlip
    (q : A × B → Space3) : ((A × (Space3 × X)) × B) → (B × (Space3 × X)) × A :=
  fun p => ((p.2,(p.1.2.1 + q (p.1.1,p.2),p.1.2.2)),p.1.1)

private theorem movingDistinguishedFlip_preserving (μ : Measure A) (ν : Measure B)
    (ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q) :
    MeasurePreserving (movingDistinguishedFlip (X := X) q)
      ((μ.prod (volume.prod ρ)).prod ν) ((ν.prod (volume.prod ρ)).prod μ) := by
  let η := (volume : Measure Space3).prod ρ
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm (α := A) (β := B))
      (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have hp := ((movingTransferOrder_preserving ν μ η).symm.comp
    (hSwap.prod (MeasurePreserving.id η))).comp
      ((movingTransferMomentum_preserving (ν := μ.prod ν) (ρ := ρ) hq).comp
        (movingTransferOrder_preserving μ ν η))
  exact hp

private theorem movingDistinguished_transfer_inner_integrable (μ : Measure A) (ν : Measure B)
    (ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ}
    {u : A × (Space3 × X) → ℂ} {v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod (volume.prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν))
    (hu : MemLp u 2 (μ.prod (volume.prod ρ))) (hv : MemLp v 2 (ν.prod (volume.prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod (volume.prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    Integrable (fun p => conj (u p.1) * (K p * v (movingDistinguishedFlip q p).1))
      ((μ.prod (volume.prod ρ)).prod ν) := by
  let η := (volume : Measure Space3).prod ρ
  let K₀ (p : (A × (Space3 × X)) × B) := (‖K p‖ : ℂ)
  let u₀ (p : A × (Space3 × X)) := (‖u p‖ : ℂ)
  let v₀ (p : B × (Space3 × X)) := (‖v p‖ : ℂ)
  let t (p : (A × (Space3 × X)) × B) := conj (u p.1) * (K p * v (movingDistinguishedFlip q p).1)
  let W := movingDistinguishedTransfer ν q K₀ v₀
  have hMajor₀ : ∀ᵐ p ∂(μ.prod η).prod ν, ‖K₀ p‖ ≤ ‖D (p.1.1,p.2)‖ := by
    filter_upwards [hMajor] with p hp
    dsimp only [K₀]
    rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hW : MemLp W 2 (μ.prod η) := (movingDistinguished_transfer_bound μ ν ρ hq
    (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hK.norm) hD
    (Complex.ofRealCLM.comp_memLp' hv.norm) hMajor₀).1
  have hW' : Integrable (fun p => ‖u₀ p * W p‖) (μ.prod η) :=
    ((Complex.ofRealCLM.comp_memLp' hu.norm).integrable_mul hW).norm
  have hF := (movingDistinguishedFlip_preserving μ ν ρ hq).quasiMeasurePreserving
  have ht : AEStronglyMeasurable t ((μ.prod η).prod ν) :=
    hu.star.aestronglyMeasurable.comp_fst.mul
      (hK.mul (hv.aestronglyMeasurable.comp_fst.comp_quasiMeasurePreserving hF))
  apply (integrable_prod_iff ht).mpr
  refine ⟨(movingDistinguished_transfer_integrable μ ν ρ hq hK hD hv hMajor).mono
    (fun p hp => hp.const_mul (conj (u p))),?_⟩
  refine hW'.congr (ae_of_all _ fun p => ?_)
  let f (b : B) := ‖K (p,b)‖ * ‖v (movingDistinguishedFlip q (p,b)).1‖
  have hW₀ : W p = ((∫ b, f b ∂ν : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with b
    exact (Complex.ofReal_mul _ _).symm
  have hpos : 0 ≤ ∫ b, f b ∂ν := integral_nonneg fun b => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  change ‖u₀ p * W p‖ = ∫ b, ‖t (p,b)‖ ∂ν
  simp only [hW₀,u₀,t,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg hpos]
  rw [← integral_const_mul]

private theorem movingDistinguished_transfer_inner_integral (μ : Measure A) (ν : Measure B)
    (ρ : Measure X) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3}
    {K : (A × (Space3 × X)) × B → ℂ}
    {u : A × (Space3 × X) → ℂ} {v : B × (Space3 × X) → ℂ}
    (hi : Integrable (fun p => conj (u p.1) * (K p * v (movingDistinguishedFlip q p).1))
      ((μ.prod (volume.prod ρ)).prod ν)) :
    (∫ p, conj (u p) * movingDistinguishedTransfer ν q K v p ∂μ.prod (volume.prod ρ)) =
      ∫ p, conj (u p.1) * (K p * v (movingDistinguishedFlip q p).1)
        ∂(μ.prod (volume.prod ρ)).prod ν := by
  rw [integral_prod _ hi]
  simp only [movingDistinguishedTransfer,movingDistinguishedFlip,integral_const_mul]

/-- Reversing the transfer takes the hard momentum from the original
incoming endpoint back to the outgoing endpoint. -/
def movingDistinguishedReverseKernel (q : A × B → Space3)
    (K : (A × (Space3 × X)) × B → ℂ) : (B × (Space3 × X)) × A → ℂ :=
  fun p => conj (K ((p.2,(p.1.2.1 - q (p.2,p.1.1),p.1.2.2)),p.1.1))

set_option maxHeartbeats 1200000 in
/-- The weighted transfer has exactly the adjoint obtained by reversing
the physical hard momentum transfer and taking the adjoint soft and
spin entry. Both Bochner integrations are on the original measures. -/
theorem movingDistinguished_transfer_adjoint (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ}
    {u : A × (Space3 × X) → ℂ} {v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod (volume.prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν))
    (hu : MemLp u 2 (μ.prod (volume.prod ρ))) (hv : MemLp v 2 (ν.prod (volume.prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod (volume.prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    let q' : B × A → Space3 := fun p => -q (p.2,p.1)
    let K' := movingDistinguishedReverseKernel q K
    (∫ p, conj (u p) * movingDistinguishedTransfer ν q K v p ∂μ.prod (volume.prod ρ)) =
      conj (∫ p, conj (v p) * movingDistinguishedTransfer μ q' K' u p ∂ν.prod (volume.prod ρ)) := by
  intro q' K'
  have hq' : Measurable q' := (hq.comp (measurable_snd.prodMk measurable_fst)).neg
  let η := (volume : Measure Space3).prod ρ
  have hμν := movingDistinguishedFlip_preserving μ ν ρ hq
  have hνμ := movingDistinguishedFlip_preserving ν μ ρ hq'
  have hForm : K' = fun p => conj (K (movingDistinguishedFlip q' p)) := by
    funext p
    simp only [K',movingDistinguishedReverseKernel,movingDistinguishedFlip,q',sub_eq_add_neg]
  have hK' : AEStronglyMeasurable K' ((ν.prod η).prod μ) := by
    rw [hForm]
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (hK.comp_quasiMeasurePreserving hνμ.quasiMeasurePreserving)
  have hD' : MemLp (fun p : B × A => D (p.2,p.1)) 2 (ν.prod μ) :=
    hD.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  have hMajor' : ∀ᵐ p ∂(ν.prod η).prod μ, ‖K' p‖ ≤ ‖D (p.2,p.1.1)‖ := by
    filter_upwards [hνμ.quasiMeasurePreserving.ae hMajor] with p hp
    rw [hForm]
    simpa only [Complex.norm_conj,movingDistinguishedFlip] using hp
  have hL := movingDistinguished_transfer_inner_integrable μ ν ρ hq hK hD hu hv hMajor
  have hR := movingDistinguished_transfer_inner_integrable ν μ ρ hq' hK' hD' hv hu hMajor'
  rw [movingDistinguished_transfer_inner_integral μ ν ρ hL,
    movingDistinguished_transfer_inner_integral ν μ ρ hR, ← integral_conj]
  have hG : AEStronglyMeasurable
      (fun p => conj (conj (v p.1) * (K' p * u (movingDistinguishedFlip q' p).1)))
      ((ν.prod η).prod μ) :=
    Complex.continuous_conj.comp_aestronglyMeasurable hR.aestronglyMeasurable
  have he := integral_map hμν.measurable.aemeasurable
    (f := fun p => conj (conj (v p.1) * (K' p * u (movingDistinguishedFlip q' p).1)))
    (by rw [hμν.map_eq]; exact hG)
  rw [hμν.map_eq] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards with p
  simp only [hForm,movingDistinguishedFlip,q',add_neg_cancel_right,map_mul,starRingEnd_self_apply]
  ring

end QG.Scalar.Fields
