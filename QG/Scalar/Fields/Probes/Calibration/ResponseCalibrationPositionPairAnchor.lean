import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionPairBound

/-! The common anchor can be integrated with the spectator measure
without requiring an absolute position bound on either Fourier phase. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Fields

variable {A B S X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S]
    [MeasurableSpace X] {α : Measure A} {β : Measure B} {τ : Measure S} {ξ : Measure X}
    [SFinite α] [SFinite β] [SFinite τ] [SFinite ξ]

theorem responseCalibration_positionPair_anchor {U : Set A} {V : Set B}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hu : α U < ⊤) (hv : β V < ⊤)
    {f : (A × S) × X → ℂ} {g : (B × S) × X → ℂ}
    (hf : MemLp f 2 ((α.prod τ).prod ξ)) (hg : MemLp g 2 ((β.prod τ).prod ξ))
    {K : ((A × B) × S) × X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable K (((α.prod β).prod τ).prod ξ)) (hb : ∀ z, ‖K z‖ ≤ C)
    (hs : ∀ z, K z ≠ 0 → z.1.1 ∈ U ×ˢ V) :
    let F (z : ((A × B) × S) × X) :=
      K z * conj (f ((z.1.1.1,z.1.2),z.2)) * g ((z.1.1.2,z.1.2),z.2)
    (∀ᵐ b ∂ξ, Integrable (fun z => F (z,b)) ((α.prod β).prod τ)) ∧
    Integrable (fun b => ∫ z, F (z,b) ∂((α.prod β).prod τ)) ξ ∧
      ‖∫ b, ∫ z, F (z,b) ∂((α.prod β).prod τ) ∂ξ‖ ≤
        C * Real.sqrt ((β.real V) * ∫ z, ‖f z‖^2 ∂((α.prod τ).prod ξ)) *
          Real.sqrt ((α.real U) * ∫ z, ‖g z‖^2 ∂((β.prod τ).prod ξ)) := by
  intro F
  let J := MeasurableEquiv.prodAssoc (α := A × B) (β := S) (γ := X)
  let J₁ := MeasurableEquiv.prodAssoc (α := A) (β := S) (γ := X)
  let J₂ := MeasurableEquiv.prodAssoc (α := B) (β := S) (γ := X)
  have hJ := measurePreserving_prodAssoc (α.prod β) τ ξ
  have hJ₁ := measurePreserving_prodAssoc α τ ξ
  have hJ₂ := measurePreserving_prodAssoc β τ ξ
  let f' := f ∘ J₁.symm
  let g' := g ∘ J₂.symm
  let K' := K ∘ J.symm
  have hf' := hf.comp_measurePreserving (hJ₁.symm J₁)
  have hg' := hg.comp_measurePreserving (hJ₂.symm J₂)
  have hk' := hm.comp_measurePreserving (hJ.symm J)
  have h := responseCalibration_positionPair_bound hU hV hu hv
    (f := f') (g := g') hf' hg' (K := K') hC hk'
    (fun z => hb (J.symm z)) (fun z hz => hs (J.symm z) hz)
  let F' (z : (A × B) × (S × X)) :=
    K' z * conj (f' (z.1.1,z.2)) * g' (z.1.2,z.2)
  have hI : Integrable F (((α.prod β).prod τ).prod ξ) := hJ.integrable_comp_of_integrable h.1
  refine ⟨hI.prod_left_ae, hI.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hI]
  refine (norm_integral_le_integral_norm F).trans ?_
  have he : (∫ z, ‖F z‖ ∂(((α.prod β).prod τ).prod ξ)) =
      ∫ z, ‖F' z‖ ∂((α.prod β).prod (τ.prod ξ)) :=
    hJ.integral_comp' (fun z => ‖F' z‖)
  rw [he]
  have h₁ := (hJ₁.symm J₁).integral_comp' (fun z => ‖f z‖^2)
  have h₂ := (hJ₂.symm J₂).integral_comp' (fun z => ‖g z‖^2)
  change (∫ z, ‖f' z‖^2 ∂α.prod (τ.prod ξ)) = _ at h₁
  change (∫ z, ‖g' z‖^2 ∂β.prod (τ.prod ξ)) = _ at h₂
  exact h.2.trans_eq (by rw [h₁, h₂])

end QG.Scalar.Fields
