import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCutAction
import QG.Scalar.Scattering.AnnularFrames.CellAnnularComplexComparison

/-! Onto rotation and reversal comparison on each full rest cut. -/

noncomputable section

open Function MeasureTheory
open scoped InnerProductSpace
open scoped ComplexConjugate

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

set_option maxHeartbeats 1500000

open private rotationRestrictScalars from QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularAbsorption

private def antiunitaryRestrictScalars {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : H ≃ₗᵢ⋆[ℂ] H) : H ≃ₗᵢ[ℝ] H where
  toEquiv := C.toEquiv
  map_add' := C.map_add
  map_smul' r x := by
    change C ((r : ℂ) • x) = (r : ℂ) • C x
    rw [map_smulₛₗ, Complex.conj_ofReal]
  norm_map' := C.norm_map

private theorem exists_regularCutComparison {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (ρ : VacancySO3 → V ≃ₗᵢ[ℂ] V) (σ : VacancySO3 → W ≃ₗᵢ[ℂ] W)
    (D : V ≃ₗᵢ⋆[ℂ] V) (M : W ≃ₗᵢ⋆[ℂ] W)
    (hρ : ∀ x, Measurable (fun h => ρ h x)) (hσ : ∀ x, Measurable (fun h => σ h x))
    (hρmul : ∀ h k x, ρ (h * k) x = ρ h (ρ k x))
    (hσmul : ∀ h k x, σ (h * k) x = σ h (σ k x))
    (hD : Involutive D) (hM : Involutive M)
    (hDρ : ∀ h, Function.Commute D (ρ h)) (hMσ : ∀ h, Function.Commute M (σ h))
    (F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] V) (G : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] W)
    (hF : OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ) F)
    (hG : OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ) G)
    (hFρ : ∀ n h f, F n (regularComplexRotation h f) = ρ h (F n f))
    (hGσ : ∀ n h f, G n (regularComplexRotation h f) = σ h (G n f))
    (hFD : ∀ n f, F n (regularConjugation f) = D (F n f))
    (hGM : ∀ n f, G n (regularConjugation f) = M (G n f)) :
    ∃ E : V ≃ₗᵢ[ℂ] W, (∀ h x, E (ρ h x) = σ h (E x)) ∧
      (∀ x, E (D x) = M (E x)) := by
  obtain ⟨f, hfrot, hfmate⟩ := exists_embedding_into_regularCopies
    ρ hρ hρmul D hD hDρ σ M G hG hGσ hGM
  obtain ⟨g, hgrot, hgmate⟩ := exists_embedding_into_regularCopies
    σ hσ hσmul M hM hMσ ρ D F hF hFρ hFD
  let : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let : InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
  refine ⟨complexOrthogonalComparison f g, ?_, ?_⟩
  · intro h x
    exact complexOrthogonalComparison_intertwines f g
      (rotationRestrictScalars ρ h) (rotationRestrictScalars σ h) (hfrot h) (hgrot h) x
  · intro x
    exact complexOrthogonalComparison_intertwines f g
      (antiunitaryRestrictScalars D) (antiunitaryRestrictScalars M) hfmate hgmate x

/-- If the internal parity carrier contains an equivariant physical triple sector,
the full radius cut of its velocity extension is unitarily equivalent to the
full screened body cut of that parity. The equivalence respects rotations and
the antiunitary which reverses velocity. -/
theorem exists_restVelocityCutComparison {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (b odd : Bool) (U : VacancySO3 → H ≃ₗᵢ[ℂ] H) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hmeas : ∀ x, Measurable (fun h => U h x))
    (hmul : ∀ h k x, U (h * k) x = U h (U k x))
    (hCC : Involutive C) (hcomm : ∀ h, Function.Commute C (U h))
    (J : tripleBodyParity b odd →ₗᵢ[ℂ] H)
    (hU : ∀ h x, J (tripleParityRotation b odd h x) = U h (J x))
    (hC : ∀ x, J (tripleParityMate b odd x) = C (J x)) :
    ∃ E : tripleBodyParity b odd ≃ₗᵢ[ℂ] RestVelocityCut b H,
      (∀ h x, E (tripleParityRotation b odd h x) = restVelocityRotation b h (U h) (E x)) ∧
      (∀ x, E (tripleParityMate b odd x) = restVelocityMate b C hCC (E x)) := by
  obtain ⟨F, hF, hFrot, hFmate⟩ :=
    exists_tripleParityRegularCopies b odd
  obtain ⟨G, hG, hGrot, hGmate⟩ :=
    exists_restVelocityRegularCopies (H := H) b odd U C J hU hC
  exact exists_regularCutComparison
    (V := tripleBodyParity b odd) (W := RestVelocityCut b H)
    (tripleParityRotation b odd) (fun h => restVelocityRotation b h (U h))
    (tripleParityMate b odd) (restVelocityMate b C hCC)
    (measurable_tripleParityRotation b odd) (measurable_restVelocityRotation b U hmeas)
    (tripleParityRotation_mul b odd) (restVelocityRotation_mul b U hmul)
    (tripleParityMate_involutive b odd) (restVelocityMate_involutive b C hCC)
    (tripleParityMate_commutes b odd)
    (fun h => restVelocityMate_commutes b h (U h) C hCC (hcomm h))
    F G hF hG hFrot hGrot hFmate hGmate

end QG.Scalar.Scattering.AnnularFrame
