import QG.Scalar.Scattering.AnnularFrames.CellAnnularConjugateBasis
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularCoordinates

/-! A separable rotation representation embeds into countably many
scalar regular waves, compatibly with its real structure. -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open QG.Scalar.Binding

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev RegularSequence (I : Type*) := lp (fun _ : I => RotationWaves ℂ) 2

private theorem extendRegular_hasSum (e : I ↪ ℕ) (f : RegularSequence I) :
    HasSum (fun n => ‖Function.extend e f 0 n‖ ^ (2 : ℝ≥0∞).toReal) (‖f‖ ^ (2 : ℝ≥0∞).toReal) := by
  have h : (fun n => ‖Function.extend e f 0 n‖ ^ (2 : ℝ≥0∞).toReal) =
      Function.extend e (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) 0 := by
    funext n
    by_cases hn : n ∈ range e
    · obtain ⟨i, rfl⟩ := hn
      rw [e.injective.extend_apply, e.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hn]
      simp
  rw [h, hasSum_extend_zero e.injective]
  exact lp.hasSum_norm (by norm_num) f

private def extendRegularSequence (e : I ↪ ℕ) (f : RegularSequence I) : RegularSequence ℕ :=
  ⟨Function.extend e f 0, memℓp_gen (extendRegular_hasSum e f).summable⟩

/-- Index the scalar waves by natural numbers, with zero on unused indices. -/
private def extendRegular (e : I ↪ ℕ) : RegularSequence I →ₗᵢ[ℂ] RegularSequence ℕ where
  toFun := extendRegularSequence e
  map_add' f g := by
    apply lp.ext
    funext n
    change Function.extend e (⇑(f + g)) 0 n = Function.extend e f 0 n + Function.extend e g 0 n
    by_cases hn : n ∈ range e
    · obtain ⟨i, rfl⟩ := hn
      simp only [e.injective.extend_apply, lp.coeFn_add, Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ hn, Pi.zero_apply, add_zero]
  map_smul' a f := by
    apply lp.ext
    funext n
    change Function.extend e (⇑(a • f)) 0 n = a • Function.extend e f 0 n
    by_cases hn : n ∈ range e
    · obtain ⟨i, rfl⟩ := hn
      simp only [e.injective.extend_apply, lp.coeFn_smul, Pi.smul_apply]
    · simp only [Function.extend_apply' _ _ _ hn, Pi.zero_apply, smul_zero]
  norm_map' f := by
    have h := (extendRegular_hasSum e f).tsum_eq
    change (∑' n, ‖extendRegularSequence e f n‖ ^ (2 : ℝ≥0∞).toReal) =
      ‖f‖ ^ (2 : ℝ≥0∞).toReal at h
    rw [← lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable (ρ : VacancySO3 → H ≃ₗᵢ[ℂ] H) (hmeas : ∀ x : H, Measurable (fun g => ρ g x))

private def rotationRestrictScalars (g : VacancySO3) : H ≃ₗᵢ[ℝ] H where
  toEquiv := (ρ g).toEquiv
  map_add' := (ρ g).map_add
  map_smul' r x := (ρ g).map_smul (↑r : ℂ) x
  norm_map' := (ρ g).norm_map

/-- The complex-linear inverse-orbit embedding on normalized Haar measure. -/
private def complexRegularOrbit : H →ₗᵢ[ℂ] RotationWaves H where
  toFun := regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas
  map_add' := (regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas).map_add
  map_smul' a x := by
    apply Lp.ext
    filter_upwards [ae_regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas (a • x),
      ae_regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas x,
      Lp.coeFn_smul a (regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas x)] with g h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
    exact (ρ g⁻¹).map_smul a x
  norm_map' := (regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas).norm_map

private theorem ae_complexRegularOrbit (x : H) :
    ⇑(complexRegularOrbit ρ hmeas x) =ᵐ[vacancySO3Haar] fun g => ρ g⁻¹ x :=
  ae_regularOrbitEmbedding (rotationRestrictScalars ρ) hmeas x

private theorem complexRegularOrbit_rotation
    (hmul : ∀ h k : VacancySO3, ∀ x : H, ρ (h * k) x = ρ h (ρ k x))
    (h : VacancySO3) (x : H) :
    complexRegularOrbit ρ hmeas (ρ h x) = regularRotate h (complexRegularOrbit ρ hmeas x) :=
  regularOrbitEmbedding_intertwines (rotationRestrictScalars ρ) hmeas hmul h x

private theorem complexRegularOrbit_mate (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ h : VacancySO3, Function.Commute C (ρ h)) (x : H) :
    complexRegularOrbit ρ hmeas (C x) =
      C.toContinuousLinearEquiv.toContinuousLinearMap.compLp (complexRegularOrbit ρ hmeas x) := by
  apply Lp.ext
  filter_upwards [ae_complexRegularOrbit ρ hmeas (C x), ae_complexRegularOrbit ρ hmeas x,
    C.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp' (complexRegularOrbit ρ hmeas x)]
    with g h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  exact (hC g⁻¹ x).symm

include hmeas in
/-- Every separable complex Hilbert rotation representation with a commuting
antiunitary involution embeds into an ordinary countable sum of regular waves. -/
theorem exists_regularRealEmbedding [CompleteSpace H]
    (hmul : ∀ h k : VacancySO3, ∀ x : H, ρ (h * k) x = ρ h (ρ k x))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C)
    (hC : ∀ h : VacancySO3, Function.Commute C (ρ h)) :
    ∃ J : H →ₗᵢ[ℂ] lp (fun _ : ℕ => RotationWaves ℂ) 2,
      (∀ h x n, J (ρ h x) n = regularComplexRotation h (J x n)) ∧
      (∀ x n, J (C x) n = regularConjugation (J x n)) := by
  obtain ⟨I, hI, B, hB⟩ := exists_conjugationHilbertBasis C hCC
  let : Countable I := hI
  let e : I ↪ ℕ := (nonempty_embedding_nat I).some
  let W := (regularCoordinates B).comp (complexRegularOrbit ρ hmeas)
  refine ⟨(extendRegular e).comp W, ?_, ?_⟩
  · intro h x n
    change Function.extend e (⇑(W (ρ h x))) 0 n = regularComplexRotation h (Function.extend e (⇑(W x)) 0 n)
    by_cases hn : n ∈ range e
    · obtain ⟨i, rfl⟩ := hn
      rw [e.injective.extend_apply, e.injective.extend_apply]
      change regularCoordinates B (complexRegularOrbit ρ hmeas (ρ h x)) i = _
      rw [complexRegularOrbit_rotation ρ hmeas hmul]
      exact regularCoordinates_rotation B h (complexRegularOrbit ρ hmeas x) i
    · simp only [Function.extend_apply' _ _ _ hn, Pi.zero_apply, map_zero]
  · intro x n
    change Function.extend e (⇑(W (C x))) 0 n = regularConjugation (Function.extend e (⇑(W x)) 0 n)
    by_cases hn : n ∈ range e
    · obtain ⟨i, rfl⟩ := hn
      rw [e.injective.extend_apply, e.injective.extend_apply]
      change regularCoordinates B (complexRegularOrbit ρ hmeas (C x)) i = _
      rw [complexRegularOrbit_mate ρ hmeas C hC]
      exact regularCoordinates_reversal B C (antiunitary_inner C) hB (complexRegularOrbit ρ hmeas x) i
    · simp only [Function.extend_apply' _ _ _ hn, Pi.zero_apply, map_zero]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem regularCopies_map_sum {F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] K}
    (hF : OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ) F)
    (T : K →+ K) (hT : Continuous T) {v w : RegularSequence ℕ}
    (h : ∀ n, F n (w n) = T (F n (v n))) :
    hF.linearIsometry w = T (hF.linearIsometry v) := by
  have hv := (hF.hasSum_linearIsometry v).map T hT
  have he : (T ∘ fun n => F n (v n)) = fun n => F n (w n) :=
    funext fun n => (h n).symm
  rw [he] at hv
  exact (hF.hasSum_linearIsometry w).unique hv

include hmeas in
/-- A countable orthogonal family of real regular copies absorbs any
separable Hilbert rotation representation with commuting conjugation. -/
theorem exists_embedding_into_regularCopies [CompleteSpace H]
    (hmul : ∀ h k : VacancySO3, ∀ x : H, ρ (h * k) x = ρ h (ρ k x))
    (C : H ≃ₗᵢ⋆[ℂ] H) (hCC : Involutive C)
    (hC : ∀ h : VacancySO3, Function.Commute C (ρ h))
    (σ : VacancySO3 → K ≃ₗᵢ[ℂ] K) (D : K ≃ₗᵢ⋆[ℂ] K)
    (F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] K)
    (hF : OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ) F)
    (hrot : ∀ n h f, F n (regularComplexRotation h f) = σ h (F n f))
    (hrev : ∀ n f, F n (regularConjugation f) = D (F n f)) :
    ∃ J : H →ₗᵢ[ℂ] K,
      (∀ h x, J (ρ h x) = σ h (J x)) ∧ (∀ x, J (C x) = D (J x)) := by
  obtain ⟨J, hJrot, hJrev⟩ := exists_regularRealEmbedding ρ hmeas hmul C hCC hC
  refine ⟨hF.linearIsometry.comp J, ?_, ?_⟩
  · intro h x
    change hF.linearIsometry (J (ρ h x)) = σ h (hF.linearIsometry (J x))
    exact regularCopies_map_sum hF (σ h).toLinearEquiv.toLinearMap.toAddMonoidHom
      (σ h).continuous (fun n => (congrArg (F n) (hJrot h x n)).trans (hrot n h (J x n)))
  · intro x
    change hF.linearIsometry (J (C x)) = D (hF.linearIsometry (J x))
    exact regularCopies_map_sum hF D.toLinearEquiv.toLinearMap.toAddMonoidHom
      D.continuous (fun n => (congrArg (F n) (hJrev x n)).trans (hrev n (J x n)))

end QG.Scalar.Scattering.AnnularFrame
