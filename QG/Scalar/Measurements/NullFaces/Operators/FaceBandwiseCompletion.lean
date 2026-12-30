import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBandDimension

/-! Fourier expansion in the orthogonal complement of the finite retained span. -/

noncomputable section

open Filter MeasureTheory Submodule
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson

variable {d : ℕ} {S : Set Space3}

open private faceOneBodyBand_basis_aux from QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand

private theorem faceHilbert_completion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SecondCountableTopology E]
    (hInf : ¬ FiniteDimensional ℂ E) (w : Fin d → E) (hw : Orthonormal ℂ w) :
    ∃ v : ℕ → E, Orthonormal ℂ (Sum.elim w v) ∧
      ∀ y : E, HasSum (fun j => ⟪v j, y⟫_ℂ • v j) (y - ∑ i, ⟪w i, y⟫_ℂ • w i) := by
  let V := Submodule.span ℂ (Set.range w)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hComp : ¬ FiniteDimensional ℂ Vᗮ := by
    intro hFinite
    let : FiniteDimensional ℂ Vᗮ := hFinite
    let e : (V × Vᗮ) ≃ₗ[ℂ] E := V.prodEquivOfIsCompl _ V.isCompl_orthogonal
    exact hInf e.finiteDimensional
  let : SecondCountableTopology Vᗮ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨b⟩ := faceOneBodyBand_basis_aux hComp
  let v (j : ℕ) : E := b j
  have hMem (i : Fin d) : w i ∈ V := subset_span (Set.mem_range_self i)
  have hMixed (i : Fin d) (j : ℕ) : ⟪w i, v j⟫_ℂ = 0 :=
    V.inner_right_of_mem_orthogonal (hMem i) (b j).2
  refine ⟨v, orthonormal_iff_ite.mpr ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simpa only [Sum.elim_inl, Sum.inl.injEq] using (orthonormal_iff_ite.mp hw) i j
    · simpa only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false] using hMixed i j
    · simpa only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false] using
        (inner_eq_zero_symm.mpr (hMixed j i))
    · change ⟪b i, b j⟫_ℂ = _
      simpa only [Sum.inr.injEq] using (orthonormal_iff_ite.mp b.orthonormal) i j
  · intro y
    let p : E := ∑ i, ⟪w i, y⟫_ℂ • w i
    have hRetained : V.starProjection y = p := by
      apply V.eq_starProjection_of_mem_orthogonal
      · exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (hMem i)
      · intro z hz
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
        rw [← hc, sum_inner]
        apply Finset.sum_eq_zero
        intro i _
        rw [inner_smul_left, inner_sub_right]
        have hi : ⟪w i, p⟫_ℂ = ⟪w i, y⟫_ℂ := by
          rw [show p = ∑ j, ⟪w j, y⟫_ℂ • w j from rfl, inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_right, (orthonormal_iff_ite.mp hw) i i, ite_eq_left rfl, mul_one]
          · intro j _ hji
            rw [inner_smul_right, (orthonormal_iff_ite.mp hw) i j, ite_eq_right (Ne.symm hji), mul_zero]
          · simp
        rw [hi, sub_self, mul_zero]
    have hSum := (b.hasSum_orthogonalProjectionOnto y).mapL (Vᗮ).subtypeL
    simpa only [map_smul, Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, hRetained] using hSum

set_option maxHeartbeats 500000 in
/-- Extend a finite orthonormal list in an infinite-dimensional momentum band by
a sequence of unused amplitudes. The expansion is unconditional in momentum Lebesgue L². -/
theorem faceOneBodyBand_complete (hInf : ¬ FiniteDimensional ℂ (faceOneBodyBand S))
    (u : Fin d → Amp) (hu : ∀ i, Amplitude (u i))
    (hS : ∀ i, ∀ᵐ k ∂volume, k ∉ S → u i k = 0)
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0) :
    ∃ unused : ℕ → Amp, (∀ j, Amplitude (unused j)) ∧
      (∀ j, ∀ᵐ k ∂volume, k ∉ S → unused j k = 0) ∧
      (∀ i j : Fin d ⊕ ℕ, pairAmp (Sum.elim u unused i) (Sum.elim u unused j) =
        if i = j then 1 else 0) ∧
      ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∉ S → f k = 0) →
        HasSum (fun j => pairAmp (unused j) f • ampLp (unused j))
          (ampLp f - ampLp (faceFamilyAmplitude u Finset.univ f)) := by
  let w (i : Fin d) := faceAmpOfBand (u i) (hu i) (hS i)
  have hw : Orthonormal ℂ w := orthonormal_iff_ite.mpr fun i j => by
    change ⟪ampLp (u i), ampLp (u j)⟫_ℂ = _
    exact (ampLp_inner (hu i) (hu j)).trans (hOrtho i j)
  obtain ⟨v, hOrtho', hSum⟩ := faceHilbert_completion hInf w hw
  let unused (j : ℕ) : Amp := frameRep (v j)
  have hv : ∀ j, Amplitude (unused j) := fun j => faceOneBodyBand_valid (v j)
  have huV (s : Fin d ⊕ ℕ) : Amplitude (Sum.elim u unused s) := by
    cases s with
    | inl i => exact hu i
    | inr j => exact hv j
  have hCoe (s : Fin d ⊕ ℕ) :
      ampLp (Sum.elim u unused s) = ((Sum.elim w v s : faceOneBodyBand S) : RealFrameAmbient) := by
    cases s with
    | inl i => rfl
    | inr j => exact ampLp_faceOneBodyBand_rep (v j)
  refine ⟨unused, hv, fun j => faceOneBodyBand_support (v j), ?_, ?_⟩
  · intro i j
    rw [← ampLp_inner (huV i) (huV j), hCoe i, hCoe j]
    exact (orthonormal_iff_ite.mp hOrtho') i j
  · intro f hf hfS
    let y := faceAmpOfBand f hf hfS
    let C := (faceOneBodyBand S).subtypeL
    have hTerm (j : ℕ) :
        C (⟪v j, y⟫_ℂ • v j) = pairAmp (unused j) f • ampLp (unused j) := by
      rw [map_smul]
      have hRep : ampLp (unused j) = (v j : RealFrameAmbient) :=
        ampLp_faceOneBodyBand_rep (v j)
      rw [← ampLp_inner (hv j) hf, hRep]
      rfl
    have hTarget : C (y - ∑ i, ⟪w i, y⟫_ℂ • w i) =
        ampLp f - ampLp (faceFamilyAmplitude u Finset.univ f) := by
      rw [map_sub, map_sum, faceFamilyAmplitude, faceAmpLp_sum _ (fun i => amplitude_smul _ (hu i))]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, ampLp_smul _ (hu i)]
        change ⟪ampLp (u i), ampLp f⟫_ℂ • ampLp (u i) = _
        rw [ampLp_inner (hu i) hf]
    have hResult := ((hSum y).mapL C).congr_fun fun j => (hTerm j).symm
    exact hTarget ▸ hResult

private theorem faceLowMomentum_nonempty_ball {hbar R : ℝ} (hhbar : 0 < hbar) :
    Metric.ball (0 : Space3) (R / hbar) ⊆ {k : Space3 | hbar * ‖k‖ ≤ R} := by
  intro k hk
  rw [Metric.mem_ball, dist_zero_right] at hk
  change hbar * ‖k‖ ≤ R
  rw [mul_comm]
  exact ((lt_div_iff₀ hhbar).mp hk).le

/-- Complete a retained list of physical amplitudes in the positive low-momentum
band. The original retained profiles and their energy floor are preserved. -/
theorem faceBandwiseOneBody_exists {hbar R a : ℝ} (hhbar : 0 < hbar) (hR : 0 < R)
    (u : Fin d → Amp) (hu : ∀ i, Amplitude (u i))
    (hLow : ∀ i, ∀ᵐ k ∂volume, R < hbar * ‖k‖ → u i k = 0)
    (hFloor : ∀ i, ∀ᵐ k ∂volume, hbar * ‖k‖ ≤ a → u i k = 0)
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0) :
    ∃ M : FaceBandwiseOneBody hbar R a, ∃ e : Fin M.retainedSize ≃ Fin d,
      ∀ i, M.retained i = u (e i) := by
  let S : Set Space3 := {k | hbar * ‖k‖ ≤ R}
  have hInf : ¬ FiniteDimensional ℂ (faceOneBodyBand S) :=
    faceOneBodyBand_not_finiteDimensional (div_pos hR hhbar) (faceLowMomentum_nonempty_ball (R := R) hhbar)
  have hS (i : Fin d) : ∀ᵐ k ∂volume, k ∉ S → u i k = 0 := by
    simpa only [S, Set.mem_ofPred_eq, not_le] using hLow i
  obtain ⟨unused, hv, hvS, hOrth, hComplete⟩ := faceOneBodyBand_complete hInf u hu hS hOrtho
  refine ⟨⟨d, u, unused, hu, hv, hLow, ?_, hFloor, hOrth, ?_⟩, Equiv.refl _, fun _ => rfl⟩
  · simpa only [S, Set.mem_ofPred_eq, not_le] using hvS
  · simpa only [S, Set.mem_ofPred_eq, not_le] using hComplete

end QG.Scalar.Laboratory
