import QG.Scalar.Scattering.Transport.FieldPrincipalProfiles

/-! Finite radial profiles from patchwise modes and invariant observations. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Scattering

set_option autoImplicit false

/-- Centred dilation of any block preserves the total body momentum. -/
theorem fieldCentredDilation_momentum {k : ℕ} (c : Constants) (B : Finset (Fin k))
    (q : Shell k) (r : ℝ) :
    Body.momentum c (fieldCentredDilation B q r) = Body.momentum c q := by
  apply congrArg (fun p : Space3 => c.length • p)
  calc
    (∑ i, fieldCentredDilation B q r i) =
        (∑ i ∈ Finset.univ \ B, fieldCentredDilation B q r i) +
          ∑ i ∈ B, fieldCentredDilation B q r i :=
      (Finset.sum_sdiff (Finset.subset_univ B)).symm
    _ = (∑ i ∈ Finset.univ \ B, q i) + ∑ i ∈ B, q i := by
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro i hi
        rw [fieldCentredDilation_apply, ite_eq_right (Finset.mem_sdiff.mp hi).2]
      · exact fieldCentredDilation_sum B q r
    _ = ∑ i, q i := Finset.sum_sdiff (Finset.subset_univ B)

/-- On each radial section, coefficients that depend only on an invariant observation
are constant and the finitely many patch modes span the resulting profiles. -/
theorem profiles_of_modes {c : Constants} {x : Realized c} {k : ℕ}
    (S : Set x.H.E) (s : Spins k) {ι : Type} [Countable ι]
    (D : ι → Set (Shell k)) (B : ι → Finset (Fin k))
    (rank : ι → ℕ) (W : ∀ i, Fin (rank i) → Shell k → ℂ)
    {Label : ι → Type*} (obs : ∀ i, Shell k → Label i)
    (hD : ∀ i, MeasurableSet (D i)) (hB : ∀ i, 3 ≤ (B i).card)
    (hCover : ∀ u ∈ S, ∀ᵐ q ∂volume, x.F.wave k u q s ≠ 0 → ∃ i, q ∈ D i)
    (hObs : ∀ i z (r : ℝ), r ∈ Ioo (1 : ℝ) 2 → fieldCentredDilation (B i) z r ∈ D i →
      obs i (fieldCentredDilation (B i) z r) = obs i z)
    (hWave : ∀ i, ∀ u ∈ S, ∃ A : Fin (rank i) → Label i → ℂ,
      ∀ᵐ q ∂volume, q ∈ D i → x.F.wave k u q s = ∑ l, W i l q * A l (obs i q)) :
    FieldCutProfiles x S s := by
  let mode (i : ι) (z : Shell k) (l : Fin (rank i)) (r : ℝ) :=
    W i l (fieldCentredDilation (B i) z r)
  let V (i : ι) (z : Shell k) := Submodule.span ℂ (Set.range (mode i z))
  refine ⟨ι, inferInstance, D, B, V, hD, hB,
    fun i z => FiniteDimensional.span_of_finite ℂ (Set.finite_range (mode i z)), hCover, ?_⟩
  intro i u hu
  obtain ⟨A, hA⟩ := hWave i u hu
  let Q (zr : Shell k × ℝ) := fieldCentredDilation (B i) zr.1 zr.2
  let Ω : Set (Shell k × ℝ) := univ ×ˢ Ioo (1 : ℝ) 2
  have hΩ : MeasurableSet Ω := MeasurableSet.univ.prod measurableSet_Ioo
  have hQ : Measure.QuasiMeasurePreserving Q
      (((volume : Measure (Shell k)).prod volume).restrict Ω) volume :=
    ⟨fieldCentredDilation_measurable (B i), (fieldCentredDilation_joint_ac (B i)).1⟩
  have hSections := Measure.ae_ae_of_ae_prod ((ae_restrict_iff' hΩ).mp (hQ.ae hA))
  filter_upwards [hSections] with z hz
  let b : ℝ → ℂ := ∑ l, A l (obs i z) • mode i z l
  have hb : b ∈ V i z :=
    (V i z).sum_mem fun l _ => (V i z).smul_mem _ (Submodule.subset_span (Set.mem_range_self l))
  refine ⟨b, hb, ?_⟩
  filter_upwards [hz] with r hr hScale hPatch
  have hEq := hr ⟨mem_univ z, hScale⟩ hPatch
  change x.F.wave k u (fieldCentredDilation (B i) z r) s =
    ∑ l, W i l (fieldCentredDilation (B i) z r) * A l (obs i (fieldCentredDilation (B i) z r)) at hEq
  rw [hEq, hObs i z r hScale hPatch]
  simp only [b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mode]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end QG.Scalar.Integration.RegisteredPrincipalVacancies
