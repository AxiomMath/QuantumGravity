import QG.Scalar.Scattering.Transport.FieldCutExhaust
import QG.Boson.Coordinates

/-! A single occupation patch and its Bose permutations supply the scalar test. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {k : ℕ} {v : ℕ → x.H.E}

/-- A bounded physical sequence gives a bounded Lebesgue `L²` square
integral at any one occupation and spin. -/
theorem fieldCut_bound (h : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) (s : Spins k) :
    ∃ C : ℝ, ∀ j, (∫ q, ‖x.F.wave k (v j) q s‖ ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := h
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  refine ⟨C ^ 2, fun j => ?_⟩
  calc
    (∫ q, ‖x.F.wave k (v j) q s‖ ^ 2) = ‖S.coordinate ⟨k,s⟩ (v j)‖ ^ 2 :=
      (Recognition.sqNorm ((x.F.valid k (v j)).1 s)).symm
    _ ≤ ‖v j‖ ^ 2 := le_hasSum (S.coordinate_sum (v j)) ⟨k,s⟩ (fun _ _ => sq_nonneg _)
    _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC j) 2

/-- Masking a spin wave on a measurable patch preserves the uniform square
integral bound. -/
theorem fieldCut_bound_indicator (h : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C)
    (s : Spins k) {D : Set (Shell k)} (hD : MeasurableSet D) :
    ∃ C : ℝ, ∀ j, (∫ q, ‖D.indicator (fun q => x.F.wave k (v j) q s) q‖ ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := fieldCut_bound h s
  refine ⟨C, fun j => ?_⟩
  have hwave := (x.F.valid k (v j)).1 s
  refine (integral_mono ((hwave.indicator hD.nullMeasurableSet).integrable_norm_pow (by decide))
    (hwave.integrable_norm_pow (by decide)) ?_).trans (hC j)
  intro q
  by_cases hq : q ∈ D <;> simp [hq]

/-- For a Bose-symmetric wave, scalar tests on one patch for all spins
extend to the union of its momentum permutations. -/
theorem FieldCutTest.of_bose {g : ℕ} (h : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C)
    {D : Set (Shell k)} (hD : MeasurableSet D)
    (hCover : ∀ j, ∀ᵐ q ∂volume, ∀ s, x.F.wave k (v j) q s ≠ 0 →
      ∃ τ : Equiv.Perm (Fin k), q ∘ τ ∈ D)
    (hTest : ∀ s, FieldCutTest c g (fun j => D.indicator (fun q => x.F.wave k (v j) q s)))
    (s : Spins k) : FieldCutTest c g (fun j q => x.F.wave k (v j) q s) := by
  let A (τ : Equiv.Perm (Fin k)) : Set (Shell k) := (fun q => q ∘ τ) ⁻¹' D
  refine FieldCutTest.of_cover A (fun τ => (shell_perm_preserving τ).measurable hD)
    (fun j => (x.F.valid k (v j)).1 s) (fieldCut_bound h s) ?_ ?_
  · exact fun j => (hCover j).mono fun _ hq => hq s
  · intro τ
    refine ((hTest (s ∘ τ)).relabel τ).congr fun j => ?_
    filter_upwards [(x.F.valid k (v j)).2.1 τ] with q hsym
    by_cases hq : q ∈ A τ
    · rw [indicator_of_mem (show q ∘ τ ∈ D from hq), indicator_of_mem hq, hsym s]
    · rw [indicator_of_notMem (show q ∘ τ ∉ D from hq), indicator_of_notMem hq]

end QG.Scalar.Scattering
