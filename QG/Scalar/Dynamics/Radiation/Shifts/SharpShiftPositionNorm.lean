import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
import QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks

/-! The norm price of the original conversion on a bounded physical energy interval. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration QG.Scalar.Integration.RegisteredConversionWindow
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private wideSupport wideProjection_sq_sum narrowSquare_selfAdjoint wide_selfAdjoint
  narrowSquare_norm_le_projection window_norm_le_projection wide_norm_le_one wide_off_support
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap

private theorem position_polarized_sum_norm (c : Constants) (s : Schedule) (I : Finset ℕ)
    (T : ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ j ∈ I, ‖T j‖ ≤ C) :
    ‖∑ j ∈ I, polarized c s j (T j)‖ ≤ 4*C := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let P (j : ℕ) := E.P (wideSupport c j)
  let N (j : ℕ) := E.bounded (fun e => narrow c s j e * narrow c s j e)
  let W (j : ℕ) := E.bounded (wide c j)
  have hN (j : ℕ) (v : completedHilbert.E) : ‖N j v‖ ≤ ‖P j v‖ :=
    narrowSquare_norm_le_projection c s j v
  have hW (j : ℕ) (v : completedHilbert.E) : ‖W j v‖ ≤ ‖P j v‖ :=
    window_norm_le_projection c j (wide_borel c j) (wide_norm_le_one c j)
      (fun _ he => wide_off_support he) v
  have hRow (j : ℕ) (hj : j ∈ I) (w v : completedHilbert.E) :
      ‖⟪w, polarized c s j (T j) v⟫_ℂ‖ ≤ C * (‖P j w‖ * ‖P j v‖) := by
    have hPair (p q : completedHilbert.E) (hp : ‖p‖ ≤ ‖P j w‖) (hq : ‖q‖ ≤ ‖P j v‖) :
        ‖⟪p, T j q⟫_ℂ‖ ≤ C * (‖P j w‖ * ‖P j v‖) := by
      calc
        _ ≤ ‖p‖ * ‖T j q‖ := norm_inner_le_norm _ _
        _ ≤ ‖P j w‖ * (C * ‖P j v‖) :=
          mul_le_mul hp ((T j).le_of_opNorm_le (hT j hj) q |>.trans
            (mul_le_mul_of_nonneg_left hq hC)) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have hNAdj : (N j).adjoint = N j := (narrowSquare_selfAdjoint c s j).adjoint_eq
    have hWAdj : (W j).adjoint = W j := (wide_selfAdjoint c j).adjoint_eq
    have hApply : polarized c s j (T j) v =
        (1 / 2 : ℂ) • (N j (T j (W j v)) + W j (T j (N j v))) := rfl
    rw [hApply, inner_smul_right, inner_add_right, ← (N j).adjoint_inner_left, hNAdj,
      ← (W j).adjoint_inner_left, hWAdj, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hAdd := norm_add_le ⟪N j w, T j (W j v)⟫_ℂ ⟪W j w, T j (N j v)⟫_ℂ
    linarith only [hAdd, hPair _ _ (hN j w) (hW j v), hPair _ _ (hW j w) (hN j v)]
  have hProj (u : completedHilbert.E) :
      Real.sqrt (∑ j ∈ I, ‖P j u‖ ^ 2) ≤ 2 * ‖u‖ := by
    have h := Real.sqrt_le_sqrt (wideProjection_sq_sum c I u)
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (norm_nonneg _),
      show Real.sqrt 4 = 2 by norm_num] at h
  apply opNorm_le_bound _ (by positivity)
  intro v
  let z := (∑ j ∈ I, polarized c s j (T j)) v
  have hTest (w : completedHilbert.E) : ‖⟪w, z⟫_ℂ‖ ≤ (4*C * ‖v‖) * ‖w‖ := by
    calc
      _ = ‖∑ j ∈ I, ⟪w, polarized c s j (T j) v⟫_ℂ‖ := by
        simp only [z, _root_.sum_apply, inner_sum]
      _ ≤ ∑ j ∈ I, C * (‖P j w‖ * ‖P j v‖) :=
        norm_sum_le_of_le _ fun j hj => hRow j hj w v
      _ = C * ∑ j ∈ I, ‖P j w‖ * ‖P j v‖ := (Finset.mul_sum ..).symm
      _ ≤ C * (Real.sqrt (∑ j ∈ I, ‖P j w‖ ^ 2) * Real.sqrt (∑ j ∈ I, ‖P j v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I _ _) hC
      _ ≤ C * ((2 * ‖w‖) * (2 * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hProj w) (hProj v) (Real.sqrt_nonneg _) (by positivity)) hC
      _ = _ := by ring
  change ‖z‖ ≤ 4*C * ‖v‖
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  · have h := hTest z
    rw [inner_self_eq_norm_sq_to_K] at h
    have hSq : ‖z‖ ^ 2 ≤ (4*C * ‖v‖) * ‖z‖ := by simpa using h
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

private theorem position_spectral_projection_norm (E : Spectrum completedHilbert)
    {A : Set ℝ} (hA : MeasurableSet A) : ‖E.P A‖ ≤ 1 := by
  rw [← boundedInd E hA]
  exact boundedNorm E (indBB hA) zero_le_one
    (fun e => by by_cases he : e ∈ A <;> simp [ind, he])

/-- Required norm of the actual stage Hamiltonian between the original
conversion gates and position factors, uniformly over the installed dyads. -/
def SharpSpeciesGateNorm (D : PairDyads) (c : Constants) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) (first : ℕ) (C : ℝ) : Prop :=
  ∀ j ≥ first, ‖RegisteredConversionRow.sandwich c stage j (L j)
    (QG.Scalar.Integration.RegisteredSpeciesConversion.stageFockHamiltonian
      D c (completedSectors.fock c.hbar) ha (r j))‖ ≤ C * (r j) ^ (1 / 16 : ℝ)

/-- On any measurable energy set bounded above by `u`, the original
compression costs at most four times the largest eligible stage price. -/
theorem sharp_position_compression_norm (D : PairDyads) (c : Constants) (s : Schedule)
    (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) (first stop : ℕ)
    {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (hGate : SharpSpeciesGateNorm D c stage ha L first C)
    {A : Set ℝ} (hA : MeasurableSet A) (hAu : A ⊆ Iic u) :
    ‖compression D c s stage ha L A first stop‖ ≤ 4 * (C * (4*u/c.mass) ^ (1 / 16 : ℝ)) := by
  let I := (Finset.Ico first stop).filter (fun j => c.mass * r j / 4 ≤ u)
  let P : Op completedHilbert := (base c).F.energy.P A
  let T (j : ℕ) := RegisteredConversionRow.sandwich c stage j (L j)
    (QG.Scalar.Integration.RegisteredSpeciesConversion.stageFockHamiltonian
      D c (completedSectors.fock c.hbar) ha (r j))
  let K := ∑ j ∈ I, polarized c s j (T j)
  have hComp : compression D c s stage ha L A first stop = P * K * P := by
    change P * (∑ j ∈ Finset.Ico first stop, speciesRow D c s stage ha L j) * P =
      P * (∑ j ∈ I, polarized c s j (T j)) * P
    simp only [I, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    · rename_i hj
      simpa only [mul_zero, zero_mul] using
        compressedRow_zero_of_late D s stage ha L hA hAu (lt_of_not_ge hj)
  have hMass := mass_pos c
  have hK : ‖K‖ ≤ 4 * (C * (4*u/c.mass) ^ (1 / 16 : ℝ)) := by
    apply position_polarized_sum_norm c s I T (by positivity)
    intro j hj
    obtain ⟨hIndex, hFloor⟩ := Finset.mem_filter.mp hj
    apply (hGate j (Finset.mem_Ico.mp hIndex).1).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.rpow_le_rpow (by unfold r; positivity) _ (by norm_num)
    apply (le_div_iff₀ hMass).mpr
    linarith only [hFloor, mul_comm (r j) c.mass]
  have hP := position_spectral_projection_norm (base c).F.energy hA
  rw [hComp]
  calc
    ‖P * K * P‖ ≤ ‖P * K‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ ‖P * K‖ := mul_le_of_le_one_right (norm_nonneg _) hP
    _ ≤ ‖P‖ * ‖K‖ := norm_mul_le _ _
    _ ≤ ‖K‖ := mul_le_of_le_one_left (norm_nonneg _) hP
    _ ≤ _ := hK

end QG.Scalar.Dynamics.Radiation
