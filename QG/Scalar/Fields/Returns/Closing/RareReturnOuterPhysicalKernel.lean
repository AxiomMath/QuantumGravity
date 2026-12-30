import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

/-! The original common and polarized rows have the required kernel
on every low-count column of each interval compression. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {c : Constants} {x : Realized c}

/-- In the finite energy readback of the original compressed color,
the two literal right guards kill all the low-count columns. Close
in energy at the same count to obtain the generator kernel without
any upper energy restriction. -/
theorem rareReturn_outer_physical_colour_kernel (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (G : Spectrum x.H) (first : ℕ) (stage : ℕ → ℕ)
    {A : Set ℝ} (hA : MeasurableSet A)
    (common subtracted : ℕ → Finset ℕ) (B price : ℕ → ℝ)
    (K near middle T : ℕ → Op x.H) (χ χwide : ℕ → ℝ → ℂ)
    (hχ : ∀ d j, j ∈ subtracted d → IsBoundedBorel (χ j) ∧ IsBoundedBorel (χwide j))
    (hRead : ∀ (d : ℕ) (u : x.H.E), boundedEnergy x d u → finiteCount x 4 u →
      let E := x.F.energy
      let D (j : ℕ) := outerVisibleCarrierProjection S c first j stage
      let P (j : ℕ) := outerSubtractionProjection S c first (B j) (price j)
      let R (j : ℕ) (v : x.H.E) :=
        P j (near j (middle j (T j (middle j (near j (P j v))))))
      let v := E.P A u
      Graph G.operator u (E.P A
        ((∑ j ∈ common d, D j (K j (D j v))) +
          ∑ j ∈ subtracted d, (1/2 : ℂ) •
            (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) v)) +
              E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) v))))))
    {v : x.H.E} (hv : finiteCount x 4 v) : Graph G.operator v 0 := by
  let E := x.F.energy
  let vCut (d : ℕ) := E.P (Iic (d : ℝ)) v
  apply rareReturn_outer_generator_zero_of_limits (gCut := fun _ => 0)
    (spectrum_Iic_tendsto E v)
  · refine Eventually.of_forall fun d => ?_
    have hd : boundedEnergy x d (vCut d) := by
      change E.P (Iic (d : ℝ)) (E.P (Iic (d : ℝ)) v) = E.P (Iic (d : ℝ)) v
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        ← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    have hc : finiteCount x 4 (vCut d) := outer_energy_project_finiteCount measurableSet_Iic hv
    have ha : finiteCount x 4 (E.P A (vCut d)) := outer_energy_project_finiteCount hA hc
    have hD (j : ℕ) : outerVisibleCarrierProjection S c first j stage (E.P A (vCut d)) = 0 :=
      outerVisibleCarrierProjection_low_count S hF first j stage ha
    have hR {j : ℕ} {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
        let P := outerSubtractionProjection S c first (B j) (price j)
        let w := E.bounded f (E.P A (vCut d))
        P (near j (middle j (T j (middle j (near j (P w)))))) = 0 :=
      outerSubtractionRow_low_count S hF first (B j) (price j) (near j) (middle j) (T j)
        (outer_energy_multiplier_finiteCount hf ha)
    have hLeft : (∑ j ∈ common d, outerVisibleCarrierProjection S c first j stage
        (K j (outerVisibleCarrierProjection S c first j stage (E.P A (vCut d))))) = 0 := by
      exact Finset.sum_eq_zero fun j _ => by rw [hD, map_zero, map_zero]
    let R (j : ℕ) (v : x.H.E) :=
      let P := outerSubtractionProjection S c first (B j) (price j)
      P (near j (middle j (T j (middle j (near j (P v))))))
    have hRight : (∑ j ∈ subtracted d, (1/2 : ℂ) •
        (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) (E.P A (vCut d)))) +
          E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) (E.P A (vCut d)))))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hNarrow, hWide⟩ := hχ d j hj
      have h₀ : R j (E.bounded (χwide j) (E.P A (vCut d))) = 0 := hR hWide
      have h₁ : R j (E.bounded (fun e => χ j e * χ j e) (E.P A (vCut d))) = 0 :=
        hR (bbMul hNarrow hNarrow)
      rw [h₀, h₁, map_zero, map_zero, zero_add, smul_zero]
    have hcol := hRead d (vCut d) hd hc
    change Graph G.operator (vCut d) (E.P A (_ + ∑ j ∈ subtracted d, (1/2 : ℂ) •
      (E.bounded (fun e => χ j e * χ j e) (R j (E.bounded (χwide j) (E.P A (vCut d)))) +
        E.bounded (χwide j) (R j (E.bounded (fun e => χ j e * χ j e) (E.P A (vCut d))))))) at hcol
    rw [hLeft, hRight, add_zero, map_zero] at hcol
    exact hcol
  · exact Eventually.of_forall fun _ => rfl

end QG.Scalar.Fields
