import QG.Scalar.Fields.Newton.Profiles.NewtonColourPolarized
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

/-! The polarized colour commutator for the capped full square. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Scattering Recognition QG.Spectral Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (wide wide_borel)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (polarized polarized_apply)
open private narrowSquare narrowSquare_borel narrowSquare_selfAdjoint wide_selfAdjoint
  wideSupport wideSupport_measurable wideProjection_sq_sum narrowSquare_norm_le_projection
  window_norm_le_projection wide_norm_le_one wide_off_support
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

set_option autoImplicit false

/-- Polarizing and summing the rows costs at most the fourfold overlap
of their wide spectral supports. -/
theorem opening_square_polarized (c : Constants) (s : Schedule) (I : Finset ℕ)
    (n : ℕ) {d θ R κ : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (U : ℕ → Op completedHilbert) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
    let G := Sq.bounded (closingColourExpSymbol R θ)
    let S := Icc (d / 4) (4 * d)
    (∀ j ∈ I, d / 4 ≤ 4 * (c.mass * r j) →
      ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
        E.P S x = x → E.P S y = y →
        ‖⟪x, G (U j y) - U j (G y)⟫_ℂ‖ ≤ κ * (‖x‖ * ‖G y‖)) →
    ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
      E.P S x = x → E.P S y = y →
      let A := ∑ j ∈ I, polarized c s j (U j)
      ‖⟪x, G (A y) - A (G y)⟫_ℂ‖ ≤ 4 * κ * (‖x‖ * ‖G y‖) := by
  intro E Sq G S hU x y hx hy hxS hyS A
  let N (j : ℕ) := E.bounded (narrowSquare c s j)
  let W (j : ℕ) := E.bounded (wide c j)
  let P (j : ℕ) := E.P (wideSupport c j)
  let C (B : Op completedHilbert) (z : completedHilbert.E) := G (B z) - B (G z)
  have hS : MeasurableSet S := measurableSet_Icc
  have hg := closingColourExpSymbol_borel R hθ
  have hComm {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
      (z : completedHilbert.E) : E.bounded f (E.bounded g z) = E.bounded g (E.bounded f z) := by
    rw [boundedMul E hf hg, boundedMul E hg hf, mul_comm]
  have hBand {f : ℝ → ℂ} (hf : IsBoundedBorel f) {z : completedHilbert.E} (hz : E.P S z = z) :
      E.P S (E.bounded f z) = E.bounded f z := by
    rw [← boundedInd E hS, hComm (indBB hS) hf, boundedInd E hS, hz]
  have hSquareComm {f : ℝ → ℂ} (hf : IsBoundedBorel f) (z : completedHilbert.E) :
      G (E.bounded f z) = E.bounded f (G z) :=
    wickVertexDyadic_energyShell_commute completedSectors c.hbar
      (relativeEntry_countSquareEnergy c.hbar) hg hf z
  have hnG (j : ℕ) (z : completedHilbert.E) : G (N j z) = N j (G z) :=
    hSquareComm (narrowSquare_borel c s j) z
  have hwG (j : ℕ) (z : completedHilbert.E) : G (W j z) = W j (G z) :=
    hSquareComm (wide_borel c j) z
  have hN (j : ℕ) (z : completedHilbert.E) : ‖N j z‖ ≤ ‖P j z‖ :=
    narrowSquare_norm_le_projection c s j z
  have hW (j : ℕ) (z : completedHilbert.E) : ‖W j z‖ ≤ ‖P j z‖ :=
    window_norm_le_projection c j (wide_borel c j) (wide_norm_le_one c j)
      (fun _ he => wide_off_support he) z
  have hRow (j : ℕ) : ⟪x, C (polarized c s j (U j)) y⟫_ℂ =
      (1 / 2 : ℂ) * (⟪N j x, C (U j) (W j y)⟫_ℂ + ⟪W j x, C (U j) (N j y)⟫_ℂ) := by
    have hPol (z : completedHilbert.E) : polarized c s j (U j) z =
        (1 / 2 : ℂ) • (N j (U j (W j z)) + W j (U j (N j z))) :=
      polarized_apply c s j (U j) z
    have hPlacement : C (polarized c s j (U j)) y =
        (1 / 2 : ℂ) • (N j (C (U j) (W j y)) + W j (C (U j) (N j y))) := by
      change G (polarized c s j (U j) y) - polarized c s j (U j) (G y) = _
      rw [hPol, hPol, map_smul, map_add, hnG, hwG, ← hwG j y, ← hnG j y,
        ← smul_sub, add_sub_add_comm, ← map_sub (N j), ← map_sub (W j)]
    have hNAdj : (N j).adjoint = N j := (narrowSquare_selfAdjoint c s j).adjoint_eq
    have hWAdj : (W j).adjoint = W j := (wide_selfAdjoint c j).adjoint_eq
    rw [hPlacement, inner_smul_right, inner_add_right, ← (N j).adjoint_inner_left, hNAdj,
      ← (W j).adjoint_inner_left, hWAdj]
  have hRowBound (j : ℕ) (hj : j ∈ I) :
      ‖⟪x, C (polarized c s j (U j)) y⟫_ℂ‖ ≤ κ * (‖P j x‖ * ‖P j (G y)‖) := by
    rw [hRow]
    by_cases hmeet : d / 4 ≤ 4 * (c.mass * r j)
    · have hCount := fun {g : ℝ → ℂ} (hg : IsBoundedBorel g)
          {z : completedHilbert.E} (hz : finiteCount (base c) n z) =>
          outer_energy_multiplier_finiteCount (x := base c) hg hz
      have hOne := hU j hj hmeet (N j x) (W j y) (hCount (narrowSquare_borel c s j) hx)
        (hCount (wide_borel c j) hy) (hBand (narrowSquare_borel c s j) hxS)
        (hBand (wide_borel c j) hyS)
      have hTwo := hU j hj hmeet (W j x) (N j y) (hCount (wide_borel c j) hx)
        (hCount (narrowSquare_borel c s j) hy) (hBand (wide_borel c j) hxS)
        (hBand (narrowSquare_borel c s j) hyS)
      have h₁ : ‖⟪N j x, C (U j) (W j y)⟫_ℂ‖ ≤ κ * (‖P j x‖ * ‖P j (G y)‖) := by
        refine hOne.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hN j x) ?_
          (norm_nonneg _) (norm_nonneg _)) hκ)
        rw [hwG]
        exact hW j (G y)
      have h₂ : ‖⟪W j x, C (U j) (N j y)⟫_ℂ‖ ≤ κ * (‖P j x‖ * ‖P j (G y)‖) := by
        refine hTwo.trans (mul_le_mul_of_nonneg_left (mul_le_mul (hW j x) ?_
          (norm_nonneg _) (norm_nonneg _)) hκ)
        rw [hnG]
        exact hN j (G y)
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hAdd := norm_add_le ⟪N j x, C (U j) (W j y)⟫_ℂ ⟪W j x, C (U j) (N j y)⟫_ℂ
      linarith only [hAdd, h₁, h₂]
    · have hEmpty : wideSupport c j ∩ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he =>
        he.1.2.not_ge ((not_le.mp hmeet).le.trans he.2.1)
      have hxP : P j x = 0 := by
        calc
          P j x = P j (E.P S x) := by rw [hxS]
          _ = E.P (wideSupport c j ∩ S) x := by
            change (E.P (wideSupport c j) * E.P S) x = _
            rw [← E.inter _ _ (wideSupport_measurable c j) hS]
          _ = 0 := by
            rw [hEmpty]
            exact (lawZero E MeasurableSet.empty x).mp measure_empty
      have hxN : N j x = 0 := norm_le_zero_iff.mp ((hN j x).trans_eq (by rw [hxP, norm_zero]))
      have hxW : W j x = 0 := norm_le_zero_iff.mp ((hW j x).trans_eq (by rw [hxP, norm_zero]))
      simp only [hxN, hxW, inner_zero_left, add_zero, mul_zero, norm_zero]
      positivity
  have hProj (z : completedHilbert.E) :
      Real.sqrt (∑ j ∈ I, ‖P j z‖ ^ 2) ≤ 2 * ‖z‖ := by
    have h := Real.sqrt_le_sqrt (wideProjection_sq_sum c I z)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (norm_nonneg _),
      show Real.sqrt 4 = 2 by norm_num] at h
    exact h
  have hSum : C A y = ∑ j ∈ I, C (polarized c s j (U j)) y := by
    simp only [A, C, _root_.sum_apply, map_sum, Finset.sum_sub_distrib]
  change ‖⟪x, C A y⟫_ℂ‖ ≤ _
  rw [hSum, inner_sum]
  calc
    _ ≤ ∑ j ∈ I, κ * (‖P j x‖ * ‖P j (G y)‖) := norm_sum_le_of_le _ hRowBound
    _ = κ * ∑ j ∈ I, ‖P j x‖ * ‖P j (G y)‖ := (Finset.mul_sum ..).symm
    _ ≤ κ * (Real.sqrt (∑ j ∈ I, ‖P j x‖ ^ 2) *
        Real.sqrt (∑ j ∈ I, ‖P j (G y)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I _ _) hκ
    _ ≤ κ * ((2 * ‖x‖) * (2 * ‖G y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hProj x) (hProj (G y)) (Real.sqrt_nonneg _) (by positivity)) hκ
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
