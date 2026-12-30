import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
import QG.Scalar.Integration.LocalTests.RegisteredColourVisible
import QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts

/-! The clipped energy exponential commutator on the finite visible sum. -/

noncomputable section

open MeasureTheory Set QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private closingColourExpSymbol_borel from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourExpSpectral
open private visibleProjection_star visibleProjection_finiteCount
  from QG.Scalar.Integration.LocalTests.RegisteredColourVisible
open private visible_wave from QG.Scalar.Integration.LocalTests.RegisteredVisibleCuts
open private disjointProjections_sum norm_sum_sq from QG.Scalar.BlackHoles.Records.OpticalTransport.JointFlightCutoff

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- On a closed energy interval at count cutoff `n`, the visible sum
inherits the local exponential commutator bound with the same constant. -/
theorem newton_colour_visible (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (I : Finset ℕ) (n : ℕ) (lo hi D : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let G : Op completedHilbert := E.bounded (closingColourExpSymbol D 1)
    let B := Icc lo hi
    (∀ i ∈ I, lo ≤ c.mass * (10^5 * r i) →
      ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
        E.P B x = x → E.P B y = y →
        ‖⟪x, G (K n i y) - K n i (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖) →
    ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
      E.P B x = x → E.P B y = y →
      ‖⟪x, G (visibleSum c visible stage K I n y) -
        visibleSum c visible stage K I n (G y)⟫_ℂ‖ ≤ κ * ‖x‖ * ‖G y‖ := by
  intro E G B hK x y hx hy hxB hyB
  let P (i : ℕ) := outerVisibleCarrierProjection completedSectors c visible i stage
  have hP (i : ℕ) : IsStarProjection (P i) := visibleProjection_star c visible i stage
  have hB : MeasurableSet B := measurableSet_Icc
  have hBand (i : ℕ) {v : completedHilbert.E} (hv : E.P B v = v) :
      E.P B (P i v) = P i v := by
    have hComm : Commute (P i) (E.P B) := visible_energy_cut c visible i stage hB
    calc
      E.P B (P i v) = P i (E.P B v) :=
        congrArg (fun T : Op completedHilbert => T v) hComm.eq.symm
      _ = P i v := congrArg (P i) hv
  have hComm (i : ℕ) (v : completedHilbert.E) : P i (G v) = G (P i v) := by
    have hf := closingColourExpSymbol_borel D zero_le_one
    apply completedSectors.ext
    intro m
    filter_upwards [visible_wave c visible i stage m (G v), visible_wave c visible i stage m v,
      fock_energy_bounded_wave (base c).F hf m (P i v),
      fock_energy_bounded_wave (base c).F hf m v] with k hPG hPV hGP hGV
    change completedSectors.wave m (G (P i v)) k =
      closingColourExpSymbol D 1 (freeTotal c.hbar k).1 • completedSectors.wave m (P i v) k at hGP
    change completedSectors.wave m (G v) k =
      closingColourExpSymbol D 1 (freeTotal c.hbar k).1 • completedSectors.wave m v k at hGV
    rw [hPG, hGP, hPV, hGV]
    split <;> simp
  let w (i : ℕ) := G (K n i (P i y)) - K n i (G (P i y))
  have hPair (i : ℕ) (hi : i ∈ I) :
      ‖⟪P i x, w i⟫_ℂ‖ ≤ κ * (‖P i x‖ * ‖P i (G y)‖) := by
    by_cases hl : lo ≤ c.mass * (10^5 * r i)
    · rw [hComm, ← mul_assoc]
      exact hK i hi hl (P i x) (P i y)
        (visibleProjection_finiteCount c visible i stage hx)
        (visibleProjection_finiteCount c visible i stage hy) (hBand i hxB) (hBand i hyB)
    · let C := Iic (c.mass * (10^5 * r i))
      have hC : MeasurableSet C := measurableSet_Iic
      have hCap : E.P C (P i y) = P i y := visible_energy_cap c visible i stage y
      have hDisjoint : B ∩ C = ∅ :=
        (Set.disjoint_left.mpr fun _ (hb : _ ∈ B) (hc : _ ∈ C) =>
          hl (hb.1.trans hc)).inter_eq
      have hZero : P i y = 0 := by
        calc
          P i y = (E.P B * E.P C) (P i y) := by
            rw [mul_apply_eq_comp, hCap, hBand i hyB]
          _ = 0 := by
            rw [← E.inter _ _ hB hC, hDisjoint]
            exact (lawZero E MeasurableSet.empty (P i y)).mp measure_empty
      rw [hComm i y, hZero]
      simp [w, hZero]
  have hApart : Pairwise fun i j => P i * P j = 0 := fun _ _ hij =>
    outerVisibleCarrierProjection_orthogonal completedSectors c visible stage hij
  have hProj (v : completedHilbert.E) : Real.sqrt (∑ i ∈ I, ‖P i v‖ ^ 2) ≤ ‖v‖ := by
    have hOrth : Pairwise fun i j => ⟪P i v, P j v⟫_ℂ = 0 := by
      intro i j hij
      rw [← ContinuousLinearMap.adjoint_inner_right, (hP i).isSelfAdjoint.adjoint_eq]
      change ⟪v, (P i * P j) v⟫_ℂ = 0
      simp only [hApart hij, zero_apply, inner_zero_right]
    let Q := ∑ i ∈ I, P i
    have hQ : IsStarProjection Q := disjointProjections_sum P hP hApart I
    have hContract : ‖Q v‖ ≤ ‖v‖ :=
      (Q.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (hQ.norm_le _))
    rw [← norm_sum_sq (fun i => P i v) I hOrth, ← sum_apply, Real.sqrt_sq (norm_nonneg _)]
    exact hContract
  have hSum : G (visibleSum c visible stage K I n y) - visibleSum c visible stage K I n (G y) =
      ∑ i ∈ I, P i (w i) := by
    simp only [visibleSum, sum_apply, mul_apply_eq_comp, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change G (P i (K n i (P i y))) - P i (K n i (P i (G y))) = P i (w i)
    dsimp only [w]
    rw [map_sub, hComm i y, hComm i (K n i (P i y))]
  calc
    _ = ‖∑ i ∈ I, ⟪P i x, w i⟫_ℂ‖ := by
      rw [hSum, inner_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← ContinuousLinearMap.adjoint_inner_left, (hP i).isSelfAdjoint.adjoint_eq]
    _ ≤ ∑ i ∈ I, κ * (‖P i x‖ * ‖P i (G y)‖) :=
      norm_sum_le_of_le _ hPair
    _ = κ * ∑ i ∈ I, ‖P i x‖ * ‖P i (G y)‖ := (Finset.mul_sum ..).symm
    _ ≤ κ * (Real.sqrt (∑ i ∈ I, ‖P i x‖ ^ 2) * Real.sqrt (∑ i ∈ I, ‖P i (G y)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt I _ _) hκ
    _ ≤ κ * (‖x‖ * ‖G y‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hProj x) (hProj (G y)) (Real.sqrt_nonneg _) (norm_nonneg _)) hκ
    _ = _ := (mul_assoc _ _ _).symm

end QG.Scalar.Fields
