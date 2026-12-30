import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountTransfer
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalAverage

/-! The physical energy bins stay banded after both ordered averages. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

private def countEnergyBin (σ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) * σ) (((j : ℝ) + 1) * σ)

private theorem countEnergyBin_separation {σ : ℝ} (hσ : 0 < σ) {B i j : ℕ}
    (hfar : i + B < j ∨ j + B < i) {x y : ℝ}
    (hx : x ∈ countEnergyBin σ i) (hy : y ∈ countEnergyBin σ j) :
    (B : ℝ) * σ < |x-y| := by
  rcases hfar with h | h
  · have h' : (i : ℝ) + B + 1 ≤ j := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_right h' hσ.le
    have hxy : (B : ℝ) * σ < y-x := by
      rcases hx with ⟨_, hx⟩
      rcases hy with ⟨hy, _⟩
      nlinarith only [h'', hx, hy]
    have hpos : 0 ≤ y-x := (mul_nonneg (Nat.cast_nonneg B) hσ.le).trans hxy.le
    rwa [abs_sub_comm, abs_of_nonneg hpos]
  · have h' : (j : ℝ) + B + 1 ≤ i := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_right h' hσ.le
    have hxy : (B : ℝ) * σ < x-y := by
      rcases hx with ⟨hx, _⟩
      rcases hy with ⟨_, hy⟩
      nlinarith only [h'', hx, hy]
    have hpos : 0 ≤ x-y := (mul_nonneg (Nat.cast_nonneg B) hσ.le).trans hxy.le
    rwa [abs_of_nonneg hpos]

/-- Every nonzero energy block of the two ordered averages has bin indices
within the same fixed transfer neighbourhood. `B * σ` dominates the
Fourier support radius multiplied by the physical averaging width. -/
theorem relativeEntry_countOrderedAverages_energyBins {H : Hilbert}
    (S : Sectors H) (hbar : ℝ) {σ w R : ℝ} (hσ : 0 < σ) (hw : 0 < w)
    (sWidth : ℝ) (T : Op H) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hFourier : ∀ d : ℝ, R < |d| → (∫ t, ψ t * wave t d) = 0)
    {B i j : ℕ} (hB : R*w ≤ (B : ℝ)*σ) (hfar : i+B < j ∨ j+B < i) :
    let E := (S.fock hbar).energy
    let SumSq := (relativeEntry_countSquareEnergy hbar).spectral S
    (E.P (countEnergyBin σ i)).comp ((relativeEntry_countOrderedAverages E SumSq w sWidth T hψ).comp
      (E.P (countEnergyBin σ j))) = 0 := by
  intro E SumSq
  let p := countEnergyBin σ i
  let q := countEnergyBin σ j
  have hp : MeasurableSet p := measurableSet_Ico
  have hq : MeasurableSet q := measurableSet_Ico
  have hzero := relativeEntry_countAverage_transfer E w T hψ hp hq (fun x hx y hy => by
    apply hFourier
    rw [abs_div, abs_of_pos hw, lt_div_iff₀ hw]
    exact hB.trans_lt (countEnergyBin_separation hσ hfar hx hy))
  change (E.P p).comp ((relativeEntry_countOrderedAverages E SumSq w sWidth T hψ).comp (E.P q)) = 0
  rw [relativeEntry_countOrderedAverages,
    relativeEntry_countAverage_compression _ _ _ _ _ hψ
      (relativeEntry_countEnergySquare_commutes S hp) (relativeEntry_countEnergySquare_commutes S hq),
    hzero, relativeEntry_countAverage_zero]

end QG.Scalar.Fields
