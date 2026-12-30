import QG.Scalar.Fields.Returns.Gap.RareReturnGapSecondInsertion
import Mathlib.Data.Nat.Sqrt

/-! Finite same-schedule sums of the ordered mixed second insertion. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private SplitPlane splitMeasure incidentMeasure splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private nextIncident_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapSecondInsertion

/-- The construction colours the dyadic exponent by the parity of the square block `m² ≤ d
< (m+1)²` to which that exponent belongs. -/
def rareReturn_gapColour (D : RareGapCut) (n : ℕ) : ℕ := Nat.sqrt (n + D.first) % 2

private def colourPrefix (D : RareGapCut) (colour N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => rareReturn_gapColour D n = colour)

private theorem colourPrefix_card (D : RareGapCut) (colour N : ℕ) :
    (colourPrefix D colour N).card ≤ N := by
  simpa only [colourPrefix, Finset.card_range] using Finset.card_filter_le (Finset.range N)
    (fun n => rareReturn_gapColour D n = colour)

/-- A pair of nonintersecting physical windows makes the ordered two-block
output zero on the specified laboratory annulus. -/
theorem rareReturn_gapMixedTwoBlock_zero_outside {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (i j l m : Axis) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (f : Lp ℂ 2 (incidentMeasure ν)) (hAnn : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → r/L ≤ ‖x.1‖)
    (hOutside : ¬ (cutDyad D.first a < L/r ∧
      cutDyad D.first b < 4 * cutDyad D.first a * gapStageWidth D (cutDyad D.first a))) :
    rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f = 0 := by
  apply Lp.ext
  let Q := splitIncident_quasiPreserving (incidentMeasure ν)
  have hP := (splitIncident_quasiPreserving ν).comp
    ((nextIncident_preserving ν).quasiMeasurePreserving.comp Q)
  filter_upwards [rareReturn_gapMixedTwoBlock_ae ν c cut D a b i j l m f,
    hP.ae hAnn, Lp.coeFn_zero ℂ 2 (splitMeasure (incidentMeasure ν))] with z hz hinc h0
  let x : SplitPlane := (z.2.1, z.1.1 + z.1.2)
  let y : SplitPlane := z.1
  let q : Space3 × Y := (x.1 + x.2, z.2.2)
  change _ = rareReturn_gapMixedCoefficient c cut D b l m y *
    (rareReturn_gapMixedCoefficient c cut D a i j x * f q) at hz
  change f q ≠ 0 → r/L ≤ ‖q.1‖ at hinc
  rw [h0, hz, Pi.zero_apply]
  by_contra hp
  obtain ⟨hMy, hprod⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hMx, hq⟩ := mul_ne_zero_iff.mp hprod
  have hx : rareReturn_gapShell cut D a x ≠ 0 := by
    intro h; exact hMx (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
  have hy : rareReturn_gapShell cut D b y ≠ 0 := by
    intro h; exact hMy (by simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, h])
  have hX := (rareReturn_gapShell_support cut D a x hx).2.2.1 2
  have hshape : ‖q.1‖ < (cutDyad D.first a)⁻¹ := by
    have hh : planeTriple x 2 = -(x.1+x.2) := by change -x.1-x.2 = _; abel
    simpa only [hh, norm_neg, q] using hX.2
  have ht := (hinc hq).trans_lt hshape
  rw [inv_eq_one_div, div_lt_div_iff₀ hL (cutDyad_pos _ _)] at ht
  have hm : ‖planeTriple x 1‖ = ‖planeTriple y 2‖ := by
    change ‖y.1+y.2‖ = ‖-y.1-y.2‖
    rw [show -y.1-y.2 = -(y.1+y.2) by abel, norm_neg]
  apply hOutside
  refine ⟨(lt_div_iff₀ hr).mpr ?_, (rareReturn_gapShell_overlap cut D a b x y 1 2 hx hy hm).2⟩
  simpa only [mul_one, mul_comm] using ht

/-- First insert colour `first`, then insert colour `second` on the scalar daughter. Both
finite prefixes refer to the original dyadic schedule. -/
def rareReturn_gapMixedColourSum {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (first second N₁ N₂ : ℕ) (i j l m : Axis)
    (f : Lp ℂ 2 (incidentMeasure ν)) : Lp ℂ 2 (splitMeasure (incidentMeasure ν)) :=
  ∑ a ∈ colourPrefix D first N₁, ∑ b ∈ colourPrefix D second N₂,
    rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f

/-- The physical windows make the colour sum independent of both larger
prefixes, with the same order of the two insertions. -/
theorem rareReturn_gapMixedColourSum_stable {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SigmaFinite ν] (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (first second N₁ N₂ M₁ M₂ : ℕ) (i j l m : Axis) {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hN₁ : N₁ ≤ M₁) (hN₂ : N₂ ≤ M₂)
    (h₁ : L/r ≤ cutDyad D.first N₁)
    (h₂ : ∀ a < N₁, cutDyad D.first a < L/r →
      4 * cutDyad D.first a * gapStageWidth D (cutDyad D.first a) ≤ cutDyad D.first N₂)
    (f : Lp ℂ 2 (incidentMeasure ν)) (hAnn : ∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → r/L ≤ ‖x.1‖) :
    rareReturn_gapMixedColourSum ν c cut D first second N₁ N₂ i j l m f =
      rareReturn_gapMixedColourSum ν c cut D first second M₁ M₂ i j l m f := by
  have hsubset (colour : ℕ) {N M : ℕ} (h : N ≤ M) : colourPrefix D colour N ⊆ colourPrefix D colour M :=
    Finset.filter_subset_filter _ (Finset.range_mono h)
  have hindex (colour : ℕ) {N M a : ℕ} (ha : a ∈ colourPrefix D colour M)
      (hn : a ∉ colourPrefix D colour N) : N ≤ a := by
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge h), (Finset.mem_filter.mp ha).2⟩)
  have hdyad {N M : ℕ} (h : N ≤ M) : cutDyad D.first N ≤ cutDyad D.first M :=
    pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h _)
  unfold rareReturn_gapMixedColourSum
  calc
    _ = ∑ a ∈ colourPrefix D first N₁, ∑ b ∈ colourPrefix D second M₂,
        rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_subset (hsubset second hN₂)
      intro b hb hb'
      apply rareReturn_gapMixedTwoBlock_zero_outside ν c cut D a b i j l m hL hr f hAnn
      exact fun hwin => not_lt_of_ge ((h₂ a (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) hwin.1).trans
        (hdyad (hindex second hb hb'))) hwin.2
    _ = _ := by
      apply Finset.sum_subset (hsubset first hN₁)
      intro a ha ha'
      apply Finset.sum_eq_zero
      intro b _
      apply rareReturn_gapMixedTwoBlock_zero_outside ν c cut D a b i j l m hL hr f hAnn
      exact fun hwin => not_lt_of_ge (h₁.trans (hdyad (hindex first ha ha'))) hwin.1

/-- Quantitative norm after both ordered shell sums, with a common width
bound on the two physical prefixes. The count costs are their literal
dyad counts and the bound is uniform in the chosen colours. -/
theorem rareReturn_gapMixedColourSum_norm (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
      (cut : ShearCut) (D : RareGapCut) (first second N₁ N₂ : ℕ) (i j l m : Axis)
      {L R W : ℝ}, 0 < L → 0 < R → 0 ≤ W →
      (∀ a < max N₁ N₂, gapStageWidth D (cutDyad D.first a) ≤ W) →
      ∀ f : Lp ℂ 2 (incidentMeasure ν),
      (∀ᵐ x ∂incidentMeasure ν, f x ≠ 0 → ‖x.1‖ ≤ R/L) →
      ‖rareReturn_gapMixedColourSum ν c cut D first second N₁ N₂ i j l m f‖ ≤
        (N₁ : ℝ) * (N₂ : ℝ) * C * R^2 * W^8 / L^2 * ‖f‖ := by
  obtain ⟨C, hC, hB⟩ := rareReturn_gapMixedTwoBlock_annular c
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro Y _ ν _ cut D first second N₁ N₂ i j l m L R W hL hR hW hWidth f hAnn
  let P := Real.sqrt C * R^2 * W^8 / L^2 * ‖f‖
  have hP : 0 ≤ P := by positivity
  have hB' (a b : ℕ) (ha : a ∈ colourPrefix D first N₁) (hb : b ∈ colourPrefix D second N₂) :
      ‖rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f‖ ≤ P := by
    let w := gapStageWidth D (cutDyad D.first a)
    let v := gapStageWidth D (cutDyad D.first b)
    have hw : w ≤ W := hWidth a ((Finset.mem_range.mp (Finset.mem_filter.mp ha).1).trans_le (le_max_left _ _))
    have hv : v ≤ W := hWidth b ((Finset.mem_range.mp (Finset.mem_filter.mp hb).1).trans_le (le_max_right _ _))
    have hw₀ : 0 ≤ w := (gapWidth_pos D (cutDyad D.first a)).le
    have hv₀ : 0 ≤ v := (gapWidth_pos D (cutDyad D.first b)).le
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hP
    calc
      _ ≤ C * R^4 * w^9 * v^7 / L^4 * ‖f‖^2 := hB ν cut D a b i j l m hL hR f hAnn
      _ ≤ C * R^4 * W^9 * W^7 / L^4 * ‖f‖^2 := by gcongr
      _ = P ^ 2 := by dsimp only [P]; rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hC]; ring
  calc
    _ ≤ ∑ a ∈ colourPrefix D first N₁, ∑ b ∈ colourPrefix D second N₂,
        ‖rareReturn_gapMixedTwoBlock ν c cut D a b i j l m f‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _a ∈ colourPrefix D first N₁, ∑ _b ∈ colourPrefix D second N₂, P :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hB' a b ha hb
    _ = ((colourPrefix D first N₁).card : ℝ) * ((colourPrefix D second N₂).card : ℝ) * P := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (N₁ : ℝ) * (N₂ : ℝ) * P := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (Nat.cast_le.mpr (colourPrefix_card D first N₁)) (Nat.cast_le.mpr (colourPrefix_card D second N₂))
        (by positivity) (by positivity)) hP
    _ = _ := by dsimp only [P]; ring

end QG.Scalar.Fields
