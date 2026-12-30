import QG.Scalar.Fields.Returns.Gap.RareReturnGapCompression

/-! A common physical block estimate for vertices satisfying the pointwise splitting bound.
-/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth rareSplitGap_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos gapShell_contract gapShell_measurable from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private ballMajorant ballMajorant_mem ballMajorant_sq from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator

def rareReturn_splitLeastLeg (z : SplitPlane) : ℝ := min ‖z.1‖ (min ‖z.2‖ ‖z.1+z.2‖)
def rareReturn_splitGreatestLeg (z : SplitPlane) : ℝ := max ‖z.1‖ (max ‖z.2‖ ‖z.1+z.2‖)

/-- The coefficient in the unit-strength rotation of a fixed vertex
component `V = Vsplit / ħ` after the laboratory gap cut and division by the frequency gap. -/
def rareReturn_gapVertexCoefficient (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (V : SplitPlane → ℂ) (z : SplitPlane) : ℂ :=
  (rareReturn_gapShell cut D n z / rareSplitGap z : ℝ) * V z

private def vertexEnvelope (C t w : ℝ) : ℝ :=
  let a := (4*t*w)⁻¹
  C * t⁻¹ / (Real.sqrt a * a)

private theorem gapVertexCoefficient_bound (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    {V : SplitPlane → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z)) (z : SplitPlane) :
    let t := cutDyad D.first n
    let w := gapStageWidth D t
    ‖rareReturn_gapVertexCoefficient cut D n V z‖ ≤ ballMajorant (vertexEnvelope C t w) t⁻¹ z.1 := by
  intro t w
  have ht : 0 < t := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos _ _
  let a := (4*t*w)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  by_cases hz : rareReturn_gapShell cut D n z = 0
  · simp only [rareReturn_gapVertexCoefficient, hz, zero_div, Complex.ofReal_zero, zero_mul, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by dsimp [vertexEnvelope]; positivity) _
  obtain ⟨_, _, hlegs, hgap⟩ := rareReturn_gapShell_support cut D n z hz
  have hthird : a < ‖z.1+z.2‖ ∧ ‖z.1+z.2‖ < t⁻¹ := by
    have he : planeTriple z 2 = -(z.1 + z.2) := by change -z.1-z.2 = _; abel
    simpa only [he, norm_neg] using hlegs 2
  have hmin : a ≤ rareReturn_splitLeastLeg z := le_min (hlegs 0).1.le (le_min (hlegs 1).1.le hthird.1.le)
  have hmax : rareReturn_splitGreatestLeg z ≤ t⁻¹ := max_le (hlegs 0).2.le (max_le (hlegs 1).2.le hthird.2.le)
  have hgap' := ha.trans hgap
  have hM := gapShell_contract cut D n z
  have hB : z.1 ∈ Metric.ball (0 : Space3) t⁻¹ := mem_ball_zero_iff.mpr (hlegs 0).2
  have hV' : ‖V z‖ ≤ C * t⁻¹ / Real.sqrt a :=
    (hV z hz).trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hmax hC) (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hmin))
  rw [rareReturn_gapVertexCoefficient, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg hM.1 hgap'.le)]
  change _ ≤ (Metric.ball (0 : Space3) t⁻¹).indicator (fun _ => vertexEnvelope C t w) z.1
  rw [Set.indicator_of_mem hB]
  calc
    _ ≤ (1/a) * (C*t⁻¹ / Real.sqrt a) := by
      have hquot : rareReturn_gapShell cut D n z / rareSplitGap z ≤ 1/a :=
        div_le_div₀ zero_le_one hM.2 ha hgap.le
      exact mul_le_mul hquot hV' (norm_nonneg _) (by positivity)
    _ = _ := by
      change (1/a) * (C*t⁻¹ / Real.sqrt a) = C*t⁻¹ / (Real.sqrt a * a)
      simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
      ring

/-- The ordered upward block of a measurable splitting component obeying
`|V| ≤ C max(|k|,|p|,|k+p|) / √min(|k|,|p|,|k+p|)`. The bound
is only needed on the nonzero shell of the original cutoff. -/
def rareReturn_gapVertexBlock {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (V : SplitPlane → ℂ) (hVmeas : Measurable V)
    (C : ℝ) (hC : 0 ≤ C) (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z)) :
    Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν) := by
  let t := cutDyad D.first n
  let w := gapStageWidth D t
  have hm : Measurable (rareReturn_gapVertexCoefficient cut D n V) :=
    ((gapShell_measurable cut D n).div rareSplitGap_continuous.measurable).complex_ofReal.mul hVmeas
  refine rareReturn_splitBlock ν (hm.comp measurable_fst) (ballMajorant_mem (vertexEnvelope C t w) t⁻¹)
    (fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (gapVertexCoefficient_bound cut D n hC hV z.1).trans (le_abs_self _)

theorem rareReturn_gapVertexBlock_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (V : SplitPlane → ℂ) (hVmeas : Measurable V)
    (C : ℝ) (hC : 0 ≤ C) (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z))
    (f : Lp ℂ 2 (incidentMeasure ν)) :
    rareReturn_gapVertexBlock ν cut D n V hVmeas C hC hV f =ᵐ[splitMeasure ν]
      fun z => rareReturn_gapVertexCoefficient cut D n V z.1 * f (z.1.1 + z.1.2, z.2) := by
  unfold rareReturn_gapVertexBlock
  exact rareReturn_splitBlock_ae ν _ _ _ f

/-- Squared upward and adjoint block norms for any fixed vertex component satisfying the
pointwise bound, with arbitrary sigma-finite spectators. -/
theorem rareReturn_gapVertexBlock_norm {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (V : SplitPlane → ℂ) (hVmeas : Measurable V)
    (C : ℝ) (hC : 0 ≤ C) (hV : ∀ z, rareReturn_gapShell cut D n z ≠ 0 →
      ‖V z‖ ≤ C * rareReturn_splitGreatestLeg z / Real.sqrt (rareReturn_splitLeastLeg z)) :
    let t := cutDyad D.first n
    let w := gapStageWidth D t
    let B := rareReturn_gapVertexBlock ν cut D n V hVmeas C hC hV
    let price := (4 * Real.pi / 3) * C^2 * 4^3 * w^3 / t^2
    ‖B‖^2 ≤ price ∧ ‖B.adjoint‖^2 ≤ price := by
  intro t w B price
  have ht : 0 < t := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos _ _
  let a := (4 * t * w)⁻¹
  let M := ballMajorant (vertexEnvelope C t w) t⁻¹
  have hB : ‖B‖ ≤ Real.sqrt (∫ k, ‖M k‖^2) := by
    dsimp only [B, M, rareReturn_gapVertexBlock]
    exact rareReturn_splitBlock_norm ν _ _ _
  have hm : 0 ≤ ∫ k, ‖M k‖^2 := integral_nonneg fun _ => sq_nonneg _
  have hmass : (∫ k, ‖M k‖^2) = price := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [ballMajorant_sq _ (inv_nonneg.mpr ht.le)]
    change (C * t⁻¹ / (Real.sqrt a * a))^2 * ((4 * Real.pi / 3) * t⁻¹^3) = price
    rw [div_pow, mul_pow (Real.sqrt a), Real.sq_sqrt (by dsimp [a]; positivity)]
    dsimp only [a, price]
    field_simp [ht.ne', hw.ne']
  have hsq := pow_le_pow_left₀ (norm_nonneg B) hB 2
  rw [Real.sq_sqrt hm, hmass] at hsq
  have hadj : ‖B.adjoint‖ = ‖B‖ := LinearIsometryEquiv.norm_map _ _
  exact ⟨hsq, by rw [hadj]; exact hsq⟩

end QG.Scalar.Fields
