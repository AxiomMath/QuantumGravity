import QG.Scalar.Scattering.Trees.Expansion.FastTreeOperator
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! Measurability, fixed-cutoff majorants, and parent screens for both physical vertices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos gapShell_contract from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private ballMajorant ballMajorant_mem from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private screenCoordinate_conj screenCoordinate_symmetric from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection
open private tensorScreen_finset_sum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen

private theorem fastTreeRegular_gapShell_bound (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (x y d : Component) :
    ∃ M : Space3 → ℝ, MemLp M 2 volume ∧ ∀ z,
      ‖(rareReturn_gapShell cut D n z : ℂ) * fastTreeGap c x y d z‖ ≤ M z.1 := by
  let t := cutDyad D.first n
  let w := gapStageWidth D t
  let δ := (4 * t * w)⁻¹
  let R := t⁻¹
  have ht : 0 < t := cutDyad_pos D.first n
  have hw : 0 < w := gapWidth_pos D t
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hR : 0 < R := inv_pos.mpr ht
  obtain ⟨B, hB, hPrice⟩ := fastTreeGap_port c hδ hR
  let C := B * fastTreeCost false δ
  have hC : 0 ≤ C := mul_nonneg hB (fastTreeCost_nonneg false hδ)
  refine ⟨ballMajorant C R, ballMajorant_mem C R, fun z => ?_⟩
  by_cases hz : rareReturn_gapShell cut D n z = 0
  · rw [hz, Complex.ofReal_zero, zero_mul, norm_zero, ballMajorant]
    exact Set.indicator_nonneg (fun _ _ => hC) _
  obtain ⟨_, _, hLeg, _⟩ := rareReturn_gapShell_support cut D n z hz
  have hParent : planeTriple z 2 = -(z.1 + z.2) := by
    change -z.1 - z.2 = _
    abel
  have hLower : δ ≤ ‖z.1 + z.2‖ := by
    simpa only [hParent, norm_neg] using (hLeg 2).1.le
  have hUpper : ‖z.1 + z.2‖ ≤ R := by
    simpa only [hParent, norm_neg] using (hLeg 2).2.le
  have hPort : FastTreePort δ R δ false x y z := by
    refine ⟨hδ, ?_, ?_, by simp, by simp⟩
    · rw [min_self, rareReturn_splitLeastLeg]
      exact le_min (hLeg 0).1.le (le_min (hLeg 1).1.le hLower)
    · have hMax : rareReturn_splitGreatestLeg z ≤ R :=
        max_le (hLeg 0).2.le (max_le (hLeg 1).2.le hUpper)
      exact hMax.trans (by linarith)
  have hBall : z.1 ∈ Metric.ball (0 : Space3) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hLeg 0).2
  have hCut := gapShell_contract cut D n z
  rw [ballMajorant, indicator_of_mem hBall, norm_mul, Complex.norm_real, Real.norm_of_nonneg hCut.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hCut.2).trans (hPrice hPort d)

private theorem fastTreeRegular_parent_sum {ι : Type} [Fintype ι] (p : Space3)
    (C : ℂ) (f : ι → ℂ) (a : ι → Component) :
    Screen p (fun d => conj (C * ∑ s, f s * screenCoordinate d p (a s))) := by
  let F (s : ι) : Fibre := conj (f s) • screenCoordinate (a s) p
  have h := screen_smul (conj C) (tensorScreen_finset_sum p Finset.univ F fun s _ =>
    screen_smul _ (screenCoordinate_screen (a s) p))
  convert h using 1
  funext d
  simp only [map_sum, map_mul, screenCoordinate_conj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F]
  apply congrArg (fun t : ℂ => conj C * t)
  exact Finset.sum_congr rfl fun s _ => by rw [screenCoordinate_symmetric d (a s) p]

/-- Each physical vertex has a square-integrable majorant in the first daughter momentum at fixed cutoff. -/
theorem FastTreeVertex.regular (V : FastTreeVertex) (c : Constants) (A : Shear c)
    (D : RareGapCut) (j : ℕ) : FastTreeRegular (V.kernel c A.cut D j) := by
  cases V with
  | shear =>
    refine ⟨fun x y d => ?_, fun x y d => ?_, fun x y => ?_⟩
    · exact (((rareShearFilter_measurable A.cut ((1 : ℝ)⁻¹)).complex_ofReal).mul
        (fastTreeShear_measurable c x y d)).aemeasurable
    · obtain ⟨B, _, hB⟩ := fastTreeShear_shell c A
      refine ⟨fun p => B * shellMajorant A.cut.first p,
        (shellMajorant_mem A.cut.first).const_mul B, ae_of_all _ fun z => ?_⟩
      simpa only [FastTreeVertex.kernel, FastTreeVertex.value, rareShearFilter, inv_one, one_smul]
        using hB x y d z
    · refine ae_of_all _ fun z => ?_
      simpa only [FastTreeVertex.kernel, FastTreeVertex.value, fastTreeShear, mul_assoc] using
        fastTreeRegular_parent_sum (z.1 + z.2)
          ((rareShearFilter A.cut ((1 : ℝ)⁻¹) z : ℂ) * (6 / ((c.hbar : ℂ) * Real.sqrt 2)))
          (fun s : Spins 3 => fastTreeWhite c s z * screenCoordinate x z.1 (s 0) *
            screenCoordinate y z.2 (s 1)) (fun s => s 2)
  | gap I =>
    refine ⟨fun x y d => ?_, fun x y d => ?_, fun x y => ?_⟩
    · exact ((fastTreeFilter_measurable A.cut D (I j) 1).complex_ofReal.aemeasurable).mul
        (fastTreeGap_measurable c x y d)
    · choose M hM hPrice using fun n => fastTreeRegular_gapShell_bound c A.cut D n x y d
      refine ⟨fun p => ∑ n ∈ I j, M n p, memLp_finsetSum (I j) (fun n _ => hM n),
        ae_of_all _ fun z => ?_⟩
      simp only [FastTreeVertex.kernel, FastTreeVertex.value, fastTreeFilter, one_smul,
        Complex.ofReal_sum, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hPrice n z)
    · refine ae_of_all _ fun z => ?_
      simpa only [FastTreeVertex.kernel, FastTreeVertex.value, fastTreeGap, mul_assoc] using
        fastTreeRegular_parent_sum (z.1 + z.2)
          ((fastTreeFilter A.cut D (I j) 1 z : ℂ) * (c.hbar : ℂ)⁻¹)
          (fun t : Component => relativeEntry_wickShell_physicalVertex c x y t (wickVertexPlane z) /
            (rareSplitGap z : ℂ)) (fun t => t)

end QG.Scalar.Scattering
