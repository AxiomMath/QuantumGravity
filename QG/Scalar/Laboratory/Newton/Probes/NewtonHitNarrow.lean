import QG.Scalar.Laboratory.Newton.Probes.NewtonHitThreshold
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Operator-norm approximation of the physical narrow square by energy rays. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open private narrowSquare narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private spectralBounded_sum from QG.Scalar.Fields.Occupation.LocalizerSum
open private boundedSmul boundedSub bbSub from QG.Spectral.Continuous

set_option autoImplicit false

/-- The narrow square is an operator-norm limit of finite linear
combinations of closed lower energy rays. -/
theorem newton_hit_narrow_approx (c : Constants) (s : Schedule) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (a : Fin d → ℝ) (z : Fin d → ℂ),
      ‖(base c).F.energy.bounded (fun e => narrow c s j e * narrow c s j e) -
          ∑ i, z i • (base c).F.energy.P (Iic (a i))‖ < ε := by
  let E := (base c).F.energy
  let F (t : ℝ) : ℂ := narrowSquare c s j (-t)
  have hNarrow : Continuous (narrow c s j) :=
    Complex.ofRealCLM.continuous.comp (((s.support j).1 0).continuous.comp
      (continuous_id.div_const _))
  have hF : Continuous F := (hNarrow.comp continuous_neg).mul (hNarrow.comp continuous_neg)
  have hZero (t : ℝ) (ht : -t / c.mass ∉ Icc (r j / 2) (2 * r j)) : F t = 0 := by
    have hz : s.χ j (-t / c.mass) = 0 := by
      by_contra hn
      exact ht ((s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr hn)))
    simp [F, narrowSquare, narrow, hz]
  have hBot : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-(2 * r j) * c.mass - 1)] with t ht
    symm
    apply hZero
    intro hmem
    have hu := (div_le_iff₀ (mass_pos c)).mp hmem.2
    linarith only [ht, hu]
  have hTop : Tendsto F atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (-(r j / 2) * c.mass + 1)] with t ht
    symm
    apply hZero
    intro hmem
    have hl := (le_div_iff₀ (mass_pos c)).mp hmem.1
    linarith only [ht, hl]
  obtain ⟨d, a, z, hStep⟩ := newton_hit_threshold_step F hF hBot hTop (half_pos hε)
  let g (i : Fin d) : ℝ → ℂ := z i • ind (Iic (-a i))
  have hg (i : Fin d) : IsBoundedBorel (g i) :=
    bbSmul (z i) (indBB measurableSet_Iic)
  obtain ⟨hSum, hCalc⟩ := spectralBounded_sum E Finset.univ g hg
  have hRay (i : Fin d) : E.bounded (g i) = z i • E.P (Iic (-a i)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [boundedSmul E (z i) (indBB measurableSet_Iic) v, boundedInd E measurableSet_Iic]
    rfl
  have hPoint (e : ℝ) :
      ‖narrowSquare c s j e - (∑ i, g i) e‖ ≤ ε / 2 := by
    simpa only [F, neg_neg, Finset.sum_apply, g, Pi.smul_apply, ind, indicator_apply,
      mem_Iic, le_neg, Pi.one_apply, smul_eq_mul, mul_one, mul_zero, mul_ite] using hStep (-e)
  refine ⟨d, fun i => -a i, z, ?_⟩
  change ‖E.bounded (narrowSquare c s j) - ∑ i, z i • E.P (Iic (-a i))‖ < ε
  simp_rw [← hRay]
  rw [← hCalc]
  have hDiff : E.bounded (narrowSquare c s j - ∑ i, g i) =
      E.bounded (narrowSquare c s j) - E.bounded (∑ i, g i) :=
    ContinuousLinearMap.ext fun v => boundedSub E (narrowSquare_borel c s j) hSum v
  rw [← hDiff]
  exact (boundedNorm E (bbSub (narrowSquare_borel c s j) hSum) (half_pos hε).le hPoint).trans_lt
    (half_lt_self hε)

end QG.Scalar.Laboratory
