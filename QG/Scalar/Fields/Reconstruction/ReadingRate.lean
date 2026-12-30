import QG.Scalar.Geometry.Dirichlet.RateRealization
import QG.Scalar.Geometry.ForwardRates.VelocityInput
import QG.Canonical.StrongFields

/-! Bounded continuous rate representatives for spatial sampling. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal BoundedContinuousFunction Topology

namespace QG.Scalar.Fields
open QG.Geometry QG.ScalarModel QG.Approximation QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

private theorem rateTest_l6_bound (a : List Axis) (ha : a.length ≤ 1) (f : Test) :
    lpNorm (testDerivatives a f) 6 volume ≤ sobolevFactor * ‖includeRate f‖ := by
  let g := testDerivatives a f
  have hmem (i : Axis) : MemLp (partialD g i) 2 volume := by
    rw [← testD_apply]
    exact (testD i g).memLp 2 volume
  have hsob := (sobolev_l6_of_memLp (g.smooth 1) hmem (Or.inl (g.memLp 2 volume))).2
  have hder (i : Axis) : lpNorm (partialD g i) 2 volume ≤ ‖includeRate f‖ := by
    have hn : ‖scalarL2 (testD i g)‖ = lpNorm (testD i g) 2 volume := SchwartzMap.norm_toLp
    rw [← testD_apply, ← hn]
    change ‖scalarL2 (testDerivatives (i :: a) f)‖ ≤ _
    have h₂ : (i :: a).length ≤ 2 := by simp; omega
    rw [← rateDerivativeL2_test (i :: a) h₂ f]
    exact rateDerivativeL2_bound _ h₂ _
  have hs : ∑ i : Axis, lpNorm (partialD g i) 2 volume ≤ 3 * ‖includeRate f‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hder i)
  calc
    _ ≤ compactSobolevConstant * (3 * ‖includeRate f‖) :=
      hsob.trans (mul_le_mul_of_nonneg_left hs compactSobolevConstant_nonneg)
    _ = _ := by rw [sobolevFactor]; ring

private theorem lpNorm_ball_four_le {f : Function3} (hf : MemLp f 6 volume) (x : Space3) :
    lpNorm f 4 (volume.restrict (ball x 1)) ≤
      (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal * lpNorm f 6 volume := by
  let μ := volume.restrict (ball x 1)
  have hμ : μ univ = volume (ball (0 : Space3) 1) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_center]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 4) (q := 6) (μ := μ)
    (by norm_num) hf.aestronglyMeasurable.restrict
  have he : eLpNorm f 4 μ ≤ eLpNorm f 6 volume * volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ) := by
    simp only [hμ, ENNReal.toReal_ofNat, show 1 / (4 : ℝ) - 1 / 6 = 1 / 12 by norm_num] at h
    refine h.trans ?_
    gcongr
    exact Measure.restrict_le_self
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne) he

private abbrev rateTestBCF : Test →L[ℝ] (Space3 →ᵇ ℝ) :=
  SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℝ

private theorem rateTestBCF_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Test, ‖rateTestBCF f‖ ≤ C * ‖includeRate f‖ := by
  obtain ⟨M, hM, hMorrey⟩ := exists_morrey_ball_constant
  let V := (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : 0 ≤ sobolevFactor := mul_nonneg (by norm_num) compactSobolevConstant_nonneg
  refine ⟨M * (4 * V * sobolevFactor), by positivity, fun f =>
    BoundedContinuousFunction.norm_le_of_nonempty.mpr ?_⟩
  intro x
  let D := V * (sobolevFactor * ‖includeRate f‖)
  change ‖f x‖ ≤ _
  have hm := hMorrey f (f.smooth 1) x 1 zero_lt_one
  simp only [Real.one_rpow, one_mul, toReal_eLpNorm] at hm
  have hF : lpNorm f 4 (volume.restrict (ball x 1)) ≤ D :=
    (lpNorm_ball_four_le (f.memLp 6 volume) x).trans
      (mul_le_mul_of_nonneg_left (rateTest_l6_bound [] (by simp) f) hV)
  have hD (i : Axis) : lpNorm (partialD f i) 4 (volume.restrict (ball x 1)) ≤ D := by
    rw [← testD_apply]
    exact (lpNorm_ball_four_le ((testD i f).memLp 6 volume) x).trans
      (mul_le_mul_of_nonneg_left (rateTest_l6_bound [i] (by simp) f) hV)
  have hs : (∑ i : Axis, lpNorm (partialD f i) 4 (volume.restrict (ball x 1))) ≤ 3 * D := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
  calc
    _ ≤ M * (D + 3 * D) := hm.trans (mul_le_mul_of_nonneg_left (add_le_add hF hs) hM.le)
    _ = _ := by dsimp only [D]; ring

/-- The rate completion has a bounded continuous representative, with the
supremum norm controlled by the unweighted rate norm. -/
def rateBCF : Rate →L[ℝ] (Space3 →ᵇ ℝ) :=
  rateTestBCF.toLinearMap.extendOfNorm includeRate.toLinearMap

theorem norm_rateBCF_apply_le (u : Rate) (x : Space3) :
    ‖rateBCF u x‖ ≤ ‖rateBCF‖ * ‖u‖ :=
  (BoundedContinuousFunction.norm_coe_le_norm (rateBCF u) x).trans (rateBCF.le_opNorm u)

theorem rateBCF_test (f : Test) : ⇑(rateBCF (includeRate f)) = ⇑f := by
  obtain ⟨C, _, hC⟩ := rateTestBCF_bound
  have he : rateBCF (includeRate f) = rateTestBCF f :=
    LinearMap.extendOfNorm_eq dense_rate ⟨C, hC⟩ f
  rw [he]
  rfl

/-- The continuous representative agrees with the original zeroth rate slot
for Lebesgue-almost every point. -/
theorem rateBCF_ae (u : Rate) : ⇑(rateBCF u) =ᵐ[volume] ⇑(rateValue u) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_rate u)
  choose f hf using hv
  have htest : Tendsto (fun n => includeRate (f n)) atTop (𝓝 u) := by
    simpa only [hf] using hlim
  have hB := rateBCF.continuous.continuousAt.tendsto.comp htest
  have hL := tendstoInMeasure_of_tendsto_Lp (rateValue.continuous.continuousAt.tendsto.comp htest)
  obtain ⟨n, hn, hN⟩ := hL.exists_seq_tendsto_ae
  have he : ∀ j : ℕ, ⇑(rateValue (includeRate (f (n j)))) =ᵐ[volume]
      ⇑(rateBCF (includeRate (f (n j)))) := fun j => by
    rw [rateBCF_test]
    exact rateValue_test _
  filter_upwards [hN, ae_all_iff.mpr he] with x hx hxe
  have hpoint := (BoundedContinuousFunction.evalCLM ℝ x).continuous.continuousAt.tendsto.comp
    (hB.comp hn.tendsto_atTop)
  exact tendsto_nhds_unique hpoint (hx.congr' (Eventually.of_forall hxe))

/-- For a smooth physical input the completed velocity slot gives the actual
velocity at every sampling point, including for the scalar component. -/
theorem rateBCF_velocityInput (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) (x : Space3) :
    rateBCF (velocityInput i (coordinates 2 y)) x = velocity y i x := by
  have h := (rateBCF_ae (velocityInput i (coordinates 2 y))).trans (velocityInput_ae i [] (by simp) hy)
  exact congrFun (Measure.eq_of_ae_eq h (rateBCF _).continuous
    (QG.Canonical.Energy.velocity_smooth hy i).continuous) x

end QG.Scalar.Fields
