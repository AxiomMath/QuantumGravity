import QG.Canonical.BlackHoles.RelayBank
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
import QG.Scalar.BlackHoles.Records.OpticalTransport.RouteMeanRegularity
import QG.Recognition.TimeAverage

/-! Norm and time continuity of the actual radial belt correction. -/

noncomputable section
open scoped Classical InnerProductSpace Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven MeasureTheory Filter Recognition
open QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {F : Barrier} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {H : ScalarModel.Null.Harmonics} {δ : ℝ}

private def opticalPhase (L : Route t) (q : ℝ) : Op (Dits L.light.n) :=
  L.light.Z.bounded (forward 1 q)

private theorem opticalPhase_norm (L : Route t) (q : ℝ) : ‖opticalPhase L q‖ ≤ 1 :=
  boundedNorm _ (forwardBB _ _) zero_le_one fun e => (forwardNorm _ _ e).le

private theorem opticalPhase_apply_continuous (L : Route t) (v : (Dits L.light.n).E) :
    Continuous (fun q => opticalPhase L q v) := by
  let S := L.light.Z
  let := S.finite v
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto (fun s : ℝ => S.bounded (forward 1 s) v) (𝓝 q)
    (𝓝 (S.bounded (forward 1 q) v))
  simp_rw [boundedEval _ (forwardBB _ _)]
  apply ((fromSpectral S).repr v).iso.continuous.tendsto _ |>.comp
  refine sqDominated (μ := S.law v) (fun s => bbLp _ (forwardBB 1 s)) (bbLp _ (forwardBB 1 q))
    (integrable_const (4 : ℝ)) ?_ ?_
  · refine Eventually.of_forall fun s => ae_of_all _ fun e => ?_
    have h := norm_sub_le (forward 1 s e) (forward 1 q e)
    rw [forwardNorm, forwardNorm] at h
    nlinarith [norm_nonneg (forward 1 s e - forward 1 q e)]
  · exact ae_of_all _ fun e =>
      (show Continuous (fun s : ℝ => forward 1 s e) by unfold forward; fun_prop).tendsto q

private theorem opticalPhase_continuous (L : Route t) : Continuous (opticalPhase L) := by
  let b := EuclideanSpace.basisFun (Fin L.light.n) ℂ
  have heq (q : ℝ) : opticalPhase L q =
      ∑ j : Fin L.light.n, (innerSL ℂ (b j)).smulRight (opticalPhase L q (b j)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    simp_rw [← (opticalPhase L q).map_smul]
    rw [← map_sum, b.sum_repr']
  rw [funext heq]
  exact continuous_finsetSum _ fun j _ =>
    (ContinuousLinearMap.smulRightL ℂ _ _ (innerSL ℂ (b j))).continuous.comp
      (opticalPhase_apply_continuous L (b j))

theorem beltGenerator_formula (B : Belt x H L δ) (q : ℝ) :
    B.generator q =
      opticalPhase L (L.m q) * L.light.H * (opticalPhase L (L.m q)).adjoint +
        deriv L.m q • opticsTransport L.light - L.light.H := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, hw, h⟩ := B.correction q v
  change B.generator q v =
    opticalPhase L (L.m q) (L.light.H ((opticalPhase L (L.m q)).adjoint v)) +
      deriv L.m q • opticsTransport L.light v - L.light.H v
  rwa [QG.Spectral.graphUnique (opticsTransport_graph L.light v) hw]

theorem beltGenerator_norm_le (B : Belt x H L δ) (hR : 0 < R) (q : ℝ) :
    ‖B.generator q‖ ≤ (6 + 30 * ‖deriv L.m q‖) * bandwidth R := by
  let U := opticalPhase L (L.m q)
  have hU : ‖U‖ ≤ 1 := opticalPhase_norm L _
  have hUA : ‖U.adjoint‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hU
  have hconj : ‖U * L.light.H * U.adjoint‖ ≤ ‖L.light.H‖ := by
    calc
      _ ≤ ‖U * L.light.H‖ * ‖U.adjoint‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖L.light.H‖) * ‖U.adjoint‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖L.light.H‖) * 1 := by gcongr
      _ = _ := by simp
  rw [beltGenerator_formula]
  change ‖U * L.light.H * U.adjoint + deriv L.m q • opticsTransport L.light - L.light.H‖ ≤ _
  calc
    _ ≤ ‖U * L.light.H * U.adjoint + deriv L.m q • opticsTransport L.light‖ + ‖L.light.H‖ :=
      norm_sub_le _ _
    _ ≤ (‖L.light.H‖ + ‖deriv L.m q‖ * ‖opticsTransport L.light‖) + ‖L.light.H‖ := by
      rw [← norm_smul]
      exact add_le_add (norm_add_le _ _ |>.trans (add_le_add hconj le_rfl)) le_rfl
    _ ≤ (3 * bandwidth R + ‖deriv L.m q‖ * (30 * bandwidth R)) + 3 * bandwidth R := by
      gcongr <;> first | exact optics_energy_norm L.light hR | exact opticsTransport_norm L.light hR
    _ = _ := by ring

theorem beltGenerator_continuous (B : Belt x H L δ) (hR : 0 < R) :
    Continuous B.generator := by
  have hm := (routeMean_contDiff L hR 2).continuous
  have hd := (routeMean_contDiff L hR 2).continuous_deriv (by norm_num)
  have hU := (opticalPhase_continuous L).comp hm
  have hUA := ContinuousLinearMap.adjoint.continuous.comp hU
  rw [funext (beltGenerator_formula B)]
  exact (((hU.mul continuous_const).mul hUA).add (hd.smul continuous_const)).sub continuous_const

theorem beltGenerator_norm_le_delay (B : Belt x H L δ) (hR : 0 < R) (q : ℝ) :
    ‖B.generator q‖ ≤
      (6 + 30 * (massLevel d R s₀ * ∫ s, ‖deriv L.delay s‖)) * bandwidth R := by
  refine (beltGenerator_norm_le B hR q).trans ?_
  have hb : 0 ≤ bandwidth R := div_nonneg (sq_nonneg _) hR.le
  gcongr
  exact routeMean_deriv_norm_le L hR q

open QG.Canonical.AppliedControls (delayKernel)

theorem beltGenerator_norm_le_scaledDelay (B : Belt x H L δ) (hR : 0 < R) (q : ℝ)
    {density : ℝ → ℝ} (hDensity : Differentiable ℝ density)
    (hdelay : L.delay = delayKernel density R) :
    ‖B.generator q‖ ≤
      (6 + 30 * (massLevel d R s₀ * ((∫ s, ‖deriv density s‖) / R ^ (5/2 : ℝ)))) *
        bandwidth R := by
  simpa only [hdelay, delayKernel_deriv_integral hDensity hR] using beltGenerator_norm_le_delay B hR q


theorem beltGenerator_norm_le_uniform (B : Belt x H L δ) (hR : 1 ≤ R) (q : ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hstart : massLevel d R s₀ ≤ M * R)
    {density : ℝ → ℝ} (hDensity : Differentiable ℝ density)
    (hdelay : L.delay = delayKernel density R) :
    ‖B.generator q‖ ≤ (6 + 30 * (M * ∫ s, ‖deriv density s‖)) * bandwidth R := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let D := ∫ s, ‖deriv density s‖
  have hD : 0 ≤ D := integral_nonneg fun s => norm_nonneg _
  have hwidth : 0 < R ^ (5/2 : ℝ) := Real.rpow_pos_of_pos hRpos _
  have hscale : R ≤ R ^ (5/2 : ℝ) := by
    calc
      R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hcoeff : massLevel d R s₀ * (D / R ^ (5/2 : ℝ)) ≤ M * D := by
    calc
      _ ≤ (M * R) * (D / R ^ (5/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hstart (div_nonneg hD hwidth.le)
      _ ≤ (M * R ^ (5/2 : ℝ)) * (D / R ^ (5/2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hM)
          (div_nonneg hD hwidth.le)
      _ = _ := by field_simp [hwidth.ne']
  refine (beltGenerator_norm_le_scaledDelay B hRpos q hDensity hdelay).trans ?_
  have hb : 0 ≤ bandwidth R := div_nonneg (sq_nonneg _) hRpos.le
  gcongr

end QG.Scalar.Records
