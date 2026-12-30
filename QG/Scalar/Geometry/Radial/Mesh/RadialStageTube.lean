import QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
import QG.Boson.AmpSpace

/-! Exact recentering and finite-mesh localization for the native fraction stage. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000

variable {s : Schedule} {j : ℕ}

theorem stage_weight_translate (S : Stage s j) (z : Amp) (a y : Space3) :
    weight S.probe S.cutoff (DS.translate a z) y = weight S.probe S.cutoff z (y + a) := by
  simp only [weight, QG.Canonical.BH.FractionSymbol.translate_add]

theorem stage_normalization_translate (S : Stage s j) (z : Amp) (a : Space3) :
    normalization S.probe S.cutoff (DS.translate a z) = normalization S.probe S.cutoff z := by
  simp only [normalization, stage_weight_translate]
  exact integral_add_right_eq_self (μ := (volume : Measure Space3)) _ a

/-- The barycentre shifts by the same displacement as the native Fourier
translation. The weight and its first moment are integrated on all of space. -/
theorem stage_centre_translate (S : Stage s j) (z : Amp) (a : Space3)
    (hw : Integrable (weight S.probe S.cutoff z))
    (hm : Integrable (fun y => weight S.probe S.cutoff z y • y))
    (hn : normalization S.probe S.cutoff z ≠ 0) :
    centre S.probe S.cutoff (DS.translate a z) = a + centre S.probe S.cutoff z := by
  let W := weight S.probe S.cutoff z
  let g (y : Space3) := W y • (y - a)
  have hchange :
      (∫ y, weight S.probe S.cutoff (DS.translate a z) y • y) = ∫ y, g y := by
    simpa only [g, stage_weight_translate, add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := (volume : Measure Space3)) g a)
  have hg : (∫ y, g y) = (∫ y, W y • y) - (∫ y, W y) • a := by
    have hd : Integrable (fun y => W y • a) := hw.smul_const a
    simp only [g, smul_sub]
    rw [integral_sub hm hd, integral_smul_const]
  unfold centre
  rw [stage_normalization_translate, hchange, hg, smul_sub, smul_smul]
  have h : -(normalization S.probe S.cutoff z)⁻¹ * (∫ y, W y) = -1 := by
    change -(normalization S.probe S.cutoff z)⁻¹ * normalization S.probe S.cutoff z = -1
    rw [neg_mul, inv_mul_cancel₀ hn]
  rw [h, neg_one_smul, sub_neg_eq_add, add_comm]

theorem stage_radialData_translate (S : Stage s j) (z : Amp) (a : Space3)
    (hw : Integrable (weight S.probe S.cutoff z))
    (hm : Integrable (fun y => weight S.probe S.cutoff z y • y))
    (hn : normalization S.probe S.cutoff z ≠ 0) :
    S.radialData (DS.translate a z) = S.radialData z := by
  simp only [Stage.radialData, stage_centre_translate S z a hw hm hn,
    QG.Canonical.BH.FractionSymbol.translate_add]
  rw [show -(a + centre S.probe S.cutoff z) + a = -centre S.probe S.cutoff z by abel]

private theorem pair_translate_fourier (f z : Amp) (y : Space3) :
    pairAmp f (DS.translate y z) =
      𝓕 (fun k => ∑ c : Component, conj (f k c) * z k c) ((2 * Real.pi)⁻¹ • y) := by
  rw [pairAmp, Real.fourier_eq']
  apply integral_congr_ae
  exact .of_forall fun k => by
    dsimp only
    have he : -2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • y⟫_ℝ = -⟪k,y⟫_ℝ := by
      rw [real_inner_smul_right, ← mul_assoc]
      field_simp [Real.pi_ne_zero]
    rw [he]
    simp only [DS.translate, Pi.smul_apply, smul_eq_mul, cis, mul_comm Complex.I, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem pair_translate_continuous {f z : Amp} (hf : Amplitude f) (hz : Amplitude z) :
    Continuous (fun y => pairAmp f (DS.translate y z)) := by
  have hF := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (amplitude_integrable hf hz)
  simp only [pair_translate_fourier]
  exact hF.comp (continuous_id.const_smul ((2 * Real.pi)⁻¹))

private theorem pair_translate_tendsto (f z : Amp) :
    Tendsto (fun y => pairAmp f (DS.translate y z)) (cocompact Space3) (𝓝 0) := by
  simp only [pair_translate_fourier]
  let e := Homeomorph.smulOfNeZero (α := Space3) ((2 * Real.pi)⁻¹)
    (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  exact (tendsto_integral_exp_inner_smul_cocompact
    (fun k => ∑ c : Component, conj (f k c) * z k c)).comp
    e.isClosedEmbedding.tendsto_cocompact

theorem amplitude_scalar_part {z : Amp} (hz : Amplitude z) : Amplitude (scalar z) := by
  constructor
  · intro a
    rcases a with ⟨i, l⟩ | ⟨⟩
    · exact zero_amplitude.1 (tt i l)
    · exact hz.1 sc
  · exact ae_of_all _ fun k => by simp [Screen, scalar, tt]

private theorem probe_pair_project (S : Stage s j) (f z : Amp) (hf : Amplitude f) :
    pairAmp f (scalar (S.project z)) = ∑ i,
      (∑ k, S.mesh i k * pairAmp (S.modes.b k) z) * pairAmp f (scalar (S.modes.b i)) := by
  unfold Stage.project meshProject
  simp only [Matrix.mulVec, dotProduct]
  let q (i : Fin S.modes.d) := ∑ k, S.mesh i k * pairAmp (S.modes.b k) z
  have he : scalar (∑ i, q i • S.modes.b i) =
      ∑ i, q i • scalar (S.modes.b i) := by
    funext k c
    cases c <;> simp [scalar, Finset.sum_apply, Pi.smul_apply, sc]
  change pairAmp f (scalar (∑ i, q i • S.modes.b i)) = _
  rw [he]
  simp only [pairAmp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have he' (k : Space3) : (∑ a : Component, ∑ i,
      conj (f k a) * (q i * scalar (S.modes.b i) k a)) = ∑ i,
      q i * ∑ a : Component, conj (f k a) * scalar (S.modes.b i) k a := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.mul_sum, mul_left_comm]
  simp only [he']
  rw [integral_finsetSum]
  · simp only [integral_const_mul, q, pairAmp]
  · exact fun i _ => (amplitude_integrable hf (amplitude_scalar_part (S.modes.valid i))).const_mul _

/-- All coordinates of the projected translated orbit are Fourier
pairings. Its native probe power is continuous and tends to zero at
spatial infinity, even when the mesh does not commute with translation. -/
theorem stage_projected_probePower_continuous_tendsto (S : Stage s j)
    {z : Amp} (hz : Amplitude z) :
    Continuous (fun y => probePower S.probe (S.project (DS.translate y z))) ∧
      Tendsto (fun y => probePower S.probe (S.project (DS.translate y z)))
        (cocompact Space3) (𝓝 0) := by
  have hpair (i : Fin S.count) (y : Space3) :=
    probe_pair_project S (S.probe i) (DS.translate y z) (S.probes i).1.1
  simp only [probePower, hpair]
  constructor
  · refine continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun l _ => ?_).norm.pow 2
    exact (continuous_finsetSum _ fun k _ =>
      (pair_translate_continuous (S.modes.valid k) hz).const_mul (S.mesh l k)).mul continuous_const
  · have hrow (l : Fin S.modes.d) :
        Tendsto (fun y => ∑ k, S.mesh l k * pairAmp (S.modes.b k) (DS.translate y z))
          (cocompact Space3) (𝓝 0) := by
      simpa only [mul_zero, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun k _ =>
          (pair_translate_tendsto (S.modes.b k) z).const_mul (S.mesh l k))
    have hcoord (i : Fin S.count) : Tendsto (fun y => ∑ l,
        (∑ k, S.mesh l k * pairAmp (S.modes.b k) (DS.translate y z)) *
          pairAmp (S.probe i) (scalar (S.modes.b l))) (cocompact Space3) (𝓝 0) := by
      simpa only [zero_mul, Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun l _ => (hrow l).mul_const
          (pairAmp (S.probe i) (scalar (S.modes.b l))))
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (hcoord i).norm.pow 2)

/-- Active projected translations lie in a fixed spatial ball at this
stage and input. The radius may depend on both. -/
theorem stage_active_projected_bounded (S : Stage s j) {z : Amp} (hz : Amplitude z) :
    ∃ R : ℝ, {y : Space3 | S.edge < probePower S.probe (S.project (DS.translate y z))} ⊆
      closedBall (0 : Space3) R := by
  have ht := (stage_projected_probePower_continuous_tendsto S hz).2
  have htail := ht.eventually (Iio_mem_nhds S.edgePositive)
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact htail (0 : Space3)
  refine ⟨R, fun y hy => by_contra fun h => ?_⟩
  change S.edge < probePower S.probe (S.project (DS.translate y z)) at hy
  exact lt_asymm (hR h) hy

/-- The hard membership clauses and regularity on the active projected
orbit suffice for the exact native `onTube` contract. The boundedness
and measurability of the symbol are needed only on that orbit. -/
theorem stage_onTube_of_active_projected (S : Stage s j) {z : Amp} (hz : Amplitude z)
    (hzero : ∀ w, probePower S.probe w ≤ S.edge → S.localSymbol w = 0)
    (hInput : z ∈ S.tube)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hMeas : AEStronglyMeasurable (fun y => S.localSymbol (S.project (DS.translate y z)))
      (volume.restrict {y : Space3 |
        S.edge < probePower S.probe (S.project (DS.translate y z))}))
    (hBound : ∃ M : ℝ, ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      |S.localSymbol (S.project (DS.translate y z))| ≤ M) :
    S.onTube z := by
  let P (y : Space3) := probePower S.probe (DS.translate y z)
  let L (y : Space3) := S.localSymbol (S.project (DS.translate y z))
  let U := {y : Space3 | S.edge < probePower S.probe (S.project (DS.translate y z))}
  have hU : MeasurableSet U := (isOpen_lt continuous_const
    (stage_projected_probePower_continuous_tendsto S hz).1).measurableSet
  have hOff (y : Space3) (hy : y ∉ U) : L y = 0 :=
    hzero _ (le_of_not_gt hy)
  have hL : U.indicator L = L := Set.indicator_eq_self.mpr (fun y hy =>
    by_contra fun hn => hy (hOff y hn))
  have hLm : AEStronglyMeasurable L volume :=
    hL ▸ (aestronglyMeasurable_indicator_iff hU).2 hMeas
  obtain ⟨R, hR⟩ := stage_active_projected_bounded S hz
  obtain ⟨M, hM⟩ := hBound
  let C := closedBall (0 : Space3) R
  let g (y : Space3) := P y ^ 2 * L y
  have hPc : Continuous (fun y => P y ^ 2) :=
    (stage_probePower_continuous_tendsto S hz).1.pow 2
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Space3) R).image hPc).bddAbove
  have hgm : AEStronglyMeasurable g volume := hPc.aestronglyMeasurable.mul hLm
  have hg : IntegrableOn g C volume := by
    refine Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hgm
      (M := max B 0 * max M 0) ?_
    apply (ae_restrict_iff' measurableSet_closedBall).2
    filter_upwards with y hy
    by_cases h : y ∈ U
    · simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (P y))]
      exact mul_le_mul ((hB (mem_image_of_mem _ hy)).trans (le_max_left _ _))
        ((hM y h).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · simp only [g, hOff y h, mul_zero, norm_zero]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨hInput, hProj, ?_⟩
  have hgEq : C.indicator g = g := Set.indicator_eq_self.mpr (fun y hy =>
    hR (by_contra fun h => hy (by simp [g, hOff y h])))
  change Integrable g
  rw [← hgEq]
  exact hg.integrable_indicator measurableSet_closedBall

/-- A continuous bounded extension on the projected orbit gives the
measurability premise through continuity, while stage validity gives
the cutoff law. -/
theorem stage_onTube_of_continuous_active_projected (S : Stage s j) {z : Amp}
    (hz : Amplitude z) (hValid : S.valid) (hInput : z ∈ S.tube)
    (hProj : ∀ y, S.edge < probePower S.probe (S.project (DS.translate y z)) →
      S.project (DS.translate y z) ∈ S.tube)
    (hCont : Continuous (fun y => S.localSymbol (S.project (DS.translate y z)))) :
    S.onTube z := by
  refine stage_onTube_of_active_projected S hz hValid.1 hInput hProj
    hCont.aestronglyMeasurable.restrict ?_
  obtain ⟨R, hR⟩ := stage_active_projected_bounded S hz
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Space3) R).image hCont.abs).bddAbove
  exact ⟨M, fun y hy => hM (mem_image_of_mem _ (hR hy))⟩

end QG.Scalar.Geometry
