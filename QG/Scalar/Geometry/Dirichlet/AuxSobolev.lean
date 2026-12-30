import QG.Scalar.Geometry.Dirichlet.PerturbHolder
import QG.Canonical.SmallBranch
import QG.Geometry.Constraints.Morrey

/-! Homogeneous spatial estimates for the actual decaying auxiliary fields. -/

noncomputable section
open Filter Metric Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry

open ScalarModel QG.Geometry QG.Canonical.SmallBranch

def sobolevRadius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem sobolevRadius_pos (n : ℕ) : 0 < sobolevRadius n := by unfold sobolevRadius; positivity

theorem sobolevRadius_tendsto : Tendsto sobolevRadius atTop atTop := by
  change Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
      Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop)

def sobolevCutoff (n : ℕ) : ContDiffBump (0 : Space3) :=
  ⟨sobolevRadius n, 2 * sobolevRadius n, sobolevRadius_pos n, by linarith [sobolevRadius_pos n]⟩

theorem eventually_in_sobolevBall (x : Space3) :
    ∀ᶠ n in atTop, x ∈ ball 0 (sobolevRadius n) := by
  filter_upwards [sobolevRadius_tendsto.eventually_gt_atTop ‖x‖] with n hn
  exact mem_ball_zero_iff.mpr hn

theorem sobolevCutoff_dilate (n : ℕ) :
    (⇑(sobolevCutoff n) : Function3) = fun x => sobolevCutoff 0 ((sobolevRadius n)⁻¹ • x) := by
  funext x
  simp only [ContDiffBump.apply, sobolevCutoff, sub_zero,
    mul_div_cancel_right₀ _ (sobolevRadius_pos n).ne']
  norm_num [sobolevRadius]

private theorem sobolevCutoff_partialD_dilate (n : ℕ) (i : Axis) :
    partialD (sobolevCutoff n) i =
      fun x => (sobolevRadius n)⁻¹ * partialD (sobolevCutoff 0) i ((sobolevRadius n)⁻¹ • x) := by
  rw [sobolevCutoff_dilate]
  funext x
  simp only [partialD, fderiv_comp_smul, smul_apply, smul_eq_mul]

private theorem sobolevCutoff_partialD_zero {n : ℕ} {x : Space3}
    (hx : x ∈ ball 0 (sobolevRadius n)) (i : Axis) : partialD (sobolevCutoff n) i x = 0 := by
  have he := (sobolevCutoff n).eventuallyEq_one_of_mem_ball hx
  rw [partialD, (he.fderiv (𝕜 := ℝ)).eq_of_nhds]
  simp

private theorem sobolevCutoff_partialD_l3 (n : ℕ) (i : Axis) :
    lpNorm (partialD (sobolevCutoff n) i) 3 volume =
      lpNorm (partialD (sobolevCutoff 0) i) 3 volume := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (partialD_continuous (sobolevCutoff n).contDiff i).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (partialD_continuous (sobolevCutoff 0).contDiff i).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  conv_lhs => rw [sobolevCutoff_partialD_dilate n i]
  simp only [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sobolevRadius_pos n).le), mul_pow,
    integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖partialD (sobolevCutoff 0) i x‖ ^ (3 : ℕ))
    (sobolevRadius_pos n).le, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (sobolevRadius_pos n).ne', one_pow, one_mul]

def sobolevTail (n : ℕ) (f : Function3) : Function3 :=
  (ball 0 (sobolevRadius n))ᶜ.indicator f

theorem sobolevTail_l6_tendsto {f : Function3} (hf : MemLp f 6 volume) :
    Tendsto (fun n => lpNorm (sobolevTail n f) 6 volume) atTop (𝓝 0) := by
  let F : Function3 := fun x => ‖f x‖ ^ (6 : ℕ)
  have hF : Integrable F := by
    simpa only [F, ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have he (n : ℕ) : (fun x => ‖sobolevTail n f x‖ ^ (6 : ℕ)) =
      (ball 0 (sobolevRadius n))ᶜ.indicator F := by
    funext x
    by_cases hx : x ∈ (ball (0 : Space3) (sobolevRadius n))ᶜ <;> simp [sobolevTail, F, hx]
  have hball : Tendsto (fun n => ∫ x in ball 0 (sobolevRadius n), F x) atTop (𝓝 (∫ x, F x)) :=
    (ball_integral_limit hF).comp sobolevRadius_tendsto
  have htail : Tendsto (fun n => ∫ x, ‖sobolevTail n f x‖ ^ (6 : ℕ)) atTop (𝓝 0) := by
    simp_rw [he, integral_indicator measurableSet_ball.compl, setIntegral_compl measurableSet_ball hF]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∫ x, F x)).sub hball
  have hp := (Real.continuousAt_rpow_const 0 (6 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp htail
  have hl (n : ℕ) := lpNorm_eq_integral_norm_rpow_toReal (p := 6) (by norm_num) (by norm_num)
    (hf.aestronglyMeasurable.indicator measurableSet_ball.compl :
      AEStronglyMeasurable (sobolevTail n f) volume)
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hl
  have hp' : Tendsto (fun n => (∫ x, ‖sobolevTail n f x‖ ^ (6 : ℕ)) ^ (6 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (6 : ℝ)⁻¹ ≠ 0)] using hp
  exact hp'.congr' (Eventually.of_forall fun n => (hl n).symm)

private theorem cutoffError_of_l6 {f : Function3} (hf : MemLp f 6 volume) (i : Axis) :
    Tendsto (fun n => lpNorm (partialD (sobolevCutoff n) i * f) 2 volume) atTop (𝓝 0) := by
  let : ENNReal.HolderTriple 3 6 2 := by
    have h : Real.HolderTriple 3 6 2 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  have hM := (sobolevTail_l6_tendsto hf).const_mul (lpNorm (partialD (sobolevCutoff 0) i) 3 volume)
  simp only [mul_zero] at hM
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hM
  have he : partialD (sobolevCutoff n) i * f = partialD (sobolevCutoff n) i * sobolevTail n f := by
    funext x
    by_cases hx : x ∈ ball (0 : Space3) (sobolevRadius n)
    · simp only [Pi.mul_apply, sobolevCutoff_partialD_zero hx, zero_mul]
    · simp [sobolevTail, hx]
  rw [he, ← sobolevCutoff_partialD_l3 n i]
  exact spatial_lpNorm_mul (compact_partialD_memLp (sobolevCutoff n).contDiff (sobolevCutoff n).hasCompactSupport 3 i)
    (hf.indicator measurableSet_ball.compl.nullMeasurableSet)

private theorem cutoffError_of_l2 {f : Function3} (hf : MemLp f 2 volume) (i : Axis) :
    Tendsto (fun n => lpNorm (partialD (sobolevCutoff n) i * f) 2 volume) atTop (𝓝 0) := by
  have hk := (sobolevCutoff 0).hasCompactSupport.fderiv_apply ℝ (axis i)
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous (partialD_continuous (sobolevCutoff 0).contDiff i)
  have hpos : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hi : Tendsto (fun n => (sobolevRadius n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp sobolevRadius_tendsto
  have hl := (hi.mul_const M).mul_const (lpNorm f 2 volume)
  simp only [zero_mul] at hl
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hl
  let c := (sobolevRadius n)⁻¹ * M
  have hc : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (sobolevRadius_pos n).le) hpos
  have hn : MemLp (c • (fun x => ‖f x‖) : Function3) 2 volume := hf.norm.const_smul c
  have hh := lpNorm_mono_real (f := partialD (sobolevCutoff n) i * f) hn
    (fun x => by
      rw [Pi.mul_apply, norm_mul, sobolevCutoff_partialD_dilate n i]
      simp only [norm_mul, Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr (sobolevRadius_pos n).le)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr (sobolevRadius_pos n).le)) (norm_nonneg _))
  simpa only [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc, lpNorm_norm hf.aestronglyMeasurable, c]
    using hh

private theorem sobolev_cutoff_limit {f : Function3} (hf : ContDiff ℝ 1 f)
    (hd : ∀ i : Axis, MemLp (partialD f i) 2 volume)
    (he : ∀ i : Axis, Tendsto (fun n => lpNorm (partialD (sobolevCutoff n) i * f) 2 volume) atTop (𝓝 0)) :
    MemLp f 6 volume ∧ lpNorm f 6 volume ≤ compactSobolevConstant * ∑ i, lpNorm (partialD f i) 2 volume := by
  let F (n : ℕ) : Function3 := (sobolevCutoff n : Function3) * f
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := (sobolevCutoff n).contDiff.mul hf
  have hK (n : ℕ) : HasCompactSupport (F n) := (sobolevCutoff n).hasCompactSupport.mul_right
  have hF6 (n : ℕ) : MemLp (F n) 6 volume :=
    (hF n).continuous.memLp_of_hasCompactSupport (hK n)
  have hDer (n : ℕ) (i : Axis) : lpNorm (partialD (F n) i) 2 volume ≤
      lpNorm (partialD (sobolevCutoff n) i * f) 2 volume + lpNorm (partialD f i) 2 volume := by
    have hp : partialD (F n) i = partialD (sobolevCutoff n) i * f + (sobolevCutoff n : Function3) * partialD f i := by
      funext x
      simpa only [F, Pi.add_apply, Pi.mul_def, add_comm, mul_comm (f x)] using
        partialD_mul ((sobolevCutoff n).contDiff.differentiable one_ne_zero x)
          (hf.differentiable one_ne_zero x) i
    have hx : MemLp (partialD (sobolevCutoff n) i * f) 2 volume := by
      apply Continuous.memLp_of_hasCompactSupport
      · exact (partialD_continuous (sobolevCutoff n).contDiff i).mul hf.continuous
      · exact ((sobolevCutoff n).hasCompactSupport.fderiv_apply ℝ (axis i)).mul_right
    have hdom : lpNorm ((sobolevCutoff n : Function3) * partialD f i) 2 volume ≤ lpNorm (partialD f i) 2 volume := by
      rw [← lpNorm_norm (hd i).aestronglyMeasurable 2]
      refine lpNorm_mono_real (hd i).norm (fun x => ?_)
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg ((sobolevCutoff n).nonneg' x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sobolevCutoff n).le_one
    rw [hp]
    exact (lpNorm_add_le hx (by norm_num)).trans (add_le_add_right hdom _)
  let B (n : ℕ) := compactSobolevConstant *
    ∑ i : Axis, (lpNorm (partialD (sobolevCutoff n) i * f) 2 volume + lpNorm (partialD f i) 2 volume)
  let L := compactSobolevConstant * ∑ i : Axis, lpNorm (partialD f i) 2 volume
  have hB : Tendsto (fun n => ENNReal.ofReal (B n)) atTop (𝓝 (ENNReal.ofReal L)) := by
    apply ENNReal.tendsto_ofReal
    have hs := tendsto_finsetSum Finset.univ (fun i _ => (he i).add
      (tendsto_const_nhds (x := lpNorm (partialD f i) 2 volume)))
    simpa only [B, L, zero_add] using hs.const_mul compactSobolevConstant
  have hb (n : ℕ) : eLpNorm (F n) 6 volume ≤ ENNReal.ofReal (B n) := by
    rw [← ofReal_lpNorm (hF6 n)]
    exact ENNReal.ofReal_le_ofReal ((compact_sobolev (hF n) (hK n)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hDer n i) compactSobolevConstant_nonneg))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_in_sobolevBall x] with n hn
      simp only [F, Pi.mul_apply, (sobolevCutoff n).one_of_mem_closedBall (ball_subset_closedBall hn), one_mul])
  have hle : eLpNorm f 6 volume ≤ ENNReal.ofReal L := by
    apply (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hF n).continuous.aestronglyMeasurable)
      f hf.continuous.aestronglyMeasurable hlim).trans
    rw [← hB.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hb)
  exact ⟨lt_of_le_of_lt hle ENNReal.ofReal_lt_top, by
    rw [← toReal_eLpNorm]
    have hL : 0 ≤ L := mul_nonneg compactSobolevConstant_nonneg (Finset.sum_nonneg fun _ _ => lpNorm_nonneg)
    simpa only [ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle⟩

/-- The homogeneous L⁶ Sobolev bound for smooth L⁶ functions or their L² derivatives. -/
theorem sobolev_l6_of_memLp {f : Function3} (hf : ContDiff ℝ 1 f)
    (hd : ∀ i : Axis, MemLp (partialD f i) 2 volume) (h : MemLp f 2 volume ∨ MemLp f 6 volume) :
    MemLp f 6 volume ∧ lpNorm f 6 volume ≤ compactSobolevConstant * ∑ i, lpNorm (partialD f i) 2 volume :=
  sobolev_cutoff_limit hf hd (h.elim cutoffError_of_l2 cutoffError_of_l6)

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

private theorem lpNorm_three_le_of_two_and_six {f : Function3} (h₂ : MemLp f 2 volume)
    (h₆ : MemLp f 6 volume) :
    MemLp f 3 volume ∧ lpNorm f 3 volume ≤ max (lpNorm f 2 volume) (lpNorm f 6 volume) := by
  let : ENNReal.HolderTriple 2 6 (3/2) := by
    have h : Real.HolderTriple 2 6 (3/2) := by rw [Real.holderTriple_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos] using h.ennrealOfReal
  have hr : ((3 / 2 : ℝ≥0∞) * ENNReal.ofReal (↑(2 : ℕ) : ℝ)) = 3 := by
    rw [ENNReal.ofReal_natCast, Nat.cast_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have hs := eLpNorm_norm_rpow (μ := volume) (p := (3/2)) (q := (↑(2 : ℕ) : ℝ))
    f h₂.aestronglyMeasurable (by norm_num)
  rw [hr, ENNReal.rpow_natCast] at hs
  have he : eLpNorm (f*f) (3/2) volume = eLpNorm f 3 volume ^ (2 : ℕ) := by
    have heq : (fun x => ‖f x‖ ^ (↑(2 : ℕ) : ℝ)) = f*f := by
      funext x
      rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs, Pi.mul_apply, _root_.sq]
    rwa [heq] at hs
  have hg : MemLp (f*f) (3/2) volume := h₂.mul h₆
  have hmem : MemLp f 3 volume := by
    have ht := hg.eLpNorm_lt_top
    rw [he, ENNReal.pow_lt_top_iff] at ht
    exact ht.resolve_right (by norm_num)
  have hprod := spatial_lpNorm_mul (r := 3/2) h₂ h₆
  rw [← toReal_eLpNorm, he, ENNReal.toReal_pow] at hprod
  have hle : lpNorm f 3 volume ^ 2 ≤ max (lpNorm f 2 volume) (lpNorm f 6 volume) ^ 2 := by
    refine hprod.trans ?_
    rw [_root_.sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) lpNorm_nonneg
      (lpNorm_nonneg.trans (le_max_left _ _))
  exact ⟨hmem, le_of_sq_le_sq hle ((lpNorm_nonneg (f := f) (p := 2) (μ := volume)).trans (le_max_left _ _))⟩

private theorem auxDerivative_l2 {a : Aux} {R : ℝ} (ha : smallAux R a)
    {f : Function3} (hf : f ∈ auxFields a) (j : Fin 3) (α : Fin (j.val+1) → Axis) :
    MemLp (spatialDerivative f (List.ofFn α)) 2 volume ∧
      lpNorm (spatialDerivative f (List.ofFn α)) 2 volume ≤ auxNorm a := by
  obtain ⟨k, hk, hslot⟩ := List.mem_iff_getElem.mp hf
  have hlen : (auxFields a).length = 8 := by simp [auxFields]
  let p : AuxCoordinate := (⟨k, hlen ▸ hk⟩, ⟨j, α⟩)
  have he : derivative a p = spatialDerivative f (List.ofFn α) := by
    simp [derivative, p, List.getElem?_eq_getElem hk, hslot]
  rw [← he]
  refine ⟨ha.1 p, ?_⟩
  have hp : lpNorm (derivative a p) 2 volume = ‖auxCoordinates a p‖ := by
    rw [auxCoordinates, dite_eq_left (ha.1 p), Lp.norm_toLp]
    rfl
  rw [hp, auxNorm]
  exact Finset.single_le_sum (fun k _ => norm_nonneg (auxCoordinates a k)) (Finset.mem_univ p)

private theorem auxGradient_l2 {a : Aux} {R : ℝ} (ha : smallAux R a)
    {f : Function3} (hf : f ∈ auxFields a) (i : Axis) :
    MemLp (partialD f i) 2 volume ∧ lpNorm (partialD f i) 2 volume ≤ auxNorm a := by
  simpa [List.ofFn_succ, spatialDerivative] using
    auxDerivative_l2 ha hf (0 : Fin 3) (fun _ => i)

private theorem auxHessian_l2 {a : Aux} {R : ℝ} (ha : smallAux R a)
    {f : Function3} (hf : f ∈ auxFields a) (i j : Axis) :
    MemLp (partialD (partialD f i) j) 2 volume ∧
      lpNorm (partialD (partialD f i) j) 2 volume ≤ auxNorm a := by
  simpa [List.ofFn_succ, spatialDerivative] using
    auxDerivative_l2 ha hf (1 : Fin 3) (fun k => if k = 0 then j else i)

private theorem lpNorm_six_bound_of_directions {f : Function3} {D : ℝ} (hf : ContDiff ℝ 1 f)
    (h : MemLp f 2 volume ∨ MemLp f 6 volume)
    (hd : ∀ i : Axis, MemLp (partialD f i) 2 volume ∧ lpNorm (partialD f i) 2 volume ≤ D) :
    MemLp f 6 volume ∧ lpNorm f 6 volume ≤ (3 * compactSobolevConstant) * D := by
  obtain ⟨hm, hs⟩ := sobolev_l6_of_memLp hf (fun i => (hd i).1) h
  have hb : ∑ i : Axis, lpNorm (partialD f i) 2 volume ≤ 3 * D := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hd i).2)
  refine ⟨hm, hs.trans ?_⟩
  calc
    _ ≤ compactSobolevConstant * (3 * D) := mul_le_mul_of_nonneg_left hb compactSobolevConstant_nonneg
    _ = _ := by ring

/-- The actual stationary auxiliary slots have uniform pointwise control
and uniform physical L³ control of their first spatial derivatives. -/
theorem auxField_pointwise_l3_auxNorm :
    ∃ K > (0 : ℝ), ∀ {c : Constants} {y : Amp} {a : Aux} {R : ℝ},
      QG.Canonical.Energy.Stationary c y 0 a → smallAux R a →
      ∀ f ∈ auxFields a, (∀ x, ‖f x‖ ≤ K * auxNorm a) ∧
        ∀ i, MemLp (partialD f i) 3 volume ∧ lpNorm (partialD f i) 3 volume ≤ K * auxNorm a := by
  obtain ⟨M, hM, hMorrey⟩ := exists_morrey_ball_constant
  let V := (volume (ball (0 : Space3) 1) ^ (1 / 12 : ℝ)).toReal
  let S := 3 * compactSobolevConstant
  let K := 1 + M * (4 * V * S) + S
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := mul_nonneg (by norm_num) compactSobolevConstant_nonneg
  have hK₁ : M * (4 * V * S) ≤ K := by
    dsimp only [K]
    linarith only [hS]
  have hK₂ : max 1 S ≤ K := by
    apply max_le
    · dsimp only [K]
      linarith only [hS, mul_nonneg hM.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hV) hS)]
    · dsimp only [K]
      linarith only [mul_nonneg hM.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hV) hS)]
  refine ⟨K, zero_lt_one.trans_le ((le_max_left 1 S).trans hK₂), ?_⟩
  intro c y a R hstat ha f hf
  have hd := auxGradient_l2 ha hf
  have hs (n : ℕ) := (hstat.regular f hf).1 n
  have h6 := lpNorm_six_bound_of_directions (hs 1) (Or.inr (hstat.dirichlet f hf)) hd
  have hg (i : Axis) := lpNorm_six_bound_of_directions
    (partialD_smooth (m := 1) (hs 2) i) (Or.inl (hd i).1) (auxHessian_l2 ha hf i)
  have hA : 0 ≤ auxNorm a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  constructor
  · intro x
    have hm := hMorrey f (hs 1) x 1 zero_lt_one
    simp only [Real.one_rpow, one_mul, toReal_eLpNorm] at hm
    have hF : lpNorm f 4 (volume.restrict (ball x 1)) ≤ V * (S * auxNorm a) :=
      (lpNorm_ball_four_le h6.1 x).trans (mul_le_mul_of_nonneg_left h6.2 hV)
    have hD (i : Axis) : lpNorm (partialD f i) 4 (volume.restrict (ball x 1)) ≤ V * (S * auxNorm a) :=
      (lpNorm_ball_four_le (hg i).1 x).trans (mul_le_mul_of_nonneg_left (hg i).2 hV)
    have hSum : (∑ i : Axis, lpNorm (partialD f i) 4 (volume.restrict (ball x 1))) ≤
        3 * (V * (S * auxNorm a)) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hD i)
    calc
      _ ≤ M * (V * (S * auxNorm a) + 3 * (V * (S * auxNorm a))) :=
        hm.trans (mul_le_mul_of_nonneg_left (add_le_add hF hSum) hM.le)
      _ = (M * (4 * V * S)) * auxNorm a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK₁ hA
  · intro i
    obtain ⟨hi, h₃⟩ := lpNorm_three_le_of_two_and_six (hd i).1 (hg i).1
    refine ⟨hi, h₃.trans ?_⟩
    apply max_le
    · have h := mul_le_mul_of_nonneg_right ((le_max_left 1 S).trans hK₂) hA
      rw [one_mul] at h
      exact (hd i).2.trans h
    · exact (hg i).2.trans (mul_le_mul_of_nonneg_right ((le_max_right 1 S).trans hK₂) hA)

end QG.Scalar.Geometry
