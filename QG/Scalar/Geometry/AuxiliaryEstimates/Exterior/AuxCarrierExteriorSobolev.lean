import QG.Scalar.Geometry.MassVariation.MassRayValueSobolev

/-! A pointwise readout of spatial energy on an exterior comparison ball. -/

noncomputable section
open MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem cutoff_mul_localL2 {a f : Function3} {r D : ℝ}
    (ha : ∀ x ∉ ball (0 : Space3) r, a x = 0)
    (hD : 0 ≤ D) (hbound : ∀ x, ‖a x‖ ≤ D)
    (hf : MemLp f 2 (volume.restrict (ball (0 : Space3) r))) :
    lpNorm (a * f) 2 volume ≤ D * lpNorm f 2 (volume.restrict (ball (0 : Space3) r)) := by
  let K := ball (0 : Space3) r
  let g := K.indicator f
  have hK : NullMeasurableSet K volume := measurableSet_ball.nullMeasurableSet
  have hg : MemLp g 2 volume := (memLp_indicator_iff_restrict hK).mpr hf
  have hNorm : lpNorm g 2 volume = lpNorm f 2 (volume.restrict K) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hK]
  calc
    _ ≤ lpNorm (D • fun x => ‖g x‖) 2 volume := by
      refine lpNorm_mono_real (hg.norm.const_smul D) ?_
      intro x
      by_cases hx : x ∈ K
      · simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g, indicator_of_mem hx, norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
      · simp [g, indicator_of_notMem hx, ha x hx]
    _ = _ := by
      rw [lpNorm_const_smul, lpNorm_norm hg.aestronglyMeasurable, hNorm]
      simp [K, Real.norm_eq_abs, abs_of_nonneg hD]

private theorem cutoff_jet_bound {a : Function3} {r : ℝ} (ha : Continuous a)
    (h : tsupport a ⊆ closedBall (0 : Space3) r) : ∃ D ≥ 0, ∀ x, ‖a x‖ ≤ D := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Space3) r).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : Space3) r
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx')), norm_zero]
    exact le_max_right _ _

/-- A continuous squared slot dominated by a continuous local energy inherits
its Lebesgue L² price. The energy is integrated on the actual ball. -/
theorem carrierExterior_localL2_of_energy {r a A : ℝ} {f E : Function3}
    (ha : 0 < a) (hA : 0 ≤ A) (hf : Continuous f) (hE : Continuous E)
    (hDom : ∀ x ∈ ball (0 : Space3) r, a * ‖f x‖ ^ 2 ≤ E x)
    (hEnergy : (∫ x in ball (0 : Space3) r, E x) ≤ a * A ^ 2) :
    MemLp f 2 (volume.restrict (ball (0 : Space3) r)) ∧
      lpNorm f 2 (volume.restrict (ball (0 : Space3) r)) ≤ A := by
  let K := ball (0 : Space3) r
  let μ := volume.restrict K
  have hμ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space3) r).exists_bound_of_continuousOn hf.continuousOn
  have hB' : ∀ᵐ x ∂μ, ‖f x‖ ≤ B :=
    (ae_restrict_mem measurableSet_ball).mono fun x hx => hB x (ball_subset_closedBall hx)
  have hm : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable B hB'
  have hInt (g : Function3) (hg : Continuous g) : Integrable g μ :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) r)).mono_set
      ball_subset_closedBall
  have hDom' : ∀ᵐ x ∂μ, a * ‖f x‖ ^ 2 ≤ E x :=
    (ae_restrict_mem measurableSet_ball).mono hDom
  have hSq : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ A ^ 2 := by
    have hi := integral_mono_ae (((hInt _ (hf.norm.pow 2))).const_mul a)
      (hInt E hE) hDom'
    rw [integral_const_mul] at hi
    exact le_of_mul_le_mul_left (hi.trans hEnergy) ha
  refine ⟨hm,?_⟩
  have hnorm : lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [Real.rpow_natCast]
  rw [hnorm]
  exact (Real.sqrt_le_iff).mpr ⟨hA,hSq⟩

/-- On a ball of fixed positive radius, the value at its centre is controlled
by the spatial Lebesgue L² norms of the field and its ordered first and second
derivatives on that ball. -/
theorem exists_carrierExterior_pointwise_of_spatialL2 {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ (f : Function3), ContDiff ℝ 2 f → ∀ A ≥ 0,
      let μ := volume.restrict (ball (0 : Space3) r)
      (MemLp f 2 μ ∧ lpNorm f 2 μ ≤ A) →
      (∀ i, MemLp (partialD f i) 2 μ ∧ lpNorm (partialD f i) 2 μ ≤ A) →
      (∀ i j, MemLp (partialD (partialD f i) j) 2 μ ∧
        lpNorm (partialD (partialD f i) j) 2 μ ≤ A) → ‖f 0‖ ≤ C * A := by
  let β : ContDiffBump (0 : Space3) := ⟨r/4,r/2,by positivity,by linarith⟩
  let b : Function3 := β
  have hb : ContDiff ℝ 2 b := β.contDiff
  have hs : tsupport b ⊆ closedBall (0 : Space3) (r/2) := β.tsupport_eq.subset
  have hs₁ (i : Axis) : tsupport (partialD b i) ⊆ closedBall (0 : Space3) (r/2) :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hs
  have hs₂ (i j : Axis) : tsupport (partialD (partialD b i) j) ⊆ closedBall (0 : Space3) (r/2) :=
    (tsupport_fderiv_apply_subset ℝ (axis j)).trans (hs₁ i)
  have hB (i : Axis) : ContDiff ℝ 1 (partialD b i) := partialD_smooth hb i
  have hBB (i j : Axis) : Continuous (partialD (partialD b i) j) :=
    (partialD_smooth (m := 0) (hB i) j).continuous
  obtain ⟨D₀,hD₀,hD₀b⟩ := cutoff_jet_bound hb.continuous hs
  choose D₁ hD₁ hD₁b using fun i => cutoff_jet_bound (hB i).continuous (hs₁ i)
  choose D₂ hD₂ hD₂b using fun i j => cutoff_jet_bound (hBB i j) (hs₂ i j)
  let D := D₀ + (∑ i, D₁ i) + ∑ i, ∑ j, D₂ i j
  have hS₁ : 0 ≤ ∑ i, D₁ i := Finset.sum_nonneg fun i _ => hD₁ i
  have hS₂ : 0 ≤ ∑ i, ∑ j, D₂ i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD₂ i j
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hle₀ : D₀ ≤ D := by dsimp [D]; linarith
  have hle₁ (i : Axis) : D₁ i ≤ D := by
    dsimp [D]
    linarith [Finset.single_le_sum (f := D₁) (fun j _ => hD₁ j) (Finset.mem_univ i)]
  have hle₂ (i j : Axis) : D₂ i j ≤ D := by
    have h := (Finset.single_le_sum (f := D₂ i) (fun k _ => hD₂ i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ k, D₂ i k)
        (fun l _ => Finset.sum_nonneg fun k _ => hD₂ l k) (Finset.mem_univ i))
    dsimp [D]
    linarith
  obtain ⟨L,hL,hPoint⟩ := Dirichlet.norm_le_homogeneous_spatial_jets
  refine ⟨L * (1 + 42 * D), by positivity, ?_⟩
  intro f hf A hA
  dsimp only
  intro h₀ h₁ h₂
  let μ := volume.restrict (ball (0 : Space3) r)
  let F := b * f
  have hCut {a : Function3} (h : tsupport a ⊆ closedBall (0 : Space3) (r/2)) :
      ∀ x ∉ ball (0 : Space3) r, a x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hx' => hx
      (closedBall_subset_ball (by linarith : r / 2 < r) (h hx')))
  have hLocal {a g : Function3} (ht : tsupport a ⊆ closedBall (0 : Space3) (r/2))
      (ha : ∀ x, ‖a x‖ ≤ D) (hg : MemLp g 2 μ ∧ lpNorm g 2 μ ≤ A) :
      lpNorm (a * g) 2 volume ≤ D * A :=
    (cutoff_mul_localL2 (hCut ht) hD ha hg.1).trans (mul_le_mul_of_nonneg_left hg.2 hD)
  have hbd : ∀ x, ‖b x‖ ≤ D := fun x => (hD₀b x).trans hle₀
  have hb₁ (i : Axis) : ∀ x, ‖partialD b i x‖ ≤ D := fun x => (hD₁b i x).trans (hle₁ i)
  have hb₂ (i j : Axis) : ∀ x, ‖partialD (partialD b i) j x‖ ≤ D :=
    fun x => (hD₂b i j x).trans (hle₂ i j)
  have hf₁ (i : Axis) : ContDiff ℝ 1 (partialD f i) := partialD_smooth hf i
  have hf₂ (i j : Axis) : Continuous (partialD (partialD f i) j) :=
    (partialD_smooth (m := 0) (hf₁ i) j).continuous
  have hmem {a g : Function3} (ha : Continuous a) (hg : Continuous g)
      (h : HasCompactSupport a) : MemLp (a*g) 2 volume :=
    (ha.mul hg).memLp_of_hasCompactSupport (h.mul_right (f' := g))
  have hbC : HasCompactSupport b := β.hasCompactSupport
  have hb₁C (i : Axis) : HasCompactSupport (partialD b i) := hbC.fderiv_apply ℝ (axis i)
  have hb₂C (i j : Axis) : HasCompactSupport (partialD (partialD b i) j) :=
    (hb₁C i).fderiv_apply ℝ (axis j)
  have hF : ContDiff ℝ 2 F := hb.mul hf
  have hFC : HasCompactSupport F := hbC.mul_right (f' := f)
  have hFF (i : Axis) : partialD F i = partialD b i * f + b * partialD f i := by
    funext x
    change partialD (fun y => b y * f y) i x = partialD b i x * f x + b x * partialD f i x
    rw [partialD_mul (hb.differentiable (by decide) x) (hf.differentiable (by decide) x) i]
    ring
  have hFirst (i : Axis) : lpNorm (partialD F i) 2 volume ≤ 2 * (D * A) := by
    rw [hFF]
    refine (lpNorm_add_le (hmem (hB i).continuous hf.continuous (hb₁C i)) (by norm_num)).trans ?_
    calc
      _ ≤ D * A + D * A := add_le_add (hLocal (hs₁ i) (hb₁ i) h₀) (hLocal hs hbd (h₁ i))
      _ = _ := by ring
  have hSecond (i j : Axis) : lpNorm (partialD (partialD F i) j) 2 volume ≤ 4 * (D * A) := by
    have hEq : partialD (partialD F i) j =
        (partialD (partialD b i) j * f + partialD b i * partialD f j) +
        (partialD b j * partialD f i + b * partialD (partialD f i) j) := by
      rw [hFF]
      funext x
      have hbi := (hB i).differentiable one_ne_zero x
      have hfi := (hf₁ i).differentiable one_ne_zero x
      have hb' := hb.differentiable (by decide) x
      have hf' := hf.differentiable (by decide) x
      have hAdd :
          partialD (partialD b i * f + b * partialD f i) j x =
            partialD (partialD b i * f) j x + partialD (b * partialD f i) j x := by
        exact congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis j))
          (fderiv_add (hbi.mul hf') (hb'.mul hfi))
      rw [hAdd]
      change partialD (fun y => partialD b i y * f y) j x +
        partialD (fun y => b y * partialD f i y) j x = _
      rw [partialD_mul hbi hf', partialD_mul hb' hfi]
      simp only [Pi.add_apply, Pi.mul_apply]
      ring
    rw [hEq]
    have hm₁ := hmem (hBB i j) hf.continuous (hb₂C i j)
    have hm₂ := hmem (hB i).continuous (hf₁ j).continuous (hb₁C i)
    have hm₃ := hmem (hB j).continuous (hf₁ i).continuous (hb₁C j)
    refine (lpNorm_add_le (hm₁.add hm₂) (by norm_num)).trans ?_
    refine (add_le_add (lpNorm_add_le hm₁ (by norm_num)) (lpNorm_add_le hm₃ (by norm_num))).trans ?_
    calc
      _ ≤ (D*A + D*A) + (D*A + D*A) := add_le_add
        (add_le_add (hLocal (hs₂ i j) (hb₂ i j) h₀) (hLocal (hs₁ i) (hb₁ i) (h₁ j)))
        (add_le_add (hLocal (hs₁ j) (hb₁ j) (h₁ i)) (hLocal hs hbd (h₂ i j)))
      _ = _ := by ring
  have hb0 : β (0 : Space3) = 1 :=
    β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
  have hf0 : F 0 = f 0 := by simp [F,b,hb0]
  rw [← hf0]
  refine (hPoint F hF (hF.continuous.memLp_of_hasCompactSupport hFC)
    (fun i => ((partialD_smooth (m := 1) hF i).continuous).memLp_of_hasCompactSupport
      (hFC.fderiv_apply ℝ (axis i)))
    (fun i j => (partialD_smooth (m := 0) (partialD_smooth (m := 1) hF i) j).continuous.memLp_of_hasCompactSupport ((hFC.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis j))) 0).trans ?_
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (Finset.sum_le_sum fun i _ => hFirst i)
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hSecond i j)) hL.le).trans
  simp only [Finset.sum_const, Finset.card_univ, Axis, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  nlinarith [mul_nonneg hL.le hA]

/-- The centre value of a wave slot is controlled by a local energy
density coercive on its spatial jet through order two. -/
theorem exists_carrierExterior_pointwise_of_energy {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ (f E : Function3), ContDiff ℝ 2 f → Continuous E →
      ∀ {a A : ℝ}, 0 < a → 0 ≤ A →
        (∀ x ∈ ball (0 : Space3) r, a * ‖f x‖ ^ 2 ≤ E x ∧
          (∀ i, a * ‖partialD f i x‖ ^ 2 ≤ E x) ∧
          (∀ i j, a * ‖partialD (partialD f i) j x‖ ^ 2 ≤ E x)) →
        (∫ x in ball (0 : Space3) r, E x) ≤ a * A ^ 2 → ‖f 0‖ ≤ C * A := by
  obtain ⟨C,hC,hPoint⟩ := exists_carrierExterior_pointwise_of_spatialL2 hr
  refine ⟨C,hC,fun f E hf hE a A ha hA hDom hEnergy => hPoint f hf A hA ?_ ?_ ?_⟩
  · exact carrierExterior_localL2_of_energy ha hA hf.continuous hE
      (fun x hx => (hDom x hx).1) hEnergy
  · intro i
    exact carrierExterior_localL2_of_energy ha hA (partialD_smooth (m := 1) hf i).continuous hE
      (fun x hx => (hDom x hx).2.1 i) hEnergy
  · intro i j
    exact carrierExterior_localL2_of_energy ha hA
      (partialD_smooth (m := 0) (partialD_smooth (m := 1) hf i) j).continuous hE
      (fun x hx => (hDom x hx).2.2 i j) hEnergy

end QG.Scalar.Geometry.AuxiliaryPrice
