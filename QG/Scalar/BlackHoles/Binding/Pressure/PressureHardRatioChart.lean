import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardLengthSlab

/-! Local hard-chart volume in total-length and relative-length coordinates. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open MeasureTheory.Measure (IsAddHaarMeasure addHaarScalarFactor
  addHaarScalarFactor_pos_of_isAddHaarMeasure isAddLeftInvariant_eq_smul)
open scoped Classical ENNReal NNReal Topology

namespace QG.Scalar.Binding.PressureHardRatioChart

open PressureHardCartesianChart PressureHardLengthSlab

/-- The Cartesian volume comparison survives the exact total-length split
and is uniform on every measurable subset of the chart neighborhood. -/
theorem exists_totalLength_volumeChart {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v]) :
    ∃ (K : Submodule ℝ (Shell n))
      (E : OpenPartialHomeomorph (Shell n) ((ℝ × (Fin n → ℝ)) × K))
      (U : Set (Shell n)) (a b : ℝ≥0∞),
      IsOpen U ∧ x ∈ U ∧ U ⊆ E.source ∧
      (∀ y, (E y).1 = totalSplit n (rawLengths n y)) ∧
      0 < a ∧ a < ⊤ ∧ 0 < b ∧ b < ⊤ ∧
      ∀ S ⊆ U, MeasurableSet S →
        let ν := ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))).prod
          (Measure.addHaar (G := K))
        a * volume S ≤ ν (E '' S) ∧ ν (E '' S) ≤ b * volume S := by
  obtain ⟨K, E, U, a, b, hU, hxU, hSource, hLengths, ha, hat, hb, hbt, hBound⟩ :=
    exists_rawLength_volumeChart x hx huv hpair
  let D := (totalSplit n).prodCongr (ContinuousLinearEquiv.refl ℝ K)
  let E' := E.transHomeomorph D.toHomeomorph
  let ν := (volume : Measure (Fin (n + 1) → ℝ)).prod (Measure.addHaar (G := K))
  let ν₀ := (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))
  let ν' := ν₀.prod (Measure.addHaar (G := K))
  let μ := Measure.map D ν
  let _ : IsAddHaarMeasure (volume : Measure (Fin (n + 1) → ℝ)) :=
    isAddHaarMeasure_volume_pi _
  let _ : IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) :=
    isAddHaarMeasure_volume_pi _
  let _ : IsAddHaarMeasure (volume : Measure ℝ) := by infer_instance
  let _ : IsAddHaarMeasure ν := by
    dsimp only [ν]
    infer_instance
  let _ : IsAddHaarMeasure ν₀ := Measure.prod.instIsAddHaarMeasure _ _
  let _ : IsAddHaarMeasure ν' := Measure.prod.instIsAddHaarMeasure ν₀ _
  let _ : IsAddHaarMeasure μ := D.isAddHaarMeasure_map ν
  let C : ℝ≥0∞ := (addHaarScalarFactor μ ν' : ℝ≥0)
  have hC : 0 < C := ENNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν')
  have hCt : C < ⊤ := ENNReal.coe_lt_top
  have hμ : μ = C • ν' := isAddLeftInvariant_eq_smul _ _
  have hi : 0 < C⁻¹ := ENNReal.inv_pos.mpr hCt.ne
  have hit : C⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hC
  refine ⟨K, E', U, C⁻¹ * a, C⁻¹ * b, hU, hxU, hSource, ?_,
    ENNReal.mul_pos hi.ne' ha.ne', ENNReal.mul_lt_top hit hat,
    ENNReal.mul_pos hi.ne' hb.ne', ENNReal.mul_lt_top hit hbt, ?_⟩
  · intro y
    change totalSplit n (E y).1 = _
    rw [hLengths]
  · intro S hS hSm
    have hImage : E' '' S = D '' (E '' S) := (image_image D E S).symm
    have hMeasure : C * ν' (E' '' S) = ν (E '' S) := by
      rw [hImage]
      calc
        _ = μ (D '' (E '' S)) := by rw [hμ, Measure.smul_apply, smul_eq_mul]
        _ = ν (D ⁻¹' (D '' (E '' S))) :=
          D.toHomeomorph.toMeasurableEquiv.map_apply _
        _ = ν (E '' S) := by rw [D.injective.preimage_image]
    obtain ⟨hLower, hUpper⟩ := hBound S hS hSm
    rw [← hMeasure] at hLower hUpper
    constructor
    · simpa only [← mul_assoc, ENNReal.inv_mul_cancel hC.ne' hCt.ne, one_mul]
        using mul_le_mul_right hLower C⁻¹
    · simpa only [← mul_assoc, ENNReal.inv_mul_cancel hC.ne' hCt.ne, one_mul]
        using mul_le_mul_right hUpper C⁻¹

/-- Only the selected widths enter the shrinking part of the product volume.
The factor is independent of the centre and is positive and finite for a
nontrivial positive total-length interval and positive transverse widths. -/
theorem ratioSlab_power {n : ℕ} (s : Finset (Fin n)) {v a b : ℝ}
    (hv : 0 < v) (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ (x : Fin n → ℝ) {w : ℝ}, 0 ≤ w →
      (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) (ratioSlab s x v w a b) =
        C * ENNReal.ofReal w ^ s.card := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let f (t : ℝ) := ENNReal.ofReal (2 * t) ^ s.card * ENNReal.ofReal (2 * v) ^ (n - s.card)
  have hf : Measurable f := ((measurable_const.mul measurable_id).ennreal_ofReal.pow_const _).mul_const _
  have hInterval : μ univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have hBelow : f a * μ univ ≤ ∫⁻ t, f t ∂μ := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    dsimp only [f]
    gcongr
    exact ht.1
  have hAbove : ∫⁻ t, f t ∂μ ≤ f b * μ univ := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    dsimp only [f]
    gcongr
    exact ht.2
  have hPos : 0 < f a := ENNReal.mul_pos
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hTop : f b < ⊤ := ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  refine ⟨∫⁻ t, f t ∂μ, ?_, ?_, ?_⟩
  · exact (ENNReal.mul_pos hPos.ne' (by rw [hInterval]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')).trans_le hBelow
  · exact hAbove.trans_lt (ENNReal.mul_lt_top hTop (by rw [hInterval]; exact ENNReal.ofReal_lt_top))
  · intro x w hw
    rw [ratioSlab_volume, ← lintegral_mul_const _ hf]
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    have ht₀ : 0 ≤ 2 * t := by linarith [ht.1]
    dsimp only
    rw [ENNReal.ofReal_mul ht₀, mul_pow]
    dsimp only [f]
    exact mul_right_comm _ _ _

/-- In every neighborhood of a unit-total chart point, there is a common
positive total-length interval and transverse ball for all nearby slab
centres and all sufficiently small selected half-widths. -/
theorem uniform_ratioSlabs {n : ℕ} {Y : Type*} [PseudoMetricSpace Y]
    {W : Set ((ℝ × (Fin n → ℝ)) × Y)} (hW : IsOpen W)
    {x₀ : Fin n → ℝ} (h₀ : ‖x₀‖ ≤ 1) {z₀ : Y}
    (hMem : ((1, x₀), z₀) ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ (s : Finset (Fin n)) {x : Fin n → ℝ}, dist x x₀ ≤ ε → ∀ {w : ℝ},
        0 ≤ w → w ≤ ε →
        ratioSlab s x ε w (1 - ε) (1 + ε) ×ˢ Metric.ball z₀ ε ⊆ W := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hMem)
  let ε := min (r / 8) (1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hεr : ε ≤ r / 8 := min_le_left _ _
  have hε₁ : ε ≤ 1 / 4 := min_le_right _ _
  refine ⟨ε, hε, hε₁, ?_⟩
  intro s x hx w hw hwε
  rintro ⟨⟨t, y⟩, z⟩ ⟨hY, hZ⟩
  obtain ⟨ht, hY⟩ := hY
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  have ht₂ : t ≤ 2 := by linarith [ht.2]
  have ht₁ : |t - 1| ≤ ε := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hx' (i : Fin n) : |x i - x₀ i| ≤ ε := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x - x₀) i).trans (by simpa only [dist_eq_norm] using hx)
  have hy (i : Fin n) : |y i - x₀ i| ≤ 5 * ε := by
    have hi := hY i
    by_cases h : i ∈ s
    · simp only [lengthWindow, h, ↓reduceIte] at hi
      have h1 : |y i - t * x i| ≤ t * w := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have h2 : |t * (x i - x₀ i)| ≤ 2 * ε := by
        rw [abs_mul, abs_of_nonneg ht₀]
        exact mul_le_mul ht₂ (hx' i) (abs_nonneg _) (by norm_num)
      have h3 : |(t - 1) * x₀ i| ≤ ε := by
        rw [abs_mul, ← mul_one ε]
        exact mul_le_mul ht₁ (by simpa only [Real.norm_eq_abs] using
          (norm_le_pi_norm x₀ i).trans h₀) (abs_nonneg _) hε.le
      calc
        |y i - x₀ i| =
            |(y i - t * x i) + (t * (x i - x₀ i) + (t - 1) * x₀ i)| := by
          congr 1
          ring
        _ ≤ |y i - t * x i| + (|t * (x i - x₀ i)| + |(t - 1) * x₀ i|) :=
          (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ ≤ 5 * ε := by
          have h4 := mul_le_mul ht₂ hwε hw (by norm_num : 0 ≤ (2 : ℝ))
          linarith
    · simp only [lengthWindow, h, ↓reduceIte] at hi
      have h1 : |y i - x i| ≤ ε := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      exact (abs_sub_le _ _ _).trans (by linarith [hx' i])
  have hY' : dist y x₀ ≤ 5 * ε := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hy
  apply hBall
  change max (max (dist t 1) (dist y x₀)) (dist z z₀) < r
  rw [max_lt_iff, max_lt_iff, Real.dist_eq]
  exact ⟨⟨ht₁.trans_lt (by linarith), hY'.trans_lt (by linarith)⟩,
    (show dist z z₀ < ε from hZ).trans (by linarith)⟩

/-- A single Cartesian neighborhood has matching width powers for the local
mass of the relative-length slabs. The neighborhood can be chosen inside
any prescribed open part of the rest chart. -/
theorem exists_cartesian_ratio_bounds {n : ℕ} (x : Shell n)
    (hx : ∀ i, vacancyRestClose x i ≠ 0) {u v : Fin (n + 1)} (huv : u ≠ v)
    (hpair : LinearIndependent ℝ ![vacancyRestClose x u, vacancyRestClose x v])
    (hTotal : (totalSplit n (rawLengths n x)).1 = 1)
    {G : Set (Shell n)} (hG : IsOpen G) (hxG : x ∈ G) :
    ∃ (U : Set (Shell n)) (ε : ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧ 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ s : Finset (Fin n), ∃ A B : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧ 0 < B ∧ B < ⊤ ∧
      ∀ (y : Fin n → ℝ), dist y (totalSplit n (rawLengths n x)).2 ≤ ε → ∀ {w : ℝ},
        0 ≤ w → w ≤ ε →
        let P := U ∩
          (fun q => totalSplit n (rawLengths n q)) ⁻¹' ratioSlab s y ε w (1 - ε) (1 + ε)
        A * ENNReal.ofReal w ^ s.card ≤ volume P ∧
          volume P ≤ B * ENNReal.ofReal w ^ s.card := by
  obtain ⟨K, E, U₀, a, b, hU₀, hxU₀, hSource, hCoord, ha, hat, hb, hbt, hBound⟩ :=
    exists_totalLength_volumeChart x hx huv hpair
  let z₀ := (E x).2
  let g (q : Shell n) := totalSplit n (rawLengths n q)
  let x₀ := (g x).2
  have hx₀ : ‖x₀‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    have hsum := hTotal
    rw [totalSplit_apply] at hsum
    intro i
    change ‖(totalSplit n (rawLengths n x)).2 i‖ ≤ 1
    rw [totalSplit_apply]
    change |‖vacancyRestClose x i.castSucc‖| ≤ 1
    rw [abs_of_nonneg (norm_nonneg _), ← hsum]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (vacancyRestClose x j)) (Finset.mem_univ _)
  let Z : Set ((ℝ × (Fin n → ℝ)) × K) := univ ×ˢ Metric.ball z₀ 1
  let U := (U₀ ∩ G) ∩ (E.source ∩ E ⁻¹' Z)
  have hU : IsOpen U := (hU₀.inter hG).inter
    (E.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball))
  have hxU : x ∈ U := ⟨⟨hxU₀, hxG⟩, hSource hxU₀, mem_univ _, Metric.mem_ball_self zero_lt_one⟩
  have hUU (q : Shell n) (hq : q ∈ U) : q ∈ U₀ := hq.1.1
  have hUE : U ⊆ E.source := fun q hq => hq.2.1
  have hEOpen := E.isOpen_image_of_subset_source hU hUE
  have hPoint : ((1, x₀), z₀) ∈ E '' U := by
    have he : E x = ((1, x₀), z₀) := Prod.ext
      ((hCoord x).trans (Prod.ext hTotal rfl)) rfl
    exact ⟨x, hxU, he⟩
  obtain ⟨ε, hε, hε₁, hSmall⟩ := uniform_ratioSlabs hEOpen hx₀ hPoint
  refine ⟨U, ε, hU, hxU, fun _ hy => hy.1.2, hε, hε₁, ?_⟩
  let haar := Measure.addHaar (G := K)
  let V₀ := haar (Metric.ball z₀ ε)
  let V₁ := haar (Metric.ball z₀ 1)
  let μ := (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))
  let ν := μ.prod haar
  have hV₀ : 0 < V₀ := Metric.measure_ball_pos haar z₀ hε
  have hV₁ : 0 < V₁ := Metric.measure_ball_pos haar z₀ zero_lt_one
  have hV₀t : V₀ < ⊤ := measure_ball_lt_top
  have hV₁t : V₁ < ⊤ := measure_ball_lt_top
  have hg : Continuous g := (totalSplit n).continuous.comp
    (continuous_pi fun i => ((continuous_apply i).comp (vacancyRestClose_continuous n)).norm)
  intro s
  obtain ⟨C, hC, hCt, hMass⟩ := ratioSlab_power s hε
    (show 0 < 1 - ε by linarith) (show 1 - ε < 1 + ε by linarith)
  have hA : 0 < b⁻¹ := ENNReal.inv_pos.mpr hbt.ne
  have hAt : b⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr hb
  have hB : 0 < a⁻¹ := ENNReal.inv_pos.mpr hat.ne
  have hBt : a⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr ha
  refine ⟨b⁻¹ * (C * V₀), a⁻¹ * (C * V₁),
    ENNReal.mul_pos hA.ne' (ENNReal.mul_pos hC.ne' hV₀.ne').ne',
    ENNReal.mul_lt_top hAt (ENNReal.mul_lt_top hCt hV₀t),
    ENNReal.mul_pos hB.ne' (ENNReal.mul_pos hC.ne' hV₁.ne').ne',
    ENNReal.mul_lt_top hBt (ENNReal.mul_lt_top hCt hV₁t), ?_⟩
  intro y hy w hw hwε
  let D := ratioSlab s y ε w (1 - ε) (1 + ε)
  let P := U ∩ g ⁻¹' D
  let D₀ := D ×ˢ Metric.ball z₀ ε
  let D₁ := D ×ˢ Metric.ball z₀ 1
  have hD : MeasurableSet D := ratioSlab_measurable _ _ _ _ _ _
  have hP : MeasurableSet P := hU.measurableSet.inter (hD.preimage hg.measurable)
  have hPsub : P ⊆ U₀ := fun q hq => hUU q hq.1
  have hImageUp : E '' P ⊆ D₁ := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hq.1.2.2.2⟩
    rw [hCoord q]
    exact hq.2
  have hImageDown : D₀ ⊆ E '' P := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hSmall s hy hw hwε hp
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    change totalSplit n (rawLengths n q) ∈ D
    rw [← hCoord q]
    exact hp.1
  have hMass₀ : ν D₀ = (C * V₀) * ENNReal.ofReal w ^ s.card := by
    change μ.prod haar (D ×ˢ Metric.ball z₀ ε) = _
    rw [Measure.prod_prod, hMass y hw, mul_right_comm]
  have hMass₁ : ν D₁ = (C * V₁) * ENNReal.ofReal w ^ s.card := by
    change μ.prod haar (D ×ˢ Metric.ball z₀ 1) = _
    rw [Measure.prod_prod, hMass y hw, mul_right_comm]
  obtain ⟨hLow, hUp⟩ := hBound P hPsub hP
  have hL := (measure_mono (μ := ν) hImageDown).trans hUp
  have hH := hLow.trans (measure_mono (μ := ν) hImageUp)
  rw [hMass₀] at hL
  rw [hMass₁] at hH
  constructor
  · simpa only [← mul_assoc, ENNReal.inv_mul_cancel hb.ne' hbt.ne, one_mul]
      using mul_le_mul_right hL b⁻¹
  · simpa only [← mul_assoc, ENNReal.inv_mul_cancel ha.ne' hat.ne, one_mul]
      using mul_le_mul_right hH a⁻¹

end QG.Scalar.Binding.PressureHardRatioChart
