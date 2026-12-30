import QG.Scalar.Scattering.Reserves.MeasurableCellSplice

/-! Fixed-vector measurability of the exact upper-cell spectral polar. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical Topology

namespace QG.Scalar.Scattering

open Canonical Canonical.UpperClock

open private overlapResolution overlapResolution_coordinate overlap_selfAdjoint overlapInverseRoot
  overlapInverseRoot_bb overlapEvent from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private spectralContinuousHom spectralContinuousHom_continuous
  continuousSymbol_bounded from QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar
open private projection_norm_le_one from QG.Scalar.Scattering.UpperClock.Operators.UpperFitCompletion
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice
open private measurable_adjoint_fixed from QG.Scalar.Scattering.Reserves.MeasurableCellSplice

variable {A : Type*} [MeasurableSpace A] {H : Hilbert} [MeasurableSpace H.E] [BorelSpace H.E]

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private instance diskCompact : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

private def spectrumToDisk (X Z : Op H) (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z) :
    C(spectrum ℂ (X*Z*X), Disk) := by
  have hmul {p q : ℝ} (hp : p ≤ 1) (hq₀ : 0 ≤ q) (hq : q ≤ 1) : p * q ≤ 1 :=
    (mul_le_of_le_one_left hq₀ hp).trans hq
  have hXZ : ‖X * Z‖ ≤ 1 := (norm_mul_le _ _).trans
    (hmul (projection_norm_le_one hX) (norm_nonneg _) (projection_norm_le_one hZ))
  have hT : ‖X * Z * X‖ ≤ 1 := (norm_mul_le _ _).trans
    (hmul hXZ (norm_nonneg _) (projection_norm_le_one hX))
  have hOne : ‖(1 : Op H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hs (z : spectrum ℂ (X*Z*X)) : z.val ∈ Disk := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_mul_of_mem z.property).trans (hmul hT (norm_nonneg _) hOne)
  exact ⟨fun z => ⟨z.val, hs z⟩, continuous_subtype_val.subtype_mk hs⟩

set_option maxHeartbeats 1000000 in
private theorem measurable_overlapContinuous (X Z : A → Op H)
    (hX : ∀ q, CellFrame.IsProjection (X q)) (hZ : ∀ q, CellFrame.IsProjection (Z q))
    (hXm : ∀ v, Measurable (fun q => X q v)) (hZm : ∀ v, Measurable (fun q => Z q v))
    (f : C(Disk, ℂ)) (v : H.E) :
    Measurable (fun q => (overlapResolution (X q) (Z q) (hX q) (hZ q)).bounded
      (f.comp (spectrumToDisk (X q) (Z q) (hX q) (hZ q))) v) := by
  let S q := overlapResolution (X q) (Z q) (hX q) (hZ q)
  let D q := spectrumToDisk (X q) (Z q) (hX q) (hZ q)
  let T (q : A) (g : C(Disk, ℂ)) := spectralContinuousHom (S q) (g.comp (D q))
  have hId (q : A) : T q (.restrict Disk (.id ℂ)) = X q * Z q * X q :=
    overlapResolution_coordinate (X q) (Z q) (hX q) (hZ q)
  have hTm (w : H.E) : Measurable (fun q => (X q * Z q * X q) w) :=
    measurable_operatorFamily_apply hXm (measurable_operatorFamily_apply hZm (hXm w))
  have hAll (g : C(Disk, ℂ)) : ∀ w, Measurable (fun q => T q g w) := by
    induction g using ContinuousMap.induction_on with
    | const z =>
      intro w
      have hz (q : A) : T q (.const Disk z) w = z • w := by
        rw [show T q (.const Disk z) = spectralContinuousHom (S q) (algebraMap ℂ _ z) by rfl]
        rw [AlgHomClass.commutes]
        rfl
      simp_rw [hz]
      exact measurable_const
    | id =>
      intro w
      simp_rw [hId]
      exact hTm w
    | star_id =>
      intro w
      have hs (q : A) : T q (star (.restrict Disk (.id ℂ))) = X q * Z q * X q := by
        rw [show T q (star (.restrict Disk (.id ℂ))) = star (T q (.restrict Disk (.id ℂ))) by
          unfold T
          rw [← map_star]
          rfl, hId, (overlap_selfAdjoint _ _ (hX q) (hZ q)).star_eq]
      simp_rw [hs]
      exact hTm w
    | add g f hg hf =>
      intro w
      have he (q : A) : T q (g + f) w = T q g w + T q f w := by
        unfold T
        rw [show (g + f).comp (D q) = g.comp (D q) + f.comp (D q) from rfl, map_add, add_apply]
      simp_rw [he]
      exact (hg w).add (hf w)
    | mul g f hg hf =>
      intro w
      have he (q : A) : T q (g * f) w = T q g (T q f w) := by
        unfold T
        rw [show (g * f).comp (D q) = g.comp (D q) * f.comp (D q) from rfl, map_mul]
        rfl
      simp_rw [he]
      exact measurable_operatorFamily_apply hg (hf w)
    | closure hh g =>
      intro w
      have hc : g ∈ closure ((polynomialFunctions Disk).starClosure : Set C(Disk, ℂ)) := by
        change g ∈ ((polynomialFunctions Disk).starClosure.topologicalClosure : Set C(Disk, ℂ))
        rw [polynomialFunctions.starClosure_topologicalClosure]
        trivial
      obtain ⟨fs, hfs, hlim⟩ := mem_closure_iff_seq_limit.mp hc
      refine measurable_of_tendsto_metrizable (fun n => hh (fs n) (hfs n) w) (tendsto_pi_nhds.mpr fun q => ?_)
      let : CompactSpace (spectrum ℂ (X q * Z q * X q)) := isCompact_iff_compactSpace.mp
        (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (X q * Z q * X q))
      have hD : Continuous (fun g : C(Disk, ℂ) => g.comp (D q)) :=
        ContinuousMap.continuous_precomp (D q)
      exact (((ContinuousLinearMap.apply ℂ H.E w).continuous.comp
        ((spectralContinuousHom_continuous (S q)).comp hD)).tendsto g).comp hlim
  exact hAll f v

private def fitRamp (a : ℝ) (n : ℕ) (r : ℝ) : ℝ := min 1 (max 0 (1 + n * (r - a)))

private def fitTest (a : ℝ) (ha : 0 < a) (n : ℕ) : C(Disk, ℂ) :=
  ⟨fun z => ((fitRamp a n z.val.re * (Real.sqrt (max a z.val.re))⁻¹ : ℝ) : ℂ), by
    apply Complex.continuous_ofReal.comp
    apply Continuous.mul
    · unfold fitRamp
      fun_prop
    · fun_prop (disch := exact fun z => (Real.sqrt_pos_of_pos (ha.trans_le (le_max_left a z.val.re))).ne')⟩

private theorem norm_fitTest_le {a : ℝ} (ha : 0 < a) (n : ℕ) (z : Disk) :
    ‖fitTest a ha n z‖ ≤ (Real.sqrt a)⁻¹ := by
  have hr : 0 ≤ fitRamp a n z.val.re := le_min (by norm_num) (le_max_left _ _)
  have hn : 0 ≤ (Real.sqrt (max a z.val.re))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [fitTest, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr hn)]
  exact (mul_le_of_le_one_left hn (min_le_left _ _)).trans
    (inv_anti₀ (Real.sqrt_pos_of_pos ha) (Real.sqrt_le_sqrt (le_max_left _ _)))

omit [MeasurableSpace H.E] [BorelSpace H.E] in
private theorem fitTest_tendsto (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : 0 < a) (z : spectrum ℂ (X * Z * X)) :
    Tendsto (fun n => fitTest a ha n (spectrumToDisk X Z hX hZ z)) atTop
      (𝓝 (overlapInverseRoot a z)) := by
  have he (n : ℕ) : fitTest a ha n (spectrumToDisk X Z hX hZ z) =
      (fitRamp a n z.val.re * (Real.sqrt (max a z.val.re))⁻¹ : ℝ) := rfl
  by_cases hz : z.val.re < a
  · rw [overlapInverseRoot, ite_eq_right (show z ∉ overlapEvent a from not_le.mpr hz)]
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (a - z.val.re))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : 1 / (a - z.val.re) ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    have ht := (div_le_iff₀ (sub_pos.mpr hz)).mp hh
    have hc : 1 + (n : ℝ) * (z.val.re - a) ≤ 0 := by linarith only [ht]
    rw [he, fitRamp, max_eq_left hc, min_eq_right (by norm_num : (0 : ℝ) ≤ 1), zero_mul,
      Complex.ofReal_zero]
  · have hy : a ≤ z.val.re := le_of_not_gt hz
    rw [overlapInverseRoot, ite_eq_left (show z ∈ overlapEvent a from hy)]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      change (↑((Real.sqrt z.val.re)⁻¹) : ℂ) = fitTest a ha n (spectrumToDisk X Z hX hZ z)
      have hc : 1 ≤ 1 + (n : ℝ) * (z.val.re - a) := le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hy))
      rw [he, fitRamp, max_eq_right ((by norm_num : (0 : ℝ) ≤ 1).trans hc), min_eq_left hc,
        one_mul, max_eq_right hy]

/-- Applied strong measurability of the exact spectral polar, including at the
inclusive overlap threshold, follows from the two measurable cell projections. -/
theorem measurable_fittedPartial_of_fixedVectors (X Z : A → Op H)
    (hX : ∀ q, CellFrame.IsProjection (X q)) (hZ : ∀ q, CellFrame.IsProjection (Z q))
    (hXm : ∀ v, Measurable (fun q => X q v)) (hZm : ∀ v, Measurable (fun q => Z q v))
    {a : ℝ} (ha : 0 < a) (v : H.E) :
    Measurable (fun q => fittedPartial (X q) (Z q) (hX q) (hZ q) a v) := by
  apply measurable_operatorFamily_apply hZm
  apply measurable_operatorFamily_apply hXm
  apply measurable_of_tendsto_metrizable (fun n =>
    measurable_overlapContinuous X Z hX hZ hXm hZm (fitTest a ha n) v)
  refine tendsto_pi_nhds.mpr (fun q => ?_)
  let S := overlapResolution (X q) (Z q) (hX q) (hZ q)
  let D := spectrumToDisk (X q) (Z q) (hX q) (hZ q)
  have : CompactSpace (spectrum ℂ (X q * Z q * X q)) := isCompact_iff_compactSpace.mp
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (X q * Z q * X q))
  exact boundedTendsto S (fun n => continuousSymbol_bounded ((fitTest a ha n).comp D))
    (overlapInverseRoot_bb ha) v (C := (Real.sqrt a)⁻¹)
    (Eventually.of_forall fun n => ae_of_all _ fun z => norm_fitTest_le ha n (D z))
    (ae_of_all _ (fitTest_tendsto (X q) (Z q) (hX q) (hZ q) ha))

/-- The same data measure the exact retained initial projection. -/
theorem measurable_goodOverlap_of_fixedVectors (X Z : A → Op H)
    (hX : ∀ q, CellFrame.IsProjection (X q)) (hZ : ∀ q, CellFrame.IsProjection (Z q))
    (hXm : ∀ v, Measurable (fun q => X q v)) (hZm : ∀ v, Measurable (fun q => Z q v))
    {a : ℝ} (ha : 0 < a) (v : H.E) :
    Measurable (fun q => goodOverlap (X q) (Z q) (hX q) (hZ q) a v) := by
  simp_rw [← fittedPartial_initial _ _ _ _ ha]
  exact measurable_operatorFamily_apply (measurable_adjoint_fixed
    (measurable_fittedPartial_of_fixedVectors X Z hX hZ hXm hZm ha))
    (measurable_fittedPartial_of_fixedVectors X Z hX hZ hXm hZm ha v)


end QG.Scalar.Scattering
