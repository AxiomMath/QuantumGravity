import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyMovingFrame
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The measured joint coefficient space of a framed physical vacancy. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped ENNReal BigOperators

namespace QG.Scalar.Binding

abbrev VacancyFrameCoordinates := VacancyTotals × VacancySO3

/-- The exact physical totals and the proper rotation of the centered shape. -/
def vacancyFrameCoordinates {m : ℕ} (c : Constants) (k : Shell (m + 2)) :
    VacancyFrameCoordinates :=
  (vacancyTotals c k, vacancyShellFrameMatrix k)

theorem vacancyFrameCoordinates_measurable {m : ℕ} (c : Constants) :
    Measurable (vacancyFrameCoordinates (m := m) c) :=
  (vacancyTotals_measurable c _).prodMk (vacancyShellFrameMatrix_measurable m)

/-- The physical domain of one side of a vacancy patch in an assigned strip. -/
def vacancyFrameStrip {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2))) :
    Set (Shell (m + 2)) :=
  vacancyTotals c ⁻¹' vacancyRegion I ∩ S

theorem vacancyFrameStrip_measurable {m : ℕ} (c : Constants) {I : Set ℝ}
    (hI : MeasurableSet I) {S : Set (Shell (m + 2))} (hS : MeasurableSet S) :
    MeasurableSet (vacancyFrameStrip c I S) :=
  ((vacancyTotals_measurable c _) (vacancyRegion_measurable hI)).inter hS

/-- Joint Lebesgue and probability Haar reference, restricted to the allowed totals. -/
def vacancyFrameReference (I : Set ℝ) : Measure VacancyFrameCoordinates :=
  ((volume : Measure VacancyTotals).restrict (vacancyRegion I)).prod vacancySO3Haar

instance vacancyFrameReference_sigmaFinite (I : Set ℝ) :
    SigmaFinite (vacancyFrameReference I) := by
  unfold vacancyFrameReference
  infer_instance

/-- The actual joint totals and frame law induced by the labelled Cartesian measure. -/
def vacancyFrameJoint {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2))) :
    Measure VacancyFrameCoordinates :=
  Measure.map (vacancyFrameCoordinates c) (volume.restrict (vacancyFrameStrip c I S))

/-- Disintegration of the exact joint pushforward on any measurable joint event. -/
theorem vacancyFrameJoint_apply {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    {A : Set VacancyFrameCoordinates} (hA : MeasurableSet A) :
    vacancyFrameJoint c I S A = ∫⁻ z in vacancyRegion I,
      vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals z) S
        (Prod.mk z ⁻¹' A) := by
  let Z := vacancyRegion I
  let D := vacancyPhysicalDisintegration c (m + 1)
  let T : Set (VacancyTotals × Shell (m + 2)) :=
    (fun x => (x.1, vacancyShellFrameMatrix x.2)) ⁻¹' A ∩ Z ×ˢ S
  have hZ := vacancyRegion_measurable hI
  have hF : Measurable (fun x : VacancyTotals × Shell (m + 2) =>
      (x.1, vacancyShellFrameMatrix x.2)) :=
    measurable_fst.prodMk ((vacancyShellFrameMatrix_measurable m).comp measurable_snd)
  have hT : MeasurableSet T := (hF hA).inter (hZ.prod hS)
  let G : (VacancyTotals × Shell (m + 2)) → ℝ≥0∞ := T.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hT
  let mapShell : Shell (m + 2) → VacancyTotals × Shell (m + 2) :=
    fun k => (vacancyTotals c k, k)
  have hmapShell : Measurable mapShell := (vacancyTotals_measurable c _).prodMk measurable_id
  have hgraph := D.graph G hG
  change (∫⁻ k, G (mapShell k)) = ∫⁻ z, ∫⁻ k, G (z, k) ∂D.atTotals z at hgraph
  have hleft : vacancyFrameJoint c I S A = ∫⁻ k, G (mapShell k) := by
    rw [vacancyFrameJoint, Measure.map_apply (vacancyFrameCoordinates_measurable c) hA,
      Measure.restrict_apply (vacancyFrameCoordinates_measurable c hA)]
    change volume (mapShell ⁻¹' T) = ∫⁻ k, G (mapShell k)
    change volume (mapShell ⁻¹' T) =
      ∫⁻ k, (mapShell ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) k
    rw [lintegral_indicator (hmapShell hT), lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hright (z : VacancyTotals) :
      (∫⁻ k, G (z, k) ∂D.atTotals z) = Z.indicator (fun z =>
        vacancyFrameMarginal (D.atTotals z) S (Prod.mk z ⁻¹' A)) z := by
    change (∫⁻ k, (Prod.mk z ⁻¹' T).indicator (fun _ => (1 : ℝ≥0∞)) k ∂D.atTotals z) = _
    rw [lintegral_indicator (measurable_prodMk_left hT), lintegral_const, Measure.restrict_apply_univ, one_mul]
    by_cases hz : z ∈ Z
    · rw [indicator_of_mem hz, vacancyFrameMarginal, Measure.map_apply (vacancyShellFrameMatrix_measurable m)
        (measurable_prodMk_left hA),
        Measure.restrict_apply (vacancyShellFrameMatrix_measurable m (measurable_prodMk_left hA))]
      congr 1
      ext k
      change ((z, vacancyShellFrameMatrix k) ∈ A ∧ (z ∈ Z ∧ k ∈ S)) ↔
        ((z, vacancyShellFrameMatrix k) ∈ A ∧ k ∈ S)
      simp only [hz, true_and]
    · rw [indicator_of_notMem hz]
      have he : Prod.mk z ⁻¹' T = ∅ := by
        ext k
        change ((z, vacancyShellFrameMatrix k) ∈ A ∧ (z ∈ Z ∧ k ∈ S)) ↔ False
        simp only [hz, false_and, and_false]
      rw [he, measure_empty]
  rw [hleft, hgraph]
  calc
    _ = ∫⁻ z, Z.indicator (fun z => vacancyFrameMarginal (D.atTotals z) S (Prod.mk z ⁻¹' A)) z :=
      lintegral_congr hright
    _ = _ := lintegral_indicator hZ _

/-- The bounded energy strip restricts the whole labelled configuration to a bounded set. -/
theorem vacancyFrameJoint_isFinite {m : ℕ} (c : Constants) {I : Set ℝ} {b : ℝ}
    (hb : ∀ d ∈ I, d ≤ b) (S : Set (Shell (m + 2))) :
    IsFiniteMeasure (vacancyFrameJoint c I S) := by
  have hC : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hsupport : vacancyFrameStrip c I S ⊆ Metric.closedBall 0 (b / c.length) := by
    intro k hk
    have hd : BH.Body.energy c k ≤ b := hb _ hk.1.1
    simp only [BH.Body.energy, BH.frequency, ← Finset.mul_sum] at hd
    have hsum : (∑ i, ‖k i‖) ≤ b / c.length :=
      (le_div_iff₀ hC).2 (by simpa only [mul_comm] using hd)
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg ((Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hsum)).2
    intro i
    exact (Finset.single_le_sum (f := fun j => ‖k j‖)
      (fun j _ => norm_nonneg (k j)) (Finset.mem_univ i)).trans hsum
  let _ : IsFiniteMeasure ((volume : Measure (Shell (m + 2))).restrict (vacancyFrameStrip c I S)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsupport).trans_lt measure_closedBall_lt_top⟩
  exact Measure.isFiniteMeasure_map _ (vacancyFrameCoordinates c)

private theorem vacancyFrameJoint_mutualAC_of_bounds {m : ℕ} (c : Constants) {I : Set ℝ}
    (hI : MeasurableSet I) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    {a b : VacancyTotals → ℝ≥0∞} (ha : Measurable a)
    (hpos : ∀ z ∈ vacancyRegion I, 0 < a z)
    (hbounds : ∀ z ∈ vacancyRegion I,
      let M := vacancyFrameMarginal ((vacancyPhysicalDisintegration c (m + 1)).atTotals z) S
      a z • vacancySO3Haar ≤ M ∧ M ≤ b z • vacancySO3Haar) :
    vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S := by
  have hZ := vacancyRegion_measurable hI
  constructor <;> apply Measure.AbsolutelyContinuous.mk
  · intro A hA hnull
    rw [vacancyFrameReference, Measure.prod_apply hA,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)] at hnull
    rw [vacancyFrameJoint_apply c hI hS hA]
    calc
      _ = ∫⁻ _ in vacancyRegion I, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hZ, hnull] with z hz hzero
        change vacancySO3Haar (Prod.mk z ⁻¹' A) = 0 at hzero
        have h := (hbounds z hz).2 (Prod.mk z ⁻¹' A)
        rw [Measure.smul_apply, smul_eq_mul, hzero, mul_zero] at h
        exact nonpos_iff_eq_zero.mp h
      _ = 0 := lintegral_zero
  · intro A hA hnull
    rw [vacancyFrameJoint_apply c hI hS hA] at hnull
    have hm : Measurable (fun z => a z * vacancySO3Haar (Prod.mk z ⁻¹' A)) :=
      ha.mul (measurable_measure_prodMk_left hA)
    have hzint : (∫⁻ z in vacancyRegion I, a z * vacancySO3Haar (Prod.mk z ⁻¹' A)) = 0 := by
      apply nonpos_iff_eq_zero.mp
      rw [← hnull]
      apply setLIntegral_mono' hZ
      intro z hz
      exact (hbounds z hz).1 (Prod.mk z ⁻¹' A)
    have hzAE := (lintegral_eq_zero_iff hm).1 hzint
    rw [vacancyFrameReference, Measure.prod_apply hA]
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)).2
    filter_upwards [ae_restrict_mem hZ, hzAE] with z hz hzero
    change a z * vacancySO3Haar (Prod.mk z ⁻¹' A) = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (hpos z hz).ne'

/-- Either side's joint law and the strip's product reference have the same null sets. -/
theorem VacancyFrameFamily.frameJoint_mutualAC {m : ℕ} (F : VacancyFrameFamily m)
    (j : ℕ) (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate) :
    vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  let D := vacancyPhysicalDisintegration c (m + 1)
  let a (z : VacancyTotals) := vacancyMovingFrameLower (m + 1) z.1 z.2 * D.atTotals (z.1, 0) S
  let b (z : VacancyTotals) := vacancyMovingFrameUpper (m + 1) z.1 z.2 * D.atTotals (z.1, 0) S
  have hS : MeasurableSet S := hside.elim (fun h => h ▸ P.sideMeasured) (fun h => h ▸ P.mateMeasured)
  have hL : Measurable (fun z : VacancyTotals => vacancyMovingFrameLower (m + 1) z.1 z.2) :=
    (((measurable_fst.sub measurable_snd.norm).div measurable_fst).pow_const _).ennreal_ofReal
  have hD : Measurable (fun z : VacancyTotals => D.atTotals (z.1, 0) S) :=
    (Measure.measurable_coe hS).comp (D.measurable.comp (measurable_fst.prodMk measurable_const))
  apply vacancyFrameJoint_mutualAC_of_bounds c hI hS (a := a) (b := b) (hL.mul hD)
  · intro z hz
    have h := F.physicalMovingFrameHaarLower_pos j c hz.2
    rcases hside with hs | ht
    · simpa only [a, hs] using h.1
    · simpa only [a, ht] using h.2
  · intro z hz
    have h := F.physicalMovingFrameHaarBounds j c hz.2
    rcases hside with hs | ht
    · simpa only [a, b, hs] using And.intro h.1 h.2.1
    · simpa only [a, b, ht] using And.intro h.2.2.1 h.2.2.2

/-- One jointly measurable Radon–Nikodym derivative for the entire coefficient space. -/
def vacancyFrameDensity {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2))) :
    VacancyFrameCoordinates → ℝ≥0∞ :=
  (vacancyFrameJoint c I S).rnDeriv (vacancyFrameReference I)

theorem vacancyFrameDensity_measurable {m : ℕ} (c : Constants) (I : Set ℝ)
    (S : Set (Shell (m + 2))) : Measurable (vacancyFrameDensity c I S) :=
  Measure.measurable_rnDeriv _ _

theorem vacancyFrameDensity_withDensity {m : ℕ} (c : Constants) {I : Set ℝ} {b : ℝ}
    (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I) :
    (vacancyFrameReference I).withDensity (vacancyFrameDensity c I S) = vacancyFrameJoint c I S := by
  let _ := vacancyFrameJoint_isFinite c hb S
  exact Measure.withDensity_rnDeriv_eq _ _ hAC

theorem vacancyFrameDensity_ae_bounds {m : ℕ} (c : Constants) {I : Set ℝ} {b : ℝ}
    (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
    (hAC : vacancyFrameReference I ≪ vacancyFrameJoint c I S) :
    ∀ᵐ x ∂vacancyFrameReference I, 0 < vacancyFrameDensity c I S x ∧
      vacancyFrameDensity c I S x < ⊤ := by
  let _ := vacancyFrameJoint_isFinite c hb S
  exact (Measure.rnDeriv_pos' hAC).and (Measure.rnDeriv_lt_top _ _)

/-- The inverse square root of the joint density, applied to a joint coefficient. -/
def vacancyFrameNormalize {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2)))
    (f : VacancyFrameCoordinates → ℂ) (x : VacancyFrameCoordinates) : ℂ :=
  (↑(Real.sqrt (vacancyFrameDensity c I S x).toReal⁻¹) : ℂ) * f x

theorem vacancyFrameNormalize_measurable {m : ℕ} (c : Constants) (I : Set ℝ)
    (S : Set (Shell (m + 2))) {f : VacancyFrameCoordinates → ℂ} (hf : Measurable f) :
    Measurable (vacancyFrameNormalize c I S f) := by
  have h := ((vacancyFrameDensity_measurable c I S).ennreal_toReal.inv)
  exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp h)).mul hf

private theorem vacancyFrameNormalize_sq {m : ℕ} (c : Constants) (I : Set ℝ)
    (S : Set (Shell (m + 2))) (f : VacancyFrameCoordinates → ℂ) {x : VacancyFrameCoordinates}
    (hp : 0 < vacancyFrameDensity c I S x) (ht : vacancyFrameDensity c I S x < ⊤) :
    ENNReal.ofReal (‖vacancyFrameNormalize c I S f x‖ ^ 2) =
      (vacancyFrameDensity c I S x)⁻¹ * ENNReal.ofReal (‖f x‖ ^ 2) := by
  have h := ENNReal.toReal_pos hp.ne' ht.ne
  rw [vacancyFrameNormalize, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (inv_nonneg.mpr h.le), ENNReal.ofReal_mul (inv_nonneg.mpr h.le),
    ENNReal.ofReal_inv_of_pos h, ENNReal.ofReal_toReal ht.ne]

/-- The same joint density normalizes every measurable joint restriction. -/
theorem vacancyFrameNormalize_sqIntegral {m : ℕ} (c : Constants) {I : Set ℝ} {b : ℝ}
    (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S)
    {A : Set VacancyFrameCoordinates} (hA : MeasurableSet A)
    {f : VacancyFrameCoordinates → ℂ} (hf : Measurable f) :
    (∫⁻ x in A, ENNReal.ofReal (‖vacancyFrameNormalize c I S f x‖ ^ 2) ∂vacancyFrameJoint c I S) =
      ∫⁻ x in A, ENNReal.ofReal (‖f x‖ ^ 2) ∂vacancyFrameReference I := by
  have hnorm := ((vacancyFrameNormalize_measurable c I S hf).norm.pow_const 2).ennreal_ofReal
  have hbound := (Measure.restrict_le_self (s := A) (μ := vacancyFrameReference I)).absolutelyContinuous.ae_le
    (vacancyFrameDensity_ae_bounds c hb hAC.2)
  rw [← vacancyFrameDensity_withDensity c hb hAC.1, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ (vacancyFrameDensity_measurable c I S) hnorm]
  apply lintegral_congr_ae
  filter_upwards [hbound] with x hx
  rw [Pi.mul_apply, vacancyFrameNormalize_sq c I S f hx.1 hx.2, ← mul_assoc,
    ENNReal.mul_inv_cancel hx.1.ne' hx.2.ne, one_mul]

/-- Pull the compensated coefficient back to its physical side, with zero extension. -/
def vacancyFrameWave {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2)))
    (f : VacancyFrameCoordinates → ℂ) : Shell (m + 2) → ℂ :=
  (vacancyFrameStrip c I S).indicator (vacancyFrameNormalize c I S f ∘ vacancyFrameCoordinates c)

theorem vacancyFrameWave_measurable {m : ℕ} (c : Constants) {I : Set ℝ}
    (hI : MeasurableSet I) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    {f : VacancyFrameCoordinates → ℂ} (hf : Measurable f) :
    Measurable (vacancyFrameWave c I S f) :=
  ((vacancyFrameNormalize_measurable c I S hf).comp (vacancyFrameCoordinates_measurable c)).indicator
    (vacancyFrameStrip_measurable c hI hS)

/-- Energy–momentum masks commute pointwise with the physical pullback. -/
theorem vacancyFrameWave_cut {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2)))
    (A : Set VacancyTotals) (f : VacancyFrameCoordinates → ℂ) :
    vacancyFrameWave c I S ((Prod.fst ⁻¹' A).indicator f) =
      (vacancyTotals c ⁻¹' A).indicator (vacancyFrameWave c I S f) := by
  funext k
  by_cases hk : k ∈ vacancyFrameStrip c I S <;>
    by_cases hA : vacancyTotals c k ∈ A <;>
    simp [vacancyFrameWave, vacancyFrameNormalize, vacancyFrameCoordinates, hk, hA]

/-- The compensated wave preserves the square integral after any measurable joint cut. -/
theorem vacancyFrameWave_sqIntegral {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S)
    {A : Set VacancyFrameCoordinates} (hA : MeasurableSet A)
    {f : VacancyFrameCoordinates → ℂ} (hf : Measurable f) :
    (∫⁻ k in vacancyFrameCoordinates c ⁻¹' A, ENNReal.ofReal (‖vacancyFrameWave c I S f k‖ ^ 2)) =
      ∫⁻ x in A, ENNReal.ofReal (‖f x‖ ^ 2) ∂vacancyFrameReference I := by
  let T := vacancyFrameStrip c I S
  let P := vacancyFrameCoordinates (m := m) c
  let G := fun x => ENNReal.ofReal (‖vacancyFrameNormalize c I S f x‖ ^ 2)
  have hP := vacancyFrameCoordinates_measurable (m := m) c
  have hT := vacancyFrameStrip_measurable c hI hS
  have hG : Measurable G := ((vacancyFrameNormalize_measurable c I S hf).norm.pow_const 2).ennreal_ofReal
  have hmap := vacancyFrameNormalize_sqIntegral c hb hAC hA hf
  change (∫⁻ x in A, G x ∂vacancyFrameJoint c I S) = _ at hmap
  rw [vacancyFrameJoint, Measure.restrict_map hP hA,
    Measure.restrict_restrict (hP hA), lintegral_map hG hP] at hmap
  change (∫⁻ k in P ⁻¹' A, ENNReal.ofReal (‖vacancyFrameWave c I S f k‖ ^ 2)) = _
  have hw (k : Shell (m + 2)) :
      ENNReal.ofReal (‖vacancyFrameWave c I S f k‖ ^ 2) = T.indicator (G ∘ P) k := by
    by_cases hk : k ∈ T <;> simp [vacancyFrameWave, T, P, G, hk]
  calc
    _ = ∫⁻ k in P ⁻¹' A, T.indicator (G ∘ P) k := lintegral_congr hw
    _ = _ := by
      rw [lintegral_indicator hT, Measure.restrict_restrict hT, inter_comm T (P ⁻¹' A)]
      exact hmap

/-- On either framed side the exact physical energy–momentum cuts preserve the coefficient norm. -/
theorem VacancyFrameFamily.frameWave_sqIntegral_cut {m : ℕ} (F : VacancyFrameFamily m)
    (j : ℕ) (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ}
    (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate)
    {A : Set VacancyTotals} (hA : MeasurableSet A)
    {f : VacancyFrameCoordinates → ℂ} (hf : Measurable f) :
    (∫⁻ k in vacancyTotals c ⁻¹' A, ENNReal.ofReal (‖vacancyFrameWave c I S f k‖ ^ 2)) =
      ∫⁻ x in Prod.fst ⁻¹' A, ENNReal.ofReal (‖f x‖ ^ 2) ∂vacancyFrameReference I := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  have hS : MeasurableSet S := hside.elim (fun h => h ▸ P.sideMeasured) (fun h => h ▸ P.mateMeasured)
  exact vacancyFrameWave_sqIntegral c hI hb hS (F.frameJoint_mutualAC j c hI hside)
    (measurable_fst hA) hf

/-- The physical pullback depends only on the joint coefficient's reference-measure class. -/
theorem vacancyFrameWave_congr_ae {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I)
    {f g : VacancyFrameCoordinates → ℂ} (hfg : f =ᵐ[vacancyFrameReference I] g) :
    vacancyFrameWave c I S f =ᵐ[volume] vacancyFrameWave c I S g := by
  let T := vacancyFrameStrip c I S
  let P := vacancyFrameCoordinates (m := m) c
  have hT := vacancyFrameStrip_measurable c hI hS
  have hP : Measurable P := vacancyFrameCoordinates_measurable c
  have H : ∀ᵐ k ∂(volume.restrict T), f (P k) = g (P k) :=
    (Measure.tendsto_ae_map hP.aemeasurable).eventually (hAC.ae_eq hfg)
  rw [ae_restrict_iff' hT] at H
  filter_upwards [H] with k hk
  by_cases h : k ∈ T
  · simp [vacancyFrameWave, T, h, vacancyFrameNormalize, ← show P k = vacancyFrameCoordinates c k from rfl,
      hk h]
  · simp [vacancyFrameWave, T, h]

/-- The cut norm identity applies to arbitrary almost-everywhere measurable representatives. -/
theorem vacancyFrameWave_sqIntegral_ae {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S)
    {A : Set VacancyFrameCoordinates} (hA : MeasurableSet A)
    {f : VacancyFrameCoordinates → ℂ} (hf : AEMeasurable f (vacancyFrameReference I)) :
    (∫⁻ k in vacancyFrameCoordinates c ⁻¹' A, ENNReal.ofReal (‖vacancyFrameWave c I S f k‖ ^ 2)) =
      ∫⁻ x in A, ENNReal.ofReal (‖f x‖ ^ 2) ∂vacancyFrameReference I := by
  have hg := vacancyFrameWave_congr_ae c hI hS hAC.1 hf.ae_eq_mk
  have hphys := (Measure.restrict_le_self (s := vacancyFrameCoordinates c ⁻¹' A)
    (μ := (volume : Measure (Shell (m + 2))))).absolutelyContinuous.ae_eq hg
  have href := (Measure.restrict_le_self (s := A)
    (μ := vacancyFrameReference I)).absolutelyContinuous.ae_eq hf.ae_eq_mk
  calc
    _ = ∫⁻ k in vacancyFrameCoordinates c ⁻¹' A,
        ENNReal.ofReal (‖vacancyFrameWave c I S (hf.mk f) k‖ ^ 2) :=
      lintegral_congr_ae (hphys.mono fun _ h => by rw [h])
    _ = ∫⁻ x in A, ENNReal.ofReal (‖hf.mk f x‖ ^ 2) ∂vacancyFrameReference I :=
      vacancyFrameWave_sqIntegral c hI hb hS hAC hA hf.measurable_mk
    _ = _ := lintegral_congr_ae (href.mono fun _ h => by rw [h])

open private eLpNorm_two_ofReal from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

theorem vacancyFrameWave_eLpNorm {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S)
    {f : VacancyFrameCoordinates → ℂ} (hf : AEStronglyMeasurable f (vacancyFrameReference I)) :
    eLpNorm (vacancyFrameWave c I S f) 2 volume = eLpNorm f 2 (vacancyFrameReference I) := by
  have hcongr := vacancyFrameWave_congr_ae c hI hS hAC.1 hf.ae_eq_mk
  have hsrc := (vacancyFrameWave_measurable c hI hS hf.measurable_mk).aestronglyMeasurable.congr hcongr.symm
  rw [eLpNorm_two_ofReal hsrc, eLpNorm_two_ofReal hf]
  congr 1
  simpa only [preimage_univ, Measure.restrict_univ] using
    vacancyFrameWave_sqIntegral_ae c hI hb hS hAC MeasurableSet.univ hf.aemeasurable

theorem vacancyFrameWave_memLp {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S)
    {f : VacancyFrameCoordinates → ℂ} (hf : MemLp f 2 (vacancyFrameReference I)) :
    MemLp (vacancyFrameWave c I S f) 2 volume := by
  exact (vacancyFrameWave_eLpNorm c hI hb hS hAC hf.aestronglyMeasurable).trans_lt hf

private theorem vacancyFrameWave_add {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2)))
    (f g : VacancyFrameCoordinates → ℂ) :
    vacancyFrameWave c I S (f + g) = vacancyFrameWave c I S f + vacancyFrameWave c I S g := by
  funext k
  by_cases hk : k ∈ vacancyFrameStrip c I S <;> simp [vacancyFrameWave, vacancyFrameNormalize, hk, mul_add]

private theorem vacancyFrameWave_smul {m : ℕ} (c : Constants) (I : Set ℝ) (S : Set (Shell (m + 2)))
    (a : ℂ) (f : VacancyFrameCoordinates → ℂ) :
    vacancyFrameWave c I S (a • f) = a • vacancyFrameWave c I S f := by
  funext k
  by_cases hk : k ∈ vacancyFrameStrip c I S <;>
    simp [vacancyFrameWave, vacancyFrameNormalize, hk, mul_left_comm]

section LpMap

variable {m : ℕ} (c : Constants) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))} (hS : MeasurableSet S)
    (hAC : vacancyFrameJoint c I S ≪ vacancyFrameReference I ∧
      vacancyFrameReference I ≪ vacancyFrameJoint c I S)

private def vacancyFrameWaveLp (f : Lp ℂ 2 (vacancyFrameReference I)) :
    Lp ℂ 2 (volume : Measure (Shell (m + 2))) :=
  (vacancyFrameWave_memLp c hI hb hS hAC (Lp.memLp f)).toLp (vacancyFrameWave c I S f)

private theorem vacancyFrameWaveLp_ae (f : Lp ℂ 2 (vacancyFrameReference I)) :
    vacancyFrameWaveLp c hI hb hS hAC f =ᵐ[volume] vacancyFrameWave c I S f :=
  MemLp.coeFn_toLp _

/-- The normalized coefficient pullback is a complex linear isometry on the full joint L² space. -/
def vacancyFrameWaveIsometry :
    Lp ℂ 2 (vacancyFrameReference I) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Shell (m + 2))) where
  toFun := vacancyFrameWaveLp c hI hb hS hAC
  map_add' f g := by
    apply Lp.ext
    have h := vacancyFrameWave_congr_ae c hI hS hAC.1 (Lp.coeFn_add f g)
    change vacancyFrameWaveLp c hI hb hS hAC (f + g) =ᵐ[volume]
      ↑(vacancyFrameWaveLp c hI hb hS hAC f + vacancyFrameWaveLp c hI hb hS hAC g)
    have hs := (vacancyFrameWaveLp_ae c hI hb hS hAC (f + g)).trans h
    rw [vacancyFrameWave_add] at hs
    filter_upwards [hs, vacancyFrameWaveLp_ae c hI hb hS hAC f, vacancyFrameWaveLp_ae c hI hb hS hAC g,
      Lp.coeFn_add (vacancyFrameWaveLp c hI hb hS hAC f) (vacancyFrameWaveLp c hI hb hS hAC g)]
      with k hk hf hg ha
    simpa only [ha, Pi.add_apply, hf, hg] using hk
  map_smul' a f := by
    apply Lp.ext
    have h := vacancyFrameWave_congr_ae c hI hS hAC.1 (Lp.coeFn_smul a f)
    change vacancyFrameWaveLp c hI hb hS hAC (a • f) =ᵐ[volume] ↑(a • vacancyFrameWaveLp c hI hb hS hAC f)
    have hs := (vacancyFrameWaveLp_ae c hI hb hS hAC (a • f)).trans h
    rw [vacancyFrameWave_smul] at hs
    filter_upwards [hs, vacancyFrameWaveLp_ae c hI hb hS hAC f,
      Lp.coeFn_smul a (vacancyFrameWaveLp c hI hb hS hAC f)] with k hk hf ha
    simpa only [ha, Pi.smul_apply, hf] using hk
  norm_map' f := by
    change ‖vacancyFrameWaveLp c hI hb hS hAC f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (vacancyFrameWaveLp_ae c hI hb hS hAC f),
      vacancyFrameWave_eLpNorm c hI hb hS hAC (Lp.aestronglyMeasurable f)]

theorem vacancyFrameWaveIsometry_apply_ae (f : Lp ℂ 2 (vacancyFrameReference I)) :
    vacancyFrameWaveIsometry c hI hb hS hAC f =ᵐ[volume] vacancyFrameWave c I S f :=
  vacancyFrameWaveLp_ae c hI hb hS hAC f

end LpMap

/-- Relabeling a framed tuple preserves both joint coordinates. -/
theorem vacancyFrameCoordinates_perm {m : ℕ} (c : Constants) {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) (π : Equiv.Perm (Fin (m + 2))) :
    vacancyFrameCoordinates c (k ∘ π) = vacancyFrameCoordinates c k := by
  refine Prod.ext (vacancyTotals_perm c k π) ?_
  have hπ : k ∘ π ∈ vacancyPhysicalFrameCarrier m := by
    change shape (k ∘ π) ∈ vacancyFrameCarrier m
    rw [vacancyShape_perm]
    exact vacancyFrameCarrier_perm hk π
  change vacancyShellFrameMatrix (k ∘ π) = vacancyShellFrameMatrix k
  simp only [vacancyShellFrameMatrix, dite_eq_left hπ, dite_eq_left hk, vacancyPhysicalFrameMatrix]
  apply congrArg VacancyProperFrame.matrix
  change vacancyRotationFrame ⟨shape (k ∘ π), hπ⟩ = vacancyRotationFrame ⟨shape k, hk⟩
  have he : (⟨shape (k ∘ π), hπ⟩ : vacancyFrameCarrier m) =
      ⟨shape k ∘ π, vacancyFrameCarrier_perm hk π⟩ := Subtype.ext (vacancyShape_perm k π)
  rw [he]
  exact vacancyRotationFrame_perm hk π

/-- Spatial rotations rotate the total momentum and left-translate the frame. -/
theorem vacancyFrameCoordinates_rotate {m : ℕ} (c : Constants) {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) (R : VacancyRotation) :
    vacancyFrameCoordinates c (vacancyShellIsometry R.val (m + 2) k) =
      (vacancyIsometryTotals R.val (vacancyTotals c k),
        vacancySpatialRotationMatrix R * vacancyShellFrameMatrix k) :=
  Prod.ext (vacancyTotals_isometry c R.val k) (vacancyShellFrameMatrix_act hk R (Equiv.refl _))

/-- Reflection reverses total momentum and right-translates the frame by the half-turn. -/
theorem vacancyFrameCoordinates_neg {m : ℕ} (c : Constants) {k : Shell (m + 2)}
    (hk : k ∈ vacancyPhysicalFrameCarrier m) :
    vacancyFrameCoordinates c (-k) =
      (((vacancyTotals c k).1, -(vacancyTotals c k).2), vacancyShellFrameMatrix k * vacancyFrameHalfTurn) := by
  refine Prod.ext (vacancyTotals_neg c k) ?_
  change vacancyShellFrameMatrix (-k) = vacancyShellFrameMatrix k * vacancyFrameHalfTurn
  simp only [vacancyShellFrameMatrix, dite_eq_left (vacancyPhysicalFrameCarrier_neg hk), dite_eq_left hk]
  exact vacancyPhysicalFrameMatrix_neg hk

/-- A compensated wave on a permutation invariant framed side is boson symmetric. -/
theorem vacancyFrameWave_perm {m : ℕ} (c : Constants) (I : Set ℝ) {S : Set (Shell (m + 2))}
    (hS : S ⊆ vacancyPhysicalFrameCarrier m)
    (hperm : ∀ (π : Equiv.Perm (Fin (m + 2))) (k : Shell (m + 2)), k ∘ π ∈ S ↔ k ∈ S)
    (f : VacancyFrameCoordinates → ℂ) (π : Equiv.Perm (Fin (m + 2))) (k : Shell (m + 2)) :
    vacancyFrameWave c I S f (k ∘ π) = vacancyFrameWave c I S f k := by
  have hT : k ∘ π ∈ vacancyFrameStrip c I S ↔ k ∈ vacancyFrameStrip c I S := by
    change (vacancyTotals c (k ∘ π) ∈ vacancyRegion I ∧ k ∘ π ∈ S) ↔
      (vacancyTotals c k ∈ vacancyRegion I ∧ k ∈ S)
    rw [vacancyTotals_perm c k π, hperm]
  by_cases hk : k ∈ vacancyFrameStrip c I S
  · rw [vacancyFrameWave, indicator_of_mem (hT.mpr hk), indicator_of_mem hk, Function.comp_apply,
      Function.comp_apply, vacancyFrameCoordinates_perm c (hS hk.2) π]
  · rw [vacancyFrameWave, indicator_of_notMem (fun hl => hk (hT.mp hl)), indicator_of_notMem hk]

end QG.Scalar.Binding
