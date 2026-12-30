import QG.Canonical.RadialDelay
import QG.Boson.Diagonal
import QG.Boson.LabelBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Support

/-! A nonzero screen amplitude charges three separated positive leg-energy intervals. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open QG.Canonical.RadialDelay (legEnergy)

set_option autoImplicit false

private theorem separated_positive_intervals (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (hμ : 0 < μ (Ioi 0)) :
    ∃ (I : Fin 3 → Set ℝ) (b : ℝ), 0 < b ∧
      (∀ i, MeasurableSet (I i)) ∧
      (∀ i, ∀ u ∈ I i, b ≤ u) ∧
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) ∧
      (∀ i, b ≤ μ.real (I i)) := by
  classical
  have hSupport : (Ioi (0 : ℝ) ∩ μ.support).Infinite := by
    intro hFinite
    have hRemaining : 0 < μ (Ioi 0 \ (Ioi 0 ∩ μ.support)) := by
      rwa [measure_sdiff_null (hFinite.measure_zero μ)]
    obtain ⟨u, hu, hs⟩ := μ.nonempty_inter_support_of_pos hRemaining
    exact hu.2 ⟨hu.1, hs⟩
  let e := hSupport.natEmbedding _
  let r (i : Fin 3) : ℝ := (e i.val).val
  have hr (i : Fin 3) : r i ∈ Ioi 0 ∩ μ.support := (e i.val).property
  have hInjective : Function.Injective r := fun _ _ h =>
    Fin.ext (e.injective (Subtype.ext h))
  let gap (p : Fin 3 × Fin 3) := if p.1 = p.2 then r p.1 else dist (r p.1) (r p.2)
  have hGap (p : Fin 3 × Fin 3) : 0 < gap p := by
    unfold gap
    split_ifs with h
    · exact (hr p.1).1
    · exact dist_pos.mpr (hInjective.ne h)
  let d := Finset.univ.inf' Finset.univ_nonempty gap
  have hd : 0 < d := (Finset.lt_inf'_iff _).2 (fun p _ => hGap p)
  have hdGap (p : Fin 3 × Fin 3) : d ≤ gap p := Finset.inf'_le _ (Finset.mem_univ p)
  let δ := d / 3
  have hδ : 0 < δ := div_pos hd (by norm_num)
  let I (i : Fin 3) := Metric.ball (r i) δ
  have hMass (i : Fin 3) : 0 < μ.real (I i) := by
    have hBall := (μ.mem_support_iff_forall (r i)).1 (hr i).2 (I i) (Metric.ball_mem_nhds _ hδ)
    exact ENNReal.toReal_pos hBall.ne' (measure_ne_top _ _)
  let m := Finset.univ.inf' Finset.univ_nonempty (fun i => μ.real (I i))
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 (fun i _ => hMass i)
  let b := min δ m
  have hbδ : b ≤ δ := min_le_left _ _
  refine ⟨I, b, lt_min hδ hm, fun _ => Metric.isOpen_ball.measurableSet, ?_, ?_, ?_⟩
  · intro i u hu
    have hCenter : d ≤ r i := by simpa [gap] using hdGap (i, i)
    have hNear : |u - r i| < δ := by simpa [I, Real.dist_eq] using hu
    have hLower := (abs_lt.mp hNear).1
    dsimp [δ] at hbδ hLower
    linarith
  · intro i j hij u hu v hv
    have hCenters : d ≤ dist (r i) (r j) := by simpa [gap, hij] using hdGap (i, j)
    have huNear : dist (r i) u < δ := by
      rw [dist_comm]
      exact hu
    have hvNear : dist v (r j) < δ := hv
    have hTriangle : dist (r i) (r j) ≤ dist (r i) u + (dist u v + dist v (r j)) :=
      (dist_triangle (r i) u (r j)).trans (add_le_add_right (dist_triangle u v (r j)) _)
    rw [← Real.dist_eq]
    dsimp [δ] at hbδ huNear hvNear
    linarith
  · intro i
    exact (min_le_right δ m).trans (Finset.inf'_le _ (Finset.mem_univ i))

/-- Three positive leg-energy intervals admit a common lower bound on their
energies, mutual distances and masses in the given nonzero amplitude. -/
theorem newton_positive_annuli (c : Constants) {f : Amp} (hf : Amplitude f)
    (hp : 0 < normAmp f) :
    ∃ (I : Fin 3 → Set ℝ) (b : ℝ), 0 < b ∧
      (∀ i, MeasurableSet (I i)) ∧
      (∀ i, ∀ u ∈ I i, b ≤ u) ∧
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) ∧
      (∀ i, b ≤ (pairAmp f
        (weightAmp (fun k => (I i).indicator (fun _ => (1 : ℝ)) (legEnergy c k)) f)).re) := by
  classical
  let E := legEnergy c
  have hE : Measurable E := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ / c.mass)
    fun_prop
  have hMassPos : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hE_nonneg (k : Space3) : 0 ≤ E k :=
    div_nonneg (mul_nonneg c.quantum.le (norm_nonneg k)) hMassPos.le
  let ρ : Space3 → ℝ≥0∞ := fun k => ENNReal.ofReal (ScalarModel.sq f k)
  let ν := volume.withDensity ρ
  let μ := ν.map E
  have hInt : Integrable (ScalarModel.sq f) volume :=
    integrable_finsetSum _ fun i _ => sqInt (hf.1 i)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hInt.hasFiniteIntegral
  have : IsFiniteMeasure μ := ν.isFiniteMeasure_map E
  have : NullSingletonClass μ := by
    refine ⟨fun a => ?_⟩
    rw [show μ = ν.map E from rfl, Measure.map_apply hE (measurableSet_singleton a)]
    apply withDensity_absolutelyContinuous volume ρ
    rw [show E ⁻¹' {a} = Metric.sphere (0 : Space3) (a * c.mass / c.hbar) by
      ext k
      simp only [mem_preimage, mem_singleton_iff, Metric.mem_sphere, dist_zero_right, E, legEnergy]
      rw [div_eq_iff hMassPos.ne', eq_div_iff c.quantum.ne', mul_comm c.hbar]]
    exact Measure.addHaar_sphere volume 0 _
  have hPair {s : Set ℝ} (hs : MeasurableSet s) :
      μ.real s = (pairAmp f
        (weightAmp (fun k => s.indicator (fun _ => (1 : ℝ)) (E k)) f)).re := by
    have hPre := hE hs
    rw [measureReal_def, show μ = ν.map E from rfl, Measure.map_apply hE hs,
      show ν = volume.withDensity ρ from rfl, withDensity_apply _ hPre]
    change (∫⁻ k in E ⁻¹' s, ENNReal.ofReal (ScalarModel.sq f k)).toReal = _
    have hNonneg (k : Space3) : 0 ≤ ScalarModel.sq f k :=
      Finset.sum_nonneg fun i _ => sq_nonneg ‖f k i‖
    have hIntOn : IntegrableOn (ScalarModel.sq f) (E ⁻¹' s) := hInt.integrableOn
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg)
      hIntOn.aestronglyMeasurable, ← integral_indicator hPre]
    have hPoint (k : Space3) :
        (∑ i, conj (f k i) *
          weightAmp (fun k => s.indicator (fun _ => (1 : ℝ)) (E k)) f k i) =
          (((E ⁻¹' s).indicator (ScalarModel.sq f) k : ℝ) : ℂ) := by
      by_cases hk : E k ∈ s
      · simp [ScalarModel.sq, weightAmp, hk, Complex.conj_mul', Complex.ofReal_sum]
      · simp [weightAmp, hk]
    simp_rw [pairAmp, hPoint, integral_complex_ofReal, Complex.ofReal_re]
  have hTotal : 0 < μ Set.univ := by
    have hReal : 0 < μ.real Set.univ := by
      rw [hPair MeasurableSet.univ]
      simpa [pairAmp, weightAmp, Pi.smul_apply] using (Real.sqrt_pos.mp hp)
    exact (ENNReal.toReal_pos_iff.mp hReal).1
  have hNull : μ (Iic 0) = 0 := by
    rw [show μ = ν.map E from rfl, Measure.map_apply hE measurableSet_Iic]
    apply measure_mono_null (t := E ⁻¹' {(0 : ℝ)})
    · intro k hk
      exact le_antisymm hk (hE_nonneg k)
    · rw [← Measure.map_apply hE (measurableSet_singleton 0)]
      exact measure_singleton 0
  have hPositive : 0 < μ (Ioi 0) := by
    rw [← compl_Iic, compl_eq_univ_sdiff, measure_sdiff_null hNull]
    exact hTotal
  obtain ⟨I, b, hb, hI, hLower, hGap, hMass⟩ := separated_positive_intervals μ hPositive
  exact ⟨I, b, hb, hI, hLower, hGap, fun i => (hPair (hI i)) ▸ hMass i⟩

end QG.Scalar.Fields
