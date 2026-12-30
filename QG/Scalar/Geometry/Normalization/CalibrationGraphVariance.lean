import QG.Scalar.Geometry.Normalization.CalibrationWeylLaws
import QG.Spectral.Calculus
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Probability.Moments.Variance

/-! A first-graph comparison on a normal state's original columns. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace QG.Scalar.Geometry
open ScalarModel Recognition QG.Spectral

set_option maxHeartbeats 1200000

private def columnLp {H : Hilbert} (v : ℕ → H.E)
    (hv : Summable fun j => ‖v j‖ ^ 2) : lp (fun _ : ℕ => H.E) 2 :=
  ⟨v, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hv)⟩

private theorem columnLp_norm {H : Hilbert} (v : lp (fun _ : ℕ => H.E) 2) :
    ‖v‖ ^ 2 = ∑' j, ‖v j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) v

private theorem columnLp_summable {H : Hilbert} (v : lp (fun _ : ℕ => H.E) 2) :
    Summable fun j => ‖v j‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)

private theorem spectral_column_integral {H : Hilbert} (B : Spectrum H) (ρ : State H)
    (f : ℝ → ℝ) (hf : Measurable f) (z : ℕ → H.E)
    (hz : ∀ j, Graph (B.mult fun r => (f r : ℂ)) (ρ.vec j) (z j))
    (hs : Summable fun j => ‖z j‖ ^ 2) :
    MemLp f 2 (QG.Witness.stateLaw ρ B) ∧
      (∫ r, f r ^ 2 ∂QG.Witness.stateLaw ρ B) = ∑' j, ‖z j‖ ^ 2 := by
  have hfm : Measurable (fun r => (f r : ℂ)) := Complex.continuous_ofReal.measurable.comp hf
  have hj (j : ℕ) : Integrable (fun r => f r ^ 2) (B.law (ρ.vec j)) ∧
      (∫ r, f r ^ 2 ∂B.law (ρ.vec j)) = ‖z j‖ ^ 2 := by
    have hm := ((graphSpectral B hfm).mp (hz j)).1
    constructor
    · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using sqInt hm
    · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using (graphNorm B hfm (hz j)).symm
  have hi : Integrable (fun r => f r ^ 2) (QG.Witness.stateLaw ρ B) := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    unfold QG.Witness.stateLaw
    rw [lintegral_sum_measure]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hj _).1 (ae_of_all _ fun _ => sq_nonneg _),
      (hj _).2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi, ?_⟩
  unfold QG.Witness.stateLaw at hi ⊢
  rw [integral_sum_measure hi]
  exact tsum_congr fun j => (hj j).2

private theorem spectral_columns_of_memLp {H : Hilbert} (B : Spectrum H) (ρ : State H)
    (h : MemLp id 2 (QG.Witness.stateLaw ρ B)) :
    ∃ z : ℕ → H.E, (∀ j, Graph B.operator (ρ.vec j) (z j)) ∧
      Summable (fun j => ‖z j‖ ^ 2) := by
  have hf : MemLp freq 2 (QG.Witness.stateLaw ρ B) := by
    rw [memLp_two_iff_integrable_sq_norm freqMeas.aestronglyMeasurable]
    simpa only [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs, id_eq] using h.integrable_sq
  have hmeasure (j : ℕ) : B.law (ρ.vec j) ≤ QG.Witness.stateLaw ρ B :=
    Measure.le_sum (fun i => B.law (ρ.vec i)) j
  have hdom (j : ℕ) : ρ.vec j ∈ B.operator.domain := by
    apply (multMem B freqMeas _).mpr
    apply hf.mono_measure
    exact hmeasure j
  let z (j : ℕ) : H.E := B.operator ⟨ρ.vec j, hdom j⟩
  have hz (j : ℕ) : Graph B.operator (ρ.vec j) (z j) := ⟨hdom j, rfl⟩
  refine ⟨z, hz, ?_⟩
  have hi := h.integrable_sq
  have ht : (∑' j, ENNReal.ofReal (‖z j‖ ^ 2)) ≠ ⊤ := by
    have hp := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mp hi.2
    unfold QG.Witness.stateLaw at hp
    rw [lintegral_sum_measure] at hp
    have hj (j : ℕ) : (∫⁻ r, ENNReal.ofReal (r ^ 2) ∂B.law (ρ.vec j)) =
        ENNReal.ofReal (‖z j‖ ^ 2) := by
      rw [graphNorm B freqMeas (hz j)]
      simp only [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact (ofReal_integral_eq_lintegral_ofReal
        (hi.mono_measure (hmeasure j)) (ae_of_all _ fun _ => sq_nonneg _)).symm
    simpa only [id_eq, hj] using hp.ne
  have hp := (ENNReal.hasSum_toReal ht).summable
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hp

private theorem shifted_column_norm {H : Hilbert} (B : Spectrum H) (ρ : State H)
    (q z : lp (fun _ : ℕ => H.E) 2) (hq : ∀ j, q j = ρ.vec j)
    (hz : ∀ j, Graph B.operator (ρ.vec j) (z j)) (m : ℝ) :
    ‖z - m • q‖ ^ 2 = ∫ r, (r - m) ^ 2 ∂QG.Witness.stateLaw ρ B := by
  let w := z - m • q
  have hw (j : ℕ) : Graph (B.mult fun r => ((r - m : ℝ) : ℂ)) (ρ.vec j) (w j) := by
    change Graph _ _ (z j - m • q j)
    rw [hq, sub_eq_add_neg, ← neg_smul]
    exact (shiftGraph B (-m) _ _).mpr (hz j)
  rw [columnLp_norm]
  exact (spectral_column_integral B ρ (fun r => r - m) (measurable_id.sub_const m)
    w hw (columnLp_summable w)).2.symm

private theorem variance_le_shift (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : MemLp id 2 μ)
    (m : ℝ) : variance id μ ≤ ∫ r, (r - m) ^ 2 ∂μ := by
  let f (r : ℝ) := r + -m
  have hf : MemLp f 2 μ := h.add (memLp_const (-m))
  calc
    variance id μ = variance f μ :=
      (variance_add_const measurable_id.aestronglyMeasurable (-m)).symm
    _ ≤ ∫ r, (r - m) ^ 2 ∂μ := by
      rw [variance_eq_sub hf]
      simp only [Pi.pow_apply, f, ← sub_eq_add_neg]
      exact sub_le_self _ (sq_nonneg _)

/-- The root standard deviations differ by at most the first-graph error
in the square sum on the same columns. The error may subtract any scalar
from the physical graph, since both measured variances are centered.
Finite second moments of the output law follow from the same bound. -/
theorem state_graph_variance_compare {H : Hilbert} (ρ : State H)
    (U : Unitary H H) (B C : Spectrum H) (s D : ℝ)
    (hB : MemLp id 2 (QG.Witness.stateLaw ρ B))
    (b c : ℕ → H.E)
    (hb : ∀ j, Graph B.operator (ρ.vec j) (b j))
    (hc : ∀ j, Graph C.operator (U (ρ.vec j)) (U (c j)))
    (hSum : Summable fun j => ‖c j - s • ρ.vec j - b j‖ ^ 2)
    (hD : (∑' j, ‖c j - s • ρ.vec j - b j‖ ^ 2) ≤ D ^ 2) :
    let σ := calibrationTransport U ρ
    MemLp id 2 (QG.Witness.stateLaw σ C) ∧
      |Real.sqrt (variance id (QG.Witness.stateLaw σ C)) -
        Real.sqrt (variance id (QG.Witness.stateLaw ρ B))| ≤ |D| := by
  intro σ
  let μ := QG.Witness.stateLaw ρ B
  let ν := QG.Witness.stateLaw σ C
  obtain ⟨b', hb', hbSum⟩ := spectral_columns_of_memLp B ρ hB
  have hEq : b = b' := funext fun j => graphUnique (hb j) (hb' j)
  let p := columnLp ρ.vec ρ.trace_one.summable
  let v := columnLp b (hEq ▸ hbSum)
  let d := columnLp (fun j => c j - s • ρ.vec j - b j) hSum
  let w := d + v + s • p
  have hw (j : ℕ) : w j = c j := by
    change (c j - s • ρ.vec j - b j) + b j + s • ρ.vec j = _
    abel
  have hcSum : Summable (fun j => ‖U (c j)‖ ^ 2) := by
    simp_rw [U.norm_map, ← hw]
    exact columnLp_summable w
  have hC : MemLp id 2 ν :=
    (spectral_column_integral C σ id measurable_id _ hc hcSum).1
  let q := columnLp σ.vec σ.trace_one.summable
  let z := columnLp (fun j => U (c j)) hcSum
  have hbNorm (m : ℝ) := shifted_column_norm B ρ p v (fun _ => rfl) hb m
  have hcNorm (m : ℝ) : ‖w - m • p‖ ^ 2 = ∫ r, (r - m) ^ 2 ∂ν := by
    rw [← shifted_column_norm C σ q z (fun _ => rfl) hc m, columnLp_norm, columnLp_norm]
    apply tsum_congr
    intro j
    change ‖w j - m • ρ.vec j‖ ^ 2 = ‖U (c j) - m • U (ρ.vec j)‖ ^ 2
    have hs (y : H.E) : U (m • y) = m • U y :=
      (U.toLinearEquiv.restrictScalars ℝ).map_smul _ _
    rw [hw, ← hs, ← map_sub, U.norm_map]
  have hdef : ‖d‖ ≤ |D| := by
    apply le_of_sq_le_sq _ (abs_nonneg D)
    rw [columnLp_norm, sq_abs]
    exact hD
  have hnorm (m : ℝ) : |‖w - (m + s) • p‖ - ‖v - m • p‖| ≤ |D| := by
    have h := abs_norm_sub_norm_le (w - (m + s) • p) (v - m • p)
    have he : w - (m + s) • p - (v - m • p) = d := by
      rw [add_smul]
      dsimp only [w]
      abel
    rw [he] at h
    exact h.trans hdef
  let mB := ∫ r, r ∂μ
  let mC := ∫ r, r ∂ν
  have hvB : ‖v - mB • p‖ = Real.sqrt (variance id μ) := by
    rw [← Real.sqrt_sq (norm_nonneg (v - mB • p)), hbNorm mB,
      variance_eq_integral measurable_id.aemeasurable]
    rfl
  have hvC : ‖w - mC • p‖ = Real.sqrt (variance id ν) := by
    rw [← Real.sqrt_sq (norm_nonneg (w - mC • p)), hcNorm mC,
      variance_eq_integral measurable_id.aemeasurable]
    rfl
  refine ⟨hC, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hMin : Real.sqrt (variance id μ) ≤ ‖v - (mC - s) • p‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (v - (mC - s) • p)), hbNorm]
      exact Real.sqrt_le_sqrt (variance_le_shift μ hB _)
    have hPrice := (abs_le.mp (hnorm (mC - s))).1
    rw [sub_add_cancel, hvC] at hPrice
    linarith only [hMin, hPrice]
  · have hMin : Real.sqrt (variance id ν) ≤ ‖w - (mB + s) • p‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (w - (mB + s) • p)), hcNorm]
      exact Real.sqrt_le_sqrt (variance_le_shift ν hC _)
    have hPrice := (abs_le.mp (hnorm mB)).2
    rw [hvB] at hPrice
    linarith only [hMin, hPrice]

end QG.Scalar.Geometry
