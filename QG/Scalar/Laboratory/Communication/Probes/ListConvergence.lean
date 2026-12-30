import QG.Scalar.Laboratory.Communication.Probes.ListTail
import QG.Scalar.Laboratory.Communication.Probes.SignWeight
import QG.Scalar.Laboratory.Communication.Probes.SignedMultiplier

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open private dominatedL2_tendsto from QG.Scalar.Fields.SplitStress.LabSplitMixedLimit

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

theorem list_dominated {F : ℕ → Shell m → ℂ} {L : Shell m → ℂ} {W : Shell m → ℝ}
    (hF : ∀ n, Measurable (F n)) (h : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q)))
    (hW : MemLp W 2 volume)
    (hBound : ∀ n q, shellWeight q * ‖F n q‖ ≤ W q) :
    (∀ n, MemLp (F n) 2 volume) ∧
      ∃ (hn : ∀ n, MemLp (fun q => (shellWeight q : ℂ) * F n q) 2 volume)
        (hl : MemLp (fun q => (shellWeight q : ℂ) * L q) 2 volume),
        Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hl.toLp _)) ∧
          ∀ n, ‖(hn n).toLp _‖ ≤ ‖hW.toLp _‖ := by
  let U (n : ℕ) (q : Shell m) := (shellWeight q : ℂ) * F n q
  let V (q : Shell m) := (shellWeight q : ℂ) * L q
  have hWeight (q : Shell m) : 0 ≤ shellWeight q := zero_le_one.trans (shellWeight_ge_one q)
  have hW₀ (q : Shell m) : 0 ≤ W q :=
    (mul_nonneg (hWeight q) (norm_nonneg _)).trans (hBound 0 q)
  have hU (n : ℕ) (q : Shell m) : ‖U n q‖ ≤ W q := by
    simpa only [U, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWeight q)] using
      hBound n q
  have hPoint (q : Shell m) : Tendsto (fun n => U n q) atTop (𝓝 (V q)) :=
    (h q).const_mul (shellWeight q : ℂ)
  have hV (q : Shell m) : ‖V q‖ ≤ W q :=
    le_of_tendsto (hPoint q).norm (Eventually.of_forall fun n => hU n q)
  have hL : Measurable L := measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.mpr h)
  have hWeightMeas := (shellWeight_measurable m).complex_ofReal
  have fit {G : Shell m → ℂ} (hG : Measurable G) (hDom : ∀ q, ‖G q‖ ≤ W q) :
      MemLp G 2 volume :=
    hW.mono hG.aestronglyMeasurable
      (ae_of_all _ fun q => (hDom q).trans_eq (Real.norm_of_nonneg (hW₀ q)).symm)
  have hn (n : ℕ) : MemLp (U n) 2 volume := fit (hWeightMeas.mul (hF n)) (hU n)
  have hl : MemLp V 2 volume := fit (hWeightMeas.mul hL) hV
  have hTwo : MemLp (fun q => 2 * W q) 2 volume := hW.const_mul 2
  have hTwoSq : Integrable (fun q => (2 * W q)^2) volume :=
    (memLp_two_iff_integrable_sq hTwo.aestronglyMeasurable).mp hTwo
  refine ⟨?_, hn, hl, dominatedL2_tendsto hTwoSq (fun n => ?_) ?_, ?_⟩
  · intro n
    exact fit (hF n) fun q =>
      (le_mul_of_one_le_left (norm_nonneg _) (shellWeight_ge_one q)).trans (hBound n q)
  · filter_upwards [(hn n).coeFn_toLp, hl.coeFn_toLp] with q hq hqL
    rw [hq, hqL, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hU n q) (hV q))
  · filter_upwards [ae_all_iff.2 (fun n => (hn n).coeFn_toLp), hl.coeFn_toLp] with q hq hqL
    rw [hqL]
    exact (hPoint q).congr fun n => (hq n).symm
  · intro n
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hn n).coeFn_toLp, hW.coeFn_toLp] with q hq hqW
    rw [hq, hqW, Real.norm_of_nonneg (hW₀ q)]
    exact hU n q

end QG.Scalar.Measurements.Laboratory
