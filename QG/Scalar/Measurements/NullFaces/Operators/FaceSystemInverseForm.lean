import QG.Scalar.Measurements.NullFaces.Operators.FaceCutWickKernel
import QG.Scalar.Measurements.NullFaces.Operators.FaceSystemCutClosure

/-! Bounded representatives after one inverse energy power use only the
inverse-half weights on the active slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal

open private faceWickCut_majorant faceWickCutKernel from QG.Scalar.Measurements.NullFaces.Operators.FaceCutWickKernel
open private raw_inverse_ae J_meas from QG.Boson.Removal.GraphBounds
open private inverse_waves from QG.Boson.Scale
open private dm_zero_probability one_mode_pair from QG.Boson.Removal.Linear

theorem faceJointInverseWaves {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) :
    InverseWaves S (leg h 0) (graphInverse (S.jointEnergy h 0)) := by
  apply inverse_waves S (S.joint_nonnegative hh le_rfl) hh le_rfl
  intro m v w
  exact ((shellEnergy h 0).spectral_graph S (f := fun x => (((1+x)^(m:ℝ) : ℝ) : ℂ))
    (by fun_prop) v w).mp

set_option maxHeartbeats 650000 in
theorem faceWickInverse_form {H : Hilbert} (S : Sectors H)
    {ω : Space3 → ℝ} (hm : Measurable ω) (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k)
    {I : ℕ → Op H} (hI : InverseWaves S ω I) {d e : ℕ} (hde : d + e ≤ 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e)))
    (hW : MemLp (faceWickWeightedKernel ω K) 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ∀ z w, ⟪z,T w⟫_ℂ = normal S K z (I 1 w) := by
  let μ (n : ℕ) := ((dm d).prod (dm e)).prod (dm n)
  let J₂ {n : ℕ} (p : (Modes d × Modes e) × Modes n) := J ω (Removal.join p.1.2 p.2)
  let U : Removal.Kernel d e := fun _ p => K p.1 / (J₂ p : ℂ)
  have hU (n : ℕ) : AEStronglyMeasurable (U n) (μ n) := by
    have hj : Measurable (J₂ (n := n)) := by
      exact (J_meas hm (e+n)).comp ((join_preserving e n).measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hj.complex_ofReal.inv.aestronglyMeasurable
  have hB (n : ℕ) : ∀ᵐ p ∂μ n, ‖U n p‖ ≤ ‖faceWickWeightedKernel ω K p.1‖ *
      Removal.weight ω p.1.1 p.2 * Removal.weight ω p.1.2 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_nonzero_momenta d)),
      Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_nonzero_momenta e))] with p hp hq
    have hj : 1 ≤ J₂ p := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hω _)
    have hD : 0 ≤ J₂ p - 1 := sub_nonneg.mpr hj
    have hD' : 1 + (J₂ p - 1) = J₂ p := by ring
    have h := faceWickCut_majorant hω hD hde K p.1.1 p.1.2 p.2
      (fun i => hωPos _ (hp i)) (fun i => hωPos _ (hq i))
    have hLeft : faceWickCutKernel ω (J₂ p - 1) K n p = K p.1 := by
      change (if J₂ p ≤ 1 + (J₂ p - 1) then K p.1 else 0) = _
      rw [hD', ite_eq_left le_rfl]
    change ‖faceWickCutKernel ω (J₂ p - 1) K n p‖ ≤ _ at h
    rw [hLeft, hD', norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hj)] at h
    change ‖K p.1 / (J₂ p : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hj)]
    apply (div_le_iff₀ (zero_lt_one.trans_le hj)).mpr
    convert h using 1
    ring
  obtain ⟨T, _, hForm⟩ := bounded_form S (show d ≤ 2 by omega) (show e ≤ 2 by omega) hω hm hW hU hB
  refine ⟨T, fun z w => ?_⟩
  rw [hForm, Removal.form, normal]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [triple_snd_quasiMeasurePreserving.ae (raw_inverse_ae hI 1 e n w)] with p hp
  simp only [entry, U, hp, J₂, pow_one, div_eq_mul_inv]
  ring

set_option maxHeartbeats 800000 in
theorem faceLinearInverse_form {H : Hilbert} (S : Sectors H) {ω : Space3 → ℝ}
    (hm : Measurable ω) (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k)
    {I : ℕ → Op H} (hI : InverseWaves S ω I) {f : Amp} (hf : Amplitude f)
    (hW : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f)) :
    ∃ T : Op H, ∀ (u v : realFrameSpace) w, I 1 w = S.expVec (configuration v) →
      ⟪S.expVec (configuration u),T w⟫_ℂ = -Complex.I *
        (pairAmp (configuration u) f - pairAmp f (configuration v)) *
          Complex.exp (pairAmp (configuration u) (configuration v)) := by
  let _ := dm_zero_probability
  let K10 (p : Modes 1 × Modes 0) := modeProd f p.1
  let K01 (p : Modes 0 × Modes 1) := conj (modeProd f p.2)
  let g := weightAmp (fun k => 1 + (Real.sqrt (ω k))⁻¹) f
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  have h10 : MemLp K10 2 ((dm 1).prod (dm 0)) :=
    (modeProd_memLp hf).comp_measurePreserving hfst
  have h01 : MemLp K01 2 ((dm 0).prod (dm 1)) :=
    (modeProd_memLp hf).star.comp_measurePreserving hsnd
  have hW10 : faceWickWeightedKernel ω K10 = modeProd g ∘ Prod.fst := by
    funext p
    simp [faceWickWeightedKernel, faceWickWeight, modeProd, K10, g, weightAmp, smul_eq_mul]
  have hW01 : faceWickWeightedKernel ω K01 = (fun a => conj (modeProd g a)) ∘ Prod.snd := by
    funext p
    simp [faceWickWeightedKernel, faceWickWeight, modeProd, K01, g, weightAmp, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_inv]
  obtain ⟨T10, ht10⟩ := faceWickInverse_form S hm hω hωPos hI (by decide) h10
    (hW10 ▸ (modeProd_memLp hW).comp_measurePreserving hfst)
  obtain ⟨T01, ht01⟩ := faceWickInverse_form S hm hω hωPos hI (by decide) h01
    (hW01 ▸ (modeProd_memLp hW).star.comp_measurePreserving hsnd)
  refine ⟨-Complex.I • (T10 - T01), fun u v w hw => ?_⟩
  have hu := config_valid u
  have hv := config_valid v
  have hs10 : symbol K10 (configuration u) (configuration v) = pairAmp (configuration u) f := by
    calc
      _ = ∫ p : Modes 1 × Modes 0, conj (modeProd (configuration u) p.1) * modeProd f p.1
              ∂(dm 1).prod (dm 0) := by simp [symbol, K10, modeProd, mul_comm]
      _ = _ := by
        rw [integral_fun_fst (fun x : Modes 1 => conj (modeProd (configuration u) x) * modeProd f x),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact one_mode_pair hu hf
  have hs01 : symbol K01 (configuration u) (configuration v) = pairAmp f (configuration v) := by
    calc
      _ = ∫ p : Modes 0 × Modes 1, conj (modeProd f p.2) * modeProd (configuration v) p.2
              ∂(dm 0).prod (dm 1) := by simp [symbol, K01, modeProd]
      _ = _ := by
        rw [integral_fun_snd (fun x : Modes 1 => conj (modeProd f x) * modeProd (configuration v) x),
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact one_mode_pair hf hv
  simp only [smul_apply, sub_apply, inner_smul_right, inner_sub_right, ht10, ht01, hw,
    normal_coherent S h10 hu hv, normal_coherent S h01 hu hv]
  change -Complex.I * (symbol K10 (configuration u) (configuration v) * _ -
    symbol K01 (configuration u) (configuration v) * _) = _
  rw [hs10, hs01]
  ring

end QG.Scalar.Laboratory
