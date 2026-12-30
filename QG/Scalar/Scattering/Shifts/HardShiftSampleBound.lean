import QG.Scalar.Scattering.Shifts.HardShiftSpinAction
import QG.Scalar.Scattering.Shifts.HardShiftRowMeasure
import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand

/-! Square bounds for a spin component of a physical shift sample. The
same bound applies with any measurable phase of modulus at most one. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

def hardShiftSpinSquare (u : Sector 2) (p : Shell 2) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ a : Spins 2, ‖u p a‖ ^ 2)

theorem measurable_hardShiftSpinSquare {u : Sector 2} (hu : ∀ a, Measurable (fun p => u p a)) :
    Measurable (hardShiftSpinSquare u) :=
  (Finset.measurable_sum _ fun a _ => (hu a).norm.pow_const 2).ennreal_ofReal

private theorem hardShiftRowMeasure_eq_withDensity (k : Shell 3) :
    hardShiftRowMeasure k = sampleMeasure.withDensity
      (fun z => ((hardShiftRowWeight k z).toNNReal : ℝ≥0∞)) := rfl

set_option maxHeartbeats 1400000 in
theorem hardShiftChart_sampleBounds (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) (n : Angle)
    (i : Fin 2) (a : Spins 2) (u : Sector 2)
    (hu : ∀ j, Measurable (fun p => u p j))
    (hs : ∀ p, SpinScreened p (u p)) {phase : Sample → ℂ} (hf : Measurable phase)
    (hphase : ∀ z, ‖phase z‖ ≤ 1)
    (hk : massShell (hardShiftTriple P q n))
    (hm : hardShiftMask c B (arguments (hardShiftTriple P q n)) ≠ 0) :
    let k := hardShiftTriple P q n
    let C := ∫⁻ z, hardShiftSpinSquare u (incoming c k i z.1 z.2) ∂hardShiftRowMeasure k
    (ENNReal.ofReal (‖∫ z, phase z * sample c k i a u z ∂sampleMeasure‖ ^ 2) ≤ C) ∧
      (C < ⊤ → Integrable (fun z => phase z * sample c k i a u z) sampleMeasure) := by
  dsimp only
  let k := hardShiftTriple P q n
  have hGeom := hardShiftMask_geometry c hB hsmall k hk hm
  have hn := hGeom.1.2.2.1
  let g : Sample → ℂ := fun z => (phase z * sample c k i a u z) / (hardShiftRowWeight k z : ℂ)
  have hsample : Measurable (sample c k i a u) :=
    (measurable_hardShiftSample c i a u hu).comp (measurable_const.prodMk measurable_id)
  have hg : Measurable g :=
    (hf.mul hsample).div (Complex.continuous_ofReal.measurable.comp (measurable_hardShiftRowWeight k))
  have hW : Measurable (fun z => (hardShiftRowWeight k z).toNNReal) :=
    (measurable_hardShiftRowWeight k).real_toNNReal
  have hvalue (z : Sample) :
      (hardShiftRowWeight k z).toNNReal • g z = phase z * sample c k i a u z := by
    rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (hardShiftRowWeight_nonneg k z)]
    by_cases h0 : hardShiftRowWeight k z = 0
    · have hsample0 : sample c k i a u z = 0 := by
        unfold sample
        split
        · rw [← hardShiftRowWeight, h0, Complex.ofReal_zero, zero_mul]
        · rfl
      simp [h0, hsample0]
    · have hc : (hardShiftRowWeight k z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      change _ * (_ / _) = _
      rw [mul_comm, div_mul_cancel₀ _ hc]
  have hbound (z : Sample) : ENNReal.ofReal (‖g z‖ ^ 2) ≤
      hardShiftSpinSquare u (incoming c k i z.1 z.2) := by
    by_cases hgood : activeSample k z ∧ future (shifted c k i z.1)
    · by_cases h0 : hardShiftRowWeight k z = 0
      · simp [g, h0]
      · let w (d : Spins 2) := ∑ s : Spins 2,
          (↑(∏ j : Fin 2, spinEntry c k i j z.1 z.2 (s j) (d j) : ℝ) : ℂ) *
            u (incoming c k i z.1 z.2) s
        have hgval : g z = phase z * w a := by
          have hc : (hardShiftRowWeight k z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          change phase z * sample c k i a u z / _ = _
          rw [sample, ite_eq_left hgood]
          change phase z * ((hardShiftRowWeight k z : ℂ) * w a) / _ = _
          rw [mul_left_comm, mul_div_cancel_left₀ _ hc]
        have hcap : 1 - ⟪n.val,z.2.val⟫_ℝ < ratio k ^ 2 := by
          rw [← hardShiftTriple_direction hP hq n]
          exact hgood.1.2
        have hnorm : ∑ t, ‖w t‖ ^ 2 = ∑ t, ‖u (incoming c k i z.1 z.2) t‖ ^ 2 :=
          (hardShiftChart_spin_action c hP hq n i z.1 z.2 hgood.2 hGeom.2.1 hcap (hs _)).2
        unfold hardShiftSpinSquare
        rw [hgval, ← hnorm]
        apply ENNReal.ofReal_le_ofReal
        refine (pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
          (Finset.single_le_sum (fun t _ => sq_nonneg ‖w t‖) (Finset.mem_univ a))
        simpa only [norm_mul, one_mul] using mul_le_mul_of_nonneg_right (hphase z) (norm_nonneg (w a))
    · simp [g, sample, ite_eq_right hgood]
  have hmajor := lintegral_mono (μ := hardShiftRowMeasure k) hbound
  refine ⟨?_, ?_⟩
  · calc
      _ = ENNReal.ofReal (‖∫ z, g z ∂hardShiftRowMeasure k‖ ^ 2) := by
        rw [hardShiftRowMeasure_eq_withDensity, integral_withDensity_eq_integral_smul hW]
        simp only [hvalue]
        rfl
      _ ≤ _ := (hardShiftRowMeasure_integral_sq_le hn hg.aestronglyMeasurable).trans hmajor
  · intro hfin
    let : IsProbabilityMeasure (hardShiftRowMeasure k) := hardShiftRowMeasure_probability k hn
    have hI : Integrable (fun z => ‖g z‖ ^ 2) (hardShiftRowMeasure k) := by
      refine ⟨(hg.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hmajor.trans_lt hfin
    have hL := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 hI
    have hInt := hL.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [hardShiftRowMeasure_eq_withDensity] at hInt
    simpa only [hvalue] using (integrable_withDensity_iff_integrable_smul hW).1 hInt

end QG.Scalar.Scattering
