import QG.Boson.Removal.Cost
import QG.Boson.LabelBounds
import QG.Boson.AmpSpace

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson.Removal
open ScalarModel

private theorem dm_zero_probability : IsProbabilityMeasure (dm 0) := by
  constructor
  have hcount : (Measure.count : Measure (Spins 0)) Set.univ = 1 := by
    simp [Measure.count_univ]
  rw [dm, ← Set.univ_prod_univ, Measure.prod_prod, hcount, mul_one]
  change Measure.pi (fun _ : Fin 0 => (volume : Measure Space3)) Set.univ = 1
  simp

@[simp] private theorem modeProd_zero (f : Amp) (x : Modes 0) : modeProd f x = 1 := by
  simp [modeProd]

@[simp] private theorem cost_zero (m : ℕ) (x : Modes 0) : cost m x = 1 := by
  simp [cost]

private theorem one_mode_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ x : Modes 1, conj (modeProd f x) * modeProd g x ∂dm 1) = pairAmp f g := by
  have h := ((modeProd_memLp (d := 1) hf).star).integrable_mul (modeProd_memLp hg)
  change Integrable (fun x : Modes 1 => conj (modeProd f x) * modeProd g x) (dm 1) at h
  rw [dm, integral_prod _ h]
  simp only [integral_count, modeProd, Fin.prod_univ_one, pairAmp]
  rw [← (volume_preserving_piUnique (fun _ : Fin 1 => Space3)).integral_comp'
    (fun k => ∑ i, conj (f k i) * g k i)]
  apply integral_congr_ae
  exact ae_of_all _ fun k =>
    Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Component)) _ _ (fun _ => rfl)

private theorem one_mode_norm_sq {a : Amp} (ha : Amplitude a) :
    (∫ x : Modes 1, ‖modeProd a x‖ ^ 2 ∂dm 1) = normAmp a ^ 2 := by
  have h := one_mode_pair ha ha
  rw [pair_norm_sq ha] at h
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact_mod_cast h

private theorem cost_one_le (m : ℕ) (x : Modes 1) :
    cost m x ≤ 2 * labelWeight m (x.1 0) := by
  simp only [cost, Fin.prod_univ_one, removalWeight, labelWeight]
  have h : ‖x.1 0‖ ^ (-1 / 2 : ℝ) ≤ 2 * ‖x.1 0‖ ^ (-3 / 4 : ℝ) + 1 := by
    rcases le_or_gt 1 ‖x.1 0‖ with hr | hr
    · have hhalf := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      have hq : 0 ≤ ‖x.1 0‖ ^ (-3 / 4 : ℝ) := by positivity
      linarith
    · by_cases hz : ‖x.1 0‖ = 0
      · simp [hz, Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0),
          Real.zero_rpow (by norm_num : (-3 / 4 : ℝ) ≠ 0)]
      · have hhalf := Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne (norm_nonneg (x.1 0)) (Ne.symm hz)) hr.le
          (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 2)
        have hq : 0 ≤ ‖x.1 0‖ ^ (-3 / 4 : ℝ) := by positivity
        linarith
  calc
    _ ≤ (1 + ‖x.1 0‖) ^ m * (2 * (1 + ‖x.1 0‖ ^ (-3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

private theorem cost_one_nonneg (m : ℕ) (x : Modes 1) : 0 ≤ cost m x := by
  rw [cost, Fin.prod_univ_one]
  exact mul_nonneg (by positivity) (removalWeight_nonneg _)

private theorem cost_one_measurable (m : ℕ) : Measurable (cost m (d := 1)) := by
  have h : Measurable (fun x : Modes 1 => x.1 0) := (measurable_pi_apply 0).comp measurable_fst
  change Measurable (fun x : Modes 1 => cost m x)
  simp only [cost, Fin.prod_univ_one]
  exact (measurable_const.add h.norm |>.pow_const m).mul (measurable_removalWeight.comp h)

private def weightedMode (m : ℕ) (a : Amp) (x : Modes 1) : ℂ :=
  modeProd a x * (cost m x : ℂ)

private theorem weightedMode_bound (m : ℕ) (a : Amp) (x : Modes 1) :
    ‖weightedMode m a x‖ ≤ 2 * ‖modeProd (weightAmp (labelWeight m) a) x‖ := by
  have hw : 0 ≤ labelWeight m (x.1 0) := by unfold labelWeight; positivity
  simp only [weightedMode, modeProd, Fin.prod_univ_one, weightAmp, Pi.smul_apply, smul_eq_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    abs_of_nonneg (cost_one_nonneg m x)]
  calc
    _ ≤ ‖a (x.1 0) (x.2 0)‖ * (2 * labelWeight m (x.1 0)) :=
      mul_le_mul_of_nonneg_left (cost_one_le m x) (norm_nonneg _)
    _ = _ := by ring

private theorem weightedMode_norm (m : ℕ) {a : Amp} (ha : Amplitude a)
    (hw : Amplitude (weightAmp (labelWeight m) a)) :
    MemLp (weightedMode m a) 2 (dm 1) ∧
      (∫ x, ‖weightedMode m a x‖ ^ 2 ∂dm 1) ≤ 4 * normAmp (weightAmp (labelWeight m) a) ^ 2 := by
  have hwLp := modeProd_memLp (d := 1) hw
  have hmeas : AEStronglyMeasurable (weightedMode m a) (dm 1) :=
    (modeProd_memLp ha).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp (cost_one_measurable m)).aestronglyMeasurable
  have hLp : MemLp (weightedMode m a) 2 (dm 1) :=
    (hwLp.norm.const_mul 2).mono' hmeas (ae_of_all _ (weightedMode_bound m a))
  refine ⟨hLp, ?_⟩
  rw [← one_mode_norm_sq hw, ← integral_const_mul]
  apply integral_mono (hLp.integrable_norm_pow (by decide))
    ((hwLp.integrable_norm_pow (by decide)).const_mul 4)
  intro x
  calc
    _ ≤ (2 * ‖modeProd (weightAmp (labelWeight m) a) x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (weightedMode_bound m a x) _
    _ = _ := by ring

/-- The linear creation and annihilation kernels share the same weighted bound. -/
theorem linear_symbols (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Amp, Amplitude a → Amplitude (weightAmp (labelWeight m) a) →
      ∃ (K10 : Modes 1 × Modes 0 → ℂ) (K01 : Modes 0 × Modes 1 → ℂ),
        (MemLp K10 2 ((dm 1).prod (dm 0)) ∧
          MemLp (costly m K10) 2 ((dm 1).prod (dm 0)) ∧
          (∫ p, ‖costly m K10 p‖ ^ 2 ∂(dm 1).prod (dm 0)) ≤
            C * normAmp (weightAmp (labelWeight m) a) ^ 2) ∧
        (MemLp K01 2 ((dm 0).prod (dm 1)) ∧
          MemLp (costly m K01) 2 ((dm 0).prod (dm 1)) ∧
          (∫ p, ‖costly m K01 p‖ ^ 2 ∂(dm 0).prod (dm 1)) ≤
            C * normAmp (weightAmp (labelWeight m) a) ^ 2) ∧
        ∀ f g : Amp, Amplitude f → Amplitude g →
          symbol K10 f g = pairAmp f a ∧ symbol K01 f g = pairAmp a g := by
  let _ := dm_zero_probability
  refine ⟨4, by norm_num, ?_⟩
  intro a ha hw
  let K10 (p : Modes 1 × Modes 0) : ℂ := modeProd a p.1
  let K01 (p : Modes 0 × Modes 1) : ℂ := conj (modeProd a p.2)
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  have hw10 : costly m K10 = weightedMode m a ∘ Prod.fst := by
    funext p
    simp [costly, K10, weightedMode]
  have hw01 : costly m K01 = (fun x => conj (weightedMode m a x)) ∘ Prod.snd := by
    funext p
    simp [costly, K01, weightedMode]
  obtain ⟨hLp, hnorm⟩ := weightedMode_norm m ha hw
  refine ⟨K10, K01, ⟨(modeProd_memLp ha).comp_measurePreserving hfst, ?_, ?_⟩,
    ⟨(modeProd_memLp ha).star.comp_measurePreserving hsnd, ?_, ?_⟩, ?_⟩
  · rw [hw10]
    exact hLp.comp_measurePreserving hfst
  · simp only [hw10, Function.comp_apply]
    rw [integral_fun_fst (fun x => ‖weightedMode m a x‖ ^ 2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    exact hnorm
  · rw [hw01]
    exact hLp.star.comp_measurePreserving hsnd
  · simp only [hw01, Function.comp_apply, Complex.norm_conj]
    rw [integral_fun_snd (fun x => ‖weightedMode m a x‖ ^ 2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    exact hnorm
  · intro f g hf hg
    constructor
    · calc
        symbol K10 f g =
            ∫ p : Modes 1 × Modes 0, conj (modeProd f p.1) * modeProd a p.1
              ∂(dm 1).prod (dm 0) := by
          simp [symbol, K10, mul_comm]
        _ = _ := by
          rw [integral_fun_fst (fun x : Modes 1 => conj (modeProd f x) * modeProd a x),
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact one_mode_pair hf ha
    · calc
        symbol K01 f g =
            ∫ p : Modes 0 × Modes 1, conj (modeProd a p.2) * modeProd g p.2
              ∂(dm 0).prod (dm 1) := by
          simp [symbol, K01]
        _ = _ := by
          rw [integral_fun_snd (fun x : Modes 1 => conj (modeProd a x) * modeProd g x),
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact one_mode_pair ha hg

end QG.Boson.Removal
