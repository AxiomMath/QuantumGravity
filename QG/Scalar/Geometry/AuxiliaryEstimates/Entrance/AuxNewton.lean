import QG.Canonical.ModePrice
import QG.Geometry.Constraints.NewtonRadial
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The low-frequency estimates for the shifted Newton inverse used in
the periodic auxiliary solve. The singular ball is centered at the
vanishing physical frequency in each mode. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

def shiftedFrequency (Q : ℝ) (l : ℤ) (k : Space3) : Space3 :=
  k + (Q * (l : ℝ)) • axis 2

theorem auxModeMultiplier_eq_shifted (Q : ℝ) (i : Axis) (l : ℤ) (k : Space3) :
    auxModeMultiplier Q i l k = Complex.I * (shiftedFrequency Q l k i : ℂ) := by
  have he : shiftedFrequency Q l k i = k i + Q * (l : ℝ) * kr i 2 := by
    by_cases hi : i = 2 <;>
      simp [shiftedFrequency, axis, kr, PiLp.add_apply, PiLp.smul_apply, hi]
  rw [auxModeMultiplier, he]

theorem norm_auxModeMultiplier_le (Q : ℝ) (i : Axis) (l : ℤ) (k : Space3) :
    ‖auxModeMultiplier Q i l k‖ ≤ ‖shiftedFrequency Q l k‖ := by
  rw [auxModeMultiplier_eq_shifted, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact PiLp.norm_apply_le _ _

def nearInverse (j : ℕ) (k : Space3) : ℝ :=
  (ball (0 : Space3) 1).indicator (fun x => (‖x‖ ^ j)⁻¹) k

theorem nearInverse_measurable (j : ℕ) : Measurable (nearInverse j) :=
  ((continuous_norm.pow j).measurable.inv).indicator measurableSet_ball

private theorem inv_norm_sq_rpow (k : Space3) :
    (‖k‖ ^ 2)⁻¹ = ‖k‖ ^ (-2 : ℝ) := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  rfl

theorem nearInverse_two_integrable : Integrable (nearInverse 2) := by
  change Integrable ((ball (0 : Space3) 1).indicator (fun x => (‖x‖ ^ 2)⁻¹))
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by simp [Space3]) (by norm_num [Space3]) ?_ ((continuous_norm.pow 2).measurable.inv.aestronglyMeasurable)
  exact Eventually.of_forall fun k => by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), inv_norm_sq_rpow, one_mul]

theorem nearInverse_one_memLp : MemLp (nearInverse 1) 2 volume := by
  rw [memLp_two_iff_integrable_sq (nearInverse_measurable 1).aestronglyMeasurable]
  convert nearInverse_two_integrable using 1
  funext k
  by_cases hk : k ∈ ball (0 : Space3) 1
  · simp [nearInverse, hk, inv_pow]
  · simp [nearInverse, hk]

theorem shifted_nearInverse_L1 (a : Space3) :
    MemLp (fun k : Space3 => nearInverse 2 (k+a)) 1 volume ∧
    eLpNorm (fun k : Space3 => nearInverse 2 (k+a)) 1 volume =
      eLpNorm (nearInverse 2) 1 volume := by
  have hm := memLp_one_iff_integrable.mpr nearInverse_two_integrable
  have hp := measurePreserving_add_right (volume : Measure Space3) a
  exact ⟨hm.comp_measurePreserving hp, eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp⟩

theorem shifted_nearInverse_L2 (a : Space3) :
    MemLp (fun k : Space3 => nearInverse 1 (k+a)) 2 volume ∧
    eLpNorm (fun k : Space3 => nearInverse 1 (k+a)) 2 volume =
      eLpNorm (nearInverse 1) 2 volume := by
  have hp := measurePreserving_add_right (volume : Measure Space3) a
  exact ⟨nearInverse_one_memLp.comp_measurePreserving hp,
    eLpNorm_comp_measurePreserving nearInverse_one_memLp.aestronglyMeasurable hp⟩

private theorem inverse_source_bound {a : Space3} {g f : Space3 → ℂ}
    {j : ℕ} {p : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f volume) (hp : 1 ≤ p)
    (hfB : ∀ᵐ k ∂volume, ‖f k‖ ≤ C * ((‖k+a‖ ^ j)⁻¹ * ‖g k‖)) :
    eLpNorm f p volume ≤ ENNReal.ofReal C *
      (eLpNorm g p volume + eLpNorm ((fun k => nearInverse j (k+a)) • g) p volume) := by
  let K (j : ℕ) (k : Space3) := nearInverse j (k+a)
  have hkernel (k : Space3) (j : ℕ) : (‖k+a‖ ^ j)⁻¹ ≤ 1 + K j k := by
    by_cases hk : k+a ∈ ball (0 : Space3) 1
    · simp only [K, nearInverse, indicator_of_mem hk, le_add_iff_nonneg_left, zero_le_one]
    · have hn : 1 ≤ ‖k+a‖ := by
        simpa only [mem_ball, dist_zero_right, not_lt] using hk
      simpa only [K, nearInverse, indicator_of_notMem hk, add_zero] using
        inv_le_one_of_one_le₀ (one_le_pow₀ hn (n := j))
  have hKnonneg (j : ℕ) (k : Space3) : 0 ≤ K j k :=
    indicator_nonneg (fun x _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg x) j)) (k+a)
  have hmono : ∀ᵐ k ∂volume, ‖f k‖ ≤ C * ‖(g + K j • g) k‖ := by
    filter_upwards [hfB] with k hk
    have he : (g + K j • g) k = (1 + K j k) • g k := by
      change g k + K j k • g k = _
      simp only [add_smul, one_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (add_nonneg zero_le_one (hKnonneg j k))]
    exact hk.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hkernel k j) (norm_nonneg _)) hC)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hmono p).trans ?_
  gcongr
  exact eLpNorm_add_le hp

private theorem shifted_derivative_bound {a : Space3} {g b : Space3 → ℂ}
    {j : ℕ} {C : ℝ} (hC : 0 ≤ C) (i : Axis)
    (h : ∀ᵐ k ∂volume, ‖b k‖ ≤ C * ((‖k+a‖ ^ (j+1))⁻¹ * ‖g k‖)) :
    ∀ᵐ k ∂volume, ‖Complex.I * ((k+a) i : ℂ) * b k‖ ≤
      C * ((‖k+a‖ ^ j)⁻¹ * ‖g k‖) := by
  filter_upwards [h] with k hk
  have hmul : ‖k+a‖ * (‖k+a‖ ^ (j+1))⁻¹ ≤ (‖k+a‖ ^ j)⁻¹ := by
    by_cases hz : ‖k+a‖ = 0
    · rw [hz, zero_mul]
      exact inv_nonneg.mpr (pow_nonneg (by positivity : (0 : ℝ) ≤ 0) j)
    · rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  calc
    _ ≤ ‖k+a‖ * (C * ((‖k+a‖ ^ (j+1))⁻¹ * ‖g k‖)) :=
      mul_le_mul (PiLp.norm_apply_le _ _) hk (norm_nonneg _) (norm_nonneg _)
    _ = C * ((‖k+a‖ * (‖k+a‖ ^ (j+1))⁻¹) * ‖g k‖) := by ring
    _ ≤ _ := by gcongr

private theorem shifted_derivative_measurable {a : Space3} {b : Space3 → ℂ}
    (hb : AEStronglyMeasurable b volume) (i : Axis) :
    AEStronglyMeasurable (fun k => Complex.I * ((k+a) i : ℂ) * b k) volume := by
  apply AEStronglyMeasurable.mul _ hb
  exact (show Continuous (fun k : Space3 => Complex.I * ((k+a) i : ℂ)) by fun_prop).aestronglyMeasurable

/-- A value Newton source in weighted L¹, L² and L∞ gives a weighted
integrable potential and weighted shifted derivatives in L¹ and L².
The bounds below use a translated singular ball and constants independent
of the shift, so the same inequalities can be summed over harmonics. -/
theorem value_source_inverse {a : Space3} {g b : Space3 → ℂ}
    (hb : AEStronglyMeasurable b volume) (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ k ∂volume, ‖b k‖ ≤ C * ((‖k+a‖ ^ 2)⁻¹ * ‖g k‖)) :
    let M₁ := eLpNorm (nearInverse 2) 1 volume
    let M₂ := eLpNorm (nearInverse 1) 2 volume
    eLpNorm b 1 volume ≤ ENNReal.ofReal C *
      (eLpNorm g 1 volume + M₁ * eLpNorm g ∞ volume) ∧
    ∀ i : Axis,
      eLpNorm (fun k => Complex.I * ((k+a) i : ℂ) * b k) 1 volume ≤
        ENNReal.ofReal C * (eLpNorm g 1 volume + M₂ * eLpNorm g 2 volume) ∧
      eLpNorm (fun k => Complex.I * ((k+a) i : ℂ) * b k) 2 volume ≤
        ENNReal.ofReal C * (eLpNorm g 2 volume + M₂ * eLpNorm g ∞ volume) := by
  let K (j : ℕ) (k : Space3) := nearInverse j (k+a)
  have hKm (j : ℕ) : AEStronglyMeasurable (K j) volume :=
    ((nearInverse_measurable j).comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
  have hK₁ : eLpNorm (K 2) 1 volume = eLpNorm (nearInverse 2) 1 volume :=
    (shifted_nearInverse_L1 a).2
  have hK₂ : eLpNorm (K 1) 2 volume = eLpNorm (nearInverse 1) 2 volume :=
    (shifted_nearInverse_L2 a).2
  have hval := inverse_source_bound hC hb (p := 1) le_rfl h
  refine ⟨hval.trans ?_, ?_⟩
  · gcongr
    rw [← hK₁]
    exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 1 hg
  · intro i
    have hfm := shifted_derivative_measurable (a := a) hb i
    have hfB := shifted_derivative_bound (j := 1) hC i h
    have h₁ := inverse_source_bound hC hfm (p := 1) le_rfl hfB
    have h₂ := inverse_source_bound hC hfm (p := 2) (by norm_num) hfB
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩
    · gcongr
      rw [← hK₂]
      exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (hKm 1) hg
    · gcongr
      rw [← hK₂]
      exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top 2 hg

/-- A divergence Newton source carries one inverse frequency. The L¹
potential bound uses the L² source on the translated singular ball.
Each shifted derivative is bounded in L¹ and L² by the corresponding
source norm. -/
theorem divergence_source_inverse {a : Space3} {g b : Space3 → ℂ}
    (hb : AEStronglyMeasurable b volume) (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ k ∂volume, ‖b k‖ ≤ C * (‖k+a‖⁻¹ * ‖g k‖)) :
    eLpNorm b 1 volume ≤ ENNReal.ofReal C *
      (eLpNorm g 1 volume + eLpNorm (nearInverse 1) 2 volume * eLpNorm g 2 volume) ∧
    ∀ i : Axis,
      eLpNorm (fun k => Complex.I * ((k+a) i : ℂ) * b k) 1 volume ≤
        ENNReal.ofReal C * eLpNorm g 1 volume ∧
      eLpNorm (fun k => Complex.I * ((k+a) i : ℂ) * b k) 2 volume ≤
        ENNReal.ofReal C * eLpNorm g 2 volume := by
  have hk : AEStronglyMeasurable (fun k : Space3 => nearInverse 1 (k+a)) volume :=
    (shifted_nearInverse_L2 a).1.aestronglyMeasurable
  have hval := inverse_source_bound (j := 1) hC hb (p := 1) le_rfl
    (by simpa only [pow_one] using h)
  refine ⟨hval.trans ?_, ?_⟩
  · gcongr
    rw [← (shifted_nearInverse_L2 a).2]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hk hg
  · intro i
    have hfm := shifted_derivative_measurable (a := a) hb i
    have hfB : ∀ᵐ k ∂volume, ‖Complex.I * ((k+a) i : ℂ) * b k‖ ≤ C * ‖g k‖ := by
      simpa only [pow_zero, inv_one, one_mul] using
        shifted_derivative_bound (j := 0) hC i (by simpa only [Nat.zero_add, pow_one] using h)
    exact ⟨eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm hfB 1,
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfm hfB 2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
