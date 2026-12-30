import QG.Scalar.Fields.Probes.Moments.ResponseWeightedPairLift
import QG.Boson.Removal.GraphBounds

/-! The weighted response kernel gives a bounded sandwiched normal form on
    the actual Fock sector representation. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal
open private J_join from QG.Boson.Removal.Ratio
open private J_measurable from QG.Boson.Removal

/-- One-particle multiplier for the order `23 / 15` removal moment, restricted
    to the fixed shear edge. -/
def responseRemovalLeg (k : Space3) : ℝ :=
  if ‖k‖ ≤ 2 then ‖k‖ ^ (23 / 15 : ℝ) else 0

theorem responseRemovalLeg_nonneg (k : Space3) : 0 ≤ responseRemovalLeg k := by
  unfold responseRemovalLeg
  split <;> positivity

theorem responseRemovalLeg_measurable : Measurable responseRemovalLeg := by
  unfold responseRemovalLeg
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (by fun_prop) measurable_const

private def responseActive {d : ℕ} (a : Modes d) : ℝ :=
  Real.sqrt (∏ i, min 1 (responseRemovalLeg (a.1 i)))

/-- Power of the removal moment on a sector with `d` active modes. -/
def responseMomentPower {n : ℕ} (d : ℕ) (a : Modes n) : ℝ :=
  Real.sqrt (J responseRemovalLeg a ^ d)

private theorem responseMomentPower_pos {n : ℕ} (d : ℕ) (a : Modes n) :
    0 < responseMomentPower d a := by
  have hJ : 1 ≤ J responseRemovalLeg a :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _)
  exact Real.sqrt_pos.2 (pow_pos (zero_lt_one.trans_le hJ) d)

private theorem responseMomentPower_join {d n : ℕ} (a : Modes d) (x : Modes n) :
    responseMomentPower d x ≤ responseMomentPower d (join a x) := by
  have hJ : 0 ≤ J responseRemovalLeg x :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _)).trans'
      zero_le_one
  unfold responseMomentPower
  apply Real.sqrt_le_sqrt
  apply pow_le_pow_left₀ hJ _ d
  rw [J_join]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => responseRemovalLeg_nonneg _)

private theorem responseMomentPower_measurable {n : ℕ} (d : ℕ) :
    Measurable (responseMomentPower d : Modes n → ℝ) := by
  unfold responseMomentPower
  exact ((J_measurable responseRemovalLeg_measurable).pow_const d).sqrt

/-- The two inverse moment powers act on the joined actual output and input
    sectors, with the same spectator tuple in both. -/
def responseSandwichedKernel {d e : ℕ} (K : Modes d × Modes e → ℂ) : Removal.Kernel d e :=
  fun _ p => K p.1 / ((responseMomentPower d (join p.1.1 p.2) : ℂ) *
    (responseMomentPower e (join p.1.2 p.2) : ℂ))

private theorem responseActive_weight {d n : ℕ} (a : Modes d) (x : Modes n) :
    responseActive a / responseMomentPower d x = weight responseRemovalLeg a x := by
  rw [responseActive, responseMomentPower, weight, Real.sqrt_div]
  exact Finset.prod_nonneg (fun i _ => le_min zero_le_one (responseRemovalLeg_nonneg (a.1 i)))

def responseEdgeFactor : ℝ := (2 : ℝ) ^ (23 / 30 : ℝ)

private theorem responseEdgeFactor_nonneg : 0 ≤ responseEdgeFactor := by
  unfold responseEdgeFactor
  positivity

private theorem response_leg_factor {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 2) :
    1 ≤ responseEdgeFactor * (r ^ (-23 / 30 : ℝ) * Real.sqrt (min 1 (r ^ (23 / 15 : ℝ)))) := by
  have hpos : 0 ≤ (23 / 15 : ℝ) := by norm_num
  have hf : 1 ≤ responseEdgeFactor := by
    unfold responseEdgeFactor
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hs : Real.sqrt (r ^ (23 / 15 : ℝ)) = r ^ (23 / 30 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    norm_num
  have hinv : r ^ (-23 / 30 : ℝ) * r ^ (23 / 30 : ℝ) = 1 := by
    rw [← Real.rpow_add hr]
    norm_num
  by_cases h : r ≤ 1
  · have hmin : r ^ (23 / 15 : ℝ) ≤ 1 := Real.rpow_le_one hr.le h hpos
    simpa only [min_eq_right hmin, hs, hinv, mul_one] using hf
  · have hmin : 1 ≤ r ^ (23 / 15 : ℝ) := Real.one_le_rpow (le_of_not_ge h) hpos
    rw [min_eq_left hmin, Real.sqrt_one, mul_one]
    calc
      _ = r ^ (23 / 30 : ℝ) * r ^ (-23 / 30 : ℝ) := by rw [mul_comm, hinv]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hr₂ (by norm_num)) (by positivity)

private theorem response_mode_factor {d : ℕ} (a : Modes d)
    (hn : ∀ i, a.1 i ≠ 0) (hEdge : ∀ i, ‖a.1 i‖ ≤ 2) :
    1 ≤ responseEdgeFactor ^ d * (responseModeWeight a * responseActive a) := by
  have hmin (i : Fin d) : 0 ≤ min 1 (responseRemovalLeg (a.1 i)) :=
    le_min zero_le_one (responseRemovalLeg_nonneg (a.1 i))
  have hpow : responseEdgeFactor ^ d = ∏ _i : Fin d, responseEdgeFactor := by simp
  rw [responseModeWeight, responseActive, Real.sqrt_prod _ (fun i _ => hmin i),
    ← Finset.prod_mul_distrib, hpow, ← Finset.prod_mul_distrib]
  have hi (i : Fin d) : 1 ≤ responseEdgeFactor *
      (‖a.1 i‖ ^ (-23 / 30 : ℝ) * Real.sqrt (min 1 (responseRemovalLeg (a.1 i)))) := by
    simp only [responseRemovalLeg, ite_eq_left (hEdge i)]
    exact response_leg_factor (norm_pos_iff.mpr (hn i)) (hEdge i)
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin d => (1 : ℝ))
      (fun _ _ => zero_le_one) (fun i _ => hi i))

private theorem response_active_majorant {d e : ℕ} {K : Modes d × Modes e → ℂ}
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2)) :
    ∀ᵐ p ∂(dm d).prod (dm e), ‖K p‖ ≤
      ‖((responseEdgeFactor ^ (d + e) : ℝ) : ℂ) * responseWeightedModes K p‖ *
        responseActive p.1 * responseActive p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_nonzero_momenta d),
    Measure.quasiMeasurePreserving_snd.ae (ae_nonzero_momenta e)] with p hd he
  by_cases h : K p = 0
  · rw [h, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  obtain ⟨h₁, h₂⟩ := hSupport p h
  have ha := response_mode_factor p.1 hd h₁
  have hb := response_mode_factor p.2 he h₂
  have hmul := mul_le_mul ha hb zero_le_one (zero_le_one.trans ha)
  have hnorm {n : ℕ} (v : Modes n) : 0 ≤ responseModeWeight v :=
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _
  have hco : 0 ≤ responseEdgeFactor ^ (d + e) := pow_nonneg responseEdgeFactor_nonneg _
  simp only [responseWeightedModes, norm_mul, Complex.norm_real, Real.norm_of_nonneg hco,
    Real.norm_of_nonneg (hnorm p.1), Real.norm_of_nonneg (hnorm p.2)]
  rw [pow_add]
  calc
    _ = ‖K p‖ * (1 * 1) := by ring
    _ ≤ ‖K p‖ * ((responseEdgeFactor ^ d * (responseModeWeight p.1 * responseActive p.1)) *
      (responseEdgeFactor ^ e * (responseModeWeight p.2 * responseActive p.2))) :=
      mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
    _ = _ := by ring

/-- The checked weighted quadratic kernel controls the actual normal form
    between the two indicated moment powers. The only active support loss is
    the fixed factor from the shear edge `2`. -/
theorem response_sandwiched_normal {H : Hilbert} (S : Sectors H) {d e : ℕ} (h : d + e = 2)
    {K : Modes d × Modes e → ℂ}
    (hK : AEStronglyMeasurable K ((dm d).prod (dm e)))
    (hSupport : ∀ p, K p ≠ 0 → (∀ i, ‖p.1.1 i‖ ≤ 2) ∧ (∀ i, ‖p.2.1 i‖ ≤ 2))
    (hW : MemLp (responseWeightedModes K) 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ‖T‖ ≤ 9 * responseEdgeFactor ^ 2 *
        Real.sqrt (∫ p, ‖responseWeightedModes K p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v, T w⟫_ℂ = Removal.form S (responseSandwichedKernel K) v w := by
  let D := fun p => ((responseEdgeFactor ^ (d + e) : ℝ) : ℂ) * responseWeightedModes K p
  let M := responseSandwichedKernel K
  have c₀ : 0 ≤ responseEdgeFactor ^ (d + e) := pow_nonneg responseEdgeFactor_nonneg _
  have hD : MemLp D 2 ((dm d).prod (dm e)) := hW.const_mul _
  have hM (n : ℕ) : AEStronglyMeasurable (M n) (((dm d).prod (dm e)).prod (dm n)) := by
    have hp₁ : Measurable (fun p : (Modes d × Modes e) × Modes n => join p.1.1 p.2) :=
      (join_preserving d n).measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have hp₂ : Measurable (fun p : (Modes d × Modes e) × Modes n => join p.1.2 p.2) :=
      (join_preserving e n).measurable.comp (measurable_fst.snd.prodMk measurable_snd)
    have hm₁ : Measurable (fun p : (Modes d × Modes e) × Modes n =>
        (responseMomentPower d (join p.1.1 p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((responseMomentPower_measurable d).comp hp₁)
    have hm₂ : Measurable (fun p : (Modes d × Modes e) × Modes n =>
        (responseMomentPower e (join p.1.2 p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((responseMomentPower_measurable e).comp hp₂)
    exact (hK.comp_fst.aemeasurable.div (hm₁.mul hm₂).aemeasurable).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖M n p‖ ≤ ‖D p.1‖ * weight responseRemovalLeg p.1.1 p.2 * weight responseRemovalLeg p.1.2 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (response_active_majorant hSupport)] with p hp
    let j₁ := responseMomentPower d (join p.1.1 p.2)
    let j₂ := responseMomentPower e (join p.1.2 p.2)
    let j₀ := responseMomentPower d p.2
    let j₀' := responseMomentPower e p.2
    have h₁ : 0 < j₁ := responseMomentPower_pos _ _
    have h₂ : 0 < j₂ := responseMomentPower_pos _ _
    have h₀ : 0 < j₀ := responseMomentPower_pos _ _
    have h₀' : 0 < j₀' := responseMomentPower_pos _ _
    have h₃ : j₀ ≤ j₁ := responseMomentPower_join _ _
    have h₄ : j₀' ≤ j₂ := responseMomentPower_join _ _
    change ‖K p.1 / ((j₁ : ℂ) * (j₂ : ℂ))‖ ≤ _
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg h₁.le, Real.norm_of_nonneg h₂.le,
      ← responseActive_weight, ← responseActive_weight]
    change ‖K p.1‖ / (j₁ * j₂) ≤ ‖D p.1‖ * (responseActive p.1.1 / j₀) * (responseActive p.1.2 / j₀')
    calc
      _ ≤ ‖K p.1‖ / (j₀ * j₀') :=
        div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos h₀ h₀') (mul_le_mul h₃ h₄ h₀'.le h₁.le)
      _ ≤ (‖D p.1‖ * responseActive p.1.1 * responseActive p.1.2) / (j₀ * j₀') :=
        div_le_div_of_nonneg_right hp (by positivity)
      _ = _ := by ring
  obtain ⟨T, hT, heq⟩ := bounded_form S (show d ≤ 2 by omega) (show e ≤ 2 by omega)
    responseRemovalLeg_nonneg responseRemovalLeg_measurable hD hM hb
  refine ⟨T, hT.trans_eq ?_, heq⟩
  have hn (p : Modes d × Modes e) : ‖D p‖ ^ 2 =
      (responseEdgeFactor ^ (d + e)) ^ 2 * ‖responseWeightedModes K p‖ ^ 2 := by
    unfold D
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg c₀, mul_pow]
  simp_rw [hn]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c₀, h]
  ring

end QG.Scalar.Fields
