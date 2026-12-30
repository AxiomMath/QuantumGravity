import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy
import QG.Boson.Removal.Bounded
import QG.Boson.Removal.Ratio

/-! Cut bounds for the two system slots of the replacing cubic kernel.
The shared spectator energy is controlled on the input cut. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition

variable {H : Hilbert} {hbar : ℝ}

def faceWickWeight (ω : Space3 → ℝ) {d : ℕ} (a : Modes d) : ℝ :=
  ∏ i, (1 + (Real.sqrt (ω (a.1 i)))⁻¹)

def faceWickWeightedKernel (ω : Space3 → ℝ) {d e : ℕ}
    (L : Modes d × Modes e → ℂ) (p : Modes d × Modes e) : ℂ :=
  (faceWickWeight ω p.1 : ℂ) * (faceWickWeight ω p.2 : ℂ) * L p

private theorem faceWickWeight_nonneg (ω : Space3 → ℝ) {d : ℕ} (a : Modes d) :
    0 ≤ faceWickWeight ω a := by
  exact Finset.prod_nonneg fun _ _ => by positivity

private theorem faceWickWeight_leg {x : ℝ} (hx : 0 < x) :
    1 ≤ (1 + (Real.sqrt x)⁻¹) * Real.sqrt (min 1 x) := by
  by_cases h : x ≤ 1
  · rw [min_eq_right h, add_mul, one_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hx).ne']
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  · rw [min_eq_left (le_of_not_ge h), Real.sqrt_one, mul_one]
    exact le_add_of_nonneg_right (by positivity)

private theorem faceWickWeight_times_removal {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) {d n : ℕ} (a : Modes d) (x : Modes n)
    (ha : ∀ i, 0 < ω (a.1 i)) :
    1 / Real.sqrt (J ω x ^ d) ≤ faceWickWeight ω a * Removal.weight ω a x := by
  have hm (i : Fin d) : 0 ≤ min 1 (ω (a.1 i)) := le_min zero_le_one (hω _)
  rw [Removal.weight, Real.sqrt_div (Finset.prod_nonneg (fun i _ => hm i)),
    Real.sqrt_prod _ (fun i _ => hm i), ← mul_div_assoc, faceWickWeight, ← Finset.prod_mul_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.one_le_prod₀ (fun i _ => faceWickWeight_leg (ha i))) (Real.sqrt_nonneg _)

private theorem faceWickEnergy_join {ω : Space3 → ℝ} {e n : ℕ} (b : Modes e) (x : Modes n) :
    J ω (Removal.join b x) = J ω x + ∑ j, ω (b.1 j) := by
  simp only [J, Removal.join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

private def faceWickCutKernel (ω : Space3 → ℝ) (D : ℝ) {d e : ℕ}
    (L : Modes d × Modes e → ℂ) : Removal.Kernel d e :=
  fun _ p => if J ω (Removal.join p.1.2 p.2) ≤ 1 + D then L p.1 else 0

private theorem faceWickCut_majorant {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    {D : ℝ} (hD : 0 ≤ D) {d e : ℕ} (hde : d + e ≤ 2)
    (L : Modes d × Modes e → ℂ) {n : ℕ} (a : Modes d) (b : Modes e) (x : Modes n)
    (ha : ∀ i, 0 < ω (a.1 i)) (hb : ∀ i, 0 < ω (b.1 i)) :
    ‖faceWickCutKernel ω D L n ((a,b),x)‖ ≤
      ‖((1 + D : ℝ) : ℂ) * faceWickWeightedKernel ω L (a,b)‖ *
        Removal.weight ω a x * Removal.weight ω b x := by
  have hA := faceWickWeight_times_removal hω a x ha
  have hB := faceWickWeight_times_removal hω b x hb
  have hJ : 1 ≤ J ω x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hω _)
  have hJpos : 0 < J ω x := zero_lt_one.trans_le hJ
  by_cases hk : J ω (Removal.join b x) ≤ 1 + D
  · have hsmall : J ω x ≤ 1 + D := by
      rw [faceWickEnergy_join] at hk
      exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hω _)).trans hk
    have hDiv : 1 ≤ (1 + D) * (1 / Real.sqrt (J ω x ^ d) * (1 / Real.sqrt (J ω x ^ e))) := by
      rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul (pow_nonneg hJpos.le _), ← pow_add, ← mul_div_assoc]
      apply (le_div_iff₀ (Real.sqrt_pos.2 (pow_pos hJpos _))).mpr
      rw [one_mul, mul_one]
      exact ((Real.sqrt_le_sqrt (pow_le_pow_right₀ hJ hde)).trans_eq (Real.sqrt_sq hJpos.le)).trans hsmall
    have hprod : 1 ≤ (1 + D) * ((faceWickWeight ω a * Removal.weight ω a x) *
        (faceWickWeight ω b * Removal.weight ω b x)) :=
      hDiv.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hA hB (by positivity)
          (mul_nonneg (faceWickWeight_nonneg _ _) (Real.sqrt_nonneg _))) (by positivity))
    have haN := faceWickWeight_nonneg ω a
    have hbN := faceWickWeight_nonneg ω b
    simp only [faceWickCutKernel, ite_eq_left hk, faceWickWeightedKernel, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + D),
      abs_of_nonneg haN, abs_of_nonneg hbN]
    calc
      _ ≤ ((1 + D) * ((faceWickWeight ω a * Removal.weight ω a x) *
          (faceWickWeight ω b * Removal.weight ω b x))) * ‖L (a,b)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hprod
      _ = _ := by ring
  · rw [faceWickCutKernel, ite_eq_right hk, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- The cut representative of a system Wick monomial of degree at most two.
Only the input is cut. The two-slot weight and original momentum-spin
measure appear in the operator norm estimate. -/
theorem faceWickKernel_cut_exists (F : Fock H hbar) {ω : Space3 → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (hωPos : ∀ k ≠ 0, 0 < ω k) (hm : Measurable ω)
    {D : ℝ} (hD : 0 ≤ D) {d e : ℕ} (hde : d + e ≤ 2) (L : Modes d × Modes e → ℂ)
    (hL : AEStronglyMeasurable L ((dm d).prod (dm e)))
    (hLW : MemLp (faceWickWeightedKernel ω L) 2 ((dm d).prod (dm e))) :
    ∃ T : Op H,
      ‖T‖ ≤ 9 * (1 + D) * Real.sqrt (∫ p, ‖faceWickWeightedKernel ω L p‖ ^ 2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, (faceStepEnergy F hm).P (Iic D) w = w →
        ⟪v,T w⟫_ℂ = Removal.form (faceFockSectors F) (fun _ p => L p.1) v w := by
  let S := faceFockSectors F
  let U := faceWickCutKernel ω D L
  let M := fun p => ((1 + D : ℝ) : ℂ) * faceWickWeightedKernel ω L p
  have hM : MemLp M 2 ((dm d).prod (dm e)) := hLW.const_mul _
  have hU (n : ℕ) : AEStronglyMeasurable (U n) (((dm d).prod (dm e)).prod (dm n)) := by
    have hJ (k : ℕ) : Measurable (J ω : Modes k → ℝ) :=
      measurable_const.add (Finset.measurable_sum _ fun i _ => hm.comp ((measurable_pi_apply i).comp measurable_fst))
    have hMeas : Measurable (fun p : (Modes d × Modes e) × Modes n => J ω (Removal.join p.1.2 p.2)) := by
      apply (hJ (e + n)).comp
      have hj : Measurable (Function.uncurry (@Removal.join e n)) := (join_preserving e n).measurable
      exact hj.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (hL.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).indicator
      (hMeas measurableSet_Iic)
  have hB (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖U n p‖ ≤ ‖M p.1‖ * Removal.weight ω p.1.1 p.2 * Removal.weight ω p.1.2 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_nonzero_momenta d)),
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_snd.ae (ae_nonzero_momenta e))] with p ha hb
    exact faceWickCut_majorant hω hD hde L _ _ _ (fun i => hωPos _ (ha i)) (fun i => hωPos _ (hb i))
  obtain ⟨T, hT, hForm⟩ := bounded_form S (show d ≤ 2 by omega) (show e ≤ 2 by omega)
    hω hm hM hU hB
  have hFactor : Real.sqrt (∫ p, ‖M p‖ ^ 2 ∂(dm d).prod (dm e)) =
      (1 + D) * Real.sqrt (∫ p, ‖faceWickWeightedKernel ω L p‖ ^ 2 ∂(dm d).prod (dm e)) := by
    simp_rw [M, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + D),
      mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg (1 + D)),
      Real.sqrt_sq (by positivity : 0 ≤ 1 + D)]
  refine ⟨T, by rwa [hFactor, ← mul_assoc] at hT, fun v w hw => ?_⟩
  rw [hForm]
  apply tsum_congr
  intro n
  apply integral_congr_ae
  have hP := (faceStepEnergyShell ω hm).spectral_event S (Iic D) measurableSet_Iic (e + n) w
  change ∀ᵐ k : Shell (e + n) ∂volume, S.wave (e + n) ((faceStepEnergy F hm).P (Iic D) w) k =
      if (∑ i, ω (k i)) ≤ D then S.wave (e + n) w k else 0 at hP
  rw [hw] at hP
  have hShift : ∀ᵐ p : Modes e × Modes n ∂(dm e).prod (dm n),
      (¬ J ω (Removal.join p.1 p.2) ≤ 1 + D) → raw (S.wave (e + n) w) p.1 p.2 = 0 := by
    filter_upwards [(join_preserving e n).quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae hP)]
      with p hp h
    change S.wave (e + n) w (Removal.join p.1 p.2).1 =
      if (∑ i, ω ((Removal.join p.1 p.2).1 i)) ≤ D then
        S.wave (e + n) w (Removal.join p.1 p.2).1 else 0 at hp
    have hn : ¬ (∑ i, ω ((Removal.join p.1 p.2).1 i)) ≤ D :=
      fun hle => h (add_le_add_right hle 1)
    rw [ite_eq_right hn] at hp
    simp only [raw, hp, Pi.zero_apply, mul_zero]
  filter_upwards [triple_snd_quasiMeasurePreserving.ae hShift] with p hp
  by_cases hh : J ω (Removal.join p.1.2 p.2) ≤ 1 + D
  · simp only [U, faceWickCutKernel, ite_eq_left hh, S]
  · change U n p * _ * raw (S.wave (e + n) w) p.1.2 p.2 =
      L p.1 * _ * raw (S.wave (e + n) w) p.1.2 p.2
    rw [hp hh, mul_zero, mul_zero]

end QG.Scalar.Laboratory
