import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalFreeEnergy
import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormAtOrder
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalWeightMargins
import Mathlib.Data.Nat.Choose.Bounds

/-! The commuted momentum and configuration-gradient norms in the
radial symmetrized physical variables. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.ScalarModel.BH QG.Canonical
open QG.Boson

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096


private theorem radial_forward_sq_integrable {f : Amp} (hf : Amplitude f) : Integrable (ScalarModel.sq f) :=
  integrable_finsetSum _ (fun i _ => (hf.1 i).integrable_norm_pow (by decide))

private theorem radial_forward_normAmp_eq_integral_sq {f : Amp} (hf : Amplitude f) :
    normAmp f = Real.sqrt (∫ k, ScalarModel.sq f k) := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hf hf)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [ScalarModel.sq, RCLike.re_eq_complex_re, Complex.re_sum, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]

open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

private theorem radial_forward_polynomial_comparison (o : ℕ) (k : Space3) :
    (∑ n : Fin (o+1), ‖k‖ ^ (2 * n.val)) ≤ ScalarModel.bracket k ^ (2*o) ∧
      ScalarModel.bracket k ^ (2*o) ≤ (2 : ℝ)^o * (∑ n : Fin (o+1), ‖k‖ ^ (2 * n.val)) := by
  rw [pow_mul (ScalarModel.bracket k) 2 o, ScalarModel.bracket, Real.sq_sqrt (by positivity)]
  simp_rw [pow_mul ‖k‖ 2]
  let z := ‖k‖ ^ 2
  have hz : 0 ≤ z := sq_nonneg _
  have hbinom : (1 + z)^o = ∑ n : Fin (o+1), (o.choose n.val : ℝ) * z^n.val := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [← Fin.sum_univ_eq_sum_range (fun j => z ^ j * (o.choose j : ℝ))]
    simp only [mul_comm]
  change (∑ n : Fin (o+1), z ^ n.val) ≤ (1 + z)^o ∧
    (1 + z)^o ≤ (2 : ℝ)^o * (∑ n : Fin (o+1), z ^ n.val)
  rw [hbinom, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun n _ => le_mul_of_one_le_left (pow_nonneg hz _)
      (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ n.isLt))
  · exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_two_pow o n.val) (pow_nonneg hz _)

private theorem radial_forward_xWeight_sq_component (o : ℕ) (y : Amp) (k : Space3) (c : Component) :
    ‖xWeight o y k c‖ ^ 2 = ScalarModel.bracket k ^ (2*o) * ‖y k c‖ ^ 2 := by
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real]
  have hb : 0 ≤ ScalarModel.bracket k ^ o := pow_nonneg (Real.sqrt_nonneg _) _
  rw [Real.norm_of_nonneg hb, mul_pow, ← pow_mul, Nat.mul_comm o 2]

private theorem radial_forward_ampDensity_neg_sum (o : ℕ) (y : Amp) (k : Space3) :
    ScalarModel.sq (xWeight o y) k + ScalarModel.sq (xWeight o y) (-k) =
      ∑ c : Component, ScalarModel.bracket k ^ (2*o) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
  simp only [ScalarModel.sq, radial_forward_xWeight_sq_component, realMate, Complex.norm_conj, ScalarModel.bracket,
    norm_neg, mul_add, Finset.sum_add_distrib]

private theorem radial_forward_energy_integrable_degree {o : ℕ} {y : Amp} (hy : SmoothEnergy y)
    (c : Component) (n : Fin (o+1)) :
    Integrable (fun k : Space3 => ‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)) := by
  let f (k : Space3) := ‖xWeight o y k c‖ ^ 2
  have hf : Integrable f := ((hy o).1 c).integrable_norm_pow (by decide)
  have hneg : MeasurePreserving (fun k : Space3 => -k) volume volume :=
    Measure.measurePreserving_neg volume
  have hg : Integrable (fun k => f k + f (-k)) := hf.add (hneg.integrable_comp_of_integrable hf)
  have hY : MemLp (fun k => y k c) 2 volume := by
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (hy 0).1 c
  have hYneg := hY.aestronglyMeasurable.comp_measurePreserving hneg
  have hYn : AEStronglyMeasurable (fun k => ‖realMate y k c‖ ^ 2) volume := by
    have hpow := hYneg.norm.pow 2
    change AEStronglyMeasurable (fun k : Space3 => ‖y (-k) c‖ ^ 2) volume at hpow
    simpa only [realMate, Complex.norm_conj] using hpow
  refine hg.mono' ((measurable_norm.pow_const _).aestronglyMeasurable.mul
    ((hY.aestronglyMeasurable.norm.pow 2).add hYn)) (.of_forall fun k => ?_)
  have hk : ‖k‖ ^ (2 * n.val) ≤ ScalarModel.bracket k ^ (2*o) :=
    (Finset.single_le_sum (fun r _ => pow_nonneg (norm_nonneg k) (2 * r.val))
      (Finset.mem_univ n)).trans (radial_forward_polynomial_comparison o k).1
  change |‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)| ≤ f k + f (-k)
  rw [abs_of_nonneg (by positivity)]
  simpa only [f, radial_forward_xWeight_sq_component, realMate, Complex.norm_conj, ScalarModel.bracket,
    norm_neg, mul_add] using mul_le_mul_of_nonneg_right hk (by positivity :
      0 ≤ ‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)

private theorem radial_forward_raw_energy_eq {o : ℕ} {y : Amp} (hy : SmoothEnergy y) :
    (∑ i : RadialEnergySlot o, lpNorm (rawRadialProfile y i) 2 volume ^ 2) =
      ∫ k : Space3, (∑ n : Fin (o+1), ‖k‖ ^ (2 * n.val)) *
        ∑ c : Component, (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
  classical
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_option, rawRadialProfile]
  have h (n : Fin (o+1)) :
      (∑ a : Fin n.val → Axis, ∑ c : Component,
        (lpNorm (spatialDerivative (velocity y c) (List.ofFn a)) 2 volume ^ 2 +
          ∑ i : Axis, lpNorm (spatialDerivative (partialD (position y c) i) (List.ofFn a)) 2 volume ^ 2)) =
        ∑ c : Component, ∫ k : Space3,
          ‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun a i =>
      lpNorm (spatialDerivative (partialD (position y c) i) (List.ofFn a)) 2 volume ^ 2)]
    exact radial_free_physical_energy_degree hy c n.val
  calc
    _ = ∑ n : Fin (o+1), ∑ c : Component,
          ∫ k : Space3, ‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
      exact Finset.sum_congr rfl (fun n _ => h n)
    _ = _ := by
      simp_rw [← integral_finsetSum _ (fun c _ => radial_forward_energy_integrable_degree hy c _)]
      rw [← integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun c _ =>
        radial_forward_energy_integrable_degree hy c n))]
      apply integral_congr_ae
      exact .of_forall fun k => by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm

/-- The unweighted physical energy is comparable to the (X_o) norm
with constants from the binomial coefficients of `(1 + |k|²)^o`. -/
theorem radial_forward_raw_energy_comparison (o : ℕ) {y : Amp} (hy : SmoothEnergy y) :
    (2 / (2 : ℝ)^o : ℝ) * xNorm o y ^ 2 ≤
      (∑ i : RadialEnergySlot o, lpNorm (rawRadialProfile y i) 2 volume ^ 2) ∧
    (∑ i : RadialEnergySlot o, lpNorm (rawRadialProfile y i) 2 volume ^ 2) ≤
      2 * xNorm o y ^ 2 := by
  rw [radial_forward_raw_energy_eq hy]
  let f (k : Space3) := (∑ n : Fin (o+1), ‖k‖ ^ (2 * n.val)) *
    ∑ c : Component, (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)
  let g := ScalarModel.sq (xWeight o y)
  have hf : Integrable f := by
    have hF (k : Space3) : f k =
        ∑ n : Fin (o+1), ∑ c : Component, ‖k‖ ^ (2 * n.val) *
          (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
      dsimp only [f]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    change Integrable (fun k => f k)
    simp_rw [hF]
    exact integrable_finsetSum _ (fun n _ => integrable_finsetSum _ (fun c _ =>
      radial_forward_energy_integrable_degree hy c n))
  have hg : Integrable g := radial_forward_sq_integrable (hy o)
  have hneg : MeasurePreserving (fun k : Space3 => -k) volume volume := Measure.measurePreserving_neg volume
  have hgneg : Integrable (fun k : Space3 => g (-k)) := hneg.integrable_comp_of_integrable hg
  have hG : Integrable (fun k => g k + g (-k)) := hg.add hgneg
  have hInt : ∫ k, (g k + g (-k)) = 2 * xNorm o y ^ 2 := by
    have hg₀ : 0 ≤ ∫ k, g k :=
      integral_nonneg (fun k => Finset.sum_nonneg fun c _ => sq_nonneg ‖xWeight o y k c‖)
    rw [integral_add hg hgneg, integral_neg_eq_self, xNorm, radial_forward_normAmp_eq_integral_sq (hy o)]
    change (∫ k, g k) + (∫ k, g k) = 2 * Real.sqrt (∫ k, g k) ^ 2
    rw [Real.sq_sqrt hg₀]
    ring
  have hUpper (k : Space3) : f k ≤ g k + g (-k) := by
    dsimp only [g]
    rw [radial_forward_ampDensity_neg_sum]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (radial_forward_polynomial_comparison o k).1
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hLower (k : Space3) : g k + g (-k) ≤ (2 : ℝ)^o * f k := by
    dsimp only [g]
    rw [radial_forward_ampDensity_neg_sum, ← Finset.mul_sum]
    change _ ≤ (2 : ℝ)^o * (_ * _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radial_forward_polynomial_comparison o k).2
      (Finset.sum_nonneg fun _ _ => by positivity)
  change (2 / (2 : ℝ)^o : ℝ) * xNorm o y ^ 2 ≤ ∫ k, f k ∧ _
  have h₁ := integral_mono hG (hf.const_mul ((2 : ℝ)^o)) hLower
  have h₂ := integral_mono hf hG hUpper
  rw [hInt, integral_const_mul] at h₁
  rw [hInt] at h₂
  refine ⟨?_, h₂⟩
  have hpow : 0 < (2 : ℝ)^o := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hpow).mpr
  calc
    (2 : ℝ) * xNorm o y ^ 2 ≤ 2^o * (∫ k, f k) := h₁
    _ = _ := by ring

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The energy-coordinate Cartesian rows before their L² realization. -/
def radialForwardProfile (A : Canonical.BH.Continuation g J) (t : ℝ) {o : ℕ}
    (y : Amp) (i : RadialEnergySlot o) (x : Space3) : ℝ :=
  Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * rawRadialProfile y i x

/-- Positive lower and finite upper bounds for the actual symmetrizer
give the norm comparison for the commuted physical L² representatives. -/
theorem radial_forward_symmetrized_norm_comparison
    (A : Canonical.BH.Continuation g J) (t : ℝ) (o : ℕ) {v : Amp}
    (hv : SmoothEnergy v) {m M : ℝ} (hm : 0 ≤ m)
    (hWeight : ∀ x c j, m ≤ radialPrincipalWeight A t x c j ∧
      radialPrincipalWeight A t x c j ≤ M)
    (U : RadialEnergySlot o → Lp ℝ 2 (volume : Measure Space3))
    (hU : ∀ i, ⇑(U i) =ᵐ[volume] radialForwardProfile A t v i) :
    (m * (2 / (2 : ℝ)^o)) * xNorm o v ^ 2 ≤ (∑ i, ‖U i‖ ^ 2) ∧
    (∑ i, ‖U i‖ ^ 2) ≤ (M * 2) * xNorm o v ^ 2 := by
  let y := v
  let E (i : RadialEnergySlot o) := lpNorm (rawRadialProfile y i) 2 volume ^ 2
  have hM : 0 ≤ M := hm.trans ((hWeight 0 sc none).1.trans (hWeight 0 sc none).2)
  have hSquare (i : RadialEnergySlot o) :
      m * E i ≤ ‖U i‖ ^ 2 ∧ ‖U i‖ ^ 2 ≤ M * E i := by
    let f := rawRadialProfile y i
    let d (x : Space3) := radialPrincipalWeight A t x i.1.2 i.2
    have hf := rawRadialProfile_memLp hv i
    have he : E i = ∫ x, ‖f x‖ ^ 2 := by
      change lpNorm f 2 volume ^ 2 = _
      rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf, toLp_norm_sq hf]
    have hU₂ : ‖U i‖ ^ 2 = ∫ x, ‖U i x‖ ^ 2 := by
      simpa only [Lp.toLp_coeFn] using toLp_norm_sq (Lp.memLp (U i))
    have hPoint : ∀ᵐ x ∂volume, m * ‖f x‖ ^ 2 ≤ ‖U i x‖ ^ 2 ∧
        ‖U i x‖ ^ 2 ≤ M * ‖f x‖ ^ 2 := by
      filter_upwards [hU i] with x hx
      change U i x = Real.sqrt (d x) * f x at hx
      have hd := hWeight x i.1.2 i.2
      change m ≤ d x ∧ d x ≤ M at hd
      rw [hx, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hm.trans hd.1)]
      exact ⟨mul_le_mul_of_nonneg_right hd.1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right hd.2 (sq_nonneg _)⟩
    have hInt := hf.integrable_norm_pow (by decide)
    have hUi := (Lp.memLp (U i)).integrable_norm_pow (by decide)
    have hLo := integral_mono_ae (hInt.const_mul m) hUi (hPoint.mono fun x hx => hx.1)
    have hHi := integral_mono_ae hUi (hInt.const_mul M) (hPoint.mono fun x hx => hx.2)
    rw [integral_const_mul] at hLo hHi
    rw [he, hU₂]
    exact ⟨hLo, hHi⟩
  have hLo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hSquare i).1)
  have hHi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hSquare i).2)
  rw [← Finset.mul_sum] at hLo hHi
  obtain ⟨hRawLo, hRawHi⟩ := radial_forward_raw_energy_comparison o hv
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hRawLo hm).trans hLo,
    by rw [mul_assoc]; exact hHi.trans (mul_le_mul_of_nonneg_left hRawHi hM)⟩

end QG.Scalar.Geometry.Dirichlet
