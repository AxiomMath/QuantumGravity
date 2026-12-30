import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalFreeEnergy
import QG.Scalar.Geometry.Radial.Evolution.RadialInverseEnergy

/-! The full order-six momentum and configuration-gradient norm on
the same physical coordinates as the radial variational estimate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.ScalarModel.BH QG.Canonical
open QG.Boson

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem radial_sq_integrable {f : Amp} (hf : Amplitude f) : Integrable (ScalarModel.sq f) :=
  integrable_finsetSum _ (fun i _ => (hf.1 i).integrable_norm_pow (by decide))

private theorem radial_normAmp_eq_integral_sq {f : Amp} (hf : Amplitude f) :
    normAmp f = Real.sqrt (∫ k, ScalarModel.sq f k) := by
  unfold normAmp pairAmp
  rw [← RCLike.re_eq_complex_re, ← integral_re (amplitude_integrable hf hf)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [ScalarModel.sq, RCLike.re_eq_complex_re, Complex.re_sum, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]

open private radial_spatialWeight_preserves_hermitian radial_momentum_hermitian
  radial_gradient_hermitian radial_momentum_word_spectrum radial_gradient_word_spectrum
  from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalFreeEnergy
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

private def rawRadialProfileSix (y : Amp) (i : RadialEnergySlotSix) : Function3 :=
  let f := match i.2 with
    | none => velocity y i.1.2
    | some k => partialD (position y i.1.2) k
  spatialDerivative f (List.ofFn i.1.1.2)

private theorem rawRadialProfileSix_memLp {y : Amp} (hy : SmoothEnergy y)
    (i : RadialEnergySlotSix) : MemLp (rawRadialProfileSix y i) 2 volume := by
  rcases i with ⟨⟨⟨n, a⟩, c⟩, j⟩
  cases j with
  | none =>
    obtain ⟨h₁, h₂, hEq⟩ := radial_momentum_word_spectrum hy c (List.ofFn a)
    change MemLp (spatialDerivative (velocity y c) (List.ofFn a)) 2 volume
    rw [hEq]
    exact (radial_inverseReal_lpNorm_eq h₁ h₂
      (radial_spatialWeight_preserves_hermitian (radial_momentum_hermitian y c) _)).1
  | some j =>
    obtain ⟨h₁, h₂, hEq⟩ := radial_gradient_word_spectrum hy c (List.ofFn a) j
    change MemLp (spatialDerivative (partialD (position y c) j) (List.ofFn a)) 2 volume
    rw [hEq]
    exact (radial_inverseReal_lpNorm_eq h₁ h₂
      (radial_spatialWeight_preserves_hermitian (radial_gradient_hermitian y c j) _)).1

private theorem radial_polynomial_comparison (k : Space3) :
    (∑ n : Fin 7, ‖k‖ ^ (2 * n.val)) ≤ ScalarModel.bracket k ^ 12 ∧
      ScalarModel.bracket k ^ 12 ≤ 20 * (∑ n : Fin 7, ‖k‖ ^ (2 * n.val)) := by
  have hb : ScalarModel.bracket k ^ 12 = (1 + ‖k‖ ^ 2) ^ 6 := by
    rw [show ScalarModel.bracket k ^ 12 = (ScalarModel.bracket k ^ 2) ^ 6 by ring]
    rw [ScalarModel.bracket, Real.sq_sqrt (by positivity)]
  simp_rw [hb, pow_mul ‖k‖ 2]
  set z := ‖k‖ ^ 2
  have hz : 0 ≤ z := sq_nonneg _
  have hs : (∑ n : Fin 7, z ^ n.val) = 1+z+z^2+z^3+z^4+z^5+z^6 := by
    norm_num [Fin.sum_univ_succ, add_assoc]
  rw [hs]
  constructor <;> apply sub_nonneg.mp
  · calc
      0 ≤ 5*z+14*z^2+19*z^3+14*z^4+5*z^5 := by positivity
      _ = _ := by ring
  · calc
      0 ≤ 19+14*z+5*z^2+5*z^4+14*z^5+19*z^6 := by positivity
      _ = _ := by ring

private theorem radial_xWeight_sq_component (y : Amp) (k : Space3) (c : Component) :
    ‖xWeight 6 y k c‖ ^ 2 = ScalarModel.bracket k ^ 12 * ‖y k c‖ ^ 2 := by
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real]
  have hb : 0 ≤ ScalarModel.bracket k ^ 6 := pow_nonneg (Real.sqrt_nonneg _) _
  rw [Real.norm_of_nonneg hb, mul_pow, ← pow_mul]

private theorem radial_ampDensity_neg_sum (y : Amp) (k : Space3) :
    ScalarModel.sq (xWeight 6 y) k + ScalarModel.sq (xWeight 6 y) (-k) =
      ∑ c : Component, ScalarModel.bracket k ^ 12 * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
  simp only [ScalarModel.sq, radial_xWeight_sq_component, realMate, Complex.norm_conj, ScalarModel.bracket,
    norm_neg, mul_add, Finset.sum_add_distrib]

private theorem radial_energy_integrable_degree {y : Amp} (hy : SmoothEnergy y)
    (c : Component) (n : Fin 7) :
    Integrable (fun k : Space3 => ‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)) := by
  let f (k : Space3) := ‖xWeight 6 y k c‖ ^ 2
  have hf : Integrable f := ((hy 6).1 c).integrable_norm_pow (by decide)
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
  have hk : ‖k‖ ^ (2 * n.val) ≤ ScalarModel.bracket k ^ 12 :=
    (Finset.single_le_sum (fun r _ => pow_nonneg (norm_nonneg k) (2 * r.val))
      (Finset.mem_univ n)).trans (radial_polynomial_comparison k).1
  change |‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)| ≤ f k + f (-k)
  rw [abs_of_nonneg (by positivity)]
  simpa only [f, radial_xWeight_sq_component, realMate, Complex.norm_conj, ScalarModel.bracket,
    norm_neg, mul_add] using mul_le_mul_of_nonneg_right hk (by positivity :
      0 ≤ ‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)

private theorem radial_raw_energy_six_eq {y : Amp} (hy : SmoothEnergy y) :
    (∑ i : RadialEnergySlotSix, lpNorm (rawRadialProfileSix y i) 2 volume ^ 2) =
      ∫ k : Space3, (∑ n : Fin 7, ‖k‖ ^ (2 * n.val)) *
        ∑ c : Component, (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
  classical
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_option, rawRadialProfileSix]
  have h (n : Fin 7) :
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
    _ = ∑ n : Fin 7, ∑ c : Component,
          ∫ k : Space3, ‖k‖ ^ (2 * n.val) * (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
      exact Finset.sum_congr rfl (fun n _ => h n)
    _ = _ := by
      simp_rw [← integral_finsetSum _ (fun c _ => radial_energy_integrable_degree hy c _)]
      rw [← integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun c _ =>
        radial_energy_integrable_degree hy c n))]
      apply integral_congr_ae
      exact .of_forall fun k => by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm

/-- The unweighted physical energy is comparable to the (X_6) norm
with constants from the binomial coefficients of `(1 + |k|²)^6`. -/
theorem radial_raw_energy_six_comparison {y : Amp} (hy : SmoothEnergy y) :
    (2 / 20 : ℝ) * xNorm 6 y ^ 2 ≤
      (∑ i : RadialEnergySlotSix, lpNorm (rawRadialProfileSix y i) 2 volume ^ 2) ∧
    (∑ i : RadialEnergySlotSix, lpNorm (rawRadialProfileSix y i) 2 volume ^ 2) ≤
      2 * xNorm 6 y ^ 2 := by
  rw [radial_raw_energy_six_eq hy]
  let f (k : Space3) := (∑ n : Fin 7, ‖k‖ ^ (2 * n.val)) *
    ∑ c : Component, (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2)
  let g := ScalarModel.sq (xWeight 6 y)
  have hf : Integrable f := by
    have hF (k : Space3) : f k =
        ∑ n : Fin 7, ∑ c : Component, ‖k‖ ^ (2 * n.val) *
          (‖y k c‖ ^ 2 + ‖realMate y k c‖ ^ 2) := by
      dsimp only [f]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    change Integrable (fun k => f k)
    simp_rw [hF]
    exact integrable_finsetSum _ (fun n _ => integrable_finsetSum _ (fun c _ =>
      radial_energy_integrable_degree hy c n))
  have hg : Integrable g := radial_sq_integrable (hy 6)
  have hneg : MeasurePreserving (fun k : Space3 => -k) volume volume := Measure.measurePreserving_neg volume
  have hgneg : Integrable (fun k : Space3 => g (-k)) := hneg.integrable_comp_of_integrable hg
  have hG : Integrable (fun k => g k + g (-k)) := hg.add hgneg
  have hInt : ∫ k, (g k + g (-k)) = 2 * xNorm 6 y ^ 2 := by
    have hg₀ : 0 ≤ ∫ k, g k :=
      integral_nonneg (fun k => Finset.sum_nonneg fun c _ => sq_nonneg ‖xWeight 6 y k c‖)
    rw [integral_add hg hgneg, integral_neg_eq_self, xNorm, radial_normAmp_eq_integral_sq (hy 6)]
    change (∫ k, g k) + (∫ k, g k) = 2 * Real.sqrt (∫ k, g k) ^ 2
    rw [Real.sq_sqrt hg₀]
    ring
  have hUpper (k : Space3) : f k ≤ g k + g (-k) := by
    dsimp only [g]
    rw [radial_ampDensity_neg_sum]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (radial_polynomial_comparison k).1
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hLower (k : Space3) : g k + g (-k) ≤ 20 * f k := by
    dsimp only [g]
    rw [radial_ampDensity_neg_sum, ← Finset.mul_sum]
    change _ ≤ 20 * (_ * _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (radial_polynomial_comparison k).2
      (Finset.sum_nonneg fun _ _ => by positivity)
  change (2 / 20 : ℝ) * xNorm 6 y ^ 2 ≤ ∫ k, f k ∧ _
  have h₁ := integral_mono hG (hf.const_mul 20) hLower
  have h₂ := integral_mono hf hG hUpper
  rw [hInt, integral_const_mul] at h₁
  rw [hInt] at h₂
  exact ⟨by linarith only [h₁], h₂⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Positive lower and finite upper bounds for the actual symmetrizer
give the norm comparison for the order-six physical L² representatives. -/
theorem radial_symmetrized_profile_six_norm_comparison
    (A : Canonical.BH.Continuation g J) (t : ℝ) {v : Amp}
    (hv : SmoothEnergy (toEnergy units v)) {m M : ℝ} (hm : 0 ≤ m)
    (hWeight : ∀ x c j, m ≤ radialPrincipalWeight A t x c j ∧
      radialPrincipalWeight A t x c j ≤ M)
    (U : RadialEnergySlotSix → Lp ℝ 2 (volume : Measure Space3))
    (hU : ∀ i, ⇑(U i) =ᵐ[volume] radialSymmetrizedProfileSix A t v i) :
    (m * (2 / 20)) * xNorm 6 (toEnergy units v) ^ 2 ≤ (∑ i, ‖U i‖ ^ 2) ∧
    (∑ i, ‖U i‖ ^ 2) ≤ (M * 2) * xNorm 6 (toEnergy units v) ^ 2 := by
  let y := toEnergy units v
  let E (i : RadialEnergySlotSix) := lpNorm (rawRadialProfileSix y i) 2 volume ^ 2
  have hM : 0 ≤ M := hm.trans ((hWeight 0 sc none).1.trans (hWeight 0 sc none).2)
  have hSquare (i : RadialEnergySlotSix) :
      m * E i ≤ ‖U i‖ ^ 2 ∧ ‖U i‖ ^ 2 ≤ M * E i := by
    let f := rawRadialProfileSix y i
    let d (x : Space3) := radialPrincipalWeight A t x i.1.2 i.2
    have hf := rawRadialProfileSix_memLp hv i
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
  obtain ⟨hRawLo, hRawHi⟩ := radial_raw_energy_six_comparison hv
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hRawLo hm).trans hLo,
    by rw [mul_assoc]; exact hHi.trans (mul_le_mul_of_nonneg_left hRawHi hM)⟩

end QG.Scalar.Geometry.Dirichlet
