import QG.Scalar.Geometry.Radial.Evolution.RadialHomogeneousSpectrum

/-! Weighted angular Fourier estimates from ordered physical L² jets. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Scalar.Fields

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem radial_lpNorm_mono_ae_real {f g : Space3 → ℝ}
    (hf : AEStronglyMeasurable f volume) (hg : MemLp g 2 volume)
    (h : ∀ᵐ k ∂volume, ‖f k‖ ≤ g k) : lpNorm f 2 volume ≤ lpNorm g 2 volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf h)

private theorem radial_frequency_axis_sum (k : Space3) : ‖k‖ ≤ ∑ i : Axis, ‖k i‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)

private theorem radial_ordinary_spectrum_power_price {f : Function3} {n : ℕ}
    (H : SpatialLpJets 2 n f) {B : ℝ}
    (hBound : ∀ a : List Axis, a.length ≤ n → lpNorm (spatialDerivative f a) 2 volume ≤ B) :
    lpNorm (fun k => ‖k‖^n * ‖slotFourier f H.value k‖) 2 volume ≤
      ‖angularFourierL2‖ * (Fintype.card Axis : ℝ)^n * B := by
  induction n generalizing f with
  | zero =>
    let F := angularFourierL2 (H.value.toLp f)
    have hN : lpNorm (⇑F) 2 volume = ‖F‖ := by
      rw [← toReal_eLpNorm, ← Lp.norm_toLp F (Lp.memLp F), Lp.toLp_coeFn]
    simp only [pow_zero, one_mul, mul_one]
    change lpNorm (fun k => ‖F k‖) 2 volume ≤ _
    rw [lpNorm_norm (Lp.aestronglyMeasurable F), hN]
    exact (angularFourierL2.le_opNorm (H.value.toLp f)).trans
      (mul_le_mul_of_nonneg_left (by rw [Lp.norm_toLp]; exact hBound [] (by simp))
        (ContinuousLinearMap.opNorm_nonneg _))
  | succ n ih =>
    let P := slotFourier f H.value
    let D (i : Axis) := slotFourier (partialD f i) (H.diff i).value
    let g (i : Axis) (k : Space3) := ‖k‖^n * ‖D i k‖
    have hMem (i : Axis) : MemLp (g i) 2 volume := by
      convert (angularFourierL2_norm_pow_memLp (H.diff i)).norm using 1
      funext k
      change ‖k‖^n * ‖D i k‖ = ‖‖k‖^n • D i k‖
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) n)]
    have hP : AEStronglyMeasurable (fun k => ‖k‖^(n+1) * ‖P k‖) volume :=
      (continuous_norm.pow _).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _).norm
    have hBySum : lpNorm (fun k => ‖k‖^(n+1) * ‖P k‖) 2 volume ≤ lpNorm (∑ i, g i) 2 volume := by
      apply radial_lpNorm_mono_ae_real hP (memLp_finsetSum Finset.univ (fun i _ => hMem i))
      filter_upwards [ae_all_iff.mpr (angularFourierL2_partialD (H.lower (by omega : 1 ≤ n+1)))]
        with k hk
      rw [Real.norm_of_nonneg (by positivity), pow_succ, mul_assoc]
      calc
        _ ≤ ‖k‖ ^ n * ((∑ i : Axis, ‖k i‖) * ‖P k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (radial_frequency_axis_sum k)
            (norm_nonneg _)) (by positivity)
        _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          change _ = ‖k‖^n * ‖D i k‖
          rw [show D i k = _ from hk i, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have hEach (i : Axis) : lpNorm (g i) 2 volume ≤ ‖angularFourierL2‖ * (Fintype.card Axis : ℝ)^n * B :=
      ih (H.diff i) fun a ha => by
        simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
          hBound (a ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega)
    refine hBySum.trans ((lpNorm_sum_le (fun i _ => hMem i) (by norm_num)).trans ?_)
    calc
      _ ≤ ∑ _ : Axis, ‖angularFourierL2‖ * (Fintype.card Axis : ℝ)^n * B :=
        Finset.sum_le_sum (fun i _ => hEach i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]; ring

/-- Inhomogeneous angular Fourier norms of a real slot have a common
bound from the physical L² words of the same order. -/
theorem radial_ordinary_spectrum_price {f : Function3} {n : ℕ}
    (H : SpatialLpJets 2 n f) {B : ℝ}
    (hBound : ∀ a : List Axis, a.length ≤ n → lpNorm (spatialDerivative f a) 2 volume ≤ B) :
    let p := fun k => (1 + ‖k‖)^n * ‖slotFourier f H.value k‖
    MemLp p 2 volume ∧
      lpNorm p 2 volume ≤ 2^n * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^n)) * B := by
  let P := slotFourier f H.value
  let l (k : Space3) := ‖P k‖
  let j (k : Space3) := ‖k‖^n * ‖P k‖
  let p (k : Space3) := (1 + ‖k‖)^n * ‖P k‖
  have hL : MemLp l 2 volume := (Lp.memLp _).norm
  have hJ : MemLp j 2 volume := by
    convert (angularFourierL2_norm_pow_memLp H).norm using 1
    funext k
    change ‖k‖^n * ‖P k‖ = ‖‖k‖^n • P k‖
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) n)]
  have hMajor : MemLp ((2 : ℝ)^n • (l + j)) 2 volume := (hL.add hJ).const_smul _
  have hMeas : AEStronglyMeasurable p volume :=
    ((continuous_const.add continuous_norm).pow _).aestronglyMeasurable.mul hL.aestronglyMeasurable
  have hDom (k : Space3) : ‖p k‖ ≤ ((2 : ℝ)^n • (l + j)) k := by
    have h₀ : 0 ≤ l k := norm_nonneg _
    have h₁ : 0 ≤ j k := mul_nonneg (pow_nonneg (norm_nonneg k) _) h₀
    have hp : 0 ≤ p k := mul_nonneg (pow_nonneg (by positivity) _) h₀
    rw [Real.norm_of_nonneg hp]
    change (1 + ‖k‖)^n * l k ≤ 2^n * (l k + j k)
    by_cases hk : ‖k‖ ≤ 1
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) n) h₀).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₁) (by positivity))
    · have hb : (1 + ‖k‖)^n ≤ (2 * ‖k‖)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
      refine (mul_le_mul_of_nonneg_right hb h₀).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀) (by positivity)
  refine ⟨hMajor.mono' hMeas (.of_forall hDom), (lpNorm_mono_real hMajor hDom).trans ?_⟩
  have hJb := radial_ordinary_spectrum_power_price H hBound
  have hLb := radial_ordinary_spectrum_power_price (H.lower (Nat.zero_le _))
    (fun a ha => hBound a (ha.trans (Nat.zero_le _)))
  simp only [pow_zero, one_mul, mul_one] at hLb
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2^n * (lpNorm l 2 volume + lpNorm j 2 volume) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_le hL (g := j) (by norm_num)) (by positivity)
    _ ≤ 2^n * (‖angularFourierL2‖ * B + ‖angularFourierL2‖ * (Fintype.card Axis : ℝ)^n * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hLb hJb) (by positivity)
    _ = _ := by ring

/-- The coefficient price in the screened order-m equation uses m + 2
commutes of the square-integrable spatial gradient. -/
theorem radial_homogeneous_spectrum_price {f : Function3} {m : ℕ} {B : ℝ} {d : Space3 → ℂ}
    (hd : Measurable d) (H : ∀ i : Axis, SpatialLpJets 2 (m+2) (partialD f i))
    (hBound : ∀ (i : Axis) (a : List Axis), a.length ≤ m+2 →
      lpNorm (spatialDerivative (partialD f i) a) 2 volume ≤ B)
    (hD : ∀ i : Axis, derivWeight i d =ᵐ[volume] slotFourier (partialD f i) (H i).value) :
    let p := fun k => (1 + ‖k‖^2) * ((1 + ‖k‖)^m * (‖k‖ * ‖d k‖))
    MemLp p 2 volume ∧
      lpNorm p 2 volume ≤ (Fintype.card Axis : ℝ) *
        (2^(m+2) * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^(m+2)))) * B := by
  let p (k : Space3) := (1 + ‖k‖^2) * ((1 + ‖k‖)^m * (‖k‖ * ‖d k‖))
  let J (i : Axis) (k : Space3) := (1 + ‖k‖)^(m+2) * ‖slotFourier (partialD f i) (H i).value k‖
  have hJ (i : Axis) := radial_ordinary_spectrum_price (H i) (hBound i)
  have hMeas : AEStronglyMeasurable p volume := by fun_prop
  have hDom : ∀ᵐ k ∂volume, ‖p k‖ ≤ (∑ i, J i) k := by
    filter_upwards [ae_all_iff.mpr hD] with k hk
    have hr : 0 ≤ ‖k‖ := norm_nonneg _
    have hW : (1 + ‖k‖^2) * (1 + ‖k‖)^m ≤ (1 + ‖k‖)^(m+2) := by
      rw [pow_add, mul_comm ((1 + ‖k‖)^m)]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hr]) (by positivity)
    have hGrad : ‖k‖ * ‖d k‖ ≤ ∑ i : Axis, ‖derivWeight i d k‖ := by
      simp only [derivWeight, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (radial_frequency_axis_sum k) (norm_nonneg _)
    rw [Real.norm_of_nonneg (by dsimp only [p]; positivity), Finset.sum_apply]
    calc
      _ ≤ (1 + ‖k‖)^(m+2) * (‖k‖ * ‖d k‖) := by
        dsimp only [p]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hW (by positivity)
      _ ≤ _ := by
        simp only [J, ← Finset.mul_sum, ← hk]
        exact mul_le_mul_of_nonneg_left hGrad (by positivity)
  have hSum : MemLp (∑ i, J i) 2 volume :=
    memLp_finsetSum Finset.univ (fun i _ => (hJ i).1)
  refine ⟨hSum.mono' hMeas hDom, (radial_lpNorm_mono_ae_real hMeas hSum hDom).trans
    ((lpNorm_sum_le (s := Finset.univ) (f := J) (fun i _ => (hJ i).1) (by norm_num)).trans ?_)⟩
  refine (Finset.sum_le_sum (fun i _ => (hJ i).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end QG.Scalar.Geometry
