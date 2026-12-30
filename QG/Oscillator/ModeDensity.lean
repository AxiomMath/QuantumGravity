import QG.Oscillator.Characteristic
import QG.Oscillator.Moments
import QG.Oscillator.Laplace
import QG.Oscillator.RealTaylor
import QG.Approximation.Symbols.Separable

/-! A signed radial approximation theorem. An exponentially localized
sequence cannot have Weyl radial moments of merely geometric growth. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel

/-- Multiplication by the occupation preserves annihilation of every radial moment. -/
private theorem mode_moment_mul {u : ℕ → ℝ}
    (hu : ∀ k, HasSum (fun n => u n * modeEigen k n) 0) (k : ℕ) :
    HasSum (fun n => u n * n * modeEigen k n) 0 := by
  cases k with
  | zero =>
    have h := ((hu 1).sub (hu 0)).mul_left (1/2)
    rw [sub_zero,mul_zero] at h
    apply h.congr_fun
    intro n
    rw [modeEigen_one,modeEigen_zero]
    ring
  | succ k =>
    have h := (((hu (k+2)).sub (hu (k+1))).sub ((hu k).mul_left ((k+1 : ℝ)^2))).mul_left (1/2)
    rw [sub_zero,mul_zero,sub_zero,mul_zero] at h
    apply h.congr_fun
    intro n
    rw [modeEigen_step]
    ring

theorem mode_moment_unique {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ}
    (hs : Summable (fun n => |u n| * Real.exp (a * Real.sqrt n)))
    (hu : ∀ k, HasSum (fun n => u n * modeEigen k n) 0) : ∀ n, u n = 0 := by
  apply sqrt_moments_unique ha hs
  have h (j k : ℕ) : HasSum (fun n => (u n * (n:ℝ)^j) * modeEigen k n) 0 := by
    induction j generalizing k with
    | zero => simpa using hu k
    | succ j ih =>
      simpa only [pow_succ, ← mul_assoc] using mode_moment_mul ih k
  intro j
  simpa using h j 0

private theorem angular_factor_pos (k : ℕ) : 0 < (Nat.choose (2*k) k : ℝ)/4^k := by
  have : 0 < Nat.choose (2*k) k := Nat.choose_pos (by omega)
  positivity

private theorem angular_factor_le (k : ℕ) : (Nat.choose (2*k) k : ℝ)/4^k ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.centralBinom_le_four_pow k

private theorem charSeries_geometric {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc 1)
    {u : ℕ → ℝ} {C S : ℝ} (hC : 0 < C) (hS : 1 ≤ S)
    (h : ∀ k, |∑' n, u n * modeEigen k n| ≤ C * S^k) (j : ℕ) :
    ‖charSeries U u j 0‖ ≤ C * S^j := by
  rcases Nat.even_or_odd j with he | ho
  · obtain ⟨k,rfl⟩ := he
    rw [← two_mul, charSeries_even]
    simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (angular_factor_pos k)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (angular_factor_le k)).trans
      ((h k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (by omega)) hC.le))
  · obtain ⟨k,rfl⟩ := ho
    rw [charSeries_odd, norm_zero]
    exact mul_nonneg hC.le (pow_nonneg (zero_le_one.trans hS) _)

/-- The two bounds force all radial moments to vanish. A second,
square-root moment argument then separates individual occupations. -/
theorem mode_geometric_unique {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ}
    (hs : Summable (fun n => |u n| * Real.exp (a * Real.sqrt n)))
    {C S : ℝ} (hC : 0 < C) (hS : 1 ≤ S)
    (h : ∀ k, Summable (fun n => u n * modeEigen k n))
    (hm : ∀ k, |∑' n, u n * modeEigen k n| ≤ C * S^k) : ∀ n, u n = 0 := by
  let H := Approximation.oscillatorSpace 1
  let U : H.E ≃ₗᵢ[ℂ] Osc 1 := LinearIsometryEquiv.refl _ _
  obtain ⟨B,R,hB,hR,hd,hb,hf⟩ := charSeries_bounds U ha hs
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hc := charSeries_geometric U hC hS hm
  have hsum := real_taylor hB hR hC hS₀ hd hb hc
  have hz := exp_type_vanish (u := fun j => charSeries U u j 0)
    (by positivity) (by positivity) hC hS₀
    (continuous_iff_continuousAt.mpr fun t => (hd 0 t).continuousAt)
    (exponential_of_factorial hR hf) hc (charSeries_odd U u) hsum
  apply mode_moment_unique ha hs
  intro k
  have hv := hz (2*k)
  rw [charSeries_even, mul_eq_zero] at hv
  have hne := Complex.ofReal_ne_zero.mpr (angular_factor_pos k).ne'
  have hz' := hv.resolve_left (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hne)
  rw [← Complex.ofReal_zero] at hz'
  exact (Complex.ofReal_injective hz') ▸ (h k).hasSum

theorem modeEigen_summable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (fun n => modeEigen k n * damp a n) := by
  obtain ⟨C,_,hC⟩ := radialEigen_upper one_pos 1 k
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (modeEigen_nonneg _ _) (damp_pos _ _).le) (fun n => ?_)
    ((summable_shifted_damp ha k).mul_left C)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC n) (damp_pos _ _).le

/-- A finite omission of low radial powers is allowed. The second block
of the sequence space charges each symbol coefficient at scale S^k. -/
theorem mode_columns_unique {a S : ℝ} (ha : 0 < a) (hS : 1 ≤ S) (l : ℕ)
    (u : ℕ → ℝ) (hu : ∃ B, ∀ n, |u n| ≤ B)
    (hm : ∃ D : ℝ, ∀ j,
      |∑' n, u n * (modeEigen (l+j) n * damp a n)| ≤ D * S^(l+j)) :
    ∀ n, u n = 0 := by
  obtain ⟨B,hB⟩ := hu
  obtain ⟨D,hD⟩ := hm
  let v := fun n => u n * damp a n
  have hv (k : ℕ) : Summable (fun n => v n * modeEigen k n) := by
    refine Summable.of_norm_bounded ((modeEigen_summable ha k).mul_left B) (fun n => ?_)
    dsimp [v]
    rw [abs_mul, abs_mul, abs_of_pos (damp_pos a n),
      abs_of_pos (modeEigen_pos _ _), mul_assoc, mul_comm (damp a n)]
    exact mul_le_mul_of_nonneg_right (hB n) (mul_nonneg (modeEigen_nonneg _ _) (damp_pos _ _).le)
  let M (k : ℕ) := |∑' n, v n * modeEigen k n|
  let C := 1 + |D| + ∑ k ∈ Finset.range l, M k
  have hC : 0 < C := add_pos_of_pos_of_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hle (k : ℕ) : M k ≤ C * S^k := by
    by_cases hk : k < l
    · refine le_trans ?_ (le_mul_of_one_le_right hC.le (one_le_pow₀ hS))
      exact (Finset.single_le_sum (f := M) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hk)).trans (le_add_of_nonneg_left (by positivity))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    have he (n : ℕ) : v n * modeEigen (l+j) n = u n * (modeEigen (l+j) n * damp a n) := by
      dsimp [v]
      ring
    unfold M
    simp_rw [he]
    refine (hD j).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hS) _))
    exact (le_abs_self D).trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hz := mode_geometric_unique (half_pos ha) (summable_bounded_damp ha hB)
    hC hS hv hle
  exact fun n => (mul_eq_zero.mp (hz n)).resolve_right (damp_pos _ _).ne'

end QG.Oscillator
