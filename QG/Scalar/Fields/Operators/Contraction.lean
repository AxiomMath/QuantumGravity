import QG.Scalar.Fields.Operators.ShiftEnergy
import QG.Scalar.Fields.Operators.Radial
import QG.Scalar.Fields.Operators.Dual
import QG.Scalar.Fields.Operators.Plane
import QG.Scalar.Fields.Returns.Sharp.SharpSymbol

/-! Uniform frequency estimate for the quadratic correction to a weak centre.
On the momentum plane the clipped output frequency cancels the third singularity.
The two shifted inputs each cost √L, the remaining radial L² norm costs 1/L. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson

private theorem root_bound {x y z L A B : ℝ} (hL : 0 < L)
    (hz : 0 ≤ z) (ht : z ≤ x + y) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hx : L * x ≤ A) (hy : L * y ≤ B) :
    Real.sqrt z ≤ 2 * A * B / Real.sqrt L := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hL), ← Real.sqrt_mul hz]
  have hab := one_le_mul_of_one_le_of_one_le ha hb
  have hsum : A + B ≤ 2 * A * B := by
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ A by linarith),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ B by linarith)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by nlinarith, ?_⟩
  have hm := mul_le_mul_of_nonneg_left ht hL.le
  nlinarith [sq_nonneg (2 * A * B - 1)]

private theorem kernel_bound {x y z A B C L : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hC : 0 < C) (hL : 0 < L) (ht : z ≤ x + y)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hax : L * x ≤ A) (hby : L * y ≤ B) :
    C * (x + y + z) / Real.sqrt (x * y * z) * z /
        (Real.sqrt x * A ^ 6 * (Real.sqrt y * B ^ 6)) ≤
      4 * C * Real.sqrt L * (L * x * A ^ 4)⁻¹ +
      4 * C * Real.sqrt L * (L * y * B ^ 4)⁻¹ := by
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have he : Real.sqrt (x * y * z) * (Real.sqrt x * A ^ 6 * (Real.sqrt y * B ^ 6)) =
      Real.sqrt z * (x * y * A ^ 6 * B ^ 6) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hx.le]
    linear_combination Real.sqrt y ^ 2 * Real.sqrt z * A ^ 6 * B ^ 6 * Real.sq_sqrt hx.le +
      x * Real.sqrt z * A ^ 6 * B ^ 6 * Real.sq_sqrt hy.le
  have hl : Real.sqrt L / L = (Real.sqrt L)⁻¹ := by
    field_simp
    rw [Real.sq_sqrt hL.le]
  calc
    _ = C * (x + y + z) * Real.sqrt z / (x * y * A ^ 6 * B ^ 6) := by
      rw [div_mul_eq_mul_div, div_div, he]
      field_simp
      rw [Real.sq_sqrt hz.le]
    _ ≤ C * (2 * (x + y)) * (2 * A * B / Real.sqrt L) / (x * y * A ^ 6 * B ^ 6) := by
      have hr := root_bound hL hz.le ht ha hb hax hby
      gcongr
      linarith
    _ = 4 * C * (Real.sqrt L / L) * (x * A ^ 5 * B ^ 5)⁻¹ +
        4 * C * (Real.sqrt L / L) * (y * A ^ 5 * B ^ 5)⁻¹ := by
      rw [hl]
      field_simp
      ring
    _ ≤ 4 * C * (Real.sqrt L / L) * (x * A ^ 4)⁻¹ +
        4 * C * (Real.sqrt L / L) * (y * B ^ 4)⁻¹ := by
      have h₁ : A ^ 4 ≤ A ^ 5 * B ^ 5 :=
        (pow_le_pow_right₀ ha (by decide : 4 ≤ 5)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))
      have h₂ : B ^ 4 ≤ A ^ 5 * B ^ 5 :=
        (pow_le_pow_right₀ hb (by decide : 4 ≤ 5)).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
      simp only [mul_assoc x, mul_assoc y]
      gcongr
    _ = _ := by simp only [mul_inv_rev, div_eq_mul_inv]; ring

private def adjusted (K : Shell 3 → ℂ) (L : ℝ) (n : ℕ) (k : Shell 3) : ℂ :=
  K k * clipped n (k 2) / ↑(legWeight L (k 0) * legWeight L (k 1))

private theorem adjusted_bound {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    {K : Shell 3 → ℂ}
    (hK : ∀ k, ‖K k‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (n : ℕ) (p : Space3 × Space3) :
    ‖adjusted K L n (planeTriple p)‖ ≤ scaledRadial C L p.1 + scaledRadial C L p.2 := by
  let k := planeTriple p
  have hn := (scaledRadial_mem hC hL).2.1
  rcases eq_or_ne (K k) 0 with he | he
  · change ‖K k * _ / _‖ ≤ _
    rw [he, zero_mul, zero_div, norm_zero]
    exact add_nonneg (hn _) (hn _)
  have hk (i : Fin 3) : 0 < ‖k i‖ := by
    by_contra! h
    have hzero : ∏ j, ‖k j‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm h (norm_nonneg _))
    have hle := hK k
    rw [hzero, Real.sqrt_zero, div_zero] at hle
    exact (norm_pos_iff.mpr he).not_ge hle
  have ht : ‖k 2‖ ≤ ‖k 0‖ + ‖k 1‖ := by
    change ‖-p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖
    simpa only [norm_neg] using norm_sub_le (-p.1) p.2
  have hb (i : Fin 3) : 1 ≤ bracket (L • k i) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hleg (i : Fin 3) : L * ‖k i‖ ≤ bracket (L • k i) := by
    rw [show L * ‖k i‖ = ‖L • k i‖ by rw [norm_smul, Real.norm_of_nonneg hL.le]]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
  have hc : 0 ≤ clipped n (k 2) := le_min (Nat.cast_nonneg _) (norm_nonneg _)
  have hp : 0 ≤ legWeight L (k 0) * legWeight L (k 1) := by unfold legWeight; positivity
  change ‖adjusted K L n k‖ ≤ scaledRadial C L (k 0) + scaledRadial C L (k 1)
  rw [adjusted, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hc, Real.norm_of_nonneg hp]
  refine (div_le_div_of_nonneg_right (mul_le_mul (hK k) (min_le_right _ _) hc
    ((norm_nonneg _).trans (hK k))) hp).trans ?_
  rw [Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [scaledRadial, radial, norm_smul, Real.norm_of_nonneg hL.le]
  exact kernel_bound (hk 0) (hk 1) (hk 2) hC hL ht (hb 0) (hb 1) (hleg 0) (hleg 1)

private theorem adjusted_integral (L : ℝ) (n : ℕ) (K : Shell 3 → ℂ)
    (a b d : Component) (u v : realFrameSpace) :
    (∫ p, spinTriple a b d K (frameRep u) (frameRep u) (frameRep (clipFrame n v)) p) =
    ∫ p, spinTriple a b d (adjusted K L n)
      (weightedAmp (frameRep u) (legWeight L)) (weightedAmp (frameRep u) (legWeight L))
      (frameRep v) p := by
  rw [integral_congr_ae (spinTriple_congr_ae a b d K EventuallyEq.rfl EventuallyEq.rfl
    (clipFrame_rep n v))]
  apply integral_congr_ae
  have hn := Measure.ae_ne (volume : Measure Space3) (0 : Space3)
  filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hn,
    (plane_leg_quasiMeasurePreserving 1).ae hn] with p hx hy
  have hw {k : Space3} (hk : k ≠ 0) : (legWeight L k : ℂ) ≠ 0 := by
    have hh := norm_pos_iff.mpr hk
    exact Complex.ofReal_ne_zero.mpr (by unfold legWeight bracket; positivity)
  have hx' := hw (k := p.1) hx
  have hy' := hw (k := p.2) hy
  simp only [spinTriple, adjusted, weightedAmp, Pi.smul_apply, Complex.real_smul,
    Complex.ofReal_mul]
  change _ = K (planeTriple p) * ↑(clipped n (-p.1 - p.2)) /
    (↑(legWeight L p.1) * ↑(legWeight L p.2)) * _ * _ * _
  field_simp

private theorem adjusted_spin {C L : ℝ} (hC : 0 < C) (hL : 0 < L)
    {K : Shell 3 → ℂ} (hm : Measurable K)
    (hK : ∀ k, ‖K k‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (a b d : Component) (u : realFrameSpace)
    (hu : Amplitude (weightedAmp (frameRep u) (legWeight L))) (n : ℕ) (v : realFrameSpace) :
    ‖∫ p, spinTriple a b d K (frameRep u) (frameRep u) (frameRep (clipFrame n v)) p‖ ≤
      2 * (4 * C / L * Real.sqrt (∫ k, radial k ^ 2)) *
        normAmp (weightedAmp (frameRep u) (legWeight L)) ^ 2 * ‖v‖ := by
  have hm' : Measurable (adjusted K L n) := by
    unfold adjusted clipped legWeight bracket
    fun_prop
  obtain ⟨hr, hpos, he⟩ := scaledRadial_mem hC hL
  have hv : normAmp (frameRep v) = ‖v‖ := by
    rw [normAmp, realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [adjusted_integral]
  refine (spin_bound_two a b d hm' hr hpos (adjusted_bound hC hL hK n)
    hu hu (frameRep_real v).1).trans_eq ?_
  rw [he, hv]
  ring

/-- A single contraction constant for all scales, all admitted energy inputs
and every bounded truncation of the output frequency. -/
theorem shear_frequency_bound {c : Constants} (a : Shear c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {y : Amp}, X 6 y → Amplitude (toAmp c y) →
      ∀ {L : ℝ}, 0 < L → ∀ n v,
        let d := shift (L • dilate L (toAmp c y))
        |a.A d d (clipFrame n v)| ≤ D * xNorm 6 y ^ 2 * ‖v‖ := by
  obtain ⟨C, K, hC, hm, hK, _, ha⟩ := sharp_shear a
  let R := Real.sqrt (∫ k, radial k ^ 2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hc := c.quantum
  refine ⟨(Fintype.card (Spins 3) : ℝ) * (32 * C * R / c.hbar), by positivity, ?_⟩
  intro y hy hin L hL n v d
  obtain ⟨hu, hnorm⟩ := shift_energy c hy hin hL
  rw [ha]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm (i : Spins 3) := adjusted_spin hC hL (hm i) (fun k => hK k i)
    (i 0) (i 1) (i 2) d hu n v
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2)
      (by positivity)) (norm_nonneg v)) (Nat.cast_nonneg _)).trans_eq ?_
  dsimp only [R, d]
  rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hL.le, Real.sq_sqrt hc.le]
  field_simp
  ring

end QG.Scalar.Fields
