import QG.Scalar.Fields.Returns.Gap.RareReturnGapShell

/-! The physical gap dyads meeting a laboratory annular opening. -/

noncomputable section

open Filter MeasureTheory
namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private gapWidth_pos from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell

private theorem incident_pair_ae {q : Space3 → Prop} (hq : ∀ᵐ k ∂volume, q k) :
    ∀ᵐ z : Space3 × Space3 ∂volume, q (z.1+z.2) := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hq
  filter_upwards [(plane_leg_quasiMeasurePreserving 2).ae hneg] with z hz
  change q (-(-z.1-z.2)) at hz
  rwa [show -(-z.1-z.2) = z.1+z.2 by abel] at hz

/-- A dyad contributing to a laboratory input supported between `r/L` and
`R/L` must have its scale between the two indicated bounds. The lower
bound contains the width of this same physical dyad. -/
theorem rareReturn_gapShell_annular_window (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) :
    let t := cutDyad D.first n
    let w := gapStageWidth D t
    ∀ᵐ z : Space3 × Space3 ∂volume,
      rareReturn_gapShell cut D n z ≠ 0 → f (z.1+z.2) sc ≠ 0 →
        L / (4*R) < t*w ∧ t < L/r := by
  intro t w
  filter_upwards [incident_pair_ae hf] with z hz hcut hval
  obtain ⟨_, hw, hlegs, _⟩ := rareReturn_gapShell_support cut D n z hcut
  have ht : 0 < t := cutDyad_pos _ _
  have h3 : (4*t*w)⁻¹ < ‖z.1+z.2‖ ∧ ‖z.1+z.2‖ < t⁻¹ := by
    simpa only [show planeTriple z 2 = -(z.1+z.2) by change -z.1-z.2 = _; abel, norm_neg]
      using hlegs 2
  obtain ⟨hlo, hhi⟩ := hz hval
  constructor
  · have ha := h3.1.trans_le hhi
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hL] at ha
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [ha]
  · have ha := hlo.trans_lt h3.2
    rw [inv_eq_one_div, div_lt_div_iff₀ hL ht] at ha
    exact (lt_div_iff₀ hr).mpr (by simpa only [mul_one, mul_comm] using ha)

/-- For a laboratory opening supported below `R/L`, each contributing
gap dyad costs at most `w^(7/2) / L` in the physical weighted L² norm,
times the incident norm and a constant depending on `R` and the coefficients. -/
theorem rareReturn_gapShell_annular_weighted (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) (D : RareGapCut) (n : ℕ)
      (p : ℝ), 0 ≤ p → ∀ {L r R : ℝ}, 0 < L → 0 < r → 0 < R →
      ∀ {f : Amp}, Amplitude f →
        (∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L) → ∀ i j : Axis,
      let t := cutDyad D.first n
      let w := gapStageWidth D t
      let K (z : Space3 × Space3) :=
        rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j
      let E (z : Space3 × Space3) := (1 + c.hbar * (‖z.1‖ + ‖z.2‖)) ^ (2*p)
      (∫ z, E z * ‖K z‖^2) ≤
        C * R^2 * (1 + 2*c.hbar/t) ^ (2*p) * w^7 / L^2 * (∫ k, ‖f k sc‖^2) := by
  obtain ⟨C, hC, hbound⟩ := rareReturn_gapShell_kernel_weighted c
  refine ⟨16*C, by positivity, ?_⟩
  intro cut D n p hp L r R hL hr hR f hf hs i j t w K E
  have ht : 0 < t := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos D t
  have hc := c.quantum
  have hn : 0 ≤ ∫ k, ‖f k sc‖^2 := integral_nonneg fun _ => sq_nonneg _
  by_cases h : L / (4*R) < t*w
  · have hcross := (div_lt_iff₀ (show 0 < 4*R by positivity)).mp h
    have hratio : t⁻¹ ≤ (4*R*w)/L := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht hL]
      nlinarith only [hcross]
    have hinv : t⁻¹ ^ 2 ≤ ((4*R*w)/L)^2 := pow_le_pow_left₀ (by positivity) hratio 2
    have hfactor : 0 ≤ C * (1 + 2*c.hbar/t) ^ (2*p) * w^5 := by positivity
    refine (hbound cut D n p hp hf i j).2.trans ?_
    calc
      _ = C * (1 + 2*c.hbar/t) ^ (2*p) * w^5 * (t⁻¹)^2 * (∫ k, ‖f k sc‖^2) := by
        rw [div_eq_mul_inv, inv_pow]
      _ ≤ C * (1 + 2*c.hbar/t) ^ (2*p) * w^5 * ((4*R*w)/L)^2 *
          (∫ k, ‖f k sc‖^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hfactor) hn
      _ = _ := by
        simp only [div_eq_mul_inv, mul_pow, inv_pow]
        ring
  · have hzero : (fun z => E z * ‖K z‖^2) =ᵐ[volume] 0 := by
      filter_upwards [rareReturn_gapShell_annular_window cut D n hL hr hR hs] with z hz
      by_cases hcut : rareReturn_gapShell cut D n z = 0
      · simp [K, rareReturn_openingPairKernel, hcut]
      · have hv : f (z.1+z.2) sc = 0 := by
          by_contra hval
          exact h (hz hcut hval).1
        simp [K, rareReturn_openingPairKernel, hv]
    rw [integral_congr_ae hzero]
    change (∫ _ : Space3 × Space3, (0 : ℝ)) ≤ _
    rw [integral_zero]
    positivity

/-- A fixed annular incident amplitude sees only a finite prefix of the actual
canonical laboratory gap schedule. The wavefunction is the sum of these dyad
wavefunctions on the same Lebesgue momentum plane. -/
theorem rareReturn_gapOpening_annular_sum (cut : ShearCut) (D : RareGapCut)
    (c : Constants) {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) {f : Amp}
    (hf : ∀ᵐ k ∂volume, f k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ R/L)
    (N : ℕ) (hN : L/r ≤ cutDyad D.first N) (i j : Axis) :
    ∀ᵐ z : Space3 × Space3 ∂volume,
      rareReturn_openingPairKernel c 0 (rareGapFilter cut D 1) f z i j =
        ∑ n ∈ Finset.range N, rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j := by
  have hwin := ae_all_iff.mpr (fun n => rareReturn_gapShell_annular_window cut D n hL hr hR hf)
  filter_upwards [hwin] with z hz
  by_cases hfz : f (z.1+z.2) sc = 0
  · simp [rareReturn_openingPairKernel, hfz]
  have hzero (n : ℕ) (hn : n ∉ Finset.range N) : rareReturn_gapShell cut D n z = 0 := by
    by_contra h
    have hmono : cutDyad D.first N ≤ cutDyad D.first n :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.le_of_not_gt
        (fun hlt => hn (Finset.mem_range.mpr hlt))) _)
    exact (not_lt_of_ge (hN.trans hmono)) ((hz n h hfz).2)
  have hsum : rareGapFilter cut D 1 z = ∑ n ∈ Finset.range N, rareReturn_gapShell cut D n z := by
    unfold rareGapFilter
    simp only [inv_one, one_smul]
    exact tsum_eq_sum hzero
  simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add,
    hsum, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]

end QG.Scalar.Fields
