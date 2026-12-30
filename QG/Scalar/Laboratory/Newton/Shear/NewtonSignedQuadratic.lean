import QG.Spectral.Compact
import QG.Spectral.Powers

/-! Graph and imaginary-form bounds for the quadratic columns of a signed Newton variation. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Moving one spectral power onto the quadratic column leaves only the
commutator in the imaginary part. -/
theorem newton_signed_quadratic_row {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {p h M : ℝ} {v y q b d : H.E}
    (hy : Graph (E.power p) v y) (hq : Graph (E.power p) q (b + d))
    (hb : (⟪y, b⟫_ℂ).im = 0) (hd : ‖d‖ ≤ h * M * ‖y‖) :
    ∀ w, Graph (E.power (p+p)) v w → |(⟪w, q⟫_ℂ).im| ≤ h * M * ‖y‖^2 := by
  intro w hw
  have hyw : Graph (E.power p) y w := (powerProduct hE hy p w).mpr hw
  rw [symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hyw hq,
    inner_add_right, Complex.add_im, hb, zero_add]
  calc
    _ ≤ ‖⟪y, d⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ ≤ ‖y‖ * ‖d‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (h * M * ‖y‖) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = h * M * ‖y‖^2 := by ring

/-- At most five quadratic columns fit the order-16 allowance `L/2` and
incur at most five times the individual imaginary-form cost. -/
theorem newton_signed_quadratic {H : Hilbert} (E : Spectrum H) {p L h M : ℝ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hM : 0 ≤ M) {v y : H.E}
    {I : Finset ℕ} (hI : I.card ≤ 5) {q : ℕ → H.E}
    (hRow : ∀ i ∈ I, E.graphBound 16 (q i) (L/10) ∧
      ∀ w, Graph (E.power (p+p)) v w → |(⟪w, q i⟫_ℂ).im| ≤ h * M * ‖y‖^2) :
    E.graphBound 16 (∑ i ∈ I, q i) (L/2) ∧
      ∀ w, Graph (E.power (p+p)) v w →
        |(⟪w, ∑ i ∈ I, q i⟫_ℂ).im| ≤ h * (5*M) * ‖y‖^2 := by
  have hCard : (I.card : ℝ) ≤ 5 := by exact_mod_cast hI
  choose! z hz hzNorm using fun (i : ℕ) (hi : i ∈ I) => (hRow i hi).1
  constructor
  · refine ⟨∑ i ∈ I, z i, ?_, ?_⟩
    · apply graphMem.mpr
      have hSum := (E.power 16).graph.sum_mem (t := I) fun i hi => graphMem.mp (hz i hi)
      have hPair : (∑ i ∈ I, (q i, z i)) = (∑ i ∈ I, q i, ∑ i ∈ I, z i) := by
        ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
      rwa [hPair] at hSum
    · calc
        _ ≤ ∑ i ∈ I, ‖z i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ I, L/10 := Finset.sum_le_sum (fun i hi => hzNorm i hi)
        _ = (I.card : ℝ) * (L/10) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 * (L/10) := mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = L/2 := by ring
  · intro w hw
    rw [inner_sum, Complex.im_sum]
    calc
      _ ≤ ∑ i ∈ I, |(⟪w, q i⟫_ℂ).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ I, h * M * ‖y‖^2 := Finset.sum_le_sum (fun i hi => (hRow i hi).2 w hw)
      _ = (I.card : ℝ) * (h * M * ‖y‖^2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (h * M * ‖y‖^2) := mul_le_mul_of_nonneg_right hCard (by positivity)
      _ = h * (5*M) * ‖y‖^2 := by ring

end QG.Scalar.Laboratory
