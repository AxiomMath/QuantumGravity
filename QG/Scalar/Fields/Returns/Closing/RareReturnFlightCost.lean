import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
import QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalDifference

/-! Uniform vacuum Wick costs for the initial and freely transported kick labels. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson MeasureTheory Filter
open scoped ComplexConjugate

private theorem normAmp_flight (t : ℝ) (f : Amp) :
    normAmp (freeFlight t f) = normAmp f := by
  have he : pairAmp (freeFlight t f) (freeFlight t f) = pairAmp f f := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => Finset.sum_congr rfl fun i _ => by
      let z := Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))
      have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
      change conj (z * f k i) * (z * f k i) = _
      rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', hz]
      simp
  simp only [normAmp, he]

private theorem normAmp_strength {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f) (b : ℝ) :
    normAmp ((L*b) • dilate L f) = |L*b| * normAmp f := by
  let g := dilate L f
  have hg : Amplitude g := dilate_valid hL hf
  have he : ((L*b) • g : Amp) = ((L*b : ℝ) : ℂ) • g := rfl
  change normAmp ((L*b) • g) = _
  rw [he, ← ampLp_norm (amplitude_smul _ hg), ampLp_smul _ hg, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, ampLp_norm hg]
  simp only [g, normAmp, dilate_pair hL]

private theorem shift_support {f : Amp} (hf : Amplitude f) {a b : ℝ}
    (hz : ∀ k, ¬(a ≤ ‖k‖ ∧ ‖k‖ ≤ b) → f k = 0) :
    ∀ᵐ k ∂volume, ¬(a ≤ ‖k‖ ∧ ‖k‖ ≤ b) → frameRep (shift f) k = 0 := by
  filter_upwards [shift_rep hf] with k hk
  intro hn
  rw [hk]
  have h₁ := hz k hn
  have h₂ := hz (-k) (by simpa only [norm_neg] using hn)
  funext i
  by_cases hi : i = sc <;>
    simp [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, hi, h₁, h₂]

set_option maxHeartbeats 900000 in
/-- The actual Wick vacuum cost is bounded uniformly in the signed flight time
and real strength. The quadratic and cubic factors in the strength retain the
contributions from the linear Wick term and the scalar phase. -/
theorem rareReturn_flight_wick_cost {c : Constants} (A : Shear c) {f : Amp} (hf : Annular f) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ {L : ℝ}, 0 < L → ∀ t b : ℝ, ∀ B : WhiteBasis,
      Real.sqrt ((A.form (shift (freeFlight t ((L*b) • dilate L f)))).moment B) ≤
        C * (rareReturn_annularLog δ L)^4 * |b| * (1 + |L*b| + |L*b|^2) := by
  obtain ⟨δ, M, hδ, hδM, hfz⟩ := hf.2.2
  obtain ⟨C, hC, hW⟩ := rareReturn_annular_wick_cost A hδ (hδ.trans hδM).le
  let N := 2 * normAmp f
  have hN : 0 ≤ N := by dsimp [N, normAmp]; positivity
  let C₀ := C * (5*N + 3*N^2 + N^3 + 1)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨δ, hδ, C₀, hC₀, fun {L} hL t b B => ?_⟩
  let g := (L*b) • dilate L f
  let q := freeFlight t g
  let d := shift q
  let H := rareReturn_annularLog δ L
  let s := |L*b|
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hs : 0 ≤ s := abs_nonneg _
  have hg : Amplitude g := line_valid (dilate_valid hL hf.1) _
  have hq : Amplitude q := freeFlight_valid t hg
  have hds : ‖d‖ ≤ N * s := by
    have hw := shift_bound hq
    rw [normAmp_flight, normAmp_strength hL hf.1 b] at hw
    exact hw.trans_eq (by dsimp [N, s]; ring)
  have hqz (k : Space3) (hz : ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L)) : q k = 0 := by
    have hk : ‖L • k‖ ∉ Set.Icc δ M := by
      intro hp
      have hkn : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
      rw [Set.mem_Icc, hkn] at hp
      exact hz ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm ‖k‖ L] using hp.1),
        (le_div_iff₀ hL).mpr (by simpa only [mul_comm ‖k‖ L] using hp.2)⟩
    have hzero := hfz (L • k) hk
    funext i
    simp [q, g, freeFlight, dilate, hzero]
  have hCost := hW hL d B (shift_support hq hqz)
  refine hCost.trans ?_
  change C * H^4 / L * (5 * ‖d‖ + 3 * ‖d‖^2 + ‖d‖^3) ≤
    C₀ * H^4 * |b| * (1 + s + s^2)
  have hD₂ := pow_le_pow_left₀ (norm_nonneg d) hds 2
  have hD₃ := pow_le_pow_left₀ (norm_nonneg d) hds 3
  have hx : 5 * ‖d‖ + 3 * ‖d‖^2 + ‖d‖^3 ≤
      s * ((5*N + 3*N^2 + N^3 + 1) * (1+s+s^2)) := by
    calc
      _ ≤ 5 * (N*s) + 3 * (N*s)^2 + (N*s)^3 := by linarith only [hds, hD₂, hD₃]
      _ = s * (5*N + 3*N^2 * s + N^3 * s^2) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hs
        have h₁ : 5*N ≤ 5*N * (1+s+s^2) :=
          le_mul_of_one_le_right (by positivity) (by nlinarith only [hs, sq_nonneg s])
        have h₂ : 3*N^2*s ≤ 3*N^2 * (1+s+s^2) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg s]) (by positivity)
        have h₃ : N^3*s^2 ≤ N^3 * (1+s+s^2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity)
        nlinarith only [h₁, h₂, h₃, hs, sq_nonneg s]
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C * H^4 / L)).trans_eq
  rw [show s = L * |b| by simp [s, abs_mul, abs_of_pos hL]]
  dsimp only [C₀]
  field_simp

end QG.Scalar.Fields
