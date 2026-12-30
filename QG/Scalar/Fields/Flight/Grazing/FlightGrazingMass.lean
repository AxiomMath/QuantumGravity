import QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight

/-! Mass normalization from the imaginary pairing of two grazing packets. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open private packet_bound from QG.Scalar.Fields.Flight.Grazing.FlightGrazingWeight
open private normAmp_complex_smul from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

set_option autoImplicit false

theorem flight_grazing_mass {M : ℝ} (hM : 1 ≤ M) :
    ∀ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ {lam : ℝ}, 0 < lam →
    Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
    ∀ {f z w : Amp}, Amplitude f → Amplitude z → Amplitude w →
    |(pairAmp z w).im - 1| ≤ η →
    normAmp (z - ordinaryPacket lam f) ≤ η →
    normAmp (w - ordinaryPacket lam (Complex.I • f)) ≤ η →
    |(normAmp f)^2-1| ≤ ε := by
  intro ε hε
  have hMnonneg : 0 ≤ M := by linarith
  have hdenom : 0 < 8 * M + 4 := by linarith
  let η := min 1 ε / (8 * M + 4)
  have hη : 0 < η := div_pos (lt_min (by norm_num) hε) hdenom
  have hscaled : (8 * M + 4) * η = min 1 ε := by
    dsimp only [η]
    rw [mul_comm, div_mul_cancel₀ _ hdenom.ne']
  have hsmall := hscaled.trans_le (min_le_left 1 ε)
  have hbudget := hscaled.trans_le (min_le_right 1 ε)
  have hηone : η ≤ 1 := by
    dsimp only [η]
    apply (div_le_iff₀ hdenom).mpr
    rw [one_mul]
    exact (min_le_left 1 ε).trans (by linarith)
  refine ⟨η, hη, ?_⟩
  intro lam hlam hroot hinv f z w hf hz hw hzw hzp hwq
  let x := normAmp f
  let p := ordinaryPacket lam f
  let q := ordinaryPacket lam (Complex.I • f)
  have hfI := amplitude_smul Complex.I hf
  have hnormI : normAmp (Complex.I • f) = x := by
    rw [normAmp_complex_smul hf, Complex.norm_I, one_mul]
  obtain ⟨hp, hpn⟩ := packet_bound hroot hinv hf
  obtain ⟨hq, hqn⟩ := packet_bound hroot hinv hfI
  rw [hnormI] at hqn
  have hpair : (pairAmp p q).im = x ^ 2 := by
    dsimp only [p, q, x]
    rw [ordinaryPacket_pair_im hlam hf hfI, pair_smul_right, pair_norm_sq hf, ← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.ofReal_re]
  have herror : |(pairAmp z w).im - x ^ 2| ≤
      η * (2 * M * x + η) + (2 * M * x) * η := by
    rw [← hpair]
    exact (grazing_frozen_pair_error hz hw hp hq hzp hwq).trans
      (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hqn le_rfl) hη.le)
        (mul_le_mul_of_nonneg_right hpn hη.le))
  let D := |x ^ 2 - 1|
  have hDnonneg : 0 ≤ D := abs_nonneg _
  have hD : D ≤ η + η ^ 2 + 4 * M * η * x := by
    calc
      D = |(x ^ 2 - (pairAmp z w).im) + ((pairAmp z w).im - 1)| := by
        rw [sub_add_sub_cancel]
      _ ≤ |x ^ 2 - (pairAmp z w).im| + |(pairAmp z w).im - 1| := abs_add_le _ _
      _ ≤ (η * (2 * M * x + η) + (2 * M * x) * η) + η :=
        add_le_add (by rwa [abs_sub_comm]) hzw
      _ = _ := by ring
  have hxSq : x ^ 2 - 1 ≤ D := le_abs_self _
  have hx : x ≤ D / 2 + 1 := by nlinarith only [sq_nonneg (x - 1), hxSq]
  have hlinear := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4 * M * η by positivity)
  have hcoefficient : 2 * M * η ≤ 1 / 2 := by
    nlinarith only [hsmall, hη.le, mul_nonneg hMnonneg hη.le]
  have habsorb := mul_le_mul_of_nonneg_right hcoefficient hDnonneg
  have hηsq : η ^ 2 ≤ η := by
    rw [pow_two]
    exact mul_le_of_le_one_right hη.le hηone
  change D ≤ ε
  nlinarith only [hD, hlinear, habsorb, hηsq, hbudget]

end QG.Scalar.Fields
