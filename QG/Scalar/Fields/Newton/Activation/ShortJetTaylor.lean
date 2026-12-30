import QG.Scalar.Fields.Newton.Activation.ShortJetPower
import QG.Scalar.Fields.Newton.Activation.ShortPolynomialColumn
import QG.Scalar.Fields.Newton.Activation.ShortPolynomialTaylor

/-! Substitution of polynomials of varying degree at a fixed target
order. Only local scalar derivatives and values on the spectrum
enter the price. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Use one Taylor polynomial for the highest requested weight. The
operator norm on the complementary spectral cut pays every lower
order, also when the spectrum extends beyond the derivative collar. -/
theorem short_jet_taylor {H : Hilbert} (q : ℕ) (S : Sectors H) (c : Constants)
    {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (C : ℝ) :
    ∃ D ≥ (1 : ℝ), ∀ (p : ℝ[X]) {L R : ℝ} {f : Amp} {T : Op H} {t : Amp → ℝ},
      1 ≤ L → ShortJets q S c L f T t C → IsSelfAdjoint T → ‖T‖ ≤ R →
      |t f| ≤ d → (R ≤ d ∨ |t f| ≤ d / 2) →
      (∀ s ∈ Icc (-R) R, |p.eval s| ≤ B) →
      (∀ i ≤ q+1, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s| ≤ B) →
      ShortJets q S c L f (Polynomial.aeval T p) (fun y => p.eval (t y)) D := by
  obtain ⟨K,hK,taylor⟩ := short_polynomial_taylor q hd hB
  let A := C+d
  let P := ∑ i ∈ Finset.range (q+1), K * (5*A)^i
  let E := K * (5*A)^(q+1)
  refine ⟨max 1 (E + (B+P) + P), le_max_left _ _, ?_⟩
  intro p L R f T t hL jet hT hR ht hMid hp hDeriv
  obtain ⟨u,h₀,hCoeff,err⟩ := taylor p ht hMid hp hDeriv
  have hK₀ := zero_le_one.trans hK
  obtain ⟨op,col⟩ := short_polynomial_column q hT hR p hK₀ hB hp err
  let z := t - fun _ => t f
  let Y := T - t f • 1
  have centre : ShortJets q S c L f Y z A :=
    jet.sub ((ShortJets.const q S c hL f (t f)).mono ht)
  have hZ : z f = 0 := sub_self _
  have terms := centre.series (u := u) (q+1) fun i hi => hCoeff i (Nat.le_of_lt_succ hi)
  have hA := centre.nonneg
  have hE : 0 ≤ E := by unfold E; positivity
  have remainder := centre.centred_power hZ (q+1) le_rfl
  have poly := terms.approx op hE (by
    intro J V v
    refine (col _).trans ((mul_le_mul_of_nonneg_left (remainder v) hK₀).trans_eq ?_)
    exact (mul_assoc _ _ _).symm)
  refine (poly.mono (le_max_right 1 _)).congr ?_
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp only [Pi.smul_apply, pow_zero, Pi.one_apply, smul_eq_mul, mul_one, h₀]
  · intro i _ hi
    simp only [Pi.smul_apply,Pi.pow_apply,hZ,zero_pow hi,smul_zero]

end QG.Scalar.Fields
