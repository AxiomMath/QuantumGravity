import QG.Approximation.Regulators.BandInput

/-! The added matrix has a strictly positive finite lower bound. It annihilates the trial after the known shift of the reference. -/

noncomputable section
open Finset
open scoped Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {n r : ℕ} {σ : Fin n → ℂ} {f : Occupation n → ℂ}
    {B : QG.Oscillator.Entries n} {δ : ℝ}

def bandMass (r : ℕ) (u : Occupation n → ℂ) := ∑ j ∈ lowBand n r, ‖u j‖^2

def bandPair (r : ℕ) (f u : Occupation n → ℂ) := ∑ j ∈ lowBand n r, conj (f j) * u j

theorem BandInput.self (h : BandInput σ r B f) : bandPair r f f = 1 := by
  simp only [bandPair,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum,h.unit,
    Complex.ofReal_one]

theorem BandInput.cauchy (h : BandInput σ r B f) (u : Occupation n → ℂ) :
    0 ≤ bandMass r u - ‖bandPair r f u‖ ^ 2 := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq (lowBand n r) (fun i => ‖f i‖) (fun i => ‖u i‖)
  rw [h.unit,one_mul] at he
  refine sub_nonneg.mpr ((pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans he)
  unfold bandPair
  refine (norm_sum_le _ _).trans_eq ?_
  simp

theorem raised_row (r : ℕ) (δ : ℝ) (B : QG.Oscillator.Entries n)
    (f u : Occupation n → ℂ) (i : Occupation n) (hi : i ∈ lowBand n r) :
    ∑ j ∈ lowBand n r, raisedMatrix r δ B f i j * u j =
      (∑ j ∈ lowBand n r, B i j * u j) +
      (bandIncrement r δ (level i) : ℂ) * u i - (δ:ℂ) * f i * bandPair r f u := by
  have ht : ∑ j ∈ lowBand n r, diagEntry (fun m => bandIncrement r δ (level m)) i j * u j =
      (bandIncrement r δ (level i) : ℂ) * u i := by
    simp [diagEntry,ite_mul,mem_lowBand.mp hi]
  rw [← ht,bandPair,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  rw [raisedMatrix,ite_eq_left ⟨mem_lowBand.mp hi,mem_lowBand.mp hj⟩]
  ring

theorem raised_form (r : ℕ) (δ : ℝ) (B : QG.Oscillator.Entries n) (f u : Occupation n → ℂ) :
    (finiteMatrixForm (lowBand n r) (raisedMatrix r δ B f) u u).re =
      (finiteMatrixForm (lowBand n r) B u u).re +
        (∑ j ∈ lowBand n r, bandIncrement r δ (level j) * ‖u j‖^2) -
        δ * ‖bandPair r f u‖^2 := by
  have hp : ∑ i ∈ lowBand n r, conj (u i) * ((δ:ℂ) * f i * bandPair r f u) =
      ((δ * ‖bandPair r f u‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',← mul_assoc]
    conv_rhs => lhs; rhs; rw [bandPair,map_sum]
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul,starRingEnd_self_apply]
    ring
  have hc (i) : conj (u i) * ((bandIncrement r δ (level i) : ℂ) * u i) =
      ((bandIncrement r δ (level i) * ‖u i‖^2 : ℝ) : ℂ) := by
    rw [mul_left_comm,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
  have he : finiteMatrixForm (lowBand n r) (raisedMatrix r δ B f) u u =
      ∑ i ∈ lowBand n r, conj (u i) *
        ((∑ j ∈ lowBand n r, B i j * u j) + (bandIncrement r δ (level i) : ℂ) * u i -
          (δ:ℂ) * f i * bandPair r f u) := by
    refine sum_congr rfl fun i hi => ?_
    rw [← raised_row r δ B f u i hi,mul_sum]
    simp only [mul_assoc]
  rw [he]
  simp only [mul_sub,mul_add,hc,sum_sub_distrib,sum_add_distrib,hp,Complex.sub_re,
    Complex.add_re,Complex.ofReal_re,← Complex.ofReal_sum]
  simp only [finiteMatrixForm,mul_assoc,← mul_sum]

end QG.Approximation
