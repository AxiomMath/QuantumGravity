import QG.Approximation.Regulators.Adjustment
import QG.Spectral.MatrixForms

/-! Volume I, preparing the finite matrix. The input is a positive real parity-preserving band killing one real even unit vector. Both are in the unit list coordinates. -/

noncomputable section
open Finset Filter
open scoped Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {n r : ℕ} {σ : Fin n → ℂ} {f : Occupation n → ℂ} {B : QG.Oscillator.Entries n}

structure BandInput (σ : Fin n → ℂ) (r : ℕ) (B : QG.Oscillator.Entries n) (f : Occupation n → ℂ) : Prop where
  matrix : BandMatrix σ r B
  positive : ∀ u, 0 ≤ (finiteMatrixForm (lowBand n r) B u u).re
  kills : ∀ i ∈ lowBand n r, ∑ j ∈ lowBand n r, B i j * f j = 0
  unit : ∑ j ∈ lowBand n r, ‖f j‖^2 = 1
  real : ∀ i, star (f i) = f i
  even : ∀ i, occSign σ i * f i = f i

structure BandList (A : Counts) where
  r : ℕ
  matrix : (Parameter × Parameter) → QG.Oscillator.Entries (A.g+A.s)
  f : (Parameter × Parameter) → Occupation (A.g+A.s) → ℂ
  entries : ∀ i j, Continuous fun x => matrix x i j
  vector : ∀ i, Continuous fun x => f x i
  valid : ∀ x, BandInput (scalarSigns A.g A.s) r (matrix x) (f x)

def bandSlope (r : ℕ) (δ : ℝ) := δ / (1 + r)

def bandEnergy (r : ℕ) (δ : ℝ) := bandSlope r δ * ((r:ℝ) + 1/2)

def bandGap (r : ℕ) (δ : ℝ) := bandSlope r δ / 2

def bandIncrement (r : ℕ) (δ : ℝ) (m : ℕ) :=
  bandEnergy r δ - bandSlope r δ * m + δ

def raisedMatrix (r : ℕ) (δ : ℝ) (B : QG.Oscillator.Entries n) (f : Occupation n → ℂ) : QG.Oscillator.Entries n :=
  fun i j => B i j + if level i ≤ r ∧ level j ≤ r then
    diagEntry (fun m => bandIncrement r δ (level m)) i j - (δ:ℂ) * f i * conj (f j)
    else 0

variable {δ : ℝ}

theorem bandSlope_pos (r : ℕ) (hδ : 0 < δ) : 0 < bandSlope r δ := by
  unfold bandSlope
  positivity

theorem bandGap_pos (r : ℕ) (hδ : 0 < δ) : 0 < bandGap r δ :=
  div_pos (bandSlope_pos _ hδ) two_pos

theorem bandGap_le (r : ℕ) (hδ : 0 < δ) : bandGap r δ ≤ δ := by
  have hs : bandSlope r δ ≤ δ := div_le_self hδ.le (by simp)
  exact (half_le_self (bandSlope_pos _ hδ).le).trans hs

theorem bandEnergy_add_gap (r : ℕ) (δ : ℝ) :
    bandEnergy r δ + bandGap r δ = bandSlope r δ * ((r:ℝ)+1) := by
  unfold bandEnergy bandGap
  ring

theorem BandInput.raised (h : BandInput σ r B f) (hσ : ∀ i, σ i ^ 2 = 1) (δ : ℝ) :
    BandMatrix σ r (raisedMatrix r δ B f) := by
  have hf (i) : conj (f i) = f i := h.real i
  constructor
  · intro i j
    simp only [raisedMatrix,hf,star_add,h.matrix.real]
    split <;> simp [diagEntry,h.real,apply_ite star]
  · intro i j
    simp only [raisedMatrix,h.matrix.symm i j,hf,and_comm]
    by_cases ht : i = j
    · subst j; simp
    simp only [diagEntry,ite_eq_right ht,ite_eq_right (Ne.symm ht),mul_right_comm (δ:ℂ) (f i)]
  · intro i j
    simp only [raisedMatrix,mul_add,h.matrix.scalar,hf]
    congr 1
    split
    · rw [mul_sub,show occSign σ i * occSign σ j * (↑δ * f i * f j) =
          (δ:ℂ) * (occSign σ i * f i) * (occSign σ j * f j) by ring,h.even,h.even]
      by_cases ht : i = j
      · subst j
        rw [occSign_sq hσ,one_mul]
      simp [diagEntry,ht]
    exact mul_zero _
  intro i j hij
  by_contra hk
  rw [raisedMatrix,ite_eq_right hk,add_zero] at hij
  exact hk (h.matrix.band i j hij)

theorem raised_continuous {X : Type*} [TopologicalSpace X]
    {B : X → QG.Oscillator.Entries n} {f : X → Occupation n → ℂ}
    (hB : ∀ i j, Continuous fun x => B x i j) (hf : ∀ i, Continuous fun x => f x i)
    (r : ℕ) (δ : ℝ) (i j : Occupation n) :
    Continuous fun x => raisedMatrix r δ (B x) (f x) i j := by
  unfold raisedMatrix
  by_cases h : level i ≤ r ∧ level j ≤ r
  · simp only [ite_eq_left h]
    exact (hB i j).add (continuous_const.sub
      ((continuous_const.mul (hf i)).mul (continuous_star.comp (hf j))))
  simp only [ite_eq_right h,add_zero]
  exact hB i j

end QG.Approximation
