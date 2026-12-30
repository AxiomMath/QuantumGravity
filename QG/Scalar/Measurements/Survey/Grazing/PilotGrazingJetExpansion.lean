import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTaylorScale
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantized

/-! Higher-order jets and the low-order Weyl trace of the scaled Taylor symbol. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.ScalarModel
open scoped Classical ContDiff Matrix InnerProductSpace
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
abbrev PilotGrazingJets (d k : ℕ) :=
  Σ i : Fin k, Fin (d+(i.val+1)) → PilotGrazingCoordinate
def pilotGrazingJetX {d k : ℕ} (_ : ℕ) (j : PilotGrazingJets d k) :=
  pilotGrazingXWord j.2
def pilotGrazingJetP {d k : ℕ} (_ : ℕ) (j : PilotGrazingJets d k) :=
  pilotGrazingPWord j.2
def pilotGrazingJetD {d k : ℕ} (F : Phase → ℂ) (i : ℕ) (j : PilotGrazingJets d k) : ℂ :=
  if j.1.val = i then pilotGrazingJet F (d+(j.1.val+1)) j.2 else 0

theorem pilotGrazingScaledSymbol_expansion {l : ℝ} (hl : 1 ≤ l) (d k : ℕ)
    (F : Phase → ℂ) (hF : ContDiff ℝ ∞ F) (X z : Space3) :
    let G := pilotGrazingScaledSymbol l d F
    pilotGrazingTaylor G (d+k) (X,z) =
      pilotGrazingTaylor G d (X,z) +
      pilotGrazingLeftHigher (κ := PilotGrazingJets d k)
        l X pilotGrazingJetX pilotGrazingJetP (pilotGrazingJetD F) k z := by
  dsimp only
  classical
  unfold pilotGrazingTaylor pilotGrazingLeftHigher
  rw [show d + k + 1 = (d + 1) + k by omega, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show d + 1 + i = d + (i + 1) by omega, pilotGrazingScaledSymbol_word hl d (i + 1) F hF]
  congr 1
  let I : Fin k := ⟨i, Finset.mem_range.mp hi⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single I]
  · simp [I, pilotGrazingJetD, pilotGrazingJetX, pilotGrazingJetP]
  · intro a _ ha
    have hai : a.val ≠ i := fun eq => ha (Fin.ext eq)
    simp [pilotGrazingJetD, hai]
  · simp

theorem pilotGrazingScaledSymbol_low {l : ℝ} (hl : 1 ≤ l)
    (F G : Phase → ℂ) (hF : ContDiff ℝ ∞ F) (p v w : Space3) (A B C : Mat)
    (h0 : F 0 = (⟪p,v⟫_ℝ:ℂ))
    (h1 : ∀ X z : Space3, fderiv ℝ F 0 (X,z) =
      -(⟪w,X⟫_ℝ:ℂ) + ∑ i, (v i:ℂ) * (z i:ℂ))
    (h2 : ∀ X z : Space3, iteratedFDeriv ℝ 2 F 0 (fun _ => (X,z)) =
      (∑ i, ∑ j, A i j * ((X i:ℂ) * (X j:ℂ))) +
      2 * (∑ i, ∑ j, B i j * ((X i:ℂ) * (z j:ℂ))) +
      (∑ i, ∑ j, C i j * ((z i:ℂ) * (z j:ℂ)))) (X z : Space3) :
    pilotGrazingTaylor (pilotGrazingScaledSymbol l 2 F) 2 (X,z) +
      pilotGrazingTaylor (pilotGrazingScaledSymbol l 0 G) 0 (X,z) =
        pilotGrazingLeft l p v w X A B C (G 0 + Complex.I/2 * B.trace) z := by
  have hl₀ : l ≠ 0 := (zero_lt_one.trans_le hl).ne'
  have hScale0 (n : ℕ) (H : Phase → ℂ) :
      pilotGrazingScaledSymbol l n H 0 = l^n • H 0 := by
    rw [pilotGrazingScaledSymbol, smul_zero]
  have hFactor1 : l^2 * (l⁻¹)^1 = l := by
    rw [pow_one, pow_succ l 1, pow_one, mul_assoc, mul_inv_cancel₀ hl₀, mul_one]
  have hFactor2 : l^2 * (l⁻¹)^2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hl₀, one_pow]
  have hScale1 : iteratedFDeriv ℝ 1 (pilotGrazingScaledSymbol l 2 F) 0
      (fun _ => (X,z)) = l • fderiv ℝ F 0 (X,z) := by
    rw [pilotGrazingScaledSymbol_iteratedFDeriv l 2 1 F hF, smul_zero, hFactor1, smul_apply,
      iteratedFDeriv_one_apply]
  have hScale2 : iteratedFDeriv ℝ 2 (pilotGrazingScaledSymbol l 2 F) 0
      (fun _ => (X,z)) = iteratedFDeriv ℝ 2 F 0 (fun _ => (X,z)) := by
    rw [pilotGrazingScaledSymbol_iteratedFDeriv l 2 2 F hF, smul_zero, hFactor2, one_smul]
  unfold pilotGrazingTaylor
  rw [Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_succ _ 0]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, iteratedFDeriv_zero_apply, hScale0,
    hScale1, hScale2, h0, h1 X z, h2 X z, pow_zero, one_smul, pilotGrazingLeft,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]
  norm_num [Nat.factorial]
  ring

end QG.Scalar.Measurements.Stations
