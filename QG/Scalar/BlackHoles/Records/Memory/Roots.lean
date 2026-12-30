import QG.Scalar.BlackHoles.Records.Memory.Measurement
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel

variable {H : Hilbert}

/-- The positive square root of the operator represented by a normal state. -/
def densityRoot (ρ : State H) : Op H :=
  CFC.sqrt (densityOperator ρ)

theorem root_square (ρ : State H) : densityRoot ρ * densityRoot ρ = densityOperator ρ :=
  CFC.sqrt_mul_sqrt_self _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (densityOperator_positive ρ))

theorem root_positive (ρ : State H) : (densityRoot ρ).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)

theorem root_selfAdjoint (ρ : State H) : IsSelfAdjoint (densityRoot ρ) :=
  (root_positive ρ).isSelfAdjoint

private theorem sum_norm_sq_eq_for_bases {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℂ H.E) (c : OrthonormalBasis κ ℂ H.E)
    (T : Op H) (hT : T.IsSymmetric) :
    ∑ i, ‖T (b i)‖ ^ 2 = ∑ j, ‖T (c j)‖ ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ‖⟪c j, T (b i)⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => (c.sum_sq_norm_inner_right _).symm
    _ = ∑ j, ∑ i, ‖⟪T (c j), b i⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        congrArg (fun z : ℂ => ‖z‖ ^ 2) (hT (c j) (b i)).symm
    _ = _ := Finset.sum_congr rfl fun j _ => b.sum_sq_norm_inner_left _

private theorem root_distance_entry {ι : Type} [Fintype ι] (ρ σ : State H)
    (b : OrthonormalBasis ι ℂ H.E) (i : ι) (t : ℝ)
    (he : densityRoot ρ (b i) - densityRoot σ (b i) = (t : ℂ) • b i) :
    ‖densityRoot ρ (b i) - densityRoot σ (b i)‖ ^ 2 ≤
      |basisProb ρ b i - basisProb σ b i| := by
  let v := b i
  let A := densityRoot ρ
  let B := densityRoot σ
  let a := (⟪v, A v⟫_ℂ).re
  let d := (⟪v, B v⟫_ℂ).re
  have ha : 0 ≤ a := (root_positive ρ).re_inner_nonneg_right v
  have hd : 0 ≤ d := (root_positive σ).re_inner_nonneg_right v
  have ht : t = a - d := by
    have h := congrArg (fun x : H.E => (⟪v, x⟫_ℂ).re) he
    simpa only [v, a, d, A, B, inner_sub_right, Complex.sub_re, inner_smul_right,
      b.inner_eq_one, mul_one, Complex.ofReal_re] using h.symm
  have hA (x y : H.E) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
    (root_selfAdjoint ρ).isSymmetric x y
  have hB (x y : H.E) : ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ :=
    (root_selfAdjoint σ).isSymmetric x y
  have hprod : ⟪v, A (A v)⟫_ℂ - ⟪v, B (B v)⟫_ℂ =
      (t : ℂ) * (⟪v, A v⟫_ℂ + ⟪v, B v⟫_ℂ) := by
    calc
      _ = ⟪A v, A v⟫_ℂ - ⟪B v, B v⟫_ℂ := by
        rw [← hA v (A v), ← hB v (B v)]
      _ = ⟪A v, A v - B v⟫_ℂ + ⟪A v - B v, B v⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, sub_add_sub_cancel]
      _ = _ := by
        rw [show A v - B v = (t : ℂ) • v from he, inner_smul_right, inner_smul_left,
          Complex.conj_ofReal, hA v v, mul_add]
  have hprob : basisProb ρ b i - basisProb σ b i = t * (a + d) := by
    simp only [basisProb, ← densityOperator_entry, ← root_square, mul_apply_eq_comp]
    simpa only [Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re] using
      congrArg Complex.re hprod
  have hsum : |t| ≤ a + d := by
    rw [ht]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [he, norm_smul, Complex.norm_real, b.norm_eq_one, mul_one, hprob, abs_mul,
    abs_of_nonneg (add_nonneg ha hd), pow_two]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg t)

/-- Powers–Størmer in the unhalved predual norm. -/
theorem root_distance [FiniteDimensional ℂ H.E] (ρ σ : State H)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ H.E) :
    ∑ i, ‖densityRoot ρ (b i) - densityRoot σ (b i)‖ ^ 2 ≤ predual ρ σ := by
  let D := densityRoot ρ - densityRoot σ
  have hD : D.IsSymmetric := ((root_selfAdjoint ρ).sub (root_selfAdjoint σ)).isSymmetric
  let c := hD.eigenvectorBasis rfl
  let t := hD.eigenvalues rfl
  change (∑ i, ‖D (b i)‖ ^ 2) ≤ _
  rw [sum_norm_sq_eq_for_bases b c D hD]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (basisProb_dist ρ σ c)
  exact root_distance_entry ρ σ c i (t i) (hD.apply_eigenvectorBasis rfl i)

end QG.Scalar.Records
