import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledCollar
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Finite-order derivative prices for the literal native aperture quotient. -/

noncomputable section

open Function Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeRadialRatio

private theorem scheduled_inv_norm (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖iteratedFDeriv ℝ n (Inv.inv : ℝ → ℝ) x‖ = (n ! : ℝ) * x⁻¹ ^ (n + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _),
    show (-1 - (n : ℤ)) = -(↑(n + 1) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← inv_pow, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hx.le) _)]

/-- The (n)-th reciprocal derivative bound from an aperture floor
`δ` and a base `B` for the positive-order denominator derivative powers. -/
def regularHeatScheduledReciprocalPrice (δ B : ℝ) (n : ℕ) : ℝ :=
  (n ! : ℝ) * ((n ! : ℝ) * max 1 δ⁻¹ ^ (n + 1)) * B ^ n

private theorem scheduled_reciprocal_price_nonneg (δ B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ regularHeatScheduledReciprocalPrice δ B n := by
  unfold regularHeatScheduledReciprocalPrice
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))) (pow_nonneg hB _)

/-- The aperture division price uses the Leibniz sum over a known
numerator derivative profile and the reciprocal denominator profile. -/
def regularHeatScheduledQuotientPrice (δ B : ℝ) (D : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D i *
    regularHeatScheduledReciprocalPrice δ B (n - i)

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reciprocal is priced directly on an open coefficient
neighborhood, with a bound at every order up to the supplied smoothness. -/
theorem regularHeatScheduled_reciprocal_bound {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} {k : ℕ} (hg : ContDiffOn ℝ k g U) {δ B : ℝ}
    (hδ : 0 < δ) (hFloor : ∀ p ∈ U, δ ≤ g p)
    (hB : ∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ U, ‖iteratedFDeriv ℝ n g p‖ ≤ B ^ n) :
    ContDiffOn ℝ k (fun p => (g p)⁻¹) U ∧
      ∀ n ≤ k, ∀ p ∈ U,
        ‖iteratedFDeriv ℝ n (fun p => (g p)⁻¹) p‖ ≤ regularHeatScheduledReciprocalPrice δ B n := by
  have hPos (p : E) (hp : p ∈ U) : 0 < g p := hδ.trans_le (hFloor p hp)
  refine ⟨hg.inv (fun p hp => (hPos p hp).ne'), ?_⟩
  intro n hn p hp
  have hOp : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  have hInv : ContDiffOn ℝ k (Inv.inv : ℝ → ℝ) (Ioi 0) :=
    fun x hx => (contDiffAt_inv ℝ (show 0 < x from hx).ne').contDiffWithinAt
  have hWithin (f : E → ℝ) (i : ℕ) :
      iteratedFDerivWithin ℝ i f U p = iteratedFDeriv ℝ i f p :=
    iteratedFDerivWithin_of_isOpen i hU hp
  have hWithinInv (i : ℕ) :
      iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioi 0) (g p) =
        iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) (g p) :=
    iteratedFDerivWithin_of_isOpen i hOp (hPos p hp)
  have hC (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioi 0) (g p)‖ ≤
        (n ! : ℝ) * max 1 δ⁻¹ ^ (n + 1) := by
    rw [hWithinInv, scheduled_inv_norm i (hPos p hp)]
    have hInvLe : (g p)⁻¹ ≤ max 1 δ⁻¹ :=
      (inv_anti₀ hδ (hFloor p hp)).trans (le_max_right _ _)
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
      ((pow_le_pow_left₀ (inv_nonneg.mpr (hPos p hp).le) hInvLe _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.succ_le_succ hi)))
      (pow_nonneg (inv_nonneg.mpr (hPos p hp).le) _) (Nat.cast_nonneg _)
  have hWithinB (i : ℕ) (hi₁ : 1 ≤ i) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i g U p‖ ≤ B ^ i := by
    rw [hWithin]
    exact hB i hi₁ (hi.trans hn) p hp
  have hNorm := norm_iteratedFDerivWithin_comp_le hInv hg (n := n)
    (by exact_mod_cast hn) hOp.uniqueDiffOn hU.uniqueDiffOn hPos hp hC hWithinB
  rw [hWithin] at hNorm
  exact hNorm

/-- Quotient profile in the same coefficient norm. The denominator
floor and derivative power envelope are the only division prices. -/
theorem regularHeatScheduled_quotient_bound {U : Set E} (hU : IsOpen U)
    {f g : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g U)
    {δ B : ℝ} (hδ : 0 < δ) (hB₀ : 0 ≤ B) (hFloor : ∀ p ∈ U, δ ≤ g p)
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n)
    (hD : ∀ n ≤ k, ∀ p ∈ U, ‖iteratedFDeriv ℝ n f p‖ ≤ D n)
    (hB : ∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ U, ‖iteratedFDeriv ℝ n g p‖ ≤ B ^ n) :
    ContDiffOn ℝ k (fun p => f p / g p) U ∧
      (∀ n, 0 ≤ regularHeatScheduledQuotientPrice δ B D n) ∧
      ∀ n ≤ k, ∀ p ∈ U,
        ‖iteratedFDeriv ℝ n (fun p => f p / g p) p‖ ≤ regularHeatScheduledQuotientPrice δ B D n := by
  obtain ⟨hInv, hBound⟩ := regularHeatScheduled_reciprocal_bound hU hg hδ hFloor hB
  simp only [div_eq_mul_inv]
  refine ⟨hf.mul hInv, ?_, ?_⟩
  · intro n
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ _)) (scheduled_reciprocal_price_nonneg δ B hB₀ _)
  · intro n hn p hp
    have hProduct := norm_iteratedFDerivWithin_mul_le hf hInv hU.uniqueDiffOn hp
      (n := n) (by exact_mod_cast hn)
    have hWithin (f : E → ℝ) (i : ℕ) :
        iteratedFDerivWithin ℝ i f U p = iteratedFDeriv ℝ i f p :=
      iteratedFDerivWithin_of_isOpen i hU hp
    simp only [hWithin] at hProduct
    refine hProduct.trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i ≤ k := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hD i hi' p hp) (Nat.cast_nonneg _))
      (hBound (n - i) ((Nat.sub_le _ _).trans hn) p hp)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hD₀ _))

end Quotient

/-- The native ratio profile follows from the literal six-sphere numerator
and the aperture derivative envelope. Its normalization floor is the
installed one when supplied by stage validity on the coefficient chart. -/
theorem regularHeatScheduled_ratio_price {s : Schedule} {j : ℕ} (S : Stage s j)
    {U : Set (Coeff S)} (hU : IsOpen U) (k : ℕ)
    (hSix : ContDiffOn ℝ k (fun p => S.six (amplitude S p)) U)
    {δ B : ℝ} (hδ : 0 < δ) (hB₀ : 0 ≤ B)
    (hFloor : ∀ p ∈ U, δ ≤ aperture S p)
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n)
    (hD : ∀ n ≤ k, ∀ p ∈ U,
      ‖iteratedFDeriv ℝ n (fun q => S.six (amplitude S q)) p‖ ≤ D n)
    (hB : ∀ n, 1 ≤ n → n ≤ k → ∀ p ∈ U, ‖iteratedFDeriv ℝ n (aperture S) p‖ ≤ B ^ n) :
    ContDiffOn ℝ k (ratio S) U ∧
      (∀ n, 0 ≤ regularHeatScheduledQuotientPrice δ B D n) ∧
      ∀ n ≤ k, ∀ p ∈ U, ‖iteratedFDeriv ℝ n (ratio S) p‖ ≤ regularHeatScheduledQuotientPrice δ B D n :=
  regularHeatScheduled_quotient_bound hU hSix (aperture_contDiff S k).1.contDiffOn
    hδ hB₀ hFloor D hD₀ hD hB

end QG.Scalar.Fields
