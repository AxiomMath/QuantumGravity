import QG.Scalar.Laboratory.Communication.Apertures.ApertureFailure
import QG.Scalar.Laboratory.Communication.Offers.CoverTransfer
import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! Bound the aperture failure reading by the squared column costs of its linear factor. -/

noncomputable section

open scoped Classical ENNReal InnerProductSpace ComplexOrder

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness
open private columnSum_of_bound from QG.Scalar.Laboratory.Communication.Offers.CoverTransfer
open private bareColumn_read split_twoFlags_inner positive_register_read_le
  from QG.Scalar.Laboratory.Communication.Controllers.OutputPrice
open private QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic QG.Scalar.Laboratory.PathPeak.channel_positive from QG.Scalar.Laboratory.Paths.PathPeak

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ} {K : Hilbert}

/-- Transfer a bound from reference columns under the squared centre discrepancy. -/
theorem aperture_failure_columns_le (V : x.H.E →L[ℂ] K.E) (hV : ‖V‖ ≤ 2)
    (v z : ℕ → x.H.E) {B E : ℝ≥0∞}
    (hReference : (∑' i, ENNReal.ofReal (‖V (z i)‖ ^ 2)) ≤ B)
    (hError : centreColumnError v z ≤ E) :
    (∑' i, ENNReal.ofReal (‖V (v i)‖ ^ 2)) ≤ 2 * (B + 4 * E) := by
  calc
    _ ≤ ∑' i, ENNReal.ofReal (2 * (‖V (z i)‖ ^ 2 + 4 * ‖v i - z i‖ ^ 2)) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.ofReal_le_ofReal
      have h := calc
        ‖V (v i)‖ = ‖V (z i) + V (v i - z i)‖ := by rw [map_sub, add_sub_cancel]
        _ ≤ ‖V (z i)‖ + ‖V (v i - z i)‖ := norm_add_le _ _
        _ ≤ ‖V (z i)‖ + 2 * ‖v i - z i‖ := add_le_add le_rfl (V.le_of_opNorm_le hV _)
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      nlinarith only [sq_nonneg (‖V (z i)‖ - 2 * ‖v i - z i‖)]
    _ = 2 * ((∑' i, ENNReal.ofReal (‖V (z i)‖ ^ 2)) + 4 * centreColumnError v z) := by
      simp only [centreColumnError, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (sq_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
        ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by gcongr

/-- Read the failure operator on the full bare-wait presentation. -/
theorem before_aperture_failure_probability_le (Z : Aperture w j d) (V : x.H.E →L[ℂ] K.E)
    (hV : ∀ u, ev u (apertureFailure Z) = ((‖V u‖ ^ 2 : ℝ) : ℂ))
    {ρ σ : State x.H} {a B : ℝ} (hB : 0 ≤ B)
    (hOut : Reduced (waitMap x ((a + physicalS j) * c.length)) ρ σ)
    (hColumns : (∑' i, ENNReal.ofReal (‖V (bareColumn ρ j a i)‖ ^ 2)) ≤ ENNReal.ofReal B) :
    probability σ (apertureFailure Z) ≤ B := by
  have h := (columnSum_of_bound (fun _ => sq_nonneg _) hB hColumns).2
  rw [probability, bareColumn_read hOut _, Density.read]
  change (∑' i, ev (bareColumn ρ j a i) (apertureFailure Z)).re ≤ _
  simpa only [hV, ← Complex.ofReal_tsum, Complex.ofReal_re] using h

/-- The two flags contribute separately for each input basis vector. Positivity
then bounds the mixed register reading by the sum of its basis diagonals. -/
theorem flagged_aperture_failure_probability_le {β : Type} [Fintype β] {Lout : Hilbert}
    (Z : Aperture w j d) (V : x.H.E →L[ℂ] K.E)
    (hV : ∀ u, ev u (apertureFailure Z) = ((‖V u‖ ^ 2 : ℝ) : ℂ))
    (supply : Supply β x.H Lout) (J : Split x.H (Register (Option β)) Lout)
    (b₀ b₁ : β → Op x.H)
    (hEnter : ∀ l v, supply.enter l v = J.pair (b₀ l v) (ket none) + J.pair (b₁ l v) (ket (some l)))
    {ρ σ : State x.H} {input : State (Register β)} {t a B : ℝ} (hB : 0 ≤ B)
    (hStock : Reduced (waitMap x ((t + physicalS j) * c.length)) ρ supply.stock)
    (hOut : Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length * (a - t))) input σ)
    (hColumns₀ : ∀ l, (∑' i, ENNReal.ofReal
      (‖V (x.wait (c.length * (a - t)) (b₀ l (bareColumn ρ j t i)))‖ ^ 2)) ≤ ENNReal.ofReal B)
    (hColumns₁ : ∀ l, (∑' i, ENNReal.ofReal
      (‖V (x.wait (c.length * (a - t)) (b₁ l (bareColumn ρ j t i)))‖ ^ 2)) ≤ ENNReal.ofReal B) :
    probability σ (apertureFailure Z) ≤ 2 * (Fintype.card β : ℝ) * B := by
  let W := x.wait (c.length * (a - t))
  let C := pullOp W (apertureFailure Z)
  let T := supply.output.pull (J.left.pull C)
  let v (b : β → Op x.H) (l : β) (i : ℕ) := W (b l (bareColumn ρ j t i))
  have hC (u : x.H.E) : ev u C = ((‖V (W u)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [C, ev, ← rotationPull, rotationInner]
    exact hV (W u)
  have hT : T.IsPositive :=
    QG.Scalar.Laboratory.PathPeak.channel_positive supply.output (QG.Scalar.Laboratory.PathPeak.channel_positive J.left
      ((QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic C).mpr fun u => by
        change 0 ≤ ev u C
        rw [hC]
        exact_mod_cast sq_nonneg ‖V (W u)‖))
  have hDiag (l : β) : (ev (ket l) T).re ≤ B + B := by
    have h₀ := columnSum_of_bound (fun _ => sq_nonneg _) hB (hColumns₀ l)
    have h₁ := columnSum_of_bound (fun _ => sq_nonneg _) hB (hColumns₁ l)
    change (⟪ket l, supply.output.pull (J.left.pull C) (ket l)⟫_ℂ).re ≤ _
    rw [supply.independent, bareColumn_read hStock _, Density.read]
    have hTerm (i : ℕ) :
        ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
          ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ =
          ((‖V (v b₀ l i)‖ ^ 2 + ‖V (v b₁ l i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ev (supply.enter l (bareColumn ρ j t i)) (J.left.pull C) = _
      rw [hEnter, split_twoFlags_inner, hC, hC, Complex.ofReal_add]
    change (∑' i, ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
      ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ).re ≤ _
    simp only [hTerm, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [h₀.1.tsum_add h₁.1]
    exact add_le_add h₀.2 h₁.2
  rw [probability, hOut]
  change (input.read T).re ≤ _
  exact (positive_register_read_le input T hT hDiag).trans_eq (by ring)

end QG.Scalar.Measurements.Laboratory
