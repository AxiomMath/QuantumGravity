import QG.Scalar.Integration.SlowRows.RegisteredSlowContact
import QG.Scalar.Integration.SlowRows.RegisteredSlowMass
import QG.Scalar.Fields.Transfers.MovingDistinguishedPair

/-! The full translated pairing with a three-sector shift on sharp annular counts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private movingDistinguished_sum_bound from QG.Scalar.Fields.Transfers.MovingDistinguishedPair

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- On input count `M` and output count `M+3`, the translated pairings
are integrable and absolutely summable with the two square-root count
factors and the norm of the same middle operator. -/
theorem slow_contact_sum {H : Hilbert} (S : Sectors H) {hbar : ℝ} (hh : hbar ≠ 0)
    (A : Op H) {ann : Set Space3} (ha : MeasurableSet ann) (M : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {B : ℝ}
    (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ B) (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ B)
    (hfAnn : ∀ k ∉ ann, ∀ i, f k i = 0) (hgAnn : ∀ k ∉ ann, ∀ i, g k i = 0)
    (u v : H.E)
    (hu : ((relativeEntry_countBandNumber ann ha).spectral S).P {((M+3 : ℕ) : ℝ)} u = u)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P {(M : ℝ)} v = v) :
    let w (m : ℕ) (b : Space3) := ⟪countOuterRow S (m+3) hf u b,
      countMiddleTranslate S hbar A b (countOuterRow S m hg v b)⟫_ℂ
    (∀ m, Integrable (w m)) ∧ Summable (fun m => ‖∫ b, w m b‖) ∧
      ‖∑' m, ∫ b, w m b‖ ≤ ‖A‖ * ((Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * B^2)) *
        Real.sqrt ((M : ℝ)+3) * Real.sqrt M * ‖u‖ * ‖v‖ := by
  intro w
  let X (n : ℕ) := ∫ b, ‖countOuterRow S n hf u b‖^2
  let Y (n : ℕ) := ∫ b, ‖countOuterRow S n hg v b‖^2
  let C : ℝ := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * B^2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hX (n : ℕ) : 0 ≤ X n := integral_nonneg fun _ => sq_nonneg _
  have hY (n : ℕ) : 0 ≤ Y n := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hsX, hBoundX⟩ := slow_annular_rows S ha (M+3) u hu hf hMf hfAnn
  obtain ⟨hsY, hBoundY⟩ := slow_annular_rows S ha M v hv hg hMg hgAnn
  have hShift : Function.Injective (· + 3 : ℕ → ℕ) := fun _ _ => Nat.add_right_cancel
  have hSX : Summable (fun m => X (m+3)) := hsX.comp_injective hShift
  have hTail : (∑' m, X (m+3)) ≤ ∑' n, X n :=
    hSX.tsum_le_tsum_of_inj (· + 3) hShift (fun n _ => hX n) (fun _ => le_rfl) hsX
  have hPair (m : ℕ) : Integrable (w m) ∧
      ‖∫ b, w m b‖ ≤ ‖A‖ * Real.sqrt (X (m+3)) * Real.sqrt (Y m) :=
    slow_contact_pair S hh A (m+3) m hf hg hMf hMg u v
  obtain ⟨hs, hNorm⟩ := movingDistinguished_sum_bound (norm_nonneg A)
    (fun m => hX (m+3)) hY hSX.hasSum hsY.hasSum
    (fun m => (hPair m).2.trans_eq (mul_assoc _ _ _))
  refine ⟨fun m => (hPair m).1, hs, hNorm.trans ?_⟩
  have hL : Real.sqrt (∑' m, X (m+3)) ≤ Real.sqrt C * Real.sqrt ((M : ℝ)+3) * ‖u‖ := by
    refine (Real.sqrt_le_sqrt (hTail.trans hBoundX)).trans_eq ?_
    change Real.sqrt (C * (((M+3 : ℕ) : ℝ) * ‖u‖^2)) = _
    rw [Real.sqrt_mul hC, Real.sqrt_mul (Nat.cast_nonneg (M+3)), Real.sqrt_sq (norm_nonneg _),
      Nat.cast_add, Nat.cast_ofNat, mul_assoc]
  have hR : Real.sqrt (∑' n, Y n) ≤ Real.sqrt C * Real.sqrt M * ‖v‖ := by
    refine (Real.sqrt_le_sqrt hBoundY).trans_eq ?_
    change Real.sqrt (C * ((M : ℝ) * ‖v‖^2)) = _
    rw [Real.sqrt_mul hC, Real.sqrt_mul (Nat.cast_nonneg M), Real.sqrt_sq (norm_nonneg _), mul_assoc]
  calc
    _ ≤ ‖A‖ * ((Real.sqrt C * Real.sqrt ((M : ℝ)+3) * ‖u‖) *
        (Real.sqrt C * Real.sqrt M * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hL hR (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg _)
    _ = ‖A‖ * (Real.sqrt C)^2 * Real.sqrt ((M : ℝ)+3) * Real.sqrt M * ‖u‖ * ‖v‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hC]

end QG.Scalar.Integration.RegisteredSplitting
