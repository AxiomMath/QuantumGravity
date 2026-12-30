import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-! Realization of the translated contact form as a bounded Fock block. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Oscillator

open private countOuterRow countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

variable {H : Hilbert} (S : Sectors H)

private def countRowCost (n : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2) * (n+1))

private theorem countRowCost_nonneg (n : ℕ) (M : ℝ) : 0 ≤ countRowCost n M :=
  Real.sqrt_nonneg _

private theorem countPhysicalRow_bound {hbar : ℝ} (hh : hbar ≠ 0)
    (n : ℕ) {f : Amp} (hf : Amplitude f) {M : ℝ}
    (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) (v : H.E) :
    Real.sqrt (∫ b, ‖countOuterRow S n hf v b‖^2) ≤ countRowCost n M * ‖v‖ := by
  have h := (relativeEntry_countPhysicalRow_sq S hh n hf hSup v).2
  have hs := Complex.hasSum_re (S.inner v v)
  have hm := hs.summable.le_tsum (1+n) (fun m _ => by
    rw [← sector_integral_sq (S.valid m v)]
    positivity)
  rw [hs.tsum_eq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hm
  let D := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hn : 0 ≤ D * ((n : ℝ)+1) := mul_nonneg hD (by positivity)
  calc
    _ ≤ Real.sqrt (D * ((n+1 : ℝ) * ‖v‖^2)) :=
      Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (by positivity)) hD))
    _ = _ := by
      rw [← mul_assoc, Real.sqrt_mul hn, Real.sqrt_sq (norm_nonneg _)]
      rfl

/-- One translated upward contact block. The adjoint of the left
annihilator is its physical creator and acts after the middle ladder. -/
theorem relativeEntry_countPhysical_block {hbar : ℝ} (hh : hbar ≠ 0) {d : ℕ}
    (T : Columns H (Occupation d)) (cap : ℕ) (j : Fin d) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    (n m : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {Mf Mg : ℝ} (hMf : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ Mf)
    (hMg : ∀ i, ∀ᵐ k ∂volume, ‖g k i‖ ≤ Mg) :
    let P := countMiddleTranslate S hbar (relativeEntry_countMiddle T cap j F)
    let C := Real.sqrt ((cap : ℝ) + 1) * countRowCost n Mf * countRowCost m Mg
    ∃ B : Op H, ‖B‖ ≤ C ∧ ∀ u v,
      ⟪u, B v⟫_ℂ = ∫ b, ⟪u, (relativeEntry_countAnnihilation S n
        (relativeEntry_countProbe_memLp hf b)).adjoint
        (P b (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b) v))⟫_ℂ := by
  intro P C
  let L (b : Space3) := relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf b)
  let R (b : Space3) := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hg b)
  let g (u v : H.E) (b : Space3) := ⟪L b u, P b (R b v)⟫_ℂ
  have hi (u v : H.E) : Integrable (g u v) :=
    (relativeEntry_countPhysical_contact S hh T cap j F hF n m hf hg hMf hMg u v).1
  have hb (u v : H.E) : ‖∫ b, g u v b‖ ≤ C * ‖u‖ * ‖v‖ := by
    refine (relativeEntry_countPhysical_contact S hh T cap j F hF n m hf hg hMf hMg u v).2.trans ?_
    calc
      _ ≤ Real.sqrt ((cap : ℝ)+1) * (countRowCost n Mf * ‖u‖) * (countRowCost m Mg * ‖v‖) := by
        have hL := countPhysicalRow_bound S hh n hf hMf u
        have hR := countPhysicalRow_bound S hh m hg hMg v
        have hcap : 0 ≤ Real.sqrt ((cap : ℝ)+1) := Real.sqrt_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL hcap) hR (Real.sqrt_nonneg _)
          (mul_nonneg hcap (mul_nonneg (countRowCost_nonneg _ _) (norm_nonneg _)))
      _ = _ := by dsimp only [C]; ring
  let B : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun u v => ∫ b, g u v b)
      (fun u w v => by
        simp only [g, map_add, inner_add_left]
        exact integral_add (hi u v) (hi w v))
      (fun z u v => by
        change (∫ b, g (z • u) v b) = conj z * ∫ b, g u v b
        simp only [g, map_smul, inner_smul_left, integral_const_mul])
      (fun u v w => by
        simp only [g, map_add, inner_add_right]
        exact integral_add (hi u v) (hi u w))
      (fun z u v => by
        change (∫ b, g u (z • v) b) = z * ∫ b, g u v b
        simp only [g, map_smul, inner_smul_right, integral_const_mul])
  let A := (InnerProductSpace.continuousLinearMapOfBilin (B.mkContinuous₂ C hb)).adjoint
  have hA (u v : H.E) : ⟪u, A v⟫_ℂ = ∫ b, g u v b := by
    unfold A
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (countRowCost_nonneg _ _))
    (countRowCost_nonneg _ _)
  refine ⟨A, A.opNorm_le_bound hC ?_, ?_⟩
  · intro v
    by_cases hz : A v = 0
    · rw [hz, norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    · have h := hb (A v) v
      rw [← hA, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_right_comm] at h
      exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)
  · intro u v
    rw [hA]
    apply integral_congr_ae
    exact ae_of_all _ fun b => (ContinuousLinearMap.adjoint_inner_right (L b) u (P b (R b v))).symm

end QG.Scalar.Fields
