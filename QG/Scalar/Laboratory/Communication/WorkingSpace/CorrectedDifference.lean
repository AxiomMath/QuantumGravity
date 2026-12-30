import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.ComovingWeyl

/-! Physical Weyls on corrected labels compared with the ordinary
displacements on the original labels. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Fields

set_option autoImplicit false

/-- The change of label is estimated on the physical graph, which the
dilation and field identification reach at cost one. The other term is the
Wick defect of the unchanged reference label. -/
theorem corrected_weyl_rowDifference {c : Constants} (x : Realized c)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (w : Field x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ {f g : Amp},
      Amplitude f → Amplitude g → WeightedLabel f → WeightedLabel g →
      (∀ m : ℕ, m ≤ 5 → normAmp (weightAmp (labelWeight m) g) ≤ M) →
      RowDifference (S.jointEnergy c.hbar 1) ((S.scaling L).trans x.J) 1
        (((C * (1 + Real.log L)^7 + normAmp g) *
          normAmp (weightAmp (labelWeight 3) (f - g))) +
          C * M^3 * ((1 + Real.log L)^5 / L))
        (unitaryOp (w.W (dilate L f))) (unitaryOp (S.displacement g)) := by
  obtain ⟨P, hP, hPhysical⟩ := physical_weyl_rowDifference x A S B hx w
  obtain ⟨Q, hQ, hComoving⟩ := comoving_weyl_rowDifference A S B
  let C := max P Q
  refine ⟨C, hP.trans (le_max_left _ _), ?_⟩
  intro L M hL hM f g hf hg hfW hgW hBudget v b hv
  let u := x.J (S.scaling L v)
  let N := normAmp (weightAmp (labelWeight 3) (f - g))
  let Δ := (1 + Real.log L)^5 / L
  have hb := PlanePrice.bound_nonneg hv
  have hLog := Real.log_nonneg hL
  have hLogPow : 0 ≤ (1 + Real.log L)^7 := by positivity
  have hPrice : (P * (1 + Real.log L)^7 + normAmp g) * N ≤
      (C * (1 + Real.log L)^7 + normAmp g) * N :=
    mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left P Q) hLogPow) le_rfl) (Real.sqrt_nonneg _)
  have hPhysicalInput : (physicalSpectrum x S).graphBound (1 : ℕ) u b :=
    physicalSpectrum_scaling_graphBound x S hL hv
  have hFirst : ‖w.W (dilate L f) u - w.W (dilate L g) u‖ ≤
      ((C * (1 + Real.log L)^7 + normAmp g) * N) * b :=
    (hPhysical hL hf hg hfW hgW hPhysicalInput).trans (mul_le_mul_of_nonneg_right hPrice hb)
  have hSecond : ‖w.W (dilate L g) u - x.J (S.scaling L (S.displacement g v))‖ ≤
      (C * M^3 * Δ) * b := by
    rw [show w.W (dilate L g) u = x.J (A.W S B (dilate L g) (S.scaling L v)) from
      field_action x A S B hx w (dilate_valid (zero_lt_one.trans_le hL) hg) _,
      ← map_sub, x.J.norm_map]
    have hd : ‖A.W S B (dilate L g) (S.scaling L v) - S.scaling L (S.displacement g v)‖ ≤
        (Q * M^3 * Δ) * b := hComoving hL hM hg hgW hBudget hv
    have hM3 : 0 ≤ M^3 := by positivity
    have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
    exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right P Q) hM3) hΔ) hb)
  change ‖w.W (dilate L f) u - x.J (S.scaling L (S.displacement g v))‖ ≤
    (((C * (1 + Real.log L)^7 + normAmp g) * N) + C * M^3 * Δ) * b
  exact (norm_sub_le_norm_sub_add_norm_sub _ (w.W (dilate L g) u) _).trans
    ((add_le_add hFirst hSecond).trans_eq (by ring))

end QG.Scalar.Measurements.Laboratory
