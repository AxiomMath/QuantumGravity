import QG.Scalar.Fields.Transfers.MovingHardSpectatorCutoff
import Mathlib.MeasureTheory.Integral.Pi

/-! The complete separated spectator product as a single transfer measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {a l : ℕ}

private def hardSpectatorTransferMeasure : Measure Space3 := Measure.dirac 0 + volume

private instance : SigmaFinite hardSpectatorTransferMeasure := by
  unfold hardSpectatorTransferMeasure
  infer_instance

private def hardSpectatorSignedDensity (r : ℝ) (q : Space3) : ℂ :=
  if q = 0 then 1 else -hardSpectatorDensity r q

private theorem hardSpectatorSignedDensity_volume (r : ℝ) :
    hardSpectatorSignedDensity r =ᵐ[(volume : Measure Space3)] fun q => -hardSpectatorDensity r q := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with q hq
  simp [hardSpectatorSignedDensity, hq]

private theorem hardSpectatorSignedDensity_integrable (r : ℝ) :
    Integrable (hardSpectatorSignedDensity r) hardSpectatorTransferMeasure := by
  apply Integrable.add_measure (integrable_dirac (by simp))
  exact (hardSpectatorDensity_integrable r).neg.congr (hardSpectatorSignedDensity_volume r).symm

private theorem hardSpectatorSignedDensity_mass (r : ℝ) :
    (∫ q, ‖hardSpectatorSignedDensity r q‖ ∂hardSpectatorTransferMeasure) =
      1 + ∫ q, ‖hardSpectatorDensity r q‖ := by
  rw [hardSpectatorTransferMeasure, integral_add_measure (integrable_dirac (by simp))
    (((hardSpectatorDensity_integrable r).neg.congr (hardSpectatorSignedDensity_volume r).symm).norm),
    integral_dirac]
  have hzero : hardSpectatorSignedDensity r 0 = 1 := by simp [hardSpectatorSignedDensity]
  rw [hzero, norm_one]
  congr 1
  apply integral_congr_ae
  filter_upwards [hardSpectatorSignedDensity_volume r] with q hq
  rw [hq, norm_neg]

private def hardSpectatorAllTransfer (r : ℝ) (q : Shell l) : Shell l :=
  fun j => -(r ^ (-2/3 : ℝ)) • q j

private theorem hardSpectatorAllTransfer_measurable (r : ℝ) :
    Measurable (hardSpectatorAllTransfer (l := l) r) := by
  apply Measurable.of_eval
  intro i
  have hc : Continuous (fun _ : Shell l => -(r ^ (-2/3 : ℝ))) := continuous_const
  exact (hc.smul (continuous_apply i)).measurable

private theorem hardSpectatorListDensity_integrable (l : ℕ) (r : ℝ) :
    Integrable (fun q : Shell l => ∏ j, hardSpectatorSignedDensity r (q j))
      (Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure) :=
  Integrable.fintype_prod fun _ => hardSpectatorSignedDensity_integrable r

/-- The separated product on the original hard labels. The positive
reference measure has one atom and the Lebesgue part for each spectator.
The complex product density retains the sign of each nonconstant factor. -/
def hardSpectatorSeparatedProduct (a l : ℕ) (r : ℝ) :
    HardSpectatorL2 a l →L[ℂ] HardSpectatorL2 a l :=
  hardSpectatorAverage (hardSpectatorAllTransfer_measurable r) (hardSpectatorListDensity_integrable l r)

/-- The full product has at most the l-th power of a fixed finite
total-variation price, independently of the radius and momenta. -/
theorem hardSpectatorSeparatedProduct_norm (a l : ℕ) (r : ℝ) :
    ‖hardSpectatorSeparatedProduct a l r‖ ≤ (1 + ∫ q, ‖hardSpectatorAngularEta q‖)^l := by
  refine (hardSpectatorAverage_norm (hardSpectatorAllTransfer_measurable r)
    (hardSpectatorListDensity_integrable l r)).trans ?_
  change (∫ q : Shell l, ‖∏ j, hardSpectatorSignedDensity r (q j)‖
      ∂(Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure)) ≤ _
  simp_rw [Complex.norm_prod]
  rw [integral_fintype_prod_eq_pow (ι := Fin l) (μ := hardSpectatorTransferMeasure)
    (fun q => ‖hardSpectatorSignedDensity r q‖), Fintype.card_fin, hardSpectatorSignedDensity_mass]
  apply pow_le_pow_left₀
  · have h : 0 ≤ ∫ q : Space3, ‖hardSpectatorDensity r q‖ :=
      integral_nonneg fun q => norm_nonneg (hardSpectatorDensity r q)
    linarith
  · linarith [hardSpectatorDensity_normIntegral r]

private theorem hardSpectatorAllTransfer_support {r : ℝ} (hr : 0 < r) {q : Shell l}
    (hq : (∏ j, hardSpectatorSignedDensity r (q j)) ≠ 0) (j : Fin l) :
    ‖hardSpectatorAllTransfer r q j‖ ≤ 2 * r ^ (-1/2 : ℝ) := by
  by_cases hj : q j = 0
  · simp only [hardSpectatorAllTransfer, hj, smul_zero, norm_zero]
    positivity
  have hd : hardSpectatorDensity r (q j) ≠ 0 := by
    intro hz
    apply hq
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hardSpectatorSignedDensity, hj, hz])
  have ht := hardSpectatorOneTransfer_support hr j hd
  simpa only [hardSpectatorAllTransfer, hardSpectatorOneTransfer, apply_ite (‖·‖), norm_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using ht

/-- Both separated factors in the collision therefore contribute at most
8 ħ l r^(-1/2) to the full energy transfer. This lemma is one side,
on the original labelled carrier, before any hard projection. -/
theorem hardSpectatorSeparatedProduct_energy {r : ℝ} (hr : 0 < r) (h : ℝ)
    {A B : Set ℝ} (hB : MeasurableSet B)
    (hSep : ∀ x ∈ B, ∀ y ∈ A, 4 * |h| * l * r ^ (-1/2 : ℝ) < |x-y|)
    {u : HardSpectatorL2 a l}
    (hu : ∀ᵐ p ∂dm ((a+1)+l), (freeTotal h p.1).1 ∉ A → u p = 0) :
    LpToLpRestrictCLM _ ℂ ℂ _ 2 {p : Modes ((a+1)+l) | (freeTotal h p.1).1 ∈ B}
      (hardSpectatorSeparatedProduct a l r u) = 0 := by
  refine hardSpectatorAverage_energy_restrict (hardSpectatorAllTransfer_measurable r)
    (hardSpectatorListDensity_integrable l r) h
    (Eventually.of_forall fun _ hq j => hardSpectatorAllTransfer_support hr hq j) hB ?_ hu
  intro x hx y hy
  convert hSep x hx y hy using 1
  ring

/-- Arbitrary Borel restrictions in total physical momentum survive the
entire spectator transfer, including the density parts. -/
theorem hardSpectatorSeparatedProduct_momentum (h r : ℝ) {B : Set Space3} (hB : MeasurableSet B)
    {u : HardSpectatorL2 a l}
    (hu : ∀ᵐ p ∂dm ((a+1)+l), (freeTotal h p.1).2 ∉ B → u p = 0) :
    LpToLpRestrictCLM _ ℂ ℂ _ 2 {p : Modes ((a+1)+l) | (freeTotal h p.1).2 ∉ B}
      (hardSpectatorSeparatedProduct a l r u) = 0 := by
  have hm : Measurable (fun p : Modes ((a+1)+l) => (freeTotal h p.1).2) := by
    simp only [freeTotal_space]
    exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp measurable_fst).const_smul h
  refine hardSpectatorAverage_restrict_zero (hardSpectatorAllTransfer_measurable r)
    (hardSpectatorListDensity_integrable l r) (hB.compl.preimage hm) ?_ hu
  exact Eventually.of_forall fun q _ p hp => by
    change (freeTotal h (hardSpectatorShift a (hardSpectatorAllTransfer r q) p).1).2 ∉ B
    rw [hardSpectatorShift_momentum]
    exact hp

private def hardSpectatorCharacter (q x : Space3) : ℂ :=
  Complex.exp (↑⟪q,x⟫_ℝ * Complex.I)

private theorem hardSpectatorCharacter_norm (q x : Space3) :
    ‖hardSpectatorCharacter q x‖ = 1 := by simp [hardSpectatorCharacter, Complex.norm_exp]

private theorem hardSpectatorCharacter_measurable (x : Space3) :
    Measurable (hardSpectatorCharacter · x) := by
  unfold hardSpectatorCharacter
  exact Complex.continuous_exp.measurable.comp
    (((continuous_id.inner continuous_const).measurable.complex_ofReal).mul_const Complex.I)

private theorem hardSpectatorEtaTruncated_character (r : ℝ) (x : Space3) :
    hardSpectatorEtaTruncated r x = ∫ q, hardSpectatorDensity r q * hardSpectatorCharacter q x := by
  rw [hardSpectatorEtaTruncated, Real.fourierInv_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have h : (2*Real.pi) * ⟪q,(2*Real.pi)⁻¹ • x⟫_ℝ = ⟪q,x⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  dsimp only
  rw [h, smul_eq_mul, mul_comm]
  rfl

private theorem hardSpectatorSignedDensity_character (r : ℝ) (x : Space3) :
    (∫ q, hardSpectatorSignedDensity r q * hardSpectatorCharacter q x ∂hardSpectatorTransferMeasure) =
      1 - hardSpectatorEtaTruncated r x := by
  let F (q : Space3) := hardSpectatorDensity r q * hardSpectatorCharacter q x
  have hF : Integrable F := by
    refine (hardSpectatorDensity_integrable r).norm.mono' ?_ ?_
    · exact (hardSpectatorDensity_integrable r).aestronglyMeasurable.mul
        (hardSpectatorCharacter_measurable x).aestronglyMeasurable
    · exact Eventually.of_forall fun q => by
        rw [norm_mul, hardSpectatorCharacter_norm, mul_one]
  have hEq : (fun q => hardSpectatorSignedDensity r q * hardSpectatorCharacter q x)
      =ᵐ[volume] fun q => -F q := (hardSpectatorSignedDensity_volume r).mono fun q hq => by
    simp only [F, hq, neg_mul]
  rw [hardSpectatorTransferMeasure, integral_add_measure (integrable_dirac (enorm_lt_top))
    (hF.neg.congr hEq.symm), integral_dirac, integral_congr_ae hEq, integral_neg,
    hardSpectatorEtaTruncated_character]
  simp [hardSpectatorSignedDensity, hardSpectatorCharacter, F, sub_eq_add_neg]

/-- The actual active centre, before the hard Fourier transfer. -/
def hardSpectatorActiveCentre (x : Shell ((a+1)+l)) : Space3 :=
  (((a+1 : ℕ) : ℝ))⁻¹ • ∑ i : Fin (a+1), x (Fin.castAdd l i)

theorem hardSpectatorDisplacement_pairing (q : Shell l) (x : Shell ((a+1)+l)) :
    (∑ i, ⟪hardSpectatorDisplacement a q i, x i⟫_ℝ) =
      ∑ j : Fin l, ⟪q j, x (Fin.natAdd (a+1) j) - hardSpectatorActiveCentre x⟫_ℝ := by
  simp only [hardSpectatorDisplacement, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    hardSpectatorActiveCentre, inner_sub_right, Finset.sum_sub_distrib, real_inner_smul_left,
    real_inner_smul_right, ← Finset.mul_sum, ← inner_sum, ← sum_inner]
  ring

/-- The transfer measure has the stated product symbol in the physical
relative positions. Both the atom and the continuous Fourier part
occur independently for each spectator. -/
theorem hardSpectatorSeparatedProduct_symbol (r : ℝ) (x : Shell ((a+1)+l)) :
    (∫ q : Shell l, (∏ j, hardSpectatorSignedDensity r (q j)) *
      Complex.exp (↑(-(∑ i, ⟪hardSpectatorDisplacement a (hardSpectatorAllTransfer r q) i, x i⟫_ℝ)) *
        Complex.I) ∂(Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure)) =
      ∏ j : Fin l, (1 - hardSpectatorEtaTruncated r
        (r ^ (-2/3 : ℝ) • (x (Fin.natAdd (a+1) j) - hardSpectatorActiveCentre x))) := by
  let y (j : Fin l) := r ^ (-2/3 : ℝ) • (x (Fin.natAdd (a+1) j) - hardSpectatorActiveCentre x)
  have hphase (q : Shell l) :
      -(∑ i, ⟪hardSpectatorDisplacement a (hardSpectatorAllTransfer r q) i, x i⟫_ℝ) =
        ∑ j, ⟪q j, y j⟫_ℝ := by
    rw [hardSpectatorDisplacement_pairing, ← Finset.sum_neg_distrib]
    simp only [hardSpectatorAllTransfer, y, real_inner_smul_left, real_inner_smul_right, neg_mul,
      neg_neg]
  simp_rw [hphase, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  change (∫ q : Shell l, ∏ j, hardSpectatorSignedDensity r (q j) *
      hardSpectatorCharacter (q j) (y j) ∂(Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure)) =
    ∏ j, (1 - hardSpectatorEtaTruncated r (y j))
  rw [integral_fintype_prod_eq_prod (ι := Fin l) (μ := fun _ => hardSpectatorTransferMeasure)
    (fun j q => hardSpectatorSignedDensity r q * hardSpectatorCharacter q (y j))]
  exact Finset.prod_congr rfl fun j _ => hardSpectatorSignedDensity_character r (y j)


end QG.Scalar.Fields
