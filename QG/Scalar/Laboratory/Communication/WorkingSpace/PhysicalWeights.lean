import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalGenerators
import QG.Scalar.Laboratory.Communication.Controllers.JointOrdinary
import QG.Scalar.Laboratory.Communication.WorkingSpace.FinitePlanePrice
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedStone
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic

/-! The physical linear insertion uses the polynomial weight of the
dilated label. Its infrared weight is needed only for membership. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Recognition Fields
open private weightAmp_budget labelWeight_mono labelWeight_nonneg labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_dilate from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert} {c : Constants} {f : Amp} {n m : ℕ} {L M : ℝ}

theorem weightedLabel_mono (hf : Amplitude f) (hw : WeightedLabel f) (hn : n ≤ m) :
    normAmp (weightAmp (labelWeight n) f) ≤ normAmp (weightAmp (labelWeight m) f) := by
  have h := weightAmp_budget hf (LabelBounds.measurable_labelWeight n) (hw m)
    zero_le_one (fun k => by
      rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _), one_mul]
      exact labelWeight_mono hn k)
  simpa only [one_mul] using h.2

theorem weightedLabel_norm (hf : Amplitude f) (hw : WeightedLabel f) (n : ℕ) :
    normAmp f ≤ normAmp (weightAmp (labelWeight n) f) := by
  have h := weightAmp_budget (w := fun _ => 1) hf measurable_const (hw n)
    zero_le_one (fun k => by
      rw [abs_one, abs_of_nonneg (labelWeight_nonneg _ _), one_mul]
      exact labelWeight_ge_one n k)
  have he : weightAmp (fun _ => 1) f = f := by funext k i; simp [weightAmp]
  simpa only [he, one_mul] using h.2

theorem WeightedLabel.dilation (hw : WeightedLabel f) (hf : Amplitude f) (hL : 1 ≤ L) :
    WeightedLabel (dilate L f) :=
  fun m => (response_dilated_label_weight_bound hL hf m (hw m)).1

theorem dilated_joint_weight (hL : 1 ≤ L) (hf : Amplitude f) (hw : WeightedLabel f)
    (hm : n ≤ m) :
    Amplitude (weightAmp (jointLabelWeight n) (dilate L f)) ∧
      normAmp (weightAmp (jointLabelWeight n) (dilate L f)) ≤
        normAmp (weightAmp (labelWeight m) f) := by
  have hL₀ := zero_lt_one.trans_le hL
  let w (k : Space3) := labelWeight m (L • k)
  have he : weightAmp w (dilate L f) = dilate L (weightAmp (labelWeight m) f) :=
    weightAmp_dilate L _ f
  have hW : Amplitude (weightAmp w (dilate L f)) := by rw [he]; exact dilate_valid hL₀ (hw m)
  have hh (k : Space3) : |jointLabelWeight n k| ≤ 1 * |w k| := by
    rw [one_mul, abs_of_nonneg (show 0 ≤ w k from labelWeight_nonneg _ _),
      abs_of_nonneg (by unfold jointLabelWeight; positivity : 0 ≤ jointLabelWeight n k)]
    have hk : ‖k‖ ≤ ‖L • k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL₀.le]
      exact le_mul_of_one_le_left (norm_nonneg _) hL
    calc
      _ ≤ (1 + ‖L • k‖)^m :=
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hk 1) n).trans
          (pow_le_pow_right₀ (by simp) hm)
      _ ≤ w k := le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨hA,hB⟩ := weightAmp_budget (dilate_valid hL₀ hf)
    (by unfold jointLabelWeight; fun_prop) hW zero_le_one hh
  rw [he, one_mul] at hB
  exact ⟨hA, by simpa only [normAmp, dilate_pair hL₀] using hB⟩

theorem quadraticLoad_bound {C : ℕ → ℝ} (hC : ∀ k, 0 < C k)
    (hL : 1 ≤ L) (hf : Amplitude f) (hw : WeightedLabel f)
    (hm : n ≤ m) (hM : normAmp (weightAmp (labelWeight (2*m+3)) f) ≤ M) :
    quadraticLoad C L f n ≤ C n * (1 + Real.log L)^(2*m+7) * M := by
  have hLog : 1 ≤ 1 + Real.log L := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hRoot : Real.sqrt ((1 + Real.log L)^(2*(n+1)+5)) ≤ (1 + Real.log L)^(2*m+7) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [← pow_mul]; exact pow_le_pow_right₀ hLog (by omega)⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left hRoot (hC n).le)
    ((weightedLabel_mono hf hw (by omega : 2*(n+1)+1 ≤ 2*m+3)).trans hM)
    (Real.sqrt_nonneg _) (by positivity [hC n])

/-- For each fixed order one constant suffices for every scale and
all incident labels. The price is linear in the reference norm. -/
theorem physical_field_price (A : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    let E := S.jointEnergy c.hbar 1
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f → WeightedLabel f →
      ∀ {X : Spectrum H}, Stone X (fun t => A.W S B (t • dilate L f)) →
      ∀ ⦃v : H.E⦄ ⦃b : ℝ⦄, E.graphBound (m+1 : ℕ) v b →
        ∃ y, Graph X.operator v y ∧ E.graphBound m y
          (C * (1 + Real.log L)^(2*m+7) * normAmp (weightAmp (labelWeight (2*m+3)) f) * b) := by
  intro E
  obtain ⟨C, D, hC, hD, h⟩ := physical_field_insertion A S B m
  let K := ‖3 / (c.hbar : ℂ)‖
  have hK : 0 ≤ K := norm_nonneg _
  refine ⟨1 + (D + K * C m), le_add_of_nonneg_right (by positivity [hC m]), ?_⟩
  rintro L hL f hf hw X hX v b ⟨z, hz, hb⟩
  obtain ⟨hW, hN⟩ := dilated_joint_weight hL hf hw (by omega : m+1 ≤ 2*m+3)
  obtain ⟨y, hy, hY⟩ := h hL hf hw hW hX hz
  refine ⟨y, hy, PlanePrice.bound_enlarge hY ?_⟩
  have hLog := Real.log_nonneg hL
  let R := (1 + Real.log L)^(2*m+7)
  let M := normAmp (weightAmp (labelWeight (2*m+3)) f)
  have hR : 1 ≤ R := one_le_pow₀ (le_add_of_nonneg_right hLog)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  refine mul_le_mul ?_ hb (norm_nonneg z) (by positivity [hC m])
  have hn : normAmp (weightAmp (jointLabelWeight (m+1)) (dilate L f)) ≤ R * M :=
    hN.trans (le_mul_of_one_le_left hM hR)
  refine (add_le_add (mul_le_mul_of_nonneg_left hn hD.le)
    (mul_le_mul_of_nonneg_left (quadraticLoad_bound hC hL hf hw (le_refl m)
      (le_refl M)) hK)).trans ?_
  change D * (R*M) + K * (C m * R * M) ≤ (1+(D + K * C m))*R*M
  linarith only [mul_nonneg (zero_le_one.trans hR) hM]

end QG.Scalar.Measurements.Laboratory
