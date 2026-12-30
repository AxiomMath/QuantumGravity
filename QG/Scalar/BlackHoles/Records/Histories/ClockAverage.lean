import QG.Scalar.BlackHoles.Records.Histories.ComparisonUniqueness
import QG.Scalar.BlackHoles.Records.Memory.IntegralChannel
import QG.Scalar.BlackHoles.Records.Histories.OffsetMeasurable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The normalized dial law and its concrete offset-average channel. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition
open Canonical.BodyLaunch Canonical.GuideOffset

variable {R : ℝ}

def dialWeight (ξ : Dial R) (ρ : ℝ) : ℝ := (ξ.bump (ρ / width R)) ^ 2 / width R

theorem dialWeight_nonneg (ξ : Dial R) (hR : 0 < R) (ρ : ℝ) :
    0 ≤ dialWeight ξ ρ :=
  div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hR _).le

private theorem dialWeight_measurable (ξ : Dial R) : Measurable (dialWeight ξ) := by
  have hb : Continuous ξ.bump := (ξ.shape.1 0).continuous
  unfold dialWeight
  fun_prop

theorem dialWeight_integral (ξ : Dial R) (hR : 0 < R) : ∫ ρ, dialWeight ξ ρ = 1 := by
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  unfold dialWeight
  rw [integral_div, Measure.integral_comp_div (fun u => (ξ.bump u) ^ 2), ξ.shape.2.2.1,
    abs_of_pos hw, smul_eq_mul, mul_one, div_self hw.ne']

/-- The canonical dial weight as a measure on offsets. -/
def dialMeasure (ξ : Dial R) : Measure ℝ :=
  volume.withDensity fun ρ => ENNReal.ofReal (dialWeight ξ ρ)

theorem dialMeasure_probability (ξ : Dial R) (hR : 0 < R) :
    IsProbabilityMeasure (dialMeasure ξ) := by
  refine ⟨?_⟩
  rw [dialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ENNReal.toReal_eq_one_iff, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (dialWeight_nonneg ξ hR))
      (dialWeight_measurable ξ).aestronglyMeasurable]
  exact dialWeight_integral ξ hR

theorem dialMeasure_integral (ξ : Dial R) (hR : 0 < R) (f : ℝ → ℂ) :
    (∫ ρ, f ρ ∂dialMeasure ξ) = ∫ ρ, (dialWeight ξ ρ : ℂ) * f ρ := by
  rw [dialMeasure, integral_withDensity_eq_integral_toReal_smul
    ((dialWeight_measurable ξ).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (dialWeight_nonneg ξ hR _), Complex.real_smul]

theorem dialMeasure_ae_window (ξ : Dial R) (hR : 0 < R) :
    ∀ᵐ ρ ∂dialMeasure ξ, ρ ∈ Set.Icc (-width R) (width R) := by
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  rw [dialMeasure, ae_withDensity_iff (dialWeight_measurable ξ).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun ρ hρ => ?_
  have hb : ξ.bump (ρ / width R) ≠ 0 := by
    intro h
    apply hρ
    simp [dialWeight, h]
  obtain ⟨hl, hu⟩ := ξ.shape.2.2.2 (subset_closure hb)
  exact ⟨by simpa only [neg_mul, one_mul] using ((lt_div_iff₀ hw).mp hl).le,
    by simpa only [one_mul] using ((div_lt_iff₀ hw).mp hu).le⟩

theorem dialWeight_even (ξ : Dial R) : Function.Even (dialWeight ξ) := by
  intro ρ
  rw [dialWeight, dialWeight, neg_div, ξ.shape.2.1  (ρ / width R)]

theorem dialMeasure_integral_neg (ξ : Dial R) (hR : 0 < R) (f : ℝ → ℂ) :
    (∫ ρ, f (-ρ) ∂dialMeasure ξ) = ∫ ρ, f ρ ∂dialMeasure ξ := by
  rw [dialMeasure_integral ξ hR, dialMeasure_integral ξ hR]
  let g (ρ : ℝ) := (dialWeight ξ ρ : ℂ) * f ρ
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding g
  have he (ρ : ℝ) : dialWeight ξ (-ρ) = dialWeight ξ ρ := dialWeight_even ξ ρ
  simpa only [Function.comp_apply, g, he] using h


variable {F : Barrier} {d : Mesh} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}

/-- The dial average of the concrete transfer and split trace realizes the
canonical `offsetAverage` as an actual channel. -/
theorem comparison_offsetAverage (a : Canonical.BH.Driven.Load A i h d s₀ ε δ)
    (D₀ : Receiver t L P) (old : Iso (Dits a.old) (OldRegister D₀)) (W : Window D₀ ε)
    (z : Draw t) (ξ : Dial R) :
    ∃ C : Channel Letters P.H,
      Canonical.BH.Driven.offsetAverage (comparison a D₀ old W z) ξ C.pull := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let I := comparison a D₀ old W z
  let : IsProbabilityMeasure (dialMeasure ξ) := dialMeasure_probability ξ hR
  let transfer : ℝ → Iso Letters (Register (P.String × Residual d R s₀)) := I.transfer
  obtain ⟨C₀, hC₀⟩ := integral_isometry_channel (dialMeasure ξ) transfer
    (comparison_transfer_measurable a D₀ old W z)
  let trace : Channel (Register (P.String × Residual d R s₀)) P.H := I.divide.left
  let C := postChannel C₀ trace
  refine ⟨C, ⟨C, fun _ => rfl⟩, fun u v T => ?_⟩
  change ⟪u, (postChannel C₀ trace).pull T v⟫_ℂ = _
  rw [postChannel_pull, hC₀, dialMeasure_integral ξ hR]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ρ => by
    change (dialWeight ξ ρ : ℂ) * ⟪I.transfer ρ u, I.divide.left.pull T (I.transfer ρ v)⟫_ℂ = _
    simp only [dialWeight, Complex.ofReal_div, Complex.ofReal_pow]
    congr 1
    exact (sandwichEntry (I.transfer ρ).toContinuousLinearMap (I.divide.left.pull T) u v).symm


/-- The average exists for any certified comparison with the same tape and
window. A different residual representation yields the same integrand on
the support of the dial. -/
theorem guideComparison_offsetAverage (a : Canonical.BH.Driven.Load A i h d s₀ ε δ)
    (D₀ : Receiver t L P) (W : Window D₀ ε) {z : Draw t}
    (I : Canonical.BH.Driven.GuideComparison a D₀ z) (ξ : Dial R) :
    ∃ C : Channel Letters P.H, Canonical.BH.Driven.offsetAverage I ξ C.pull := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  obtain ⟨C, hC, he⟩ := comparison_offsetAverage a D₀ I.oldInput W z ξ
  refine ⟨C, hC, fun u v T => (he u v T).trans ?_⟩
  suffices (∫ ρ, (dialWeight ξ ρ : ℂ) *
    ⟪u,(comparison a D₀ I.oldInput W z).read ρ T v⟫_ℂ) =
    ∫ ρ, (dialWeight ξ ρ : ℂ) * ⟪u,I.read ρ T v⟫_ℂ by
    simpa only [dialWeight, Complex.ofReal_div, Complex.ofReal_pow] using this
  rw [← dialMeasure_integral ξ hR, ← dialMeasure_integral ξ hR]
  apply integral_congr_ae
  filter_upwards [dialMeasure_ae_window ξ hR] with ρ hρ
  rw [comparison_read_eq I W hρ T]


theorem offsetAverage_dialEntry (a : Canonical.BH.Driven.Load A i h d s₀ ε δ)
    (D₀ : Receiver t L P) {z : Draw t} (I : Canonical.BH.Driven.GuideComparison a D₀ z)
    (ξ : Dial R) {C : Pull Letters P.H} (hC : Canonical.BH.Driven.offsetAverage I ξ C)
    (u v : Letters.E) (T : Op P.H) :
    ⟪u,C T v⟫_ℂ = ∫ ρ, ⟪u,I.read ρ T v⟫_ℂ ∂dialMeasure ξ := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  rw [dialMeasure_integral ξ hR]
  simpa only [dialWeight, Complex.ofReal_div, Complex.ofReal_pow] using hC.2 u v T

end QG.Scalar.Records
