import QG.Scalar.Laboratory.Communication.Offers.GateParity
import QG.Boson.LabelBounds

/-! Mate parity, scalar and tensor species, and weighted regularity of
the original addressed quadratures. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical
open QG.ScalarModel QG.Boson
open QG.ScalarModel.Lab (cell)

namespace QG.Scalar.Measurements.Laboratory.StageSmooth

open private physical_shape_kind from QG.Scalar.Laboratory.Communication.Offers.GateParity

private theorem bracket_pow_le_labelWeight (m : ℕ) (k : Space3) :
    bracket k ^ m ≤ labelWeight m k := by
  have h : bracket k ≤ 1 + ‖k‖ := by
    unfold bracket
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg k]⟩
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h m).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))

/-- The exact amplitude of a real Schwartz Cauchy label belongs to every
weighted screen domain, with the infrared region covered by the label estimate. -/
theorem label_amplitude_X {h : ℝ} (hh : 0 < h) (z : Label) (m : ℕ) :
    X m (amplitude h z) := by
  have hA := amplitude_valid hh z
  have hWeight : Continuous (fun k : Space3 => bracket k ^ m) := by
    unfold bracket
    fun_prop
  refine ⟨fun i => ((weighted_amplitude_valid m hh z).1 i).mono ?_ ?_, ?_⟩
  · exact hWeight.aestronglyMeasurable.smul (hA.1 i).aestronglyMeasurable
  · apply Eventually.of_forall
    intro k
    change ‖bracket k ^ m • amplitude h z k i‖ ≤
      ‖(labelWeight m k : ℂ) • amplitude h z k i‖
    have hb : 0 ≤ bracket k ^ m := pow_nonneg (Real.sqrt_nonneg _) m
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hb,
      Real.norm_of_nonneg (show 0 ≤ labelWeight m k from by unfold labelWeight; positivity)]
    exact mul_le_mul_of_nonneg_right (bracket_pow_le_labelWeight m k) (norm_nonneg _)
  · filter_upwards [hA.2] with k hk
    exact screen_smul (bracket k ^ m : ℝ) hk

variable {c : Constants} {n : ℕ} {S : ℝ} {x : Realized c} {w : Field x}
  {A : OscFrame w (StageIndex n)} {hd : 0 < c.length * cell S n}

private theorem mate_momentum_label (h : ℝ) (z : Slice) :
    realMate (amplitude h (0, z)) = (-1 : ℝ) • amplitude h (0, z) := by
  rw [← amplitude_reverseLabel, ← amplitude_smul_label]
  congr 1
  simp [reverseLabel]
  exact (neg_one_smul ℝ z).symm

private theorem mate_configuration_label (h : ℝ) (z : Slice) :
    realMate (amplitude h (z, 0)) = amplitude h (z, 0) := by
  rw [← amplitude_reverseLabel]
  simp [reverseLabel]

/-- The momentum label of the addressed q-axis is mate-odd and the
configuration label of its p-axis is mate-even, as literal functions. -/
theorem axes_mate (hA : StationAxes A (c.length * cell S n) (StageTemplates.shapes c S hd))
    (i : StageIndex n) :
    realMate (A.q i) = (-1 : ℝ) • A.q i ∧ realMate (A.p i) = A.p i := by
  let d := c.length * cell S n
  let z := StageTemplates.shapes c S hd i
  have hq : A.q i = amplitude c.hbar (0, Real.sqrt (c.hbar / d) • z) := by
    rw [(hA.2.2 i).1, ← amplitude_smul_label]
    simp only [Prod.smul_mk, smul_zero, d, z]
  have hp : A.p i = amplitude c.hbar (-Real.sqrt (c.hbar * d) • z, 0) := by
    rw [(hA.2.2 i).2, ← amplitude_smul_label]
    simp only [Prod.smul_mk, smul_zero, d, z]
  rw [hq, hp]
  exact ⟨mate_momentum_label _ _, mate_configuration_label _ _⟩

/-- The two addressed quadratures have the species assigned by the same
address table as the transfer, detection, and copy gates. -/
theorem axes_species_by_address
    (hA : StationAxes A (c.length * cell S n) (StageTemplates.shapes c S hd)) (i : StageIndex n) :
    if GateParity.tensorAddress i then TensorOnly (A.q i) ∧ TensorOnly (A.p i)
    else ScalarOnly (A.q i) ∧ ScalarOnly (A.p i) := by
  let z := StageTemplates.shapes c S hd i
  have hKind := physical_shape_kind (hd := hd) i
  rw [(hA.2.2 i).1, (hA.2.2 i).2]
  change if GateParity.tensorAddress i then
    TensorOnly (_ • amplitude c.hbar (0, z)) ∧ TensorOnly (_ • amplitude c.hbar (z, 0))
    else ScalarOnly (_ • amplitude c.hbar (0, z)) ∧ ScalarOnly (_ • amplitude c.hbar (z, 0))
  cases hi : GateParity.tensorAddress i
  · have hZ : z.1 = 0 := by simpa only [z, hi, Bool.false_eq_true, ite_false] using hKind
    simp only [Bool.false_eq_true, ite_false]
    constructor <;> apply Eventually.of_forall <;> intro k a b <;>
      simp [Pi.smul_apply, amplitude, fourierSlice, tt, hZ, transform]
  · have hZ : z.2 = 0 := by simpa only [z, hi, ite_true] using hKind
    simp only [ite_true]
    constructor <;> apply Eventually.of_forall <;> intro k <;>
      simp [Pi.smul_apply, amplitude, fourierSlice, sc, hZ, transform]

theorem axes_species (hA : StationAxes A (c.length * cell S n) (StageTemplates.shapes c S hd))
    (i : StageIndex n) :
    (ScalarOnly (A.q i) ∧ ScalarOnly (A.p i)) ∨ (TensorOnly (A.q i) ∧ TensorOnly (A.p i)) := by
  have h := axes_species_by_address hA i
  cases hi : GateParity.tensorAddress i
  · exact Or.inl (by simpa only [hi, Bool.false_eq_true, ite_false] using h)
  · exact Or.inr (by simpa only [hi, ite_true] using h)

/-- Both original addressed quadratures belong to every weighted
Lebesgue screen domain at the prescribed physical scale. -/
theorem axes_smooth (hA : StationAxes A (c.length * cell S n) (StageTemplates.shapes c S hd))
    (i : StageIndex n) (m : ℕ) : X m (A.q i) ∧ X m (A.p i) := by
  rw [(hA.2.2 i).1, (hA.2.2 i).2, ← amplitude_smul_label, ← amplitude_smul_label]
  exact ⟨label_amplitude_X c.quantum _ m, label_amplitude_X c.quantum _ m⟩

end QG.Scalar.Measurements.Laboratory.StageSmooth
