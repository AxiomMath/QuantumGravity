import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTupleInverse
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeInverse
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReconstruct

/-! Concrete Fourier densities for the eight-slot flat value-source solve,
with conjugate symmetry and the canonical Fourier reconstruction. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

def symbolTupleOf (f : AuxiliarySlot → ℂ) : SymbolTuple :=
  ((f (false, none), fun i => f (false, some i)),
    f (true, none), fun i => f (true, some i))

def symbolSlot (p : SymbolTuple) : AuxiliarySlot → ℂ
  | (false, none) => p.1.1
  | (false, some i) => p.1.2 i
  | (true, none) => p.2.1
  | (true, some i) => p.2.2 i

private theorem symbolSlot_symbolTupleOf (f : AuxiliarySlot → ℂ) (j : AuxiliarySlot) :
    symbolSlot (symbolTupleOf f) j = f j := by
  rcases j with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem symbolTupleOf_symbolSlot (p : SymbolTuple) :
    symbolTupleOf (symbolSlot p) = p := rfl

private theorem frequencyDot_neg_conj (k : Space3) (p : Axis → ℂ) :
    frequencyDot (-k) (fun i => conj (p i)) = -conj (frequencyDot k p) := by
  simp only [frequencyDot, PiLp.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    map_sum, map_mul, Complex.conj_ofReal]

private theorem vectorInverseSymbol_neg_conj (k : Space3) (p : Axis → ℂ) (i : Axis) :
    vectorInverseSymbol (-k) (fun a => conj (p a)) i = conj (vectorInverseSymbol k p i) := by
  simp [vectorInverseSymbol, frequencyProjection, frequencyDot_neg_conj, PiLp.neg_apply, map_ofNat, neg_div]

theorem vacuumAuxInverseSymbol_neg_conj (c : Constants) (k : Space3) (p : SymbolTuple) (j : AuxiliarySlot) :
    symbolSlot (vacuumAuxInverseSymbol c (-k) (symbolTupleOf (fun i => conj (symbolSlot p i)))) j =
      conj (symbolSlot (vacuumAuxInverseSymbol c k p) j) := by
  rcases j with ⟨(_ | _), (_ | _)⟩ <;>
    simp [symbolSlot, symbolTupleOf, vacuumAuxInverseSymbol, vacuumRotationInverse,
      scalarInverseSymbol, vectorInverseSymbol_neg_conj, map_ofNat]

def tupleSourceMass (f : AuxiliarySlot → ℤ → Space3 → ℂ) (l : ℤ) (k : Space3) : ℂ :=
  let p := symbolTupleOf (fun j => f j l k)
  (‖p.1.1‖ + (∑ i, ‖p.1.2 i‖) + ‖p.2.1‖ + (∑ i, ‖p.2.2 i‖) : ℝ)

def valueSolveModes (c : Constants) (Q : ℝ) (f : AuxiliarySlot → ℤ → Space3 → ℂ)
    (j : AuxiliarySlot) (l : ℤ) (k : Space3) : ℂ :=
  symbolSlot (vacuumAuxInverseSymbol c (shiftedFrequency Q l k) (symbolTupleOf (fun j => f j l k))) j

theorem valueSolveModes_measurable (c : Constants) (Q : ℝ) {f : AuxiliarySlot → ℤ → Space3 → ℂ}
    (hf : ∀ j l, Measurable (f j l)) (j : AuxiliarySlot) (l : ℤ) :
    Measurable (valueSolveModes c Q f j l) := by
  unfold valueSolveModes
  rcases j with ⟨(_ | _), (_ | _)⟩
  all_goals
    simp only [symbolSlot, vacuumAuxInverseSymbol, vacuumRotationInverse, scalarInverseSymbol,
      vectorInverseSymbol, frequencyProjection, frequencyDot, shiftedFrequency, symbolTupleOf]
    fun_prop

theorem valueSolveModes_conj {c : Constants} {Q : ℝ} {f : AuxiliarySlot → ℤ → Space3 → ℂ}
    (hf : ∀ j l, ∀ᵐ k ∂volume, f j (-l) (-k) = star (f j l k)) (j : AuxiliarySlot) (l : ℤ) :
    ∀ᵐ k ∂volume, valueSolveModes c Q f j (-l) (-k) = star (valueSolveModes c Q f j l k) := by
  filter_upwards [ae_all_iff.mpr (fun i => hf i l)] with k hk
  have hfreq : shiftedFrequency Q (-l) (-k) = -shiftedFrequency Q l k := by
    simp only [shiftedFrequency, Int.cast_neg, mul_neg, neg_smul, neg_add]
  simp only [valueSolveModes, hfreq, Complex.star_def]
  rw [show (fun i => f i (-l) (-k)) =
      (fun i => conj (symbolSlot (symbolTupleOf (fun a => f a l k)) i)) by
    funext i
    exact (hk i).trans (congrArg (starRingEnd ℂ) (symbolSlot_symbolTupleOf (fun a => f a l k) i).symm)]
  exact vacuumAuxInverseSymbol_neg_conj _ _ _ _

theorem tupleSourceMass_measurable {f : AuxiliarySlot → ℤ → Space3 → ℂ}
    (hf : ∀ j l, Measurable (f j l)) (l : ℤ) : Measurable (tupleSourceMass f l) := by
  unfold tupleSourceMass
  simp only [symbolTupleOf]
  fun_prop

def vacuumInverseConstant (c : Constants) : ℝ :=
  1 + |c.gamma| / 2 + |c.gamma| / 4 + 2 * |c.gamma|

theorem valueSolveModes_bound (c : Constants) (Q : ℝ) (f : AuxiliarySlot → ℤ → Space3 → ℂ)
    (j : AuxiliarySlot) (l : ℤ) (k : Space3) :
    ‖valueSolveModes c Q f j l k‖ ≤ vacuumInverseConstant c *
      ((‖shiftedFrequency Q l k‖ ^ 2)⁻¹ * ‖tupleSourceMass f l k‖) := by
  have hm : 0 ≤ ‖f (false, none) l k‖ + (∑ i : Axis, ‖f (false, some i) l k‖) +
      ‖f (true, none) l k‖ + (∑ i : Axis, ‖f (true, some i) l k‖) := by positivity
  simp only [valueSolveModes, tupleSourceMass, symbolTupleOf, Complex.norm_real, Real.norm_of_nonneg hm]
  have h := vacuumAuxInverseSymbol_norm_le c (shiftedFrequency Q l k)
    (symbolTupleOf (fun j => f j l k))
  rcases j with ⟨(_ | _), (_ | i)⟩
  · exact h.1
  · exact h.2.1 i
  · exact h.2.2.1
  · exact h.2.2.2 i

/-- The actual eight-slot inverse of a value load has finite-price real
representatives whenever the weighted load norm supplies this budget. -/
theorem valueSolveModes_auxPrice {c : Constants} {s : ℕ} {Q δ : ℝ}
    {f : AuxiliarySlot → ℤ → Space3 → ℂ}
    (hf : ∀ j l, Measurable (f j l))
    (hsym : ∀ j l, ∀ᵐ k ∂volume, f j (-l) (-k) = star (f j l k))
    (hbudget :
      let M₁ := eLpNorm (nearInverse 2) 1 volume
      let M₂ := eLpNorm (nearInverse 1) 2 volume
      let A₁ := modeSourceNorm s 1 (tupleSourceMass f)
      let A₂ := modeSourceNorm s 2 (tupleSourceMass f)
      let Ainf := modeSourceNorm s ∞ (tupleSourceMass f)
      ENNReal.ofReal (vacuumInverseConstant c) *
        ((A₁ + M₁ * Ainf) + 3 * ((A₁ + M₂ * A₂) + (A₂ + M₂ * Ainf))) ≤ ENNReal.ofReal δ) :
    auxPrice Q s (reconstructedAux Q (valueSolveModes c Q f)) δ := by
  have hb (j : AuxiliarySlot) (l : ℤ) : AEStronglyMeasurable (valueSolveModes c Q f j l) volume :=
    (valueSolveModes_measurable c Q hf j l).aestronglyMeasurable
  have hC : 0 ≤ vacuumInverseConstant c := by unfold vacuumInverseConstant; positivity
  refine auxPrice_reconstructedAux hb (valueSolveModes_conj hsym) (fun j => ?_)
  exact (mode_value_source_inverse (hb j)
    (fun l => (tupleSourceMass_measurable hf l).aestronglyMeasurable) hC
    (fun l => Eventually.of_forall (valueSolveModes_bound c Q f j l))).trans hbudget

/-- The Fourier witness really inverts the selected symbol off each
translated singular point. -/
theorem valueSolveModes_equation (c : Constants) (Q : ℝ) (f : AuxiliarySlot → ℤ → Space3 → ℂ)
    (l : ℤ) (k : Space3) (hk : shiftedFrequency Q l k ≠ 0) :
    vacuumAuxSymbol c (shiftedFrequency Q l k) (symbolTupleOf (fun j => valueSolveModes c Q f j l k)) =
      symbolTupleOf (fun j => f j l k) := by
  simp only [valueSolveModes, symbolTupleOf_symbolSlot]
  exact vacuumAuxSymbol_inverse c hk _

end QG.Scalar.Geometry.AuxiliaryPrice
