import QG.Scalar.Scattering.UpperClock.Calibration.FittedOrderedSymmetryDiagonal
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical
open scoped Classical Polynomial

namespace QG.Scalar.Scattering
namespace FittedOrderedSymmetry

open QG.Scalar.Binding QG.Scalar.Fields CellRegion RadialDelay
open private realMate from QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetry
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialOrderedLengthBound_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
open private trialOrderedExterior from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

variable {c : Constants} {x : Realized c}

namespace Physical

private theorem zero : Physical x (0 : Op x.H) :=
  ⟨fun _ => Commute.zero_left _, Commute.zero_left _, fun _ => by
    change (0 : x.H.E) = realMate x.θ.boundary.symmetry 0
    rw [map_zero]⟩

private theorem one : Physical x (1 : Op x.H) :=
  ⟨fun _ => Commute.one_left _, Commute.one_left _, fun _ => rfl⟩

private theorem add {T U : Op x.H} (hT : Physical x T) (hU : Physical x U) :
    Physical x (T + U) :=
  ⟨fun g => (hT.1 g).add_left (hU.1 g), hT.2.1.add_left hU.2.1,
    FittedRoundedSymmetry.commute_add (realMate x.θ.boundary.symmetry) hT.2.2 hU.2.2⟩

private theorem sub {T U : Op x.H} (hT : Physical x T) (hU : Physical x U) :
    Physical x (T - U) :=
  ⟨fun g => (hT.1 g).sub_left (hU.1 g), hT.2.1.sub_left hU.2.1,
    FittedRoundedSymmetry.commute_sub (realMate x.θ.boundary.symmetry) hT.2.2 hU.2.2⟩

private theorem mul {T U : Op x.H} (hT : Physical x T) (hU : Physical x U) :
    Physical x (T * U) :=
  ⟨fun g => (hT.1 g).mul_left (hU.1 g), hT.2.1.mul_left hU.2.1,
    hT.2.2.comp_left hU.2.2⟩

private theorem smul {T : Op x.H} (hT : Physical x T) (r : ℝ) :
    Physical x (r • T) :=
  ⟨fun g => (hT.1 g).smul_left r, hT.2.1.smul_left r,
    FittedRoundedSymmetry.commute_real_smul (realMate x.θ.boundary.symmetry) hT.2.2 r⟩

private theorem pow {T : Op x.H} (hT : Physical x T) (n : ℕ) : Physical x (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hT

private theorem polynomial {T : Op x.H} (hT : Physical x T) (p : ℝ[X]) :
    Physical x (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hT.pow n).smul b

end Physical

private theorem trialOrderedPhysicalCopy_physical (F : Profiles) (j : ℕ) (q r h : ℝ)
    {a : ℝ} (ha : 0 < a) (p : ℝ[X]) (bias gamma beta : ℝ)
    {T E₀ Eν : Op x.H} (hT : Physical x T) (hE₀ : Physical x E₀) (hEν : Physical x Eν) :
    Physical x (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta T E₀ Eν) := by
  have hJ := trialOrderedRead_physical (x := x) F j q r h
    (trialOrderedSineSymbol_measurable a) zero_le_one
  have hK := trialOrderedRead_physical (x := x) F j q r h
    (trialOrderedCosineSymbol_measurable a) zero_le_one
  have hU := trialOrderedRead_physical (x := x) F j q r h
    (trialOrderedDefectSymbol_measurable a h) zero_le_one
  have hA := trialOrderedRead_physical (x := x) F j q r h
    (trialOrderedSubtractionSymbol_measurable a) zero_le_one
  have hC := trialOrderedRead_physical (x := x) F j q r h
    (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)
  have hPoly := (hT.add hC).polynomial p
  have hGate : Physical x (trialOrderedPhysicalGate x F j q r h a p T) :=
    (hJ.pow 2).add ((((hK.mul hU).mul hPoly).mul hU).mul hK)
  have hCompl := Physical.one.sub hGate
  have hMiddle := ((hT.smul bias).sub (hE₀.smul beta)).sub ((hA.mul hEν).mul hA)
  exact (hT.sub (((hCompl.mul hT).mul hCompl).smul gamma)).add
    ((hGate.mul hMiddle).mul hGate)

section Stage

variable (x : Realized c) (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {a : ℝ} (ha : 0 < a)
  {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18) (L : ℝ) (hL : 0 < L)
  (ps : List TrialRealTaylorTerm)

/-- These are the exact Wick and Gram inputs of each copy. The two Gram
weights are one and the reserve subtraction at the original frequency. -/
def StageInputs : Prop :=
  ∀ {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r), (q = 1 ∨ q = 2) →
    Physical x (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL
      (trialOrderedGuard a j) ps) ∧
    Physical x (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      (w := fun _ => 1) (W := 1) measurable_const (fun _ => abs_one.le)) ∧
    Physical x (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL
      (w := fun k => trialReserveWeight j b (omega c 1 k)) (W := b⁻¹)
      ((trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop))
      (fun k => (abs_of_nonneg (trialReserveWeight_bound hj hb hbj (omega c 1 k)).1).trans_le
        (trialReserveWeight_bound hj hb hbj (omega c 1 k)).2))

variable {r : ℝ} (hr : 1 ≤ r) (p H : ℝ[X])
  (hStage : StageInputs x F j hj ha hb hbj L hL ps)

include hStage in
private theorem trialOrderedGramCopy_physical {q : ℝ} (hq : 1 ≤ q) (hCopy : q = 1 ∨ q = 2) :
    Physical x (trialOrderedGramCopy x F j hj ha hr hb hbj p H L hL ps hq) := by
  obtain ⟨hWick, hOne, hReserve⟩ := hStage hq hr hCopy
  unfold trialOrderedGramCopy trialOrderedEnergyCopy
  apply Physical.smul
  apply trialOrderedPhysicalCopy_physical F j q r _ ha <;>
    apply Physical.smul
  · exact (hWick.polynomial p).smul _
  · exact hOne
  · exact hReserve

include hStage in
theorem trialOrderedGramSoft_physical :
    Physical x (trialOrderedGramSoft x F j hj ha hr hb hbj p H L hL ps) := by
  let hSine := trialOrderedRead_physical (x := x) F j 1 r (trialOrderedHeight b)
    (trialOrderedSineSymbol_measurable a) zero_le_one
  have hFirst := trialOrderedGramCopy_physical x F j hj ha hb hbj L hL ps hr p H hStage
    le_rfl (Or.inl rfl)
  have hSecond := trialOrderedGramCopy_physical x F j hj ha hb hbj L hL ps hr p H hStage
    (q := 2) (by norm_num) (Or.inr rfl)
  exact hFirst.add (((hSine.mul (hFirst.sub hSecond)).mul hSine).smul (1/7 : ℝ))

end Stage

section Shell

variable (x : Realized c) {M : RadialDelay.UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m)

theorem trialOrderedGramShell_physical (i : ℕ) {ζ : ℝ → ℝ} (hζ : Measurable ζ)
    {T : Op x.H} (hT : Physical x T) :
    Physical x (trialOrderedGramShell x hζ d A i T) := by
  have hSoft := trialSoftMultiplier_equivariant x d A.profiles A.a_pos A.carrierStart i
  have hSoft' : Physical x (trialSoftMultiplier x d A.profiles a A.carrierStart i) :=
    ⟨fun g => hSoft.2.1 _ (physicalRotationLorentz_rest g), hSoft.2.2.1, hSoft.2.2.2⟩
  have hExterior : Physical x (trialOrderedExterior x hζ d A i) :=
    hSoft'.mul (trialOrderedStrongGuard_physical a (scale i) hζ)
  exact ((hExterior.mul hT).mul hExterior).smul (scale i)

variable {C₀ b₀ ε : ℝ} (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm)
  {J : ℕ} (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18)
  (hL : ∀ j ≥ J, 0 < L j)
  (S : ∀ j : {j : ℕ // J ≤ j}, TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε
    (hJ.trans j.property) (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
  (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
    (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)
  (hStage : ∀ j : {j : ℕ // J ≤ j},
    StageInputs x A.profiles j (hJ.trans j.property) A.a_pos
      (hb j j.property) (hbj j j.property) (L j) (hL j j.property) (ps j))

include hStage in
theorem trialOrderedGramDyadic_physical (i : ℕ) :
    Physical x (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) := by
  unfold trialOrderedGramDyadic
  split_ifs with hi
  · let j : {k : ℕ // J ≤ k} := ⟨d.windows.stage (scale i), (hpay i hi).choose⟩
    let T := S j
    exact trialOrderedGramSoft_physical x A.profiles j (hJ.trans j.property) A.a_pos
      (hb j j.property) (hbj j j.property) (L j) (hL j j.property) (ps j)
      (T.onset_le.trans (hpay i hi).choose_spec) T.saturation T.slack (hStage j)
  · exact Physical.zero

variable (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))

include hStage in
/-- The literal Taylor rows used by rounding satisfy the three physical
symmetries uniformly over the finite lists, selected stages and dyads. -/
theorem trialOrderedGramRows_physical (i : ℕ) :
    Physical x (if m ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0) := by
  split_ifs
  · exact trialOrderedGramShell_physical x d A i (hζ i)
      (trialOrderedGramDyadic_physical x d A b L ps hJ hb hbj hL S hpay hStage i)
  · exact Physical.zero

include hStage in
/-- Apply the rounded symmetry theorem with the very same rows used by
the fitted witness. Its choices `ps = trialOrderedEinsteinTerms c` and
`ζ = trialOrderedExteriorTaper d.windows` are permitted instances. -/
theorem fittedCell_physical_of_orderedRows {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ)
    (G : TrialShellBounds x.F.energy
      (fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
        (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0)
      (c.mass*a) (24*ε/c.mass))
    (F : FixedRowHilbertSum x.H) (E : Spectral x.H Four)
    (hControls : TrialRoundedControls x d A V G F E)
    (hSpatial : ∀ B : Set Space3, MeasurableSet B →
      E.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B))
    (hOutside : ∀ D, MeasurableSet D → E.P D * (1 - A.active) = x.F.charge.P D * (1 - A.active))
    (j : ℕ) (hInside : F.row (V.blocks.block j) * (UpperClock.fittedCell E M j * A.active) =
      UpperClock.fittedCell E M j * A.active) :
    Physical x (UpperClock.fittedCell E M j) := by
  have hRows := trialOrderedGramRows_physical x d A b L ps hJ hb hbj hL S hpay hStage ζ hζ
  exact fittedCell_physical_symmetries d A V G F E hControls hSpatial hOutside j hInside
    (fun i => (hRows i).2.1) (fun i => (hRows i).2.2) (fun i => (hRows i).1)

end Shell

end FittedOrderedSymmetry
end QG.Scalar.Scattering
