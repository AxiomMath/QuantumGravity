import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.UpperClock.Operators.FieldOperatorLimits
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramJoint

/-! Field action through the actual ordered word, its dyadic shells and
the finite compression used in the rounded trial. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering

open QG.Canonical.CellRegion QG.Canonical.RadialDelay QG.Scalar.Fields
open private realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
open private trialSoftSymbol from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier
open private trialOrderedRead_borel from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedReads
open private trialOrderedLengthBound_nonneg from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft
open private trialOrderedHeight trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialOrderedExterior trialOrderedGuardWeight
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramShell

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {out : Bool}

private theorem FieldAction.smulReal {T : Op x.H}
    (hT : FieldAction out (fieldFamilies x) (fieldFamilies x) T) (r : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (r • T) :=
  hT.smul (r : ℂ)

private theorem FieldAction.polynomial {T : Op x.H}
    (hT : FieldAction out (fieldFamilies x) (fieldFamilies x) T) (p : ℝ[X]) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n b =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (hT.pow n).smulReal b

private theorem fieldTrialOrderedRead (F : Profiles) (j : ℕ) (q r h : ℝ)
    {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (trialOrderedRead x F j q r h f B) := by
  apply fieldFamilies_diagonal
  intro n
  refine ⟨fun k => trialSoftSymbol B (f ((trialOrderedMeasurement (c := c) F j q r h).value n k)),
    fun v => ?_⟩
  exact (trialOrderedMeasurement (c := c) F j q r h).spectral_bounded (realizedSectors x)
    (trialOrderedRead_borel hf hB) n v

private theorem fieldTrialOrderedPhysicalCopy (F : Profiles) (j : ℕ) (q r h : ℝ)
    {a : ℝ} (ha : 0 < a) (p : ℝ[X]) (bias gamma beta : ℝ)
    {T E₀ Eν : Op x.H}
    (hT : FieldAction out (fieldFamilies x) (fieldFamilies x) T)
    (hE₀ : FieldAction out (fieldFamilies x) (fieldFamilies x) E₀)
    (hEν : FieldAction out (fieldFamilies x) (fieldFamilies x) Eν) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedPhysicalCopy x F j q r h a p bias gamma beta T E₀ Eν) := by
  have hJ := fieldTrialOrderedRead (x := x) (out := out) F j q r h
    (trialOrderedSineSymbol_measurable a) zero_le_one
  have hK := fieldTrialOrderedRead (x := x) (out := out) F j q r h
    (trialOrderedCosineSymbol_measurable a) zero_le_one
  have hU := fieldTrialOrderedRead (x := x) (out := out) F j q r h
    (trialOrderedDefectSymbol_measurable a h) zero_le_one
  have hA := fieldTrialOrderedRead (x := x) (out := out) F j q r h
    (trialOrderedSubtractionSymbol_measurable a) zero_le_one
  have hLength := fieldTrialOrderedRead (x := x) (out := out) F j q r h
    (trialOrderedLengthSymbol_measurable a h) (trialOrderedLengthBound_nonneg h a ha)
  have hPoly := (hT.add hLength).polynomial p
  have hGate : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedPhysicalGate x F j q r h a p T) :=
    (hJ.pow 2).add ((((hK.mul hU).mul hPoly).mul hU).mul hK)
  have hCompl := (FieldAction.one out (fieldFamilies x)).sub hGate
  have hMiddle := ((hT.smulReal bias).sub (hE₀.smulReal beta)).sub ((hA.mul hEν).mul hA)
  exact (hT.sub (((hCompl.mul hT).mul hCompl).smulReal gamma)).add
    ((hGate.mul hMiddle).mul hGate)

/-- Field action of the physical Wick stages for all parameters in their definition. -/
def FieldTrialWickStageAction (x : Realized c) (out : Bool) : Prop :=
  ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {a : ℝ} (ha : 0 < a)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (L : ℝ) (hL : 0 < L)
    (β : ℝ) (ps : List TrialRealTaylorTerm),
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialStagePhysicalTaylorWick x F j hj ha hq hr L hL β ps)

/-- Field action of the physical weighted Gram stages for all parameters in their definition. -/
def FieldTrialGramStageAction (x : Realized c) (out : Bool) : Prop :=
  ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {a : ℝ} (ha : 0 < a)
    {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (L : ℝ) (hL : 0 < L)
    {w : Space3 → ℝ} {W : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ W),
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialStagePhysicalWeightedGram x F j hj ha hq hr L hL hw hwC)

section Stage

variable (hWick : FieldTrialWickStageAction x out) (hGram : FieldTrialGramStageAction x out)
  (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {a : ℝ} (ha : 0 < a) {r : ℝ} (hr : 1 ≤ r)
  {b : ℝ} (hb : 0 < b) (hbj : b ≤ (j : ℝ)^18)
  (p H : ℝ[X]) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)

include hWick hGram in
private theorem fieldTrialOrderedGramCopy {q : ℝ} (hq : 1 ≤ q) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedGramCopy x F j hj ha hr hb hbj p H L hL ps hq) := by
  unfold trialOrderedGramCopy trialOrderedEnergyCopy
  apply FieldAction.smulReal
  apply fieldTrialOrderedPhysicalCopy F j q r _ ha <;>
    apply FieldAction.smulReal
  · exact ((hWick F j hj ha hq hr L hL (trialOrderedGuard a j) ps).polynomial p).smulReal _
  · unfold trialOrderedOneGram
    exact hGram F j hj ha hq hr L hL _ _
  · unfold trialOrderedReserveGram
    exact hGram F j hj ha hq hr L hL _ _

include hWick hGram in
/-- Both ordered copies and their signed correction act on the field closure. -/
theorem fieldTrialOrderedGramSoft :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedGramSoft x F j hj ha hr hb hbj p H L hL ps) := by
  have hSine := fieldTrialOrderedRead (x := x) (out := out) F j 1 r (trialOrderedHeight b)
    (trialOrderedSineSymbol_measurable a) zero_le_one
  have hFirst := fieldTrialOrderedGramCopy hWick hGram F j hj ha hr hb hbj p H L hL ps
    (q := 1) le_rfl
  have hSecond := fieldTrialOrderedGramCopy hWick hGram F j hj ha hr hb hbj p H L hL ps
    (q := 2) (by norm_num)
  exact hFirst.add (((hSine.mul (hFirst.sub hSecond)).mul hSine).smulReal (1/7 : ℝ))

end Stage

section Shell

variable (x : Realized c) {M : UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m)

/-- Both measured exterior factors of the guarded shell are diagonal. -/
theorem fieldTrialOrderedGramShell (i : ℕ) {ζ : ℝ → ℝ} (hζ : Measurable ζ)
    {T : Op x.H} (hT : FieldAction out (fieldFamilies x) (fieldFamilies x) T) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (trialOrderedGramShell x hζ d A i T) := by
  have hSoft : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialSoftMultiplier x d A.profiles a A.carrierStart i) := by
    apply fieldFamilies_diagonal
    intro n
    exact ⟨fun k => (trialSoftMultiplierWeight c d.windows A.profiles a A.carrierStart i k : ℂ),
      trialSoftMultiplier_wave x d A.profiles A.a_pos A.carrierStart i n⟩
  have hGuard : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedStrongGuard x a (scale i) hζ) := by
    apply fieldFamilies_diagonal
    intro n
    exact ⟨fun k => (trialOrderedGuardWeight c a (scale i) ζ k : ℂ),
      trialOrderedStrongGuard_wave x a (scale i) hζ n⟩
  have hExterior : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedExterior x hζ d A i) := hSoft.mul hGuard
  exact ((hExterior.mul hT).mul hExterior).smulReal (scale i)

variable {C₀ b₀ ε : ℝ} (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm)
  {J : ℕ} (hJ : 3 ≤ J) (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18)
  (hL : ∀ j ≥ J, 0 < L j)
  (S : ∀ j : {j : ℕ // J ≤ j}, TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε
    (hJ.trans j.property) (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
  (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
    (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)

variable (hWick : FieldTrialWickStageAction x out) (hGram : FieldTrialGramStageAction x out)

include hWick hGram in
/-- The dyadic field action uses the polynomial data of the selected stage. -/
theorem fieldTrialOrderedGramDyadic (i : ℕ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) := by
  unfold trialOrderedGramDyadic
  split_ifs with hi
  · let j : {k : ℕ // J ≤ k} := ⟨d.windows.stage (scale i), (hpay i hi).choose⟩
    let T := S j
    exact fieldTrialOrderedGramSoft hWick hGram A.profiles j (hJ.trans j.property) A.a_pos
      (T.onset_le.trans (hpay i hi).choose_spec) (hb j j.property) (hbj j j.property)
      T.saturation T.slack (L j) (hL j j.property) (ps j)
  · intro u hu
    simpa only [zero_apply, ← Pi.zero_def] using (fieldClose out (fieldFamilies x)).zero_mem

variable (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))

include hWick hGram in
/-- These are the literal guarded shell operators used in the rounded trial. -/
theorem fieldTrialOrderedGramRows (i : ℕ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (if m ≤ i then trialOrderedGramShell x (hζ i) d A i
        (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0) := by
  split_ifs
  · exact fieldTrialOrderedGramShell x d A i (hζ i)
      (fieldTrialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay hWick hGram i)
  · intro u hu
    simpa only [zero_apply, ← Pi.zero_def] using (fieldClose out (fieldFamilies x)).zero_mem

include hWick hGram in
/-- The exact finite compression of the guarded ordered shells acts on the
field closure at every real energy cap. -/
theorem fieldTrialOrderedGramCompression
    (G : TrialShellBounds x.F.energy
      (fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
        (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0)
      (c.mass*a) (24*ε/c.mass)) (D : ℝ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (G.compression D) := by
  unfold TrialShellBounds.compression
  have hEnergy := fieldFamilies_energy x (measurableSet_Iic (a := D)) out
  apply FieldAction.sum
  intro i _
  exact (hEnergy.mul
    (fieldTrialOrderedGramRows x d A b L ps hJ hb hbj hL S hpay hWick hGram ζ hζ i)).mul hEnergy

end Shell

end QG.Scalar.Scattering
