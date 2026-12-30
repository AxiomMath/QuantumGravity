import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleClosedSpan
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandSupport

/-! Split the exact physical form at a finite set of screened product coordinates. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private wickMiddleFunctional from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickExpansion

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)

/-- The finite term and the complete difference series sum to the installed
form when the localized physical endpoint pairing belongs to the closed
span of the measured product probes. The coefficients here are the exact
Cartesian coordinates, before any estimate or re-expression. -/
theorem installedPositionMiddleForm_eq_finite_add_tail {J : Type*} {I : J → Type*}
    [∀ a, DecidableEq (I a)]
    {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E)
    (e : ∀ a, I a → Amp) (he : ∀ a z, Amplitude (e a z))
    (ho : ∀ a z w, pairAmp (e a z) (e a w) = if z = w then 1 else 0)
    (P : Fin (i+1) → J) (Q : Fin (o+1) → J)
    (hL : 0 < L) (hr : r ≠ 0) (mark : Fin 5 → Option Bool) (b : Space3)
    {W : Set (Modes (o+1) × Modes (i+1))} (hW : MeasurableSet W)
    (R : Finset ((∀ t, I (Q t)) × (∀ t, I (P t)))) :
    let v (w : (∀ t, I (Q t)) × (∀ t, I (P t))) := responseCalibrationWickKernel e he 1
      (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)
    let K := installedPositionMiddleLp c B L r ε hL hr mark b
    let U := (Submodule.span ℂ (range v)).topologicalClosure
    (∀ w, ∀ᵐ z ∂(dm (o+1)).prod (dm (i+1)), z ∉ W → (v w) z = 0) →
    (∀ᵐ z ∂(dm (o+1)).prod (dm (i+1)), z ∉ W → K z = 0) →
    responseCalibration_middleSupportedEndpoint
      (count_raw_memLp (d := o+1) (n := m) (S.valid (o+1+m) y))
      (count_raw_memLp (d := i+1) (n := m) (S.valid (i+1+m) x)) hW ∈ U →
    let coeff w := ⟪v w, K⟫_ℂ * (r : ℂ)^((i+1)+(o+1))
    let A := responseCalibrationIndexedWickTerm S e he P Q m r coeff x y
    installedPositionMiddleForm c B L r ε S m mark b x y =
      (∑ w ∈ R, A w) + ∑' w, (A w - Set.indicator (↑R) A w) := by
  classical
  intro v K U hSupport hK hU coeff A
  let basis := responseCalibration_middleBasisInSpan (v := v)
    (responseCalibration_wickKernel_orthonormal e he ho P Q)
  have hb (w : (∀ t, I (Q t)) × (∀ t, I (P t))) :
      (basis w : Lp ℂ 2 ((dm (o+1)).prod (dm (i+1)))) = v w :=
    responseCalibration_middleBasisInSpan_apply _ w
  have h := responseCalibration_wickMiddleFunctional_hasSum_supported e he S m x y r hr P Q hW
    basis hb (fun w => by rw [hb]; exact hSupport w) hU hK
  simp only [hb] at h
  have hEq : wickMiddleFunctional S m x y K = installedPositionMiddleForm c B L r ε S m mark b x y :=
    responseCalibration_wickMiddleFunctional_apply S m x y
      (installedPositionMiddleKernel_memLp c B L r ε hL hr mark b)
  rw [← hEq]
  have hSplit := responseCalibration_middle_sum_split R (a := A) (a₀ := Set.indicator (↑R) A) h
    (fun w hw => indicator_of_notMem hw A)
  refine hSplit.trans ?_
  congr 1
  exact Finset.sum_congr rfl fun w hw => indicator_of_mem hw A

/-- The support hypotheses of the coefficient split follow from the
literal installed slot map and the individual mode supports. -/
theorem installedPositionMiddleForm_eq_band_finite_add_tail {J : Type*} {I : J → Type*}
    [∀ a, DecidableEq (I a)]
    {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E)
    (e : ∀ a, I a → Amp) (he : ∀ a z, Amplitude (e a z))
    (ho : ∀ a z w, pairAmp (e a z) (e a w) = if z = w then 1 else 0)
    (P : Fin (i+1) → J) (Q : Fin (o+1) → J)
    (hL : 0 < L) (hr : r ≠ 0) (mark : Fin 5 → Option Bool) (b : Space3)
    (R : Finset ((∀ t, I (Q t)) × (∀ t, I (P t)))) :
    let ω := responseCalibrationInstalledSlots ε
    let s := responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2)
    let v (w : (∀ t, I (Q t)) × (∀ t, I (P t))) := responseCalibrationWickKernel e he 1
      (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)
    let K := installedPositionMiddleLp c B L r ε hL hr mark b
    let U := (Submodule.span ℂ (range v)).topologicalClosure
    (∀ t a, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s (ω (.inr t))) → e (P t) a q = 0) →
    (∀ t a, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s (ω (.inl t))) → e (Q t) a q = 0) →
    responseCalibration_middleSupportedEndpoint
      (count_raw_memLp (d := o+1) (n := m) (S.valid (o+1+m) y))
      (count_raw_memLp (d := i+1) (n := m) (S.valid (i+1+m) x))
      (responseCalibration_middleBandSupport_measurable s ω) ∈ U →
    let coeff w := ⟪v w, K⟫_ℂ * (r : ℂ)^((i+1)+(o+1))
    let A := responseCalibrationIndexedWickTerm S e he P Q m r coeff x y
    installedPositionMiddleForm c B L r ε S m mark b x y =
      (∑ w ∈ R, A w) + ∑' w, (A w - Set.indicator (↑R) A w) := by
  intro ω s v K U hP hQ hU
  exact installedPositionMiddleForm_eq_finite_add_tail c B L r ε S m x y e he ho P Q
    hL hr mark b (responseCalibration_middleBandSupport_measurable s ω) R
    (fun w => responseCalibration_wickKernel_supported e he _ _ s ω
      (fun t => hP t (w.2 t)) (fun t => hQ t (w.1 t)))
    (installedPositionMiddleLp_supported c B L r ε hL hr mark b) hU

end QG.Scalar.Scattering.ParticleCalibration
