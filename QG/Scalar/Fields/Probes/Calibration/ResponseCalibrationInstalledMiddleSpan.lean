import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleEndpointSpan

/-! The installed five-leg split for the original translated Hilbert basis representatives. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry QG.Scalar.Laboratory
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private middle_translate_dense from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandBasis

variable {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)

local notation "scales" =>
  responseCalibrationFiveScales (radius (Prod.fst (Prod.snd B))) (radius ∘ Prod.snd (Prod.snd B))
local notation "slots" => responseCalibrationInstalledSlots ε
local notation "outN" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "inN" => Fintype.card (TrialPositiveSlots ε) + 1

/-- A translated annular basis uses the same amplitude representatives as
the calibrated local column at anchor `b`, with the incoming translation at `-b`. -/
def installedPositionMiddleBasisAmp {I : Fin 5 → Type*}
    (basis : ∀ a, HilbertBasis (I a) ℂ (faceOneBodyBand (responseCalibrationBand (scales a))))
    (b : Space3) (a : Fin 5) (z : I a) : Amp :=
  responseCalibrationTranslate (-b) (frameRep (basis a z))

theorem installedPositionMiddleBasisAmp_valid {I : Fin 5 → Type*}
    (basis : ∀ a, HilbertBasis (I a) ℂ (faceOneBodyBand (responseCalibrationBand (scales a))))
    (b : Space3) (a : Fin 5) (z : I a) :
    Amplitude (installedPositionMiddleBasisAmp B basis b a z) :=
  responseCalibration_translate_valid (-b) (faceOneBodyBand_valid (basis a z))

private theorem installedPositionMiddleBasisAmp_pair {I : Fin 5 → Type*}
    [∀ a, DecidableEq (I a)]
    (basis : ∀ a, HilbertBasis (I a) ℂ (faceOneBodyBand (responseCalibrationBand (scales a))))
    (b : Space3) (a : Fin 5) (z w : I a) :
    pairAmp (installedPositionMiddleBasisAmp B basis b a z)
      (installedPositionMiddleBasisAmp B basis b a w) = if z = w then 1 else 0 := by
  rw [installedPositionMiddleBasisAmp, installedPositionMiddleBasisAmp, responseCalibration_translate_pair,
    ← ampLp_inner (faceOneBodyBand_valid (basis a z)) (faceOneBodyBand_valid (basis a w)),
    ampLp_faceOneBodyBand_rep, ampLp_faceOneBodyBand_rep]
  exact (orthonormal_iff_ite.mp (basis a).orthonormal) z w

/-- The installed endpoint has the required closed-span membership for
the exact outgoing and incoming slots and the translated band bases. -/
theorem installedPositionMiddleEndpoint_mem_translatedBandSpan {I : Fin 5 → Type*}
    (basis : ∀ a, HilbertBasis (I a) ℂ (faceOneBodyBand (responseCalibrationBand (scales a))))
    (b : Space3) {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E) :
    let P (t : Fin inN) := slots (.inr t)
    let Q (t : Fin outN) := slots (.inl t)
    let e := installedPositionMiddleBasisAmp B basis b
    let he := installedPositionMiddleBasisAmp_valid B basis b
    responseCalibration_middleSupportedEndpoint
        (count_raw_memLp (d := outN) (n := m) (S.valid (outN+m) y))
        (count_raw_memLp (d := inN) (n := m) (S.valid (inN+m) x))
        (responseCalibration_middleBandSupport_measurable scales slots) ∈
      (Submodule.span ℂ (range fun w : (∀ t, I (Q t)) × (∀ t, I (P t)) =>
        responseCalibrationWickKernel e he 1
          (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩))).topologicalClosure := by
  intro P Q e he
  exact responseCalibration_middleSupportedEndpoint_mem_bandSpan
    (S.valid (outN+m) y) (S.valid (inN+m) x) e he P Q scales slots
    (fun t a => responseCalibration_translate_support (-b) (basis (P t) a))
    (fun t a => responseCalibration_translate_support (-b) (basis (Q t) a))
    (fun t => middle_translate_dense (-b) (basis (P t)))
    (fun t => middle_translate_dense (-b) (basis (Q t)))

/-- The finite sum and whole difference series give the exact installed
form at any fixed stage and any finite choice of ordered indices. -/
theorem installedPositionMiddleForm_eq_translatedBand_finite_add_tail {I : Fin 5 → Type*}
    [∀ a, DecidableEq (I a)]
    (c : Constants) (L r : ℝ)
    (basis : ∀ a, HilbertBasis (I a) ℂ (faceOneBodyBand (responseCalibrationBand (scales a))))
    (b : Space3) {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E)
    (hL : 0 < L) (hr : r ≠ 0) (mark : Fin 5 → Option Bool)
    (R : Finset ((∀ t : Fin outN, I (slots (.inl t))) × (∀ t : Fin inN, I (slots (.inr t))))) :
    let P (t : Fin inN) := slots (.inr t)
    let Q (t : Fin outN) := slots (.inl t)
    let e := installedPositionMiddleBasisAmp B basis b
    let he := installedPositionMiddleBasisAmp_valid B basis b
    let v (w : (∀ t, I (Q t)) × (∀ t, I (P t))) := responseCalibrationWickKernel e he 1
      (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)
    let K := installedPositionMiddleLp c B L r ε hL hr mark b
    let coeff w := ⟪v w, K⟫_ℂ * (r : ℂ)^(inN+outN)
    let A := responseCalibrationIndexedWickTerm S e he P Q m r coeff x y
    installedPositionMiddleForm c B L r ε S m mark b x y =
      (∑ w ∈ R, A w) + ∑' w, (A w - Set.indicator (↑R) A w) := by
  intro P Q e he v K coeff A
  exact installedPositionMiddleForm_eq_band_finite_add_tail c B L r ε S m x y e he
    (installedPositionMiddleBasisAmp_pair B basis b) P Q hL hr mark b R
    (fun t a => responseCalibration_translate_support (-b) (basis (P t) a))
    (fun t a => responseCalibration_translate_support (-b) (basis (Q t) a))
    (installedPositionMiddleEndpoint_mem_translatedBandSpan B ε basis b S m x y)

end QG.Scalar.Scattering.ParticleCalibration
