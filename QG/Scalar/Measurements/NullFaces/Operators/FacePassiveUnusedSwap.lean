import QG.Scalar.Measurements.NullFaces.Operators.FaceExactUnusedSwap
import QG.Scalar.Integration.Operations.Admission

/-! The passive quarter-turn sign on the incoming auxiliary modes. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

private theorem faceModeWave_neg (u : ι → Amp) (s : Finset ι) (c : s → ℂ) :
    faceModeWave u s (-c) = -faceModeWave u s c := by
  simp only [faceModeWave, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

private theorem faceSelectedParity_exists (F : Fock H hbar) (hu : ∀ i, Amplitude (u i)) :
    ∃ U : Unitary (faceSelectedFock F u s) (faceSelectedFock F u s),
      ∀ c : s → ℂ, U (faceSelectedExp F u s c) = faceSelectedExp F u s (-c) := by
  let v := faceSelectedExp F u s
  let w (c : s → ℂ) := v (-c)
  have hRange : Set.range w = Set.range v := by
    ext x
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨-c,rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨-c, by simp [w]⟩
  have hTotal : Total w := (totalSpan _).mpr (hRange ▸ (totalSpan _).mp (faceSelectedExp_total F u s))
  apply totalEquiv (faceSelectedExp_total F u s) hTotal
  ext c d
  simp only [Matrix.gram_apply, w]
  change ⟪F.expVec (faceModeWave u s c), F.expVec (faceModeWave u s d)⟫_ℂ =
    ⟪F.expVec (faceModeWave u s (-c)), F.expVec (faceModeWave u s (-d))⟫_ℂ
  rw [faceFock_exp_pair F (faceModeWave_valid hu c) (faceModeWave_valid hu d),
    faceFock_exp_pair F (faceModeWave_valid hu (-c)) (faceModeWave_valid hu (-d)),
    faceModeWave_neg, faceModeWave_neg, ← ampLp_inner (faceModeWave_valid hu c)
      (faceModeWave_valid hu d), ← ampLp_inner (amplitude_neg (faceModeWave_valid hu c))
      (amplitude_neg (faceModeWave_valid hu d)), ampLp_neg (faceModeWave_valid hu c),
    ampLp_neg (faceModeWave_valid hu d), inner_neg_left, inner_neg_right, neg_neg]

/-- The number-parity phase of the selected oscillator modes. -/
def faceSelectedParity (F : Fock H hbar) (hu : ∀ i, Amplitude (u i)) :
    Unitary (faceSelectedFock F u s) (faceSelectedFock F u s) :=
  (faceSelectedParity_exists (s := s) F hu).choose

theorem faceSelectedParity_coherent (F : Fock H hbar) (hu : ∀ i, Amplitude (u i)) (c : s → ℂ) :
    faceSelectedParity F hu (faceSelectedExp F u s c) = faceSelectedExp F u s (-c) :=
  (faceSelectedParity_exists (s := s) F hu).choose_spec c

theorem faceSelectedParity_vacuum (F : Fock H hbar) (hu : ∀ i, Amplitude (u i)) :
    faceSelectedParity F hu (faceSelectedVacuum F u s) = faceSelectedVacuum F u s := by
  rw [faceSelectedVacuum, faceSelectedParity_coherent, neg_zero]

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)

/-- The quarter-turn sends the old selected mode into the auxiliary and the
incoming auxiliary mode into the selected system slot with a minus sign. -/
def facePassiveUnusedSwap : Unitary Y Y :=
  (splitUnitary J (LinearIsometryEquiv.refl ℂ H.E) (faceSelectedParity F hu)).trans
    (faceExactUnusedSwap F hu hOrtho J)

theorem facePassiveUnusedSwap_pair (a : (faceSelectedFock F u s).E)
    (r : (faceRemainderFock F u s).E) (b : (faceSelectedFock F u s).E) :
    facePassiveUnusedSwap F hu hOrtho J
        (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair a r) b) =
      J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedParity F hu b) r) a := by
  rw [facePassiveUnusedSwap, LinearIsometryEquiv.trans_apply, splitUnitary_pair]
  exact faceExactUnusedSwap_pair F hu hOrtho J a r (faceSelectedParity F hu b)

theorem facePassiveUnusedSwap_onVacuum (v : H.E) :
    facePassiveUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J v) =
      faceExactUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J v) := by
  change facePassiveUnusedSwap F hu hOrtho J (J.pair v (faceSelectedVacuum F u s)) = _
  rw [facePassiveUnusedSwap, LinearIsometryEquiv.trans_apply, splitUnitary_pair,
    faceSelectedParity_vacuum]
  rfl

theorem facePassiveUnusedSwap_vacuum :
    facePassiveUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J F.o) =
      faceAuxiliaryInput F J F.o :=
  (facePassiveUnusedSwap_onVacuum F hu hOrtho J F.o).trans (faceExactUnusedSwap_vacuum F hu hOrtho J)

theorem facePassiveUnusedSwap_transfer (v : H.E) :
    faceAuxiliaryNonvacuum F J (facePassiveUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J v)) =
      facePassiveUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J (faceFamilyOccupation F u s v)) := by
  simp only [facePassiveUnusedSwap_onVacuum, faceExactUnusedSwap_transfer]

end QG.Scalar.Laboratory
