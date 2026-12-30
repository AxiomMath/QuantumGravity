import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
import QG.Scalar.Laboratory.Paths.PathTensorSwap

/-! Exact selected-mode exchange with an independent auxiliary vacuum. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Records

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}

def faceSelectedVacuum (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) :
    (faceSelectedFock F u s).E :=
  faceSelectedExp F u s 0

theorem faceSelectedVacuum_norm (F : Fock H hbar) :
    ‖faceSelectedVacuum F u s‖ = 1 := by
  have h : ⟪faceSelectedVacuum F u s, faceSelectedVacuum F u s⟫_ℂ = 1 := by
    change ⟪F.expVec (faceModeWave u s 0), F.expVec (faceModeWave u s 0)⟫_ℂ = _
    rw [faceModeWave_zero]
    exact vacuum_unit F
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  have hSq := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hSq
  nlinarith [norm_nonneg (faceSelectedVacuum F u s)]

def faceSelectedNonvacuum (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) :
    Op (faceSelectedFock F u s) :=
  1 - InnerProductSpace.rankOne ℂ (faceSelectedVacuum F u s) (faceSelectedVacuum F u s)

theorem faceSelectedNonvacuum_projection (F : Fock H hbar) :
    IsStarProjection (faceSelectedNonvacuum F u s) :=
  (InnerProductSpace.isStarProjection_rankOne_self (faceSelectedVacuum_norm (u := u) (s := s) F)).one_sub

private theorem faceSelectedVacuum_read (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (c : s → ℂ) :
    (1 - faceSelectedNonvacuum F u s) (faceSelectedExp F u s c) = faceSelectedVacuum F u s := by
  simp only [faceSelectedNonvacuum, sub_sub_cancel, InnerProductSpace.rankOne_apply]
  have h : ⟪faceSelectedVacuum F u s, faceSelectedExp F u s c⟫_ℂ = 1 := by
    change ⟪F.expVec (faceModeWave u s 0), F.expVec (faceModeWave u s c)⟫_ℂ = 1
    rw [faceModeWave_zero, faceFock_exp_pair F zero_amplitude (faceModeWave_valid hu c)]
    simp [pairAmp]
  rw [h, one_smul]

private theorem faceSelectedNonvacuum_zero (F : Fock H hbar) :
    faceSelectedNonvacuum F u s (faceSelectedVacuum F u s) = 0 := by
  simp only [faceSelectedNonvacuum, sub_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, faceSelectedVacuum_norm F, one_pow,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one, one_smul, sub_self]

/-- Attach the selected oscillator vacuum on the independent auxiliary leg. -/
def faceAuxiliaryInput (F : Fock H hbar) (J : Split H (faceSelectedFock F u s) Y) : Iso H Y where
  toLinearMap := (pairWith J (faceSelectedVacuum F u s)).toLinearMap
  norm_map' v := by
    change ‖J.pair v (faceSelectedVacuum F u s)‖ = ‖v‖
    rw [pairNorm, faceSelectedVacuum_norm F, mul_one]

/-- The auxiliary event that at least one of the copied modes is occupied. -/
def faceAuxiliaryNonvacuum (F : Fock H hbar) (J : Split H (faceSelectedFock F u s) Y) : Op Y :=
  J.right.pull (faceSelectedNonvacuum F u s)

theorem faceAuxiliaryNonvacuum_projection (F : Fock H hbar)
    (J : Split H (faceSelectedFock F u s) Y) :
    IsStarProjection (faceAuxiliaryNonvacuum F J) := by
  let P := faceSelectedNonvacuum F u s
  have hP := faceSelectedNonvacuum_projection (u := u) (s := s) F
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · apply onTotal (pairTotal J)
    rintro ⟨x,y⟩
    have h : P (P y) = P y := DFunLike.congr_fun hP.isIdempotentElem.eq y
    simpa only [mul_apply_eq_comp, faceAuxiliaryNonvacuum, J.second] using
      congrArg (J.pair x) h
  · rw [faceAuxiliaryNonvacuum, ← pullAdjoint, hP.isSelfAdjoint.adjoint_eq]

theorem faceAuxiliaryInitiallyVacuum (F : Fock H hbar)
    (J : Split H (faceSelectedFock F u s) Y) (v : H.E) :
    faceAuxiliaryNonvacuum F J (faceAuxiliaryInput F J v) = 0 := by
  change J.right.pull (faceSelectedNonvacuum F u s) (J.pair v (faceSelectedVacuum F u s)) = 0
  rw [J.second, faceSelectedNonvacuum_zero F]
  exact (map_zero (pairWith (swapLegs J) v))

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

/-- The physical split obtained from the selected and complementary coherent waves. -/
def faceSelectedSplit : Split (faceSelectedFock F u s) (faceRemainderFock F u s) H :=
  (faceSelected_split_exists F s hu hOrtho).choose

theorem faceSelectedSplit_coherent (f : {f : Amp // Amplitude f}) :
    F.expVec f = (faceSelectedSplit (s := s) F hu hOrtho).pair
      (faceSelectedExp F u s fun i => pairAmp (u i) f) (faceRemainderExp F u s f) :=
  (faceSelected_split_exists F s hu hOrtho).choose_spec f

/-- The original occupation projection acts on the selected Fock factor alone. -/
theorem faceSelected_occupation :
    (faceSelectedSplit (s := s) F hu hOrtho).left.pull (faceSelectedNonvacuum F u s) =
      faceFamilyOccupation F u s := by
  let J := faceSelectedSplit (s := s) F hu hOrtho
  let P := faceSelectedNonvacuum F u s
  let N := faceFamilyOccupation F u s
  have hComplement : J.left.pull (1 - P) = 1 - N := by
    apply onTotal (faceFock_coherent_total F)
    intro f
    have h := faceSelectedSplit_coherent (s := s) F hu hOrtho f
    have hKeep := faceFamilyOccupation_keep_coherent F hu s hOrtho f.2
    change J.left.pull (1 - P) (F.expVec f) = (1 - N) (F.expVec f)
    rw [hKeep, h, J.first, faceSelectedVacuum_read F hu]
    let g := (f : Amp) - faceFamilyAmplitude u s f
    have hg := amplitude_sub f.2 (faceFamilyAmplitude_valid hu s f)
    have hGo (i : s) : pairAmp (u i) g = 0 :=
      faceFamilyAmplitude_remainder_orthogonal hu hOrtho f.2 i i.2
    have hP0 := faceFamilyAmplitude_zero_of_orthogonal (fun i hi => hGo ⟨i, hi⟩)
    have hSplit := faceSelectedSplit_coherent (s := s) F hu hOrtho ⟨g, hg⟩
    change F.expVec g = J.pair (faceSelectedExp F u s fun i => pairAmp (u i) g)
      (faceRemainderExp F u s ⟨g, hg⟩) at hSplit
    rw [show (fun i : s => pairAmp (u i) g) = 0 from funext hGo] at hSplit
    change J.pair (faceSelectedVacuum F u s) (faceRemainderExp F u s f) = F.expVec g
    rw [hSplit]
    congr 1
    apply Subtype.ext
    change F.expVec g = F.expVec (g - faceFamilyAmplitude u s g)
    rw [hP0, sub_zero]
  have h := congrArg (fun T : Op H => 1 - T) hComplement
  simpa only [map_sub, Channel.total, sub_sub_cancel, J, P, N] using h

variable (J : Split H (faceSelectedFock F u s) Y)

/-- Exchange the selected oscillator factor with the independent identical copy. -/
def faceExactUnusedSwap : Unitary Y Y :=
  pathTensorSwap (faceSelectedSplit (s := s) F hu hOrtho) J

theorem faceExactUnusedSwap_pair (a : (faceSelectedFock F u s).E)
    (r : (faceRemainderFock F u s).E) (b : (faceSelectedFock F u s).E) :
    faceExactUnusedSwap F hu hOrtho J
        (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair a r) b) =
      J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair b r) a :=
  pathTensorSwap_pair _ J a r b

/-- The exact swap fixes the physical vacuum with its fresh auxiliary vacuum. -/
theorem faceExactUnusedSwap_vacuum :
    faceExactUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J F.o) =
      faceAuxiliaryInput F J F.o := by
  have h := faceSelectedSplit_coherent (s := s) F hu hOrtho ⟨0, zero_amplitude⟩
  have hCoeff : (fun i : s => pairAmp (u i) 0) = 0 := by
    funext i
    simp [pairAmp]
  change F.o = (faceSelectedSplit (s := s) F hu hOrtho).pair
    (faceSelectedExp F u s fun i => pairAmp (u i) 0)
    (faceRemainderExp F u s ⟨0, zero_amplitude⟩) at h
  rw [hCoeff] at h
  change faceExactUnusedSwap F hu hOrtho J (J.pair F.o (faceSelectedVacuum F u s)) =
    J.pair F.o (faceSelectedVacuum F u s)
  rw [h]
  exact faceExactUnusedSwap_pair F hu hOrtho J _ _ _

/-- The output auxiliary nonvacuum event is exactly the physical unused
occupation event transported by the swap, for arbitrary incident vectors. -/
theorem faceExactUnusedSwap_transfer (v : H.E) :
    faceAuxiliaryNonvacuum F J (faceExactUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J v)) =
      faceExactUnusedSwap F hu hOrtho J (faceAuxiliaryInput F J (faceFamilyOccupation F u s v)) := by
  let D := faceSelectedSplit (s := s) F hu hOrtho
  let U := faceExactUnusedSwap F hu hOrtho J
  let P := faceSelectedNonvacuum F u s
  have hInter : (faceAuxiliaryNonvacuum F J).comp U.toLinearIsometry.toContinuousLinearMap =
      U.toLinearIsometry.toContinuousLinearMap.comp (J.left.pull (D.left.pull P)) := by
    apply onTotal (pathTripleTotal D J)
    rintro ⟨a,r,b⟩
    change J.right.pull P (U (J.pair (D.pair a r) b)) =
      U (J.left.pull (D.left.pull P) (J.pair (D.pair a r) b))
    rw [J.first, D.first]
    simp only [U, D, faceExactUnusedSwap_pair, J.second]
  have h := DFunLike.congr_fun hInter (faceAuxiliaryInput F J v)
  change faceAuxiliaryNonvacuum F J (U (faceAuxiliaryInput F J v)) =
    U (J.left.pull (D.left.pull P) (J.pair v (faceSelectedVacuum F u s))) at h
  rw [J.first, faceSelected_occupation F hu hOrtho] at h
  exact h

end QG.Scalar.Laboratory
