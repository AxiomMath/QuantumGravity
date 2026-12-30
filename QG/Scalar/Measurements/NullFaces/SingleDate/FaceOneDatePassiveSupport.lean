import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveProfile
import QG.Scalar.Measurements.NullFaces.Operators.FaceAuxiliaryOccupation
import QG.Scalar.Measurements.NullFaces.Operators.FaceOccupationCut
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDomination
import QG.Witness.Processing

/-! The actual pre-shear passive marginal reads one on its occupation span
when the original, nonzero dyad preserves the two shell guards. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Scalar.Binding

private def finiteBasisIso {A I : Type} [Fintype A] {K : Hilbert}
    (b : HilbertBasis I ℂ K.E) (f : A ↪ I) : Iso (Register A) K := by
  let d := EuclideanSpace.basisFun A ℂ
  let V := d.toBasis.constr ℂ (b ∘ f)
  refine V.isometryOfOrthonormal (v := d.toBasis) (by simp) ?_
  have he : V ∘ d.toBasis = b ∘ f := funext fun i => d.toBasis.constr_basis ℂ _ i
  rw [he]
  exact b.orthonormal.comp f f.injective

private theorem finiteBasisIso_ket {A I : Type} [Fintype A] {K : Hilbert}
    (b : HilbertBasis I ℂ K.E) (f : A ↪ I) (i : A) :
    finiteBasisIso b f (ket i) = b (f i) := by
  change ((EuclideanSpace.basisFun A ℂ).toBasis.constr ℂ (b ∘ f)) (ket i) = _
  simpa only [OrthonormalBasis.coe_toBasis, ket, Function.comp_apply] using
    (EuclideanSpace.basisFun A ℂ).toBasis.constr_basis ℂ (b ∘ f) i

private theorem finiteBasisIso_fixed {A I : Type} [Fintype A] {K : Hilbert}
    (b : HilbertBasis I ℂ K.E) (f : A ↪ I) (v : K.E)
    (hv : ∀ i, i ∉ Set.range f → b.repr v i = 0) :
    projector (finiteBasisIso b f) v = v := by
  let V := finiteBasisIso b f
  let J := (Finset.univ : Finset A).map f
  have hf (i : I) (hi : i ∉ J) : b.repr v i • b i = 0 := by
    rw [hv i (fun ⟨j, hj⟩ => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩)), zero_smul]
  have hs : (∑ i ∈ J, b.repr v i • b i) = v :=
    (hasSum_sum_of_ne_finset_zero hf).unique (b.hasSum_repr v)
  rw [Finset.sum_map] at hs
  have hr : v = V (∑ i : A, b.repr v (f i) • ket i) := by
    calc
      v = ∑ i : A, b.repr v (f i) • b (f i) := hs.symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        change _ = b.repr v (f i) • finiteBasisIso b f (ket i)
        rw [finiteBasisIso_ket (K := K)]
  rw [hr]
  change V (V.toContinuousLinearMap.adjoint (V _)) = V _
  rw [adjointIso V]

variable {F₀ H Y R L : Hilbert} {hbar : ℝ} {ι : Type}
  {u : ι → Amp} {s : Finset ι} {N : ℕ} {Mode : Fin N → Type} [∀ j, Fintype (Mode j)]

private abbrev passiveLabels (e : (Σ j, Mode j) ≃ s) :
    ((Σ j, Mode j) → ℕ) ≃ (s → ℕ) :=
  e.arrowCongr (Equiv.refl ℕ)

private def passiveLabelsEmbedding (e : (Σ j, Mode j) ≃ s) (S : Finset ((Σ j, Mode j) → ℕ)) :
    ↥S ↪ (s → ℕ) :=
  ⟨fun a => passiveLabels e a.val, fun _ _ h => Subtype.ext ((passiveLabels e).injective h)⟩

/-- The counted span is embedded using the actual selected occupation basis. -/
def oneDatePassiveSupportIso (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (e : (Σ j, Mode j) ≃ s) (price : (Σ j, Mode j) → ℝ)
    (cU cD B t : ℝ) (good : Bool) :
    Iso (Register ↥(oneDatePassiveSupport price cU cD B t good)) (faceSelectedFock F u s) :=
  finiteBasisIso (faceAuxiliaryOccupationBasis F hu hOrtho)
    (passiveLabelsEmbedding e (oneDatePassiveSupport price cU cD B t good))

private theorem passiveOccupationPrice_relabel (e : (Σ j, Mode j) ≃ s)
    (price : (Σ j, Mode j) → ℝ) (a : s → ℕ) :
    occupationPrice price ((passiveLabels e).symm a) =
      faceAuxiliaryOccupationEnergy (price ∘ e.symm) a := by
  symm
  rw [faceAuxiliaryOccupationEnergy, occupationPrice, ← e.sum_comp]
  simp [passiveLabels]

def oneDatePassiveExceptionalPrice (e : (Σ j, Mode j) ≃ s) (D : ℝ) (i : s) : ℝ :=
  if D < (2 : ℝ) ^ ((e.symm i).1 : ℕ) then 1 else 0

private theorem passiveOccupationExceptions_relabel (e : (Σ j, Mode j) ≃ s)
    (D : ℝ) (a : s → ℕ) :
    (↑(∑ i : Σ j, Mode j, if D < (2 : ℝ) ^ (i.1 : ℕ)
      then ((passiveLabels e).symm a) i else 0) : ℝ) =
      faceAuxiliaryOccupationEnergy (oneDatePassiveExceptionalPrice e D) a := by
  rw [faceAuxiliaryOccupationEnergy, ← e.sum_comp, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [oneDatePassiveExceptionalPrice, Equiv.symm_apply_apply]
  split_ifs <;> simp [passiveLabels]

private theorem passiveSupport_of_rightCuts (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (e : (Σ j, Mode j) ≃ s)
    (price : (Σ j, Mode j) → ℝ) (hprice : ∀ i, 0 < price i)
    (cU cD B t : ℝ) (good : Bool)
    (P Q : Spectrum (faceSelectedFock F u s))
    (hP : ∀ a c, P.bounded (wave a) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates (price ∘ e.symm) a c))
    (hQ : ∀ a c, Q.bounded (wave a) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates
        (oneDatePassiveExceptionalPrice e (oneDatePassiveCheapCutoff cD B t)) a c))
    (v : Y.E) (hv : J.right.pull (P.P (Iic (oneDatePassiveCeiling cU B t good))) v = v)
    (hq : good ∧ oneDateCrossover B < t → J.right.pull (Q.P (Iic 32)) v = v) :
    J.right.pull (projector (oneDatePassiveSupportIso F hu hOrtho e price cU cD B t good)) v = v := by
  let U := oneDatePassiveCeiling cU B t good
  let D := oneDatePassiveCheapCutoff cD B t
  let S := oneDatePassiveSupport price cU cD B t good
  let V := oneDatePassiveSupportIso F hu hOrtho e price cU cD B t good
  let b := faceAuxiliaryOccupationBasis (s := s) F hu hOrtho
  let f := passiveLabelsEmbedding e S
  let AP := P.P (Iic U)
  let AQ := if good ∧ oneDateCrossover B < t then Q.P (Iic 32) else (1 : Op _)
  have hAQ : J.right.pull AQ v = v := by
    dsimp [AQ]
    split_ifs with hg
    · exact hq hg
    · rw [J.right.total, one_apply_eq_self]
  have hPfix (x : (faceSelectedFock F u s).E) :
      projector V (AP (AQ x)) = AP (AQ x) := by
    change projector (finiteBasisIso b f) _ = _
    apply finiteBasisIso_fixed
    intro a ha
    have hn : (passiveLabels e).symm a ∉ S := by
      intro hm
      apply ha
      refine ⟨⟨(passiveLabels e).symm a, hm⟩, ?_⟩
      exact (passiveLabels e).apply_symm_apply a
    have hAP := faceAuxiliaryOccupation_cut F hu hOrtho P hP
      (E := Iic U) measurableSet_Iic (AQ x) a
    change b.repr (AP (AQ x)) a =
      (if faceAuxiliaryOccupationEnergy (price ∘ e.symm) a ≤ U then b.repr (AQ x) a else 0)
      at hAP
    rw [hAP, ← passiveOccupationPrice_relabel]
    split_ifs with hU
    · by_cases hg : good ∧ oneDateCrossover B < t
      · have hQ' := faceAuxiliaryOccupation_cut F hu hOrtho Q hQ
          (E := Iic 32) measurableSet_Iic x a
        change b.repr (Q.P (Iic 32) x) a =
          (if faceAuxiliaryOccupationEnergy (oneDatePassiveExceptionalPrice e D) a ≤ 32 then
            b.repr x a else 0) at hQ'
        rw [show AQ = Q.P (Iic 32) by simp [AQ, hg], hQ', ← passiveOccupationExceptions_relabel]
        apply ite_eq_right
        intro hE
        apply hn
        change (passiveLabels e).symm a ∈
          (if good ∧ oneDateCrossover B < t then oneDatePassiveOccupations price U D 32
            else affordableOccupations price U)
        rw [ite_eq_left hg, mem_oneDatePassiveOccupations hprice]
        exact ⟨hU, by exact_mod_cast hE⟩
      · exfalso
        apply hn
        change (passiveLabels e).symm a ∈
          (if good ∧ oneDateCrossover B < t then oneDatePassiveOccupations price U D 32
            else affordableOccupations price U)
        rw [ite_eq_right hg, mem_affordableOccupations hprice]
        exact hU
    · rfl
  have hEq : J.right.pull (AP * AQ) = J.right.pull AP * J.right.pull AQ := by
    apply onTotal (pairTotal J)
    rintro ⟨x, y⟩
    simp only [J.second, mul_apply_eq_comp]
  apply faceSplit_right_fixed J (AP * AQ) (projector V)
  · exact hPfix
  · rw [hEq, mul_apply_eq_comp, hAQ]
    exact hv

/-- A measurable guard on the original momentum shell implies an additive
one-body upper cut whenever it implies the corresponding pointwise sum. -/
theorem oneDateShellCut_step_fixed {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Fock H hbar) (A : ShellObservable X) {E : Set X} (hE : MeasurableSet E)
    {a : Space3 → ℝ} (ha : Measurable a) (W : ℝ)
    (h : ∀ n (k : Shell n), A.value n k ∈ E → (∑ i, a (k i)) ≤ W) (v : H.E) :
    (faceStepEnergy F ha).P (Iic W) ((A.spectral (faceFockSectors F)).P E v) =
      (A.spectral (faceFockSectors F)).P E v := by
  let y := (A.spectral (faceFockSectors F)).P E v
  apply (faceFockSectors F).ext
  intro n
  filter_upwards [A.spectral_event (faceFockSectors F) E hE n v,
    (faceStepEnergyShell a ha).spectral_event (faceFockSectors F) (Iic W) measurableSet_Iic n y]
    with k hv hy
  change F.wave n y k = (if A.value n k ∈ E then F.wave n v k else 0) at hv
  change F.wave n ((faceStepEnergy F ha).P (Iic W) y) k =
    (if (∑ i, a (k i)) ≤ W then F.wave n y k else 0) at hy
  change F.wave n ((faceStepEnergy F ha).P (Iic W) y) k = F.wave n y k
  rw [hy]
  by_cases hk : A.value n k ∈ E
  · rw [ite_eq_left (h n k hk)]
  · rw [hv, ite_eq_right hk, ite_self]

/-- Exact phase covariance transports an original spectral guard through the
fixed isometric enlargement. The range of the enlargement may be proper. -/
theorem oneDateSpectralCut_lift_fixed (E : Iso F₀ H) (A : Spectrum F₀) (B : Spectrum H)
    (hPhase : ∀ q v, B.bounded (wave q) (E v) = E (A.bounded (wave q) v))
    {S : Set ℝ} (hS : MeasurableSet S) (v : F₀.E) (hv : A.P S v = v) :
    B.P S (E v) = E v := by
  have hLaw : B.law (E v) = A.law v := by
    let := A.finite v
    let := B.finite (E v)
    apply Measure.ext_of_charFun
    ext q
    rw [← waveChar, ← waveChar, ← boundedDiag B (waveBB q), ← boundedDiag A (waveBB q),
      hPhase, E.inner_map_map]
  apply projectionFixed B hS
  rw [hLaw]
  exact (faceProjection_fixed_ae A hS v).mp hv

/-- After the exact copied physical cut, weakening a one-body multiplier
preserves its ceiling on every occupied shell. -/
theorem oneDateStepCut_mono (F : Fock H hbar) {a b : Space3 → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hab : ∀ k, a k ≤ b k)
    (W : ℝ) (v : H.E) (hv : (faceStepEnergy F hb).P (Iic W) v = v) :
    (faceStepEnergy F ha).P (Iic W) v = v := by
  have h := oneDateShellCut_step_fixed F (faceStepEnergyShell b hb) measurableSet_Iic ha W
    (fun n k hk => (Finset.sum_le_sum fun i _ => hab (k i)).trans
      (show (∑ i : Fin n, b (k i)) ≤ W from hk)) v
  change (faceStepEnergy F ha).P (Iic W) ((faceStepEnergy F hb).P (Iic W) v) =
    (faceStepEnergy F hb).P (Iic W) v at h
  rwa [hv] at h

open private faceStepEnergy_vacuumLaw from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic
open private faceStepEnergy_splitPhase faceStepCoordinates_passiveLeft
  faceStepCoordinates_passiveRight from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut
open private faceCoherent_total faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

private theorem passiveStep_rightCut (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y)
    {a : Space3 → ℝ} (ha : Measurable a) (ha₀ : ∀ k, 0 ≤ a k) (w : s → ℝ)
    (hw : ∀ i : s, ∀ᵐ k ∂volume, a k ≠ w i → u i k = 0) :
    ∃ P : Spectrum (faceSelectedFock F u s),
      (∀ q c, P.bounded (wave q) (faceSelectedExp F u s c) =
        faceSelectedExp F u s (faceStepCoordinates w q c)) ∧
      ∀ θ W (v : H.E), (faceStepEnergy F ha).P (Iic W) v = v →
        let z := facePassivePath F hu hOrtho J θ (faceAuxiliaryInput F J v)
        J.right.pull (P.P (Iic W)) z = z := by
  let A := faceStepEnergy F ha
  obtain ⟨P, hP, hPtime⟩ := faceSelectedStepSpectrum_exists F hu hOrtho ha hw
  obtain ⟨C, hC, htime⟩ := faceCombinedEnergy_exists J A P
  have hPchar (q : ℝ) (c : s → ℂ) :
      P.bounded (wave q) (faceSelectedExp F u s c) =
        faceSelectedExp F u s (faceStepCoordinates w q c) := by
    rw [← hPtime, faceSelectedStepUnitary_exp]
  have hcomm (θ : ℝ) (E : Set ℝ) (hE : MeasurableSet E) (v : Y.E) :
      C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v) := by
    apply faceEnergy_commute_of_character C (facePassivePath F hu hOrtho J θ) _ hE v
    intro q
    let U := facePassivePath F hu hOrtho J θ
    let D := faceSelectedSplit (s := s) F hu hOrtho
    let T := C.bounded (wave q)
    have hR : Total (faceRemainderExp F u s) := faceCoherent_total _
    have hTotal := faceSwap_pairTotal J (faceSwap_pairTotal D (faceSelectedExp_total F u s) hR)
      (faceSelectedExp_total F u s)
    have he : T.comp U.toLinearIsometry.toContinuousLinearMap =
        U.toLinearIsometry.toContinuousLinearMap.comp T := by
      apply onTotal hTotal
      rintro ⟨⟨c,g⟩,b⟩
      change C.bounded (wave q) (facePassivePath F hu hOrtho J θ
        (J.pair (D.pair (faceSelectedExp F u s c) (faceRemainderExp F u s g))
          (faceSelectedExp F u s b))) =
        facePassivePath F hu hOrtho J θ (C.bounded (wave q)
          (J.pair (D.pair (faceSelectedExp F u s c) (faceRemainderExp F u s g))
            (faceSelectedExp F u s b)))
      simp only [D, facePassivePath_pair, htime, hPchar, A, faceStepEnergy_splitPhase F hu hOrtho ha hw,
        faceStepCoordinates_passiveLeft, faceStepCoordinates_passiveRight]
    exact DFunLike.congr_fun he
  have hvac : P.law (faceSelectedVacuum F u s) = Measure.dirac 0 := by
    rw [faceSelectedVacuum, hP, faceModeWave_zero]
    exact faceStepEnergy_vacuumLaw F ha
  refine ⟨P, hPchar, fun θ W v hv => ?_⟩
  let z := faceAuxiliaryInput F J v
  have h₁ : J.left.pull (A.P (Iic W)) z = z := by
    change J.left.pull (A.P (Iic W)) (J.pair v (faceSelectedVacuum F u s)) = _
    have hv' : A.P (Iic W) v = v := hv
    rw [J.first, hv']
    rfl
  have hvacCut : P.P (Iic 0) (faceSelectedVacuum F u s) = faceSelectedVacuum F u s := by
    apply projectionFixed P measurableSet_Iic
    rw [hvac]
    simp
  have h₂ : J.right.pull (P.P (Iic 0)) z = z := by
    change J.right.pull (P.P (Iic 0)) (J.pair v (faceSelectedVacuum F u s)) = _
    rw [J.second, hvacCut]
    rfl
  have h₃ : C.P (Iic W) z = z := faceCombined_cut_of_factors J A P C hC measurableSet_Iic
    measurableSet_Iic measurableSet_Iic (fun x hx y hy => by
      change x ≤ W at hx
      change y ≤ 0 at hy
      exact (add_le_add hx hy).trans_eq (add_zero _)) z h₁ h₂
  apply faceCombined_cut_right J A P C hC (faceStepLaw_nonneg F ha ha₀) W
  rw [hcomm θ _ measurableSet_Iic, h₃]

/-- The ordinary passive output on the supplied copy of the selected modes,
from the original field through its fixed passive enlargement and vacuum. -/
def oneDatePassiveFieldChannel (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (E : Iso F₀ H) (θ : ℝ) :
    Channel F₀ (faceSelectedFock F u s) :=
  process J.right ((facePassivePath F hu hOrtho J θ).toLinearIsometry.comp
    ((faceAuxiliaryInput F J).comp E))

/-- The same passive channel applied to the field leg of the original joint
dyad, with the arbitrary reference and other idles traced out. -/
def oneDatePassiveJointChannel (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (E : Iso F₀ H) (θ : ℝ)
    (X : Split F₀ R L) : Channel L (faceSelectedFock F u s) :=
  let P := oneDatePassiveFieldChannel F hu hOrtho J E θ
  ⟨feed X.left P.toOperation, by
    change X.left.pull (P.pull 1) = 1
    rw [P.total, X.left.total]⟩

/-- Fixing both physical shell cuts fixes the exact occupation projection on
the passive output, prior to the shear. The exception cut is used only in the
upper good profile. -/
theorem oneDatePassiveSupport_vector (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (e : (Σ j, Mode j) ≃ s)
    (price : (Σ j, Mode j) → ℝ) (hprice : ∀ i, 0 < price i) (cU cD B t : ℝ) (good : Bool)
    {a q : Space3 → ℝ} (ha : Measurable a) (hq : Measurable q)
    (ha₀ : ∀ k, 0 ≤ a k) (hq₀ : ∀ k, 0 ≤ q k)
    (haMode : ∀ i : s, ∀ᵐ k ∂volume, a k ≠ price (e.symm i) → u i k = 0)
    (hqMode : ∀ i : s, ∀ᵐ k ∂volume,
      q k ≠ oneDatePassiveExceptionalPrice e (oneDatePassiveCheapCutoff cD B t) i → u i k = 0)
    (v : H.E) (θ : ℝ)
    (hv : (faceStepEnergy F ha).P (Iic (oneDatePassiveCeiling cU B t good)) v = v)
    (hgood : good ∧ oneDateCrossover B < t → (faceStepEnergy F hq).P (Iic 32) v = v) :
    let z := facePassivePath F hu hOrtho J θ (faceAuxiliaryInput F J v)
    J.right.pull (projector (oneDatePassiveSupportIso F hu hOrtho e price cU cD B t good)) z = z := by
  obtain ⟨P, hP, hPcut⟩ := passiveStep_rightCut F hu hOrtho J ha ha₀ (price ∘ e.symm) haMode
  obtain ⟨Q, hQ, hQcut⟩ := passiveStep_rightCut F hu hOrtho J hq hq₀
    (oneDatePassiveExceptionalPrice e (oneDatePassiveCheapCutoff cD B t)) hqMode
  exact passiveSupport_of_rightCuts F hu hOrtho J e price hprice cU cD B t good P Q hP hQ _
    (hPcut θ _ v hv) (fun hg => hQcut θ _ v (hgood hg))

/-- Read the exact support on the original positive-mass dyad. The shell
transport premises test the original dyad projection on every input column
after the supplied physical passive enlargement. The normalization uses the
same field marginal and dyad mass as the one-date flag consumer. -/
theorem oneDatePassiveSupport_positiveDyad (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y) (E : Iso F₀ H) (θ : ℝ)
    (X : Split F₀ R L) (e : (Σ j, Mode j) ≃ s) (price : (Σ j, Mode j) → ℝ)
    (hprice : ∀ i, 0 < price i) (cU cD B t : ℝ) (good : Bool)
    {a q : Space3 → ℝ} (ha : Measurable a) (hq : Measurable q)
    (ha₀ : ∀ k, 0 ≤ a k) (hq₀ : ∀ k, 0 ≤ q k)
    (haMode : ∀ i : s, ∀ᵐ k ∂volume, a k ≠ price (e.symm i) → u i k = 0)
    (hqMode : ∀ i : s, ∀ᵐ k ∂volume,
      q k ≠ oneDatePassiveExceptionalPrice e (oneDatePassiveCheapCutoff cD B t) i → u i k = 0)
    (A : Op F₀)
    (hcut : ∀ x : F₀.E, (faceStepEnergy F ha).P (Iic (oneDatePassiveCeiling cU B t good))
      (E (A x)) = E (A x))
    (hgood : good ∧ oneDateCrossover B < t →
      ∀ x : F₀.E, (faceStepEnergy F hq).P (Iic 32) (E (A x)) = E (A x))
    (ρ ρ' : State F₀) (ω' : State L) (hfield : Reduced X.left.pull ω' ρ')
    (hm : 0 < dyadMass ρ A)
    (hread : ∀ T, dyadRead ρ A T = (dyadMass ρ A : ℂ) * ρ'.read T)
    (σ : State (faceSelectedFock F u s))
    (hσ : Reduced (oneDatePassiveJointChannel F hu hOrtho J E θ X).pull ω' σ) :
    σ.read (projector (oneDatePassiveSupportIso F hu hOrtho e price cU cD B t good)) = 1 := by
  let V : Iso F₀ Y := (facePassivePath F hu hOrtho J θ).toLinearIsometry.comp
    ((faceAuxiliaryInput F J).comp E)
  let Q := oneDatePassiveFieldChannel F hu hOrtho J E θ
  let T := projector (oneDatePassiveSupportIso F hu hOrtho e price cU cD B t good)
  have hT (x : F₀.E) : J.right.pull T (V (A x)) = V (A x) :=
    oneDatePassiveSupport_vector F hu hOrtho J e price hprice cU cD B t good
      ha hq ha₀ hq₀ haMode hqMode (E (A x)) θ (hcut x) (fun hg => hgood hg x)
  have hcol (n : ℕ) : ev (A (ρ.vec n)) (Q.pull T) = (‖A (ρ.vec n)‖ ^ 2 : ℝ) := by
    change ⟪A (ρ.vec n), sandwich V.toContinuousLinearMap (J.right.pull T) (A (ρ.vec n))⟫_ℂ = _
    rw [sandwichEntry]
    change ⟪V (A (ρ.vec n)), J.right.pull T (V (A (ρ.vec n)))⟫_ℂ = _
    rw [hT, V.inner_map_map]
    simp
  have hmass : dyadRead ρ A (Q.pull T) = (dyadMass ρ A : ℂ) := by
    rw [dyadRead, dyadMass, Complex.ofReal_tsum]
    exact tsum_congr hcol
  have hρ' : ρ'.read (Q.pull T) = 1 := by
    have he := (hread (Q.pull T)).symm.trans hmass
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hm.ne') (he.trans (mul_one _).symm)
  change σ.read T = 1
  refine (hσ T).trans ?_
  change ω'.read (X.left.pull (Q.pull T)) = 1
  exact (hfield (Q.pull T)).symm.trans hρ'

end QG.Scalar.Laboratory
