import QG.Scalar.Measurements.NullFaces.Operators.FaceOrdinaryProductIdentity
import QG.Scalar.Measurements.NullFaces.Operators.FaceSettingFamilyComparison
import QG.Scalar.Measurements.NullFaces.Operators.FaceWeightedFamilyClipping

/-! The physical weighted product comparison supplies the clipped generator
and the native writer comparison on the original combined dyadic energy cut. -/

noncomputable section
open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral QG.Witness

open private faceCubicSelected_nonneg from QG.Scalar.Measurements.NullFaces.Operators.FaceCubicSelectedCut

/-- The sum of the two weighted product costs, with one Green bound for each
orientation. Its factors are independent of the family size and scale. -/
def faceProjectedSwapError (c : Constants) (C D R : ℝ) (Green : Bool → ℝ) : ℝ :=
  let M := 2 + 8 * ‖1 / (2 * (c.hbar : ℂ))‖ * faceQuadratureRowFibre C
  (M * ‖faceOrdinarySwapDirection true‖ * faceQuadratureRowEnergy D R * Green false) +
    (M * ‖faceOrdinarySwapDirection false‖ * faceQuadratureRowEnergy D R * Green true)

private theorem faceProjectedSwapError_nonneg (c : Constants) {C D R : ℝ} {Green : Bool → ℝ}
    (hD : 0 ≤ D) (hGreen : ∀ j, 0 ≤ Green j) :
    0 ≤ faceProjectedSwapError c C D R Green := by
  unfold faceProjectedSwapError faceQuadratureRowEnergy faceQuadratureRowFibre
  dsimp only
  have hf (j k : Bool) : 0 ≤
      (2 + 8 * ‖1 / (2 * (c.hbar : ℂ))‖ *
        Real.sqrt ((Fintype.card (Spins 3) : ℝ)^2 * (16 * (36 * faceFibreConstant C)))) *
      ‖faceOrdinarySwapDirection k‖ * ((Real.sqrt D + Real.sqrt (D + R)) * (9 * (1 + D))) * Green j := by
    have := hGreen j
    positivity
  exact add_nonneg (hf false true) (hf true false)

variable {H Y : Hilbert} {c : Constants} {ι : Type} {u : ι → Amp} {s : Finset ι}
  (F : Fock H c.hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
  (J : Split H (faceSelectedFock F u s) Y)
  (B : Spectrum (faceSelectedFock F u s)) (w : s → ℝ) (hw : ∀ i, 0 < w i)
  (hB : ∀ t z, B.bounded (wave t) (faceSelectedExp F u s z) =
    faceSelectedExp F u s (faceStepCoordinates w t z))
  {R L C : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
  (hSupport : ∀ i : s, ∀ᵐ k ∂volume, faceDyadicSymbol c.hbar R k ≠ w i → u i k = 0)
  (hSmall : ∀ i, w i ≤ R) (A : Shear c) (white : WhiteBasis)
  {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
  (hKb : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio A.cut k)
  (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
    spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (frameRep u) (frameRep v) (frameRep w) p).re)
  (a : FaceWickCubic)
  (ha : ∀ u v w,
    let h := fun k : Space3 => c.hbar * ‖k‖
    let hm : Measurable h := by dsimp [h]; fun_prop
    let he : ∀ k, h (-k) = h k := by simp [h]
    let V := fun z => resetDilateReal (zero_lt_one.trans_le hL) (faceHighBandWhite hm he R z)
    a.A u v w = A.A (V u) (V v) (V w))
  (g : Bool → s → Amp) (hg : ∀ j i, Amplitude (g j i))
  (hgW : ∀ j i, Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (g j i)))
  (Green : Bool → ℝ) (hGreen : ∀ j, 0 ≤ Green j)
  (hRows : ∀ j, ∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 *
    normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹)
      (g j i - faceOrdinarySwapDirection j • u i))^2 ≤ (Green j)^2)
  (E : Spectrum Y) (hE : ∀ x y,
    E.law (J.pair x y) = faceCombinedLaw (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)) B x y)

include B w hw hB hR hL hSupport hSmall A K hKm hKb hK ha g hgW hGreen hRows hE in
set_option maxHeartbeats 2200000 in
/-- The finite-family norm estimate supplies both clipping premises and the
weighted generator error, on the supplied original combined cut. -/
def faceFixedCutSwapGenerator_of_projected_quadratures (D : ℝ) (hD : 0 ≤ D) :
    FaceFixedCutSwapGenerator (facePassivePath F hu hOrtho J) (E.P (Iic D))
      (fun n => faceClippedGenerator J (Finset.univ : Finset (Bool × s))
        (fun p => a.spectrum c.hbar (faceFockSectors F) white (hg p.1 p.2))
        (fun p => faceAuxiliarySpectrum F hu p.2 (faceOrdinarySwapDirection (!p.1)))
        (fun p => if p.1 then -1 else 1) n)
      (faceProjectedSwapError c C D R Green) := by
  classical
  let P := E.P (Iic D)
  let e := faceDyadicSymbol c.hbar R
  let he := faceDyadicSymbol_measurable c.hbar R
  let f (j : Bool) (i : s) := faceOrdinarySwapDirection j • u i
  let W (k : Space3) := 1 + (Real.sqrt (e k))⁻¹
  have hω (k : Space3) : 0 ≤ e k :=
    (mul_nonneg c.quantum.le (norm_nonneg _)).trans ((faceDyadicRound_bounds
      (zero_lt_one.trans_le hR) (mul_nonneg c.quantum.le (norm_nonneg k))).1)
  have hf (j : Bool) (i : s) : Amplitude (f j i) := amplitude_smul _ (hu i)
  have hfW (j : Bool) (i : s) : Amplitude (weightAmp W (f j i)) := by
    let z : ℂ := (1 + (Real.sqrt (w i))⁻¹ : ℝ)
    have hz : Amplitude (z • f j i) := amplitude_smul _ (hf j i)
    have hEq : (z • f j i) =ᵐ[volume] weightAmp W (f j i) := by
      filter_upwards [hSupport i] with k hk
      change z • (faceOrdinarySwapDirection j • u i k) =
        ((W k : ℝ) : ℂ) • (faceOrdinarySwapDirection j • u i k)
      by_cases h : e k = w i
      · simp only [W, h, z]
      · simp only [hk h, smul_zero]
    refine ⟨fun r => (memLp_congr_ae (hEq.fun_comp fun x => x r)).mp (hz.1 r), ?_⟩
    filter_upwards [hz.2, hEq] with k hk hEqK
    exact hEqK ▸ hk
  have hLow (j : Bool) (i : s) : ∀ᵐ k ∂volume, R < c.hbar * ‖k‖ → f j i k = 0 := by
    filter_upwards [hSupport i] with k hk h
    have hle := (faceDyadicRound_bounds (zero_lt_one.trans_le hR)
      (mul_nonneg c.quantum.le (norm_nonneg k))).1
    have hneq : e k ≠ w i := ne_of_gt ((hSmall i).trans_lt (h.trans_le hle))
    change faceOrdinarySwapDirection j • u i k = 0
    rw [hk hneq, smul_zero]
  have hFloor : ∃ ε > 0, ∀ i, ε ≤ w i := by
    by_cases hs : Nonempty s
    · let _ := hs
      obtain ⟨i, hi⟩ := Finite.exists_min w
      exact ⟨w i, hw i, hi⟩
    · exact ⟨1, one_pos, fun i => (hs ⟨i⟩).elim⟩
  let ε := hFloor.choose
  have hε := hFloor.choose_spec
  have hGenerator := facePassiveOrdinaryGenerator_of_combined F hu hOrtho J he hω
    hSupport B E hB (faceCubicSelected_nonneg F hu hOrtho B w hB hw) hE hε.1 hε.2 hD
  let O := hGenerator.choose
  have hO := hGenerator.choose_spec.1
  have hDerivative := hGenerator.choose_spec.2.2
  have hSpectra (j : Bool) (i : s) := stone_exists _ (QG.Scalar.Fields.ordinary_line
    (faceFockSectors F) (hf j i)) (QG.Scalar.Fields.ordinary_continuous _ (hf j i))
  choose S hS using hSpectra
  have hFamily (j : Bool) := faceProjectedSystem_setting_family F hu hOrtho J B w hw hB hR hL hD
    (hGreen j) hSmall A white hKm hKb hK a ha (f j) (g j) (hf j) (hg j)
      (hfW j) (hgW j) (hLow j) (hRows j) E hE (S j) (hS j) (faceOrdinarySwapDirection (!j))
  choose T X hProduct hError using hFamily
  have hOrd := facePassiveOrdinary_eq_signed_products F hu hOrtho J P O S T hS
    (fun v hv => by
      have h := hDerivative v hv 0
      rw [facePassivePath_zero] at h
      exact h)
    (fun j i v hv => (hProduct j i v hv).1)
  have hP : P * P = P := by
    change E.P (Iic D) * E.P (Iic D) = E.P (Iic D)
    simpa only [inter_self] using (E.inter (Iic D) (Iic D) measurableSet_Iic measurableSet_Iic).symm
  exact faceFixedCutSwapGenerator_of_weighted_families J _ _ _ P hP O hO hDerivative
    T X hOrd (fun j i v hv => (hProduct j i v hv).2) _ hError

include B w hw hB hR hL hSupport hSmall A K hKm hKb hK ha g hgW hGreen hRows hE in
set_option maxHeartbeats 1100000 in
/-- Apply the weighted projected-quadrature generator to the original writer
column. The replacing Weyl lines commute by the real skew-complement
condition on the writer's generating amplitudes. -/
def facePassiveUnusedMode_of_projected_quadratures
    (hVac : B.law (faceSelectedVacuum F u s) = Measure.dirac 0)
    (A₀ : Between H (joint H ℕ)) (hA₀ : ‖A₀‖ ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (v : (joint H ℕ).E) (hv : ‖v‖ ≤ 1)
    (Z : Set Amp) (hZ : ∀ f ∈ Z, Amplitude f)
    (hEntries : ∀ k, faceWriterEntry A₀ k ∈
      generated (unitaryOp '' ((fun f => a.weyl c.hbar (faceFockSectors F) white f) '' Z)))
    (hSkew : ∀ j i f, f ∈ Z → pairAmp (g j i) f = pairAmp f (g j i)) :
    FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ F.o
      (amplify ℕ (F.energy.P (Iic D)) v) (amplify ℕ (faceFamilyOccupation F u s))
      ((Real.pi / 2) * faceProjectedSwapError c C (2 * D) R Green) := by
  let M := faceFockSectors F
  let W := (fun f => a.weyl c.hbar M white f) '' Z
  let left (p : Bool × s) := a.spectrum c.hbar M white (hg p.1 p.2)
  let right (p : Bool × s) := faceAuxiliarySpectrum F hu p.2 (faceOrdinarySwapDirection (!p.1))
  let terms : Finset (Bool × s) := Finset.univ
  let coeff (p : Bool × s) : ℝ := if p.1 then -1 else 1
  let he := faceDyadicSymbol_measurable c.hbar R
  let C₀ := faceStepEnergy F he
  have hComm := facePassiveCombined_commute F hu hOrtho J he hSupport B E hB hE
  have hEntryLaw (x : H.E) : E.law (faceAuxiliaryInput F J x) = C₀.law x := by
    change E.law (J.pair x (faceSelectedVacuum F u s)) = C₀.law x
    let := C₀.finite x
    have hAdd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
    rw [hE, faceCombinedLaw, hVac, Measure.prod_dirac, Measure.map_map hAdd measurable_prodMk_right]
    rw [show (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun x : ℝ => (x, 0)) = id by
      funext y
      exact add_zero y, Measure.map_id]
  have hEntry (θ D' : ℝ) (x : H.E) :
      let z := faceAuxiliaryInput F J (F.energy.P (Iic D') x)
      E.P (Iic (2 * D')) (facePassivePath F hu hOrtho J θ z) =
        facePassivePath F hu hOrtho J θ z := by
    let y := F.energy.P (Iic D') x
    let z := faceAuxiliaryInput F J y
    change E.P (Iic (2 * D')) (facePassivePath F hu hOrtho J θ z) = _
    rw [hComm θ _ measurableSet_Iic z]
    congr 1
    apply projectionFixed E measurableSet_Iic
    rw [hEntryLaw]
    exact (faceProjection_fixed_ae C₀ measurableSet_Iic y).mp
      (faceDyadicEnergy_entryCut F c.quantum.le (zero_lt_one.trans_le hR) D' x)
  have hWeyl (p : Bool × s) (_ : p ∈ terms) (U : Unitary H H) (hU : U ∈ W) (t : ℝ) :
      Commute ((left p).bounded (wave t)) (unitaryOp U) := by
    obtain ⟨f, hf, rfl⟩ := hU
    let g' := t • g p.1 p.2
    have ht : Amplitude g' := amplitude_smul (t : ℂ) (hg p.1 p.2)
    have hPair : pairAmp g' f = pairAmp f g' := by
      change pairAmp ((t : ℂ) • g p.1 p.2) f = pairAmp f ((t : ℂ) • g p.1 p.2)
      rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal, hSkew p.1 p.2 f hf]
    let V := a.weyl c.hbar M white g'
    have hV : (left p).bounded (wave t) = unitaryOp V := by
      ext x
      exact ((a.stone c.hbar M white (hg p.1 p.2)).1 t x).symm
    rw [hV]
    change unitaryOp V * unitaryOp (a.weyl c.hbar M white f) =
      unitaryOp (a.weyl c.hbar M white f) * unitaryOp V
    ext x
    change V (a.weyl c.hbar M white f x) = a.weyl c.hbar M white f (V x)
    dsimp only [V]
    rw [FaceWickCubic.weyl_mul a c.hbar M white ht (hZ f hf), FaceWickCubic.weyl_mul a c.hbar M white (hZ f hf) ht,
      real_phase hPair, real_phase hPair.symm, one_smul, one_smul, add_comm g' f]
  let G := faceFixedCutSwapGenerator_of_projected_quadratures F hu hOrtho J B w hw hB hR hL
    hSupport hSmall A white hKm hKb hK a ha g hg hgW Green hGreen hRows E hE
    (2 * D) (mul_nonneg (by norm_num) hD)
  exact facePassiveUnusedMode_of_clippedGenerator F hu hOrtho J A₀ hA₀ E hD v hv terms left right coeff
    W hEntries hWeyl hComm hEntry (faceProjectedSwapError_nonneg c (mul_nonneg (by norm_num) hD) hGreen) G

end QG.Scalar.Laboratory
