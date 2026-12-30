import QG.Scalar.Measurements.NullFaces.Operators.FaceWardClipped
import QG.Scalar.Measurements.NullFaces.Operators.FaceSplitStepSpectra
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic
import QG.Scalar.Laboratory.Resets.ResetPhysicalSymbol

/-! The unused-mode comparison with the original split and spectra supplied internally. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProduct InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Witness QG.Scalar.Laboratory

open private faceStepEnergy_vacuumLaw from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveDyadic

set_option autoImplicit false

attribute [local instance] InnerProductSpace.complexToReal

@[reducible] local instance stationUnusedSwapNormed : NormedSpace ℝ FaceOneBody :=
  (InnerProductSpace.complexToReal (G := FaceOneBody)).toNormedSpace

@[reducible] local instance stationUnusedSwapSubmoduleInner (N : Submodule ℝ FaceOneBody) :
    InnerProductSpace ℝ N := Submodule.innerProductSpace N

@[reducible] local instance stationUnusedSwapSubmoduleNormed (N : Submodule ℝ FaceOneBody) :
    NormedSpace ℝ N := (stationUnusedSwapSubmoduleInner N).toNormedSpace

@[reducible] local instance stationUnusedSwapOpNorm (N : Submodule ℝ FaceOneBody) :
    Norm (N →L[ℝ] FaceOneBody) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ N FaceOneBody _ _ _ _
    (stationUnusedSwapSubmoduleNormed N) stationUnusedSwapNormed (RingHom.id ℝ)

set_option maxHeartbeats 1500000 in
/-- The selected restriction, tensor split and shear symbol exist for the
original writer, so the comparison constant depends only on the field constants. -/
theorem stationUnusedSwap_of_green_tail (c : Constants) :
    ∃ P > (0 : ℝ), ∀ {H : Hilbert} {ι : Type} {u : ι → Amp} (s : Finset ι)
    (F : Fock H c.hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (w : s → ℝ) (hw : ∀ i, 0 < w i)
    {R L : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, faceDyadicSymbol c.hbar R k ≠ w i → u i k = 0)
    (hSmall : ∀ i, w i ≤ R) (A : Shear c) (white : WhiteBasis)
    (a : FaceWickCubic)
    (ha : ∀ u v w,
      let h := fun k : Space3 => c.hbar * ‖k‖
      let hm : Measurable h := by dsimp [h]; fun_prop
      let he : ∀ k, h (-k) = h k := by simp [h]
      let V := fun z => resetDilateReal (zero_lt_one.trans_le hL) (faceHighBandWhite hm he R z)
      a.A u v w = A.A (V u) (V v) (V w))
    (A₀ : Between H (joint H ℕ)) (hA₀ : ‖A₀‖ ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (v : (joint H ℕ).E) (hv : ‖v‖ ≤ 1)
    (Z : Set Amp) (hZ : ∀ f ∈ Z, Amplitude f)
    (hEntries : ∀ k, faceWriterEntry A₀ k ∈
      generated (unitaryOp '' ((fun f => a.weyl c.hbar (faceFockSectors F) white f) '' Z)))
    (N : Submodule ℝ FaceOneBody) [CompleteSpace N]
    (hWriter : ∀ f (hf : f ∈ Z), Complex.I • faceOneBodyOfAmp f (hZ f hf) ∈ N)
    (X : Submodule ℂ FaceOneBody)
    (hUnused : ∀ i : s, faceOneBodyOfAmp (u i) (hu i) ∈ Xᗮ)
    (C : N →L[ℝ] FaceOneBody)
    (hC : ∀ v : N, frameRep (C v : FaceOneBody) =ᵐ[volume]
      weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹)
        (frameRep (v : FaceOneBody)))
    {κ : Type*} (basis : HilbertBasis κ ℝ N) {ε : ℝ} (hε : 0 ≤ ε)
    [((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓ Xᗮ).HasOrthogonalProjection]
    (hs : Summable fun k =>
      ‖((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓ Xᗮ).starProjection
        (C (basis k))‖ ^ 2)
    (hTail : (∑' k, ‖((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓ Xᗮ).starProjection
        (C (basis k))‖ ^ 2) ≤ ε ^ 2),
    Nonempty (FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ F.o
      (amplify ℕ (F.energy.P (Iic D)) v) (amplify ℕ (faceFamilyOccupation F u s))
      ((Real.pi / 2) * faceProjectedSwapError c P (2 * D) R
        (fun _ => ((Real.sqrt 2)⁻¹ * ‖C‖) * ε))) := by
  obtain ⟨P, hP, hKernel⟩ := resetPhysicalSymbol_exists c
  refine ⟨P, hP, ?_⟩
  intro H ι u s F hu hOrtho w hw R L hR hL hSupport hSmall A white a ha
    A₀ hA₀ D hD v hv Z hZ hEntries N _ hWriter X hUnused C hC κ basis ε hε _ hs hTail
  let he := faceDyadicSymbol_measurable c.hbar R
  obtain ⟨Y, ⟨J⟩⟩ := hasSplit H (faceSelectedFock F u s)
  obtain ⟨B, hLaw, hB⟩ := faceSelectedStepRestricted_exists F hu he hSupport
  obtain ⟨E, hE, _⟩ := faceCombinedEnergy_exists J (faceStepEnergy F he) B
  have hVac : B.law (faceSelectedVacuum F u s) = Measure.dirac 0 := by
    rw [hLaw]
    change (faceStepEnergy F he).law (F.expVec (faceModeWave u s 0)) = _
    rw [faceModeWave_zero]
    exact faceStepEnergy_vacuumLaw F he
  obtain ⟨K, hKm, _, hKb, hK⟩ := hKernel A
  exact faceWard_clipped_writer_of_green_tail F hu hOrtho J B w hw hB hR hL hSupport hSmall
    A white (K := K) hKm hKb hK a ha E hE hVac A₀ hA₀ hD v hv Z hZ hEntries N hWriter
    X hUnused C hC basis hε hs hTail

end QG.Scalar.Measurements.Stations
