import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWhiteNativePrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFreeWickTranslation
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFitTranslation
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Covariance of the two actual screened Wick contractions on the native energy chart. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule)
open private nativeTranslatedRep from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
open private translate_eq_spaceAmp from QG.Scalar.Geometry.CalibrationNative.NativePairCoherent
open private space_congr from QG.Boson.WhiteActions
open private nativeShear_shift_congr from QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledShear
open private physicalTrace_translate_pair_congr from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceGerm
open private physicalTraceBandScreen physicalTraceWhiteEntry from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeWick
open private nativeWeight nativeWeight_bound nativeWeight_measurable from
  QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormalNative
open private band_valid from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private theorem nativeSmoothExterior_translate {s : Schedule} {j : ℕ} (S : Stage s j)
    (β : NativeCollarEnergySpace S → ℝ) (x : Space3) (w : screenSpace) :
    physicalTraceNativeSmoothExterior S β (physicalTraceNativeScreenTranslate x w) =
      physicalTraceNativeSmoothExterior S β w := by
  let u := frameRep w
  let v := frameRep (physicalTraceNativeScreenTranslate x w)
  have he : v =ᵐ[volume] DS.translate x u := by
    rw [translate_eq_spaceAmp]
    exact physicalTrace_nativeScreenTranslate_rep x w
  let g (y : Space3) := (regularEnergyProbePower S.probe (DS.translate y u)) ^ 2 *
    β (nativeCollarProjectedLabel S (DS.translate y u))
  unfold physicalTraceNativeSmoothExterior
  change (∫ y, (regularEnergyProbePower S.probe (DS.translate y v)) ^ 2 *
    β (nativeCollarProjectedLabel S (DS.translate y v))) = ∫ y, g y
  rw [← integral_add_right_eq_self (μ := volume) g x]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change (regularEnergyProbePower S.probe (DS.translate y v)) ^ 2 *
    β (nativeCollarProjectedLabel S (DS.translate y v)) = g (y + x)
  have hPower : regularEnergyProbePower S.probe (DS.translate y v) =
      regularEnergyProbePower S.probe (DS.translate y (DS.translate x u)) := by
    simp only [regularEnergyProbePower, physicalTrace_translate_pair_congr _ y he]
  rw [hPower, physicalTrace_translate_projected_congr S y he]
  unfold g
  rw [QG.Canonical.BH.FractionSymbol.translate_add]

private theorem nativeHessian_equivariant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : H →L[ℝ] H) (F : H → ℝ) (hF : ContDiff ℝ 2 F) (hInv : ∀ v, F (Q v) = F v)
    (w u v : H) :
    fderiv ℝ (fderiv ℝ F) (Q w) (Q u) (Q v) = fderiv ℝ (fderiv ℝ F) w u v := by
  have hDiff := hF.differentiable (by decide)
  have hEq : F ∘ Q = F := funext hInv
  have hD (z : H) : (fderiv ℝ F (Q z)).comp Q = fderiv ℝ F z :=
    ((hDiff (Q z)).hasFDerivAt.comp z Q.hasFDerivAt).fderiv.symm.trans
      (congrArg (fun f => fderiv ℝ f z) hEq)
  let G (z : H) := fderiv ℝ F z (Q v)
  let K (z : H) := fderiv ℝ F z v
  have hGrad := (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hG (z : H) : fderiv ℝ G z = (fderiv ℝ (fderiv ℝ F) z).flip (Q v) := by
    simp [G, fderiv_clm_apply (hGrad z) (differentiableAt_const (Q v))]
  have hK (z : H) : fderiv ℝ K z = (fderiv ℝ (fderiv ℝ F) z).flip v := by
    simp [K, fderiv_clm_apply (hGrad z) (differentiableAt_const v)]
  have hGK : G ∘ Q = K := funext fun z => congrArg (fun A : H →L[ℝ] ℝ => A v) (hD z)
  have hChain := fderiv_comp w ((hGrad (Q w)).clm_apply (differentiableAt_const (Q v))) Q.differentiableAt
  rw [Q.fderiv] at hChain
  change fderiv ℝ (G ∘ Q) w = (fderiv ℝ G (Q w)).comp Q at hChain
  rw [hGK, hG, hK] at hChain
  exact congrArg (fun A : H →L[ℝ] ℝ => A u) hChain.symm

/-- The translated quotient contraction and the tapered free contraction are
invariant under the same Fourier translation on the full native energy band.
The translated trace readback uses a single extension for every white basis. -/
theorem physicalTrace_nativeWick_orbit {c : Constants} (A : Shear c)
    {s : Schedule} {j : ℕ} (S : Stage s j) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (strength t : ℝ)
    (β : NativeCollarEnergySpace S → ℝ) (hβ : ContDiff ℝ 2 (physicalTraceNativeSmoothExterior S β))
    (U : SignedFreeNativeEnergy (s.band j) →L[ℝ] screenSpace →L[ℝ] screenSpace)
    (T G : SignedFreeNativeEnergy (s.band j) → ℝ)
    (hU : ∀ u : SignedFreeNativeBand (s.band j),
      U ((signedFreeNativeEnergyRead (s.band j)).rangeRestrict u) =
        t • physicalWickShear (signedFreeNativeWickForm A hL strength (frameRep u)))
    (hT : ∀ (white : HilbertBasis ℕ ℝ screenSpace) (u : SignedFreeNativeBand (s.band j)),
      let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict u
      HasSum (fun n => physicalTraceWhiteEntry (physicalTraceNativeSmoothExterior S β)
        (physicalTraceBandScreen u) (U z) (white n)) (T z))
    (hG : ∀ u : SignedFreeNativeBand (s.band j),
      let z := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict u
      HasSum (normalTracePairDiagonal (U z) (nativeWeight_measurable S) (Real.sqrt_nonneg _)
        (nativeWeight_bound S) B) (G z))
    (x : Space3) (z : SignedFreeNativeEnergy (s.band j)) :
    T (physicalTrace_translateNativeEnergy (s.band j) x z) = T z ∧
      G (physicalTrace_translateNativeEnergy (s.band j) x z) = G z := by
  let read := (signedFreeNativeEnergyRead (s.band j)).rangeRestrict
  let z' := physicalTrace_translateNativeEnergy (s.band j) x z
  obtain ⟨u, hu⟩ := (signedFreeNativeEnergyRead (s.band j)).surjective_rangeRestrict z
  obtain ⟨v, hv⟩ := (signedFreeNativeEnergyRead (s.band j)).surjective_rangeRestrict z'
  have hu' : read u = z := hu
  have hv' : read v = z' := hv
  have hAmp : frameRep v =ᵐ[volume] spaceAmp x (frameRep u) := by
    refine (signedFreeNativeEnergyRep_read v).symm.trans ?_
    change signedFreeNativeEnergyRep (read v) =ᵐ[volume] spaceAmp x (frameRep u)
    rw [hv']
    refine (nativeTranslatedRep x z).trans ?_
    rw [translate_eq_spaceAmp, ← hu']
    exact space_congr x (signedFreeNativeEnergyRep_read u)
  have hScreen : physicalTraceBandScreen v = physicalTraceNativeScreenTranslate x (physicalTraceBandScreen u) := by
    apply Subtype.ext
    apply frameRep_ext
    refine EventuallyEq.trans ?_ (physicalTrace_nativeScreenTranslate_rep x (physicalTraceBandScreen u)).symm
    exact hAmp
  have hForm : signedFreeNativeWickForm A hL strength (frameRep v) =
      signedFreeNativeWickForm A hL strength (spaceAmp x (frameRep u)) := by
    unfold signedFreeNativeWickForm
    rw [nativeShear_shift_congr hL strength (band_valid v) (space_valid x (band_valid u)) hAmp]
  let Q := physicalTraceNativeScreenTranslate x
  have hVel (w : screenSpace) : U z' (Q w) = Q (U z w) := by
    rw [← hv', ← hu', hU v, hU u, hForm]
    exact physicalTrace_nativeWickShear_translate A hL strength t (band_valid u) x w
  constructor
  · let e := physicalTracePairedWhite B
    let e' : HilbertBasis ℕ ℝ screenSpace := HilbertBasis.ofRepr (Q.symm.trans e.repr)
    have hBasis (n : ℕ) : e' n = Q (e n) := rfl
    have hPoint (n : ℕ) :
        physicalTraceWhiteEntry (physicalTraceNativeSmoothExterior S β)
            (physicalTraceBandScreen v) (U z') (e' n) =
          physicalTraceWhiteEntry (physicalTraceNativeSmoothExterior S β)
            (physicalTraceBandScreen u) (U z) (e n) := by
      rw [hBasis, hScreen]
      change physicalTraceWhiteEntry _ (Q _) (U z') (Q _) = _
      unfold physicalTraceWhiteEntry
      rw [hVel]
      have hH := nativeHessian_equivariant Q.toLinearIsometry.toContinuousLinearMap
        (physicalTraceNativeSmoothExterior S β) hβ (nativeSmoothExterior_translate S β x)
        (physicalTraceBandScreen u)
      change ∀ p q : screenSpace, fderiv ℝ (fderiv ℝ (physicalTraceNativeSmoothExterior S β))
        (Q (physicalTraceBandScreen u)) (Q p) (Q q) =
          fderiv ℝ (fderiv ℝ (physicalTraceNativeSmoothExterior S β)) (physicalTraceBandScreen u) p q at hH
      rw [hH (e n) (U z (e n)), hH (U z (e n)) (e n), hH (U z (e n)) (U z (e n))]
    have hBefore := hT e u
    have hAfter := hT e' v
    change HasSum (fun n => physicalTraceWhiteEntry _ (physicalTraceBandScreen u)
      (U (read u)) (e n)) (T (read u)) at hBefore
    change HasSum (fun n => physicalTraceWhiteEntry _ (physicalTraceBandScreen v)
      (U (read v)) (e' n)) (T (read v)) at hAfter
    rw [hu'] at hBefore
    rw [hv'] at hAfter
    exact hAfter.unique (hBefore.congr_fun hPoint)
  · have hBefore := hG u
    have hAfter := hG v
    change HasSum (normalTracePairDiagonal (U (read u)) _ _ _ B) (G (read u)) at hBefore
    change HasSum (normalTracePairDiagonal (U (read v)) _ _ _ B) (G (read v)) at hAfter
    rw [hU u, hu'] at hBefore
    rw [hU v, hForm, hv'] at hAfter
    obtain ⟨hFree, hFree'⟩ := physicalTrace_nativeFreeWick_translate A S B B hL strength t (band_valid u) x
    exact (hAfter.unique hFree').trans (hBefore.unique hFree).symm

end QG.Scalar.Fields
