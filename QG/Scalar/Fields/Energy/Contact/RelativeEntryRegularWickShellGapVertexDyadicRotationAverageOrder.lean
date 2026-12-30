import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRadialPhase

/-! The normalized physical Haar average commutes with each radial spectral average. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_rotation_integrable from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private countSpectralPhase countSpectralPhase_continuous countConjugation
  countUnitary_continuous_apply from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage

theorem wickVertexDyadic_rotationAverage_countAverage {H : Hilbert}
    (V : Rotation → Unitary H H) (hV : ∀ v, Continuous fun g => V g v)
    (hInv : ∀ v, Continuous fun g => (V g).symm v)
    (A : Spectrum H) (w : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hComm : ∀ t g v, A.bounded (wave t) (V g v) = V g (A.bounded (wave t) v))
    (T : Op H) :
    wickVertexDyadic_rotationAverage V hV hInv (relativeEntry_countAverage A w T hψ) =
      relativeEntry_countAverage A w (wickVertexDyadic_rotationAverage V hV hInv T) hψ := by
  ext v
  let U (t : ℝ) := countSpectralPhase A (t/w)
  have hU (x : H.E) : Continuous fun t => U t x :=
    (countSpectralPhase_continuous A x).comp (by fun_prop)
  let C (g : Rotation) : Op H :=
    (V g).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (T.comp (V g).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hContinuous : Continuous (fun p : Rotation × ℝ =>
      wickVertexDyadic_rotationOrbit V T (U (-p.2) v) p.1) := by
    unfold wickVertexDyadic_rotationOrbit
    refine countUnitary_continuous_apply (fun x => (hV x).comp continuous_fst)
      (T.continuous.comp ?_)
    exact countUnitary_continuous_apply (fun x => (hInv x).comp continuous_fst)
      ((hU v).comp continuous_snd.neg)
  let F (p : Rotation × ℝ) := ψ p.2 • U p.2
    (wickVertexDyadic_rotationOrbit V T (U (-p.2) v) p.1)
  have hInnerCont : Continuous (fun p : Rotation × ℝ =>
      U p.2 (wickVertexDyadic_rotationOrbit V T (U (-p.2) v) p.1)) :=
    countUnitary_continuous_apply (fun x => (hU x).comp continuous_snd) hContinuous
  have hF : Integrable F (rotationHaar.prod volume) := by
    have hDom := (integrable_const (‖T‖ * ‖v‖) (μ := rotationHaar)).mul_prod hψ.norm
    refine hDom.mono' ((hψ.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).smul hInnerCont.aestronglyMeasurable) ?_
    exact ae_of_all _ fun p => by
      change ‖F p‖ ≤ (‖T‖ * ‖v‖) * ‖ψ p.2‖
      simp only [F, norm_smul, LinearIsometryEquiv.norm_map, wickVertexDyadic_rotationOrbit]
      rw [mul_comm (‖T‖ * ‖v‖)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa only [LinearIsometryEquiv.norm_map] using T.le_opNorm ((V p.1).symm (U (-p.2) v))
  have hCommInv (t : ℝ) (g : Rotation) (x : H.E) :
      A.bounded (wave t) ((V g).symm x) = (V g).symm (A.bounded (wave t) x) := by
    apply (V g).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hComm, LinearIsometryEquiv.apply_symm_apply]
  change (∫ g, wickVertexDyadic_rotationOrbit V (relativeEntry_countAverage A w T hψ) v g
      ∂rotationHaar) = ∫ t, ψ t • U t (wickVertexDyadic_rotationAverage V hV hInv T (U (-t) v))
  have hLeft (g : Rotation) :
      wickVertexDyadic_rotationOrbit V (relativeEntry_countAverage A w T hψ) v g =
        ∫ t, F (g,t) := by
    have he := DFunLike.congr_fun (relativeEntry_countAverage_compression A w
      (V g).toContinuousLinearEquiv.toContinuousLinearMap
      (V g).symm.toContinuousLinearEquiv.toContinuousLinearMap T hψ
      (fun t x => (hComm t g x).symm) (fun t x => (hCommInv t g x).symm)) v
    change wickVertexDyadic_rotationOrbit V (relativeEntry_countAverage A w T hψ) v g =
      relativeEntry_countAverage A w (C g) hψ v at he
    exact he
  have hRight (t : ℝ) : (∫ g, F (g,t) ∂rotationHaar) =
      ψ t • U t (wickVertexDyadic_rotationAverage V hV hInv T (U (-t) v)) := by
    change (∫ g, ψ t • U t (wickVertexDyadic_rotationOrbit V T (U (-t) v) g) ∂rotationHaar) =
      ψ t • U t (∫ g, wickVertexDyadic_rotationOrbit V T (U (-t) v) g ∂rotationHaar)
    rw [integral_smul]
    congr 1
    exact (((U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).integral_comp_comm
      (wickVertexDyadic_rotation_integrable V hV hInv T (U (-t) v)))
  simp_rw [hLeft]
  rw [integral_integral_swap hF]
  simp_rw [hRight]

end QG.Scalar.Fields
