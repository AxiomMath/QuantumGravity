import QG.Scalar.Fields.Peierls.WaitChartFamily
import QG.Scalar.Geometry.Radial.Regularity.RadialRateAuxiliaryPhysicalWords

/-! Continuous Dirichlet representatives of spatial words of the stationary auxiliary slots. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

open private translated_family_coordinates from QG.Scalar.Fields.Peierls.WaitChartFamily
open private spatialWordParameter spatialWordParameter_contDiffOn spatialWordParameter_slice
  from QG.Scalar.Geometry.Radial.Regularity.RadialRateOrbitWords
open private spatialWord_of_shift from QG.Scalar.Geometry.Radial.Regularity.RadialRateAuxiliaryPhysicalWords
open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option synthInstance.maxSize 2048

theorem flight_frame_orbit {c : Constants} (B : StationaryEnergy c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E} (hI : IsOpen I)
    {f : E → Amp} (hf : ∀ t ∈ I, inBall B.radius (f t) ∧ SmoothEnergy (f t))
    (hcoords : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ f) I)
    (q : AuxiliarySlot) (l : List Axis) :
    ∃ u : E → ScalarCompletion 2, ContinuousOn u I ∧ ∀ t ∈ I,
      spatialDerivative (auxiliarySlot (B.lift (f t)) q) l =
        ⇑(scalarDerivativeBCF [] (by simp) (u t)) := by

  let U : Set (Space3 × E) := univ ×ˢ I
  have hU : IsOpen U := isOpen_univ.prod hI
  let C (p : Space3 × E) := coordinates 2 (DS.translate (-p.1) (f p.2))
  let G (p : Space3 × E) := slot q (B.w (C p))
  have hSwap : ContDiff ℝ ∞ (fun p : Space3 × E => (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hTranslated : ContDiffOn ℝ ∞
      (fun p : E × Space3 => coordinates 2 (DS.translate (-p.2) (f p.1)))
      (I ×ˢ (univ : Set Space3)) :=
    translated_family_coordinates (I := I) (f := f) (fun t ht => (hf t ht).2) hcoords 2
  have hSwapMaps : MapsTo (fun p : Space3 × E => (p.2, p.1)) U (I ×ˢ (univ : Set Space3)) :=
    fun _ hp => ⟨hp.2, mem_univ _⟩
  have hC : ContDiffOn ℝ ∞ C U :=
    hTranslated.comp (f := fun p : Space3 × E => (p.2, p.1)) (s := U)
      hSwap.contDiffOn hSwapMaps
  have hCB : MapsTo C U (Metric.ball 0 B.radius) := by
    intro p hp
    apply reading_coordinates_ball B
    exact ⟨X_translate (hf p.2 hp.2).1.1 _, by rw [xNorm_translate]; exact (hf p.2 hp.2).1.2⟩
  have hW : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    fun z hz => (B.graph_analytic z hz).contDiffAt.contDiffWithinAt
  have hGSmooth : ContDiffOn ℝ ∞ G U := (slot q).contDiff.comp_contDiffOn (hW.comp hC hCB)
  have hG : ContDiffOn ℝ (l.length : ℕ) G U := hGSmooth.of_le (by simp)
  let P (t : E) : Space3 × E := (0, t)
  refine ⟨spatialWordParameter G l ∘ P, ?_, ?_⟩
  · have hWord : ContDiffOn ℝ 0 (spatialWordParameter G l) U :=
      spatialWordParameter_contDiffOn hU l 0 (by simpa only [Nat.zero_add] using hG)
    have hP : Continuous P := continuous_const.prodMk continuous_id
    exact hWord.continuousOn.comp hP.continuousOn (fun _ ht => ⟨mem_univ _, ht⟩)
  · intro t ht
    let H (x : Space3) := G (x, t)
    have hSection : ContDiff ℝ (l.length : ℕ) (fun x : Space3 => (x, t)) :=
      contDiff_id.prodMk contDiff_const
    have hHOn : ContDiffOn ℝ (l.length : ℕ) H univ :=
      hG.comp hSection.contDiffOn (fun x _ => ⟨mem_univ x, ht⟩)
    have hH : ContDiffAt ℝ (l.length : ℕ) H 0 := (contDiffOn_univ.mp hHOn).contDiffAt
    funext r
    let L : ScalarCompletion 2 →L[ℝ] ℝ :=
      (BoundedContinuousFunction.evalCLM ℝ r).comp (scalarDerivativeBCF [] (by simp))
    change spatialDerivative (auxiliarySlot (B.lift (f t)) q) l r =
      L (spatialWordParameter G l (0, t))
    have hSlice : spatialDifferentialWord H l 0 = spatialWordParameter G l (0, t) :=
      spatialWordParameter_slice l hU hG t 0 ⟨mem_univ _, ht⟩
    have hFn : L ∘ H = fun x => auxiliarySlot (B.lift (f t)) q (r + x) := by
      funext x
      change scalarDerivativeBCF [] (by simp)
        (slot q (B.w (coordinates 2 (DS.translate (-x) (f t))))) r = _
      rw [B.graph_translate (hf t ht).1 x]
      have he := congrFun (auxiliarySlot_realizeAux (auxShift x (B.w (coordinates 2 (f t)))) q) r
      rw [realizeAux_shift, auxiliarySlot_shiftAuxFields] at he
      exact he.symm
    calc
      _ = spatialDifferentialWord (L ∘ H) l 0 := by
        rw [hFn, spatialWord_of_shift]
        simp only [add_zero]
      _ = L (spatialDifferentialWord H l 0) := spatialDifferentialWord_clm_at L l hH
      _ = _ := congrArg L hSlice

end QG.Scalar.Fields
