import QG.Scalar.Measurements.Stations.Optics.StripGreen
import QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-! Time translation of the spacetime source pairing and the geometric
Legendre direction. Only the germs inside the common strip are needed. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Scalar.Geometry.ADM
open private d4_translate from QG.Scalar.Measurements.NullFaces.Operators.FaceGreenTranslation
open private direction_ext from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {p : Four} {g g' : Metric4} {φ φ' : Function4} {a : ℝ}

/-- The two integrands agree on the translated support. The spatial and
temporal Lebesgue measures use the original normalization. -/
theorem sourcePair_shift {I : Set ℝ} {K : Source}
    (hK : CompleteSource g φ I K)
    (hg : EqOn g' (g ∘ faceTimeTranslate a) (Prod.fst ⁻¹' ((fun t => t+a) ⁻¹' I)))
    (v : Source) :
    sourcePair g' (faceTranslateSource a K) (faceTranslateSource a v) = sourcePair g K v := by
  have ht : MeasurePreserving (faceTimeTranslate a) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (measurePreserving_add_right (volume : Measure Space3) 0)
  unfold sourcePair
  rw [← ht.integral_comp (faceTimeTranslate a).measurableEmbedding
    (fun q : Four => (contract (K.1 q) (v.1 q) + K.2 q * v.2 q) * massElement (g q))]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  let r := faceTimeTranslate a q
  change (contract (K.1 r) (v.1 r) + K.2 r * v.2 r) * massElement (g' q) =
    (contract (K.1 r) (v.1 r) + K.2 r * v.2 r) * massElement (g r)
  by_cases hr : r ∈ locus K
  · rw [show g' q = g r from hg (hK.2.2.2.1 ⟨r,hr,rfl⟩)]
  · have hm : K.1 r = 0 := by
      by_contra hn
      exact hr (.inl (subset_tsupport K.1 hn))
    have hs : K.2 r = 0 := by
      by_contra hn
      exact hr (.inr (subset_tsupport K.2 hn))
    simp [hm,hs,contract]

private theorem momentum_shift (c : Constants)
    (hg : g' =ᶠ[𝓝 p] g ∘ faceTimeTranslate a) :
    boundaryGeometricMomentum c g' p = boundaryGeometricMomentum c g (faceTimeTranslate a p) := by
  have hg₀ : g' p = g (faceTimeTranslate a p) := hg.eq_of_nhds
  have hD (f : Tensor → ℝ) (i : Index) :
      d4 (fun q => f (g' q)) i p = d4 (fun q => f (g q)) i (faceTimeTranslate a p) := by
    rw [← d4_translate a (fun q => f (g q))]
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) ((hg.fun_comp f).fderiv_eq (𝕜 := ℝ))
  have hh (k l : Axis) (i : Index) := hD (fun A => spatialBlock A k l) i
  have hV (k : Axis) (i : Index) := hD (fun A => shiftOf A k) i
  unfold boundaryGeometricMomentum
  simp only [hg₀]
  congr 1
  ext i j
  simp only [Matrix.of_apply,secondForm,lapseCurvature,normalD,shiftLower,hh,hV,hg₀]

private theorem scalarPi_shift (hg : g' =ᶠ[𝓝 p] g ∘ faceTimeTranslate a)
    (hφ : φ' =ᶠ[𝓝 p] φ ∘ faceTimeTranslate a) :
    scalarPi (g',φ') p = scalarPi (g,φ) (faceTimeTranslate a p) := by
  have hD (i : Index) : d4 φ' i p = d4 φ i (faceTimeTranslate a p) := by
    rw [← d4_translate a φ]
    exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) (hφ.fderiv_eq (𝕜 := ℝ))
  simp only [scalarPi,hD,hg.eq_of_nhds,Function.comp_apply]

/-- All four ADM components, including the two momentum variations. -/
theorem legendre_shift (c : Constants) (v : Source)
    (hg : g' =ᶠ[𝓝 p] g ∘ faceTimeTranslate a)
    (hφ : φ' =ᶠ[𝓝 p] φ ∘ faceTimeTranslate a) :
    boundaryLegendreDirection c g' φ' (faceTranslateSource a v) p =
      boundaryLegendreDirection c g φ v (faceTimeTranslate a p) := by
  have hm (s : ℝ) : affineMetric g' (faceTranslateSource a v).1 s =ᶠ[𝓝 p]
      (affineMetric g v.1 s) ∘ faceTimeTranslate a := by
    filter_upwards [hg] with q hq
    simp only [affineMetric,faceTranslateSource,Function.comp_apply,hq]
  have hs (s : ℝ) : affineScalar φ' (faceTranslateSource a v).2 s =ᶠ[𝓝 p]
      (affineScalar φ v.2 s) ∘ faceTimeTranslate a := by
    filter_upwards [hφ] with q hq
    simp only [affineScalar,faceTranslateSource,Function.comp_apply,hq]
  have hM (s : ℝ) := momentum_shift c (hm s)
  have hS (s : ℝ) := scalarPi_shift (hm s) (hs s)
  apply direction_ext
  · rfl
  · ext i j
    simp only [boundaryLegendreDirection,Matrix.of_apply,hM]
  · rfl
  · simp only [boundaryLegendreDirection,hS]

end QG.Scalar.Measurements.Stations
