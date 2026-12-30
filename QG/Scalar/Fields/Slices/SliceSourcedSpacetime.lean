import QG.Scalar.Fields.Slices.SliceSourcedFields
import QG.Scalar.Fields.Reconstruction.SourcedVariation
import QG.Scalar.Geometry.Flow.JointFields

/-! Spacetime smoothness of the reconstructed sourced chart fields. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem assembled_slice_chart_value (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (a : Auxiliary 2) (r : Space3) (i j : Index) :
    assembledSlice c (coordinates 2 y,a) i j r = liftMetric c y (realizeAux a) r i j := by
  let P : FieldInput := (coordinates 2 y,a)
  trans ScalarModel.assemble (fieldValues c P r).metric (1 + (fieldValues c P r).lapseCorrection)
    (fieldValues c P r).shift i j
  · induction i using Fin.cases <;> induction j using Fin.cases
    all_goals simp only [assembledSlice, ScalarModel.assemble, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    all_goals rfl
  · rw [show P = (coordinates 2 y,a) from rfl, fieldValues_eq_baseDensityValues c hy]
    rfl

private theorem translate_slice_line (x : Space3) (y v : Amp) (s : ℝ) :
    DS.translate (-x) (y + s • v) = DS.translate (-x) y + s • DS.translate (-x) v := by
  funext k
  simp only [DS.translate, Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm]

private theorem coordinates_slice_line {y v : Amp} (hy : X 2 y) (hv : X 2 v) (s : ℝ) :
    coordinates 2 (y+s • v) = coordinates 2 y + s • coordinates 2 v := by
  rw [coordinates_add hy (x_smul s hv), coordinates_smul s hv]

private theorem hasDerivAt_slice_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q w : E) : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q)

private theorem stationaryGraph_tangent_translate {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : inBall B.radius y) (hv : X 2 v) (x : Space3) :
    fderiv ℝ B.w (coordinates 2 (DS.translate (-x) y)) (coordinates 2 (DS.translate (-x) v)) =
      auxShift x (fderiv ℝ B.w (coordinates 2 y) (coordinates 2 v)) := by
  have hy' : inBall B.radius (DS.translate (-x) y) := ⟨X_translate hy.1 _, by
    rw [xNorm_translate]
    exact hy.2⟩
  have hD {z b : Amp} (hz : inBall B.radius z) (hb : X 2 b) :
      HasDerivAt (fun s : ℝ => B.w (coordinates 2 (z+s • b)))
        (fderiv ℝ B.w (coordinates 2 z) (coordinates 2 b)) 0 := by
    simp_rw [coordinates_slice_line hz.1 hb]
    have hd := (B.graph_analytic _ (reading_coordinates_ball B hz)).differentiableAt.hasFDerivAt
    exact hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_slice_line _ _) (by simp)
  have hL := hD hy' (X_translate hv (-x))
  have hR := (auxShift x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hD hy hv)
  apply hL.unique (hR.congr_of_eventuallyEq ?_)
  filter_upwards [energy_ray_ball hy hv] with s hs
  change B.w (coordinates 2 (DS.translate (-x) y + s • DS.translate (-x) v)) =
    auxShift x (B.w (coordinates 2 (y+s • v)))
  rw [← translate_slice_line]
  exact B.graph_translate hs x

private theorem sliceChartMetricTangent_translate (c : Constants)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (b a : Auxiliary 2)
    (x r : Space3) :
    sliceChartMetricTangent c (coordinates 2 (DS.translate (-x) y), auxShift x b)
      (coordinates 2 (DS.translate (-x) v), auxShift x a) r =
      sliceChartMetricTangent c (coordinates 2 y,b) (coordinates 2 v,a) (r+x) := by
  ext i j
  simp only [sliceChartMetricTangent, Matrix.of_apply]
  have hD {z w : Amp} (hz : X 2 z) (hw : X 2 w) (p u : Auxiliary 2) (r' : Space3) :
      HasDerivAt (fun s : ℝ => assembledSlice c (coordinates 2 (z+s • w),p+s • u) i j r')
        (fderiv ℝ (fun q => assembledSlice c q i j) (coordinates 2 z,p) (coordinates 2 w,u) r') 0 := by
    simp_rw [coordinates_slice_line hz hw]
    have h := sliceChartMetric_hasFDerivAt c (coordinates 2 z,p) r' i j
    have hline := (hasDerivAt_slice_line (coordinates 2 z) (coordinates 2 w)).prodMk
      (hasDerivAt_slice_line p u)
    exact h.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hL := hD (X_translate (hy 2) (-x)) (X_translate (hv 2) (-x))
    (auxShift x b) (auxShift x a) r
  have hR := hD (hy 2) (hv 2) b a (r+x)
  apply hL.unique (hR.congr_of_eventuallyEq ?_)
  apply Eventually.of_forall
  intro s
  have hs : SmoothEnergy (y+s • v) := fun m => x_add (hy m) (x_smul s (hv m))
  change assembledSlice c
    (coordinates 2 (DS.translate (-x) y + s • DS.translate (-x) v),
      auxShift x b + s • auxShift x a) i j r =
    assembledSlice c (coordinates 2 (y+s • v),b+s • a) i j (r+x)
  have hShift : auxShift x (b+s • a) = auxShift x b + s • auxShift x a := by
    rw [map_add,map_smul]
  rw [← translate_slice_line, ← hShift,
    assembled_slice_chart_value c (smoothEnergy_translate hs (-x)),
    assembled_slice_chart_value c hs, realizeAux_shift, liftMetric_shift]

/-- Joint smoothness of the full metric and scalar response in the sourced
stationary chart follows from the weighted free coordinates and the auxiliary
translation orbit. -/
theorem stationarySourcedSliceFields_contDiffOn {c : Constants} (B : StationaryEnergy c)
    {y v : ℝ → Amp} {a : ℝ → Auxiliary 2} {I : Set ℝ}
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hv : ∀ t ∈ I, SmoothEnergy (v t))
    (hY : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I)
    (hV : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ v) I)
    (ha : ContDiffOn ℝ ∞ (fun p : ScalarModel.Four => auxShift p.2 (a p.1)) (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (stationarySourcedSliceFields B y v a).1 (I ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (stationarySourcedSliceFields B y v a).2 (I ×ˢ univ) := by
  let D : Set ScalarModel.Four := I ×ˢ univ
  let Q (p : ScalarModel.Four) := coordinates 2 (DS.translate (-p.2) (y p.1))
  let U (p : ScalarModel.Four) := coordinates 2 (DS.translate (-p.2) (v p.1))
  let P (p : ScalarModel.Four) : FieldInput := (Q p,B.w (Q p))
  let V (p : ScalarModel.Four) : FieldInput :=
    (U p, fderiv ℝ B.w (Q p) (U p) + auxShift p.2 (a p.1))
  let flip (p : ScalarModel.Four) : ScalarModel.Four := (p.1,-p.2)
  have hFlip : ContDiff ℝ ∞ flip := contDiff_fst.prodMk contDiff_snd.neg
  have hFlipMap : MapsTo flip D D := fun _ hp => ⟨hp.1,mem_univ _⟩
  let Qt (p : ScalarModel.Four) := coordinates 2 (DS.translate p.2 (y p.1))
  let Ut (p : ScalarModel.Four) := coordinates 2 (DS.translate p.2 (v p.1))
  have hQt : ContDiffOn ℝ ∞ Qt D :=
    contDiffOn_joint_translate (I := I) (f := y) (fun t ht => (hy t ht).2) hY 2
  have hUt : ContDiffOn ℝ ∞ Ut D := contDiffOn_joint_translate (I := I) (f := v) hv hV 2
  have hQ : ContDiffOn ℝ ∞ Q D := by
    change ContDiffOn ℝ ∞ (Qt ∘ flip) D
    exact hQt.comp hFlip.contDiffOn hFlipMap
  have hU : ContDiffOn ℝ ∞ U D := by
    change ContDiffOn ℝ ∞ (Ut ∘ flip) D
    exact hUt.comp hFlip.contDiffOn hFlipMap
  have hQmap : MapsTo Q D (Metric.ball 0 B.radius) := by
    intro p hp
    apply reading_coordinates_ball B
    exact ⟨X_translate (hy p.1 hp.1).1.1 _, by
      rw [xNorm_translate]
      exact (hy p.1 hp.1).1.2⟩
  have hW : ContDiffOn ℝ ∞ B.w (Metric.ball 0 B.radius) :=
    fun q hq => (B.graph_analytic q hq).contDiffAt.contDiffWithinAt
  have hDW : ContDiffOn ℝ ∞ (fderiv ℝ B.w) (Metric.ball 0 B.radius) :=
    fun q hq =>
      (((B.graph_analytic q hq).contDiffAt : ContDiffAt ℝ ∞ B.w q).fderiv_right
        (m := ∞) (by simp)).contDiffWithinAt
  have hP : ContDiffOn ℝ ∞ P D := hQ.prodMk (hW.comp hQ hQmap)
  have hVV : ContDiffOn ℝ ∞ V D := hU.prodMk (((hDW.comp hQ hQmap).clm_apply hU).add ha)
  let M (p : ScalarModel.Four) := sliceChartMetricTangent c (P p) (V p) 0
  have hEntry (i j : Index) : ContDiffOn ℝ ∞ (fun p => M p i j) D := by
    let ev : (Space3 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ 0
    have hF := (assembledSlice_contDiff c i j).fderiv_right (m := ∞) (by simp)
    have hDF : ContDiffOn ℝ ∞
        (fun p => fderiv ℝ (fun q => assembledSlice c q i j) (P p) (V p)) D :=
      (hF.comp_contDiffOn hP).clm_apply hVV
    exact ev.contDiff.comp_contDiffOn hDF
  have hM : ContDiffOn ℝ ∞ M D := by
    let e : (Index → Index → ℝ) ≃L[ℝ] Tensor :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have hEntries : ContDiffOn ℝ ∞ (fun p i j => M p i j) D :=
      contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hEntry i j
    exact e.contDiff.comp_contDiffOn hEntries
  refine ⟨hM.congr ?_,?_⟩
  · intro p hp
    let q := coordinates 2 (y p.1)
    let b := B.w q
    let w := fderiv ℝ B.w q (coordinates 2 (v p.1)) + a p.1
    have he : V p = (U p, auxShift p.2 w) := by
      apply Prod.ext
      · rfl
      · change fderiv ℝ B.w (Q p) (U p) + auxShift p.2 (a p.1) = auxShift p.2 w
        rw [show fderiv ℝ B.w (Q p) (U p) = auxShift p.2
          (fderiv ℝ B.w q (coordinates 2 (v p.1))) from
          stationaryGraph_tangent_translate B (hy p.1 hp.1).1 (hv p.1 hp.1 2) p.2, ← map_add]
    have he' : P p = (Q p,auxShift p.2 b) :=
      Prod.ext rfl (B.graph_translate (hy p.1 hp.1).1 p.2)
    have hm := sliceChartMetricTangent_translate c (hy p.1 hp.1).2 (hv p.1 hp.1) b w p.2 0
    change sliceChartMetricTangent c (q,b)
      (stationarySliceChartDirection B (y p.1) (v p.1) + ((0,a p.1) : FieldInput)) p.2 =
        sliceChartMetricTangent c (P p) (V p) 0
    rw [he', he, show stationarySliceChartDirection B (y p.1) (v p.1) + ((0,a p.1) : FieldInput) =
      (coordinates 2 (v p.1),w) from Prod.ext (add_zero _) rfl]
    simpa only [zero_add] using hm.symm
  · let ev : (Space3 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ 0
    apply ((ev.comp strongReadingScalar).contDiff.comp_contDiffOn hU).congr
    intro p hp
    change strongReadingScalar (coordinates 2 (v p.1) + 0) p.2 = strongReadingScalar (U p) 0
    rw [add_zero, strongReadingScalar_eq (hv p.1 hp.1),
      show U p = coordinates 2 (DS.translate (-p.2) (v p.1)) from rfl,
      strongReadingScalar_eq (smoothEnergy_translate (hv p.1 hp.1) (-p.2)),
      position_translate_neg, zero_add]

end QG.Scalar.Fields
