import QG.Scalar.Fields.Slices.SliceFourierLoad
import QG.Scalar.Fields.Slices.Source
import QG.Scalar.Fields.Reconstruction.ReadingFields
import QG.Scalar.Fields.Reconstruction.AuxiliaryAction
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! First variation of the compact source reading on the zero-source stationary graph. -/

noncomputable section
open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology ContDiff ComplexConjugate Matrix.Norms.Frobenius

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private abbrev SpatialValue := Space3 →ᵇ ℝ

private theorem weightedValue_integrable {a : Space3 → ℝ} (ha : Integrable a)
    (f : SpatialValue) : Integrable (fun r => a r * f r) := by
  apply (ha.norm.mul_const ‖f‖).mono'
    (ha.aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun r => by
    change ‖a r * f r‖ ≤ ‖a r‖ * ‖f‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm r) (norm_nonneg _)

def weightedValue (a : Space3 → ℝ) (ha : Integrable a) : SpatialValue →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ r, a r * f r
      map_add' := fun f g => by
        simp only [BoundedContinuousFunction.add_apply, mul_add]
        exact integral_add (weightedValue_integrable ha f) (weightedValue_integrable ha g)
      map_smul' := fun s f => by
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext r
        ring }
    (∫ r, ‖a r‖) (fun f => by
      calc
        _ ≤ ∫ r, ‖a r * f r‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ r, ‖a r‖ * ‖f‖ :=
          integral_mono (weightedValue_integrable ha f).norm (ha.norm.mul_const _)
            (fun r => by rw [norm_mul]; exact
              mul_le_mul_of_nonneg_left (f.norm_coe_le_norm r) (norm_nonneg _))
        _ = _ := integral_mul_const _ _)

private def spatialValue (L : FieldInput →L[ℝ] ScalarCompletion 2) : FieldInput →L[ℝ] SpatialValue :=
  scalarDerivativeBCF [] (by simp) ∘L L

private def sliceSpatialMetric (c : Constants) (p : FieldInput) (i j : Axis) : SpatialValue :=
  BoundedContinuousFunction.const Space3 (kr i j) + spatialValue (metricInput c i j) p

private def sliceLapse (p : FieldInput) : SpatialValue :=
  1 + spatialValue lapseInput p

def sliceShift (p : FieldInput) (i : Axis) : SpatialValue :=
  spatialValue (shiftInput i) p

private def sliceLoweredShift (c : Constants) (p : FieldInput) (i : Axis) : SpatialValue :=
  ∑ j, sliceSpatialMetric c p i j * sliceShift p j

/-- Strong chart spacetime metric assembled from its spatial metric, lapse and shift. -/
def assembledSlice (c : Constants) (p : FieldInput) (i j : Index) : SpatialValue :=
  Fin.cases (Fin.cases (-(sliceLapse p)^2 +
    ∑ k, sliceLoweredShift c p k * sliceShift p k) (sliceLoweredShift c p))
    (fun k => Fin.cases (sliceLoweredShift c p k) (sliceSpatialMetric c p k)) i j

private theorem assembledSlice_apply (c : Constants) (p : FieldInput) (i j : Index) (r : Space3) :
    assembledSlice c p i j r =
      ScalarModel.assemble (fieldValues c p r).metric (1 + (fieldValues c p r).lapseCorrection)
        (fieldValues c p r).shift i j := by
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [assembledSlice, sliceLoweredShift, sliceLapse, sliceShift, sliceSpatialMetric,
      spatialValue, ScalarModel.assemble, fieldValues, scalarValue, pow_two,
      BoundedContinuousFunction.sum_apply]

/-- The assembled spacetime metric is smooth in the strong chart. -/
theorem assembledSlice_contDiff (c : Constants) (i j : Index) :
    ContDiff ℝ ∞ (fun p => assembledSlice c p i j) := by
  have hg (i j : Axis) : ContDiff ℝ ∞ (fun p => sliceSpatialMetric c p i j) :=
    contDiff_const.add (spatialValue (metricInput c i j)).contDiff
  have hn : ContDiff ℝ ∞ sliceLapse := contDiff_const.add (spatialValue lapseInput).contDiff
  have hv (i : Axis) : ContDiff ℝ ∞ (fun p => sliceShift p i) :=
    (spatialValue (shiftInput i)).contDiff
  have hb (i : Axis) : ContDiff ℝ ∞ (fun p => sliceLoweredShift c p i) :=
    ContDiff.sum fun j _ => (hg i j).mul (hv j)
  induction i using Fin.cases <;> induction j using Fin.cases
  · exact (hn.pow 2).neg.add (ContDiff.sum fun k _ => (hb k).mul (hv k))
  · exact hb _
  · exact hb _
  · exact hg _ _

def sliceWeight (J : Source) (t : ℝ) (ρ : Space3 → ℝ)
    (i j : Index) (r : Space3) : ℝ := J.1 (t, r) i j * ρ r

def sliceScalarWeight (J : Source) (t : ℝ) (ρ : Space3 → ℝ) (r : Space3) : ℝ :=
  J.2 (t, r) * ρ r

/-- Strong chart reading with the background density held fixed. -/
def strongSliceReading (c : Constants) (J : Source) (t : ℝ) (ρ : Space3 → ℝ)
    (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) (p : FieldInput) : ℝ :=
  (∑ i, ∑ j, weightedValue _ (hm i j) (assembledSlice c p i j)) +
    weightedValue _ hs (strongReadingScalar p.1)

theorem strongSliceReading_contDiff (c : Constants) (J : Source) (t : ℝ) (ρ : Space3 → ℝ)
    (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) :
    ContDiff ℝ ∞ (strongSliceReading c J t ρ hm hs) :=
  (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (weightedValue _ (hm i j)).contDiff.comp (assembledSlice_contDiff c i j)).add
    ((weightedValue _ hs).contDiff.comp
      (strongReadingScalar.contDiff.comp contDiff_fst))

theorem strongSliceReading_eq (c : Constants) (J : Source) (t : ℝ) (ρ : Space3 → ℝ)
    (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) {y : Amp} (hy : SmoothEnergy y)
    (p : Auxiliary 2) :
    strongSliceReading c J t ρ hm hs (coordinates 2 y, p) =
      ∫ r, (contract (J.1 (t,r)) (liftMetric c y (realizeAux p) r) +
        J.2 (t,r) * position y sc r) * ρ r := by
  let q : FieldInput := (coordinates 2 y, p)
  let M (i j : Index) (r : Space3) := sliceWeight J t ρ i j r * assembledSlice c q i j r
  let S (r : Space3) := sliceScalarWeight J t ρ r * strongReadingScalar q.1 r
  have hM (i j : Index) : Integrable (M i j) := weightedValue_integrable (hm i j) _
  have hS : Integrable S := weightedValue_integrable hs _
  change (∑ i, ∑ j, ∫ r, M i j r) + (∫ r, S r) = _
  simp_rw [← integral_finsetSum _ (fun j _ => hM _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hM i j)),
    ← integral_add (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hM i j))) hS]
  congr 1
  funext r
  have hmetric (i j : Index) : assembledSlice c q i j r = liftMetric c y (realizeAux p) r i j := by
    rw [assembledSlice_apply, show q = (coordinates 2 y,p) from rfl,
      fieldValues_eq_baseDensityValues c hy]
    rfl
  simp only [M, S, hmetric, q, strongReadingScalar_eq hy, sliceWeight, sliceScalarWeight,
    contract, add_mul, Finset.sum_mul]
  simp only [mul_assoc, mul_comm (ρ r)]

/-- The strong coordinate tangent carried by a canonical label. -/
def sliceLabelPhase (c : Constants) : Label →ₗ[ℝ] Phase where
  toFun z := coordinates 2 (energyData c z)
  map_add' z w := by
    have h : energyData c (z + w) = energyData c z + energyData c w := by
      funext k
      simp only [energyData, amplitude_add_label, toEnergy, weightedAmp, Pi.add_apply, smul_add]
    rw [h, coordinates_add (Canonical.CarrierLabels.smoothLabels c z 2)
      (Canonical.CarrierLabels.smoothLabels c w 2)]
  map_smul' s z := by
    rw [energyData_smul, coordinates_smul s (Canonical.CarrierLabels.smoothLabels c z 2)]
    rfl

private theorem sliceCoordinateLine (c : Constants) {y : Amp} (hy : SmoothEnergy y) (z : Label)
    (s : ℝ) :
    coordinates 2 (y + s • energyData c z) = coordinates 2 y + s • sliceLabelPhase c z := by
  have hz := Canonical.CarrierLabels.smoothLabels c z 2
  rw [coordinates_add (hy 2) (x_smul s hz), coordinates_smul s hz]
  rfl

private theorem sliceSmoothLine (c : Constants) {y : Amp} (hy : SmoothEnergy y) (z : Label)
    (s : ℝ) : SmoothEnergy (y + s • energyData c z) :=
  fun m => x_add (hy m) (x_smul s (Canonical.CarrierLabels.smoothLabels c z m))

/-- The frozen source load at a selected point of the zero-source graph. -/
def strongSliceLoad {c : Constants} (B : StationaryEnergy c) (J : Source) (t : ℝ)
    (ρ : Space3 → ℝ) (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) (p : Phase) : FieldInput →L[ℝ] ℝ :=
  fderiv ℝ (strongSliceReading c J t ρ hm hs) (p, B.w p)

/-- The label first variation, with the derivative of the selected graph in
its auxiliary component. -/
def physicalSliceVariation {c : Constants} (B : StationaryEnergy c) (J : Source) (t : ℝ)
    (ρ : Space3 → ℝ) (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) (p : Phase) : Label →ₗ[ℝ] ℝ :=
  ((strongSliceLoad B J t ρ hm hs p).comp
    ((ContinuousLinearMap.id ℝ Phase).prod (fderiv ℝ B.w p))).toLinearMap.comp (sliceLabelPhase c)

theorem physicalSliceVariation_split {c : Constants} (B : StationaryEnergy c) (J : Source) (t : ℝ)
    (ρ : Space3 → ℝ) (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) (p : Phase) (z : Label) :
    physicalSliceVariation B J t ρ hm hs p z =
      strongSliceLoad B J t ρ hm hs p (sliceLabelPhase c z, 0) +
      strongSliceLoad B J t ρ hm hs p (0, fderiv ℝ B.w p (sliceLabelPhase c z)) := by
  change strongSliceLoad B J t ρ hm hs p (sliceLabelPhase c z, fderiv ℝ B.w p (sliceLabelPhase c z)) = _
  rw [← map_add]
  congr 1; simp

private theorem sliceWeights_integrable {J : Source} {t : ℝ} {ρ : Space3 → ℝ}
    (hm : MetricSource J.1) (hs : HasCompactSupport J.2) (hsc : Continuous J.2)
    (hρ : Continuous ρ) :
    (∀ i j, Integrable (sliceWeight J t ρ i j)) ∧ Integrable (sliceScalarWeight J t ρ) := by
  let g : Space3 → Four := fun r => (t, r)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hc : Continuous (J.1 ∘ g) := ((hm.2.1 0).continuous).comp hg
  constructor
  · intro i j
    have hentry : Continuous (fun r => J.1 (t,r) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hc)
    refine (hentry.mul hρ).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hm.1.image continuous_snd) fun r hr => ?_
    have hp : (t,r) ∉ tsupport J.1 := fun hp => hr ⟨(t,r), hp, rfl⟩
    simp [image_eq_zero_of_notMem_tsupport hp]
  · refine ((hsc.comp hg).mul hρ).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (hs.image continuous_snd) fun r hr => ?_
    have hp : (t,r) ∉ tsupport J.2 := fun hp => hr ⟨(t,r), hp, rfl⟩
    change J.2 (t,r) * ρ r = 0
    simp [image_eq_zero_of_notMem_tsupport hp]

/-- The two integrable loads for a complete compact observation at one time. -/
theorem completeSource_sliceWeights_integrable {g : Metric4} {φ : Function4} {I : Set ℝ}
    {J : Source} (hJ : CompleteSource g φ I J) {t : ℝ} {ρ : Space3 → ℝ}
    (hρ : Continuous ρ) :
    (∀ i j, Integrable (sliceWeight J t ρ i j)) ∧ Integrable (sliceScalarWeight J t ρ) :=
  sliceWeights_integrable hJ.1 hJ.2.1 (hJ.2.2.1 0).continuous hρ

/-- The physical background mass element is a continuous spatial weight. -/
theorem physicalSliceDensity_continuous {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y) :
    Continuous (fun r => massElement (liftMetric c y (B.lift y) r)) := by
  have hp := reading_coordinates_ball B hy
  have hmetric (i j : Index) : Continuous (fun r => liftMetric c y (B.lift y) r i j) := by
    simp_rw [← strongReadingMetric_eq B hys]
    exact continuous_iff_continuousAt.mpr fun r =>
      (strongReadingMetric_continuousAt B (p := (coordinates 2 y, r)) hp i j).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hdet : Continuous (fun r => (liftMetric c y (B.lift y) r).det) := by
    simp only [Matrix.det_apply']
    exact continuous_finsetSum _ fun s _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => hmetric (s i) i)
  exact Real.continuous_sqrt.comp hdet.neg

/-- The chain rule differentiates the actual matched branch reading, with
the actual metric and scalar and with the background density held fixed. -/
theorem sliceReading_hasDerivAt_of_matched {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hlift : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    {y : Amp} (hy : inBall e.radius y) (hys : SmoothEnergy y)
    (J : Source) (t : ℝ) (z : Label)
    (hm : ∀ i j, Integrable (sliceWeight J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) i j))
    (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c y (B.lift y) r)))) :
    HasDerivAt (sliceReading e J t y z)
      (physicalSliceVariation B J t (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs
        (coordinates 2 y) z) 0 := by
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  let q := coordinates 2 y
  let v := sliceLabelPhase c z
  let line := fun s : ℝ => q + s • v
  let graph := fun s : ℝ => (line s, B.w (line s))
  have h0 : line 0 = q := by simp [line]
  have hline : HasDerivAt line v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    rwa [one_smul] at h
  have hq : q ∈ Metric.ball 0 B.radius :=
    reading_coordinates_ball B ⟨hy.1, hy.2.trans_le hr⟩
  have hw : HasFDerivAt B.w (fderiv ℝ B.w q) q :=
    (B.graph_analytic q hq).differentiableAt.hasFDerivAt
  have hwline : HasFDerivAt B.w (fderiv ℝ B.w q) (line 0) := by rw [h0]; exact hw
  have hg : HasDerivAt graph (v, fderiv ℝ B.w q v) 0 :=
    hline.prodMk (hwline.comp_hasDerivAt 0 hline)
  have hG : HasFDerivAt (strongSliceReading c J t ρ hm hs)
      (strongSliceLoad B J t ρ hm hs q) (graph 0) := by
    simp only [graph, h0, strongSliceLoad]
    exact ((strongSliceReading_contDiff c J t ρ hm hs).differentiable (by simp) _).hasFDerivAt
  refine (hG.comp_hasDerivAt 0 hg).congr_of_eventuallyEq ?_
  filter_upwards [branch_variation e hy hys (Canonical.CarrierLabels.smoothLabels c z)] with s hb
  let ys := y + s • energyData c z
  have hys' : SmoothEnergy ys := sliceSmoothLine c hys z s
  have hysL : e.lift ys = B.lift ys := hlift ys hb.ball hys'
  have he : coordinates 2 ys = line s := sliceCoordinateLine c hys z s
  change sliceReading e J t y z s = strongSliceReading c J t ρ hm hs (graph s)
  rw [show graph s = (coordinates 2 ys, B.w (coordinates 2 ys)) by simp only [graph, he],
    strongSliceReading_eq _ _ _ _ _ _ hys']
  have hreal : realizeAux (B.w (coordinates 2 ys)) = e.lift ys := hysL.symm
  rw [hreal]
  simp only [sliceReading, hlift y hy hys, ρ, ys]

/-- The mixed and auxiliary Hessian blocks obey the differentiated
stationarity equation on every smooth canonical label direction. -/
theorem stationarySlice_linearized {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    (z : Label) (u : Auxiliary 2) :
    let q := coordinates 2 y
    let v := sliceLabelPhase c z
    let H := fderiv ℝ (fderiv ℝ B.A) (q, B.w q)
    H (0, fderiv ℝ B.w q v) (0,u) = -H (v,0) (0,u) := by
  let q := coordinates 2 y
  let v := sliceLabelPhase c z
  let line := fun s : ℝ => q + s • v
  let graph := fun s : ℝ => (line s, B.w (line s))
  let p := (q, B.w q)
  let H := fderiv ℝ (fderiv ℝ B.A) p
  have h0 : line 0 = q := by simp [line]
  have hg0 : graph 0 = p := by simp only [graph, h0, p]
  have hline : HasDerivAt line v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    rwa [one_smul] at h
  have hq := reading_coordinates_ball B hy
  have hw : HasFDerivAt B.w (fderiv ℝ B.w q) (line 0) := by
    rw [h0]
    exact (B.graph_analytic q hq).differentiableAt.hasFDerivAt
  have hg : HasDerivAt graph (v, fderiv ℝ B.w q v) 0 :=
    hline.prodMk (hw.comp_hasDerivAt 0 hline)
  have hp : p ∈ Metric.ball 0 (2 * B.radius) := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact (max_le ((coordinates_norm_le_xNorm hy.1).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left (xNorm_nonneg 2 y))).trans_lt (B.graph_in_action y hy)
  have hA : HasFDerivAt (fderiv ℝ B.A) H (graph 0) := by
    rw [hg0]
    have h₂ : ContDiffAt ℝ 2 B.A p := (B.action_analytic p hp).contDiffAt
    have h : ContDiffAt ℝ 1 (fderiv ℝ B.A) p := h₂.fderiv_right le_rfl
    exact (h.differentiableAt one_ne_zero).hasFDerivAt
  have hC := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := fderiv ℝ B.A) (l' := H)
    (f := graph) (f' := (v, fderiv ℝ B.w q v)) (0 : ℝ) hA hg
  have hd : HasDerivAt (fun s => fderiv ℝ B.A (graph s) (0,u))
      (H (v, fderiv ℝ B.w q v) (0,u)) 0 := by
    have h := hC.clm_apply (hasDerivAt_const (0 : ℝ) ((0,u) : FieldInput))
    rwa [map_zero, add_zero] at h
  have hz : (fun s : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun s => fderiv ℝ B.A (graph s) (0,u) := by
    filter_upwards [energy_ray_ball hy (Canonical.CarrierLabels.smoothLabels c z 2)] with s hb
    let ys := y + s • energyData c z
    have he : coordinates 2 ys = line s := sliceCoordinateLine c hys z s
    change 0 = fderiv ℝ B.A (graph s) (0,u)
    rw [show graph s = (coordinates 2 ys, B.w (coordinates 2 ys)) by simp only [graph, he]]
    exact (stationary_action_aux_fderiv B hb (sliceSmoothLine c hys z s) u).symm
  have hd0 : H (v, fderiv ℝ B.w q v) (0,u) = 0 :=
    (hd.congr_of_eventuallyEq hz).unique (hasDerivAt_const _ _)
  rw [show (v, fderiv ℝ B.w q v) = ((v,0) : FieldInput) + (0, fderiv ℝ B.w q v) by simp,
    map_add, add_apply, add_eq_zero_iff_eq_neg'] at hd0
  exact hd0


def freeMetricTangent (c : Constants) (v : Phase) (i j : Axis) : SpatialValue :=
  spatialValue (metricInput c i j) (v,0)

def freeShiftTangent (c : Constants) (p : FieldInput) (v : Phase) (i : Axis) : SpatialValue :=
  ∑ j, freeMetricTangent c v i j * sliceShift p j

def freeAssembledTangent (c : Constants) (p : FieldInput) (v : Phase)
    (i j : Index) : SpatialValue :=
  Fin.cases (Fin.cases (∑ k, freeShiftTangent c p v k * sliceShift p k)
    (freeShiftTangent c p v))
    (fun k => Fin.cases (freeShiftTangent c p v k) (freeMetricTangent c v k)) i j

private theorem freeAssembledTangent_hasDerivAt (c : Constants) (p : FieldInput)
    (v : Phase) (i j : Index) :
    HasDerivAt (fun s : ℝ => assembledSlice c (p + s • ((v,0) : FieldInput)) i j)
      (freeAssembledTangent c p v i j) 0 := by
  let u : FieldInput := (v,0)
  let line := fun s : ℝ => p + s • u
  have hline : HasDerivAt line u 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add p
    rwa [one_smul] at h
  have hL (L : FieldInput →L[ℝ] ScalarCompletion 2) :
      HasDerivAt (fun s => spatialValue L (line s)) (spatialValue L u) 0 :=
    (spatialValue L).hasFDerivAt.comp_hasDerivAt 0 hline
  have hh (i j : Axis) : HasDerivAt (fun s => sliceSpatialMetric c (line s) i j)
      (freeMetricTangent c v i j) 0 :=
    (hL (metricInput c i j)).const_add _
  have hN : HasDerivAt (fun s => sliceLapse (line s)) 0 0 := by
    have hz : spatialValue lapseInput u = 0 := by
      change scalarDerivativeBCF [] (by simp) (slot (true,none) (0 : Auxiliary 2)) = 0
      rw [map_zero, map_zero]
    have h := (hL lapseInput).const_add 1
    rw [hz] at h
    exact h
  have hV (i : Axis) : HasDerivAt (fun s => sliceShift (line s) i) 0 0 := by
    have hz : spatialValue (shiftInput i) u = 0 := by
      change scalarDerivativeBCF [] (by simp) (slot (true,some i) (0 : Auxiliary 2)) = 0
      rw [map_zero, map_zero]
    have h := hL (shiftInput i)
    rw [hz] at h
    exact h
  have h0 : line 0 = p := by simp [line]
  have hb (i : Axis) : HasDerivAt (fun s => sliceLoweredShift c (line s) i)
      (freeShiftTangent c p v i) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have h := (hh i j).fun_mul (hV j)
    rw [h0, mul_zero, add_zero] at h
    exact h
  induction i using Fin.cases <;> induction j using Fin.cases
  · have ht : HasDerivAt (fun s => -(sliceLapse (line s)) ^ 2) 0 0 := by
      have h := (hN.fun_pow 2).neg
      rw [mul_zero, neg_zero] at h
      exact h
    have hbV : HasDerivAt (fun s => ∑ k, sliceLoweredShift c (line s) k * sliceShift (line s) k)
        (∑ k, freeShiftTangent c p v k * sliceShift p k) 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      have h := (hb k).fun_mul (hV k)
      rw [h0, mul_zero, add_zero] at h
      exact h
    have h := ht.fun_add hbV
    rw [zero_add] at h
    exact h
  · exact hb _
  · exact hb _
  · exact hh _ _

theorem strongSliceLoad_free_eq {c : Constants} (B : StationaryEnergy c)
    (J : Source) (t : ℝ) (ρ : Space3 → ℝ) (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
    (hs : Integrable (sliceScalarWeight J t ρ)) (p v : Phase) :
    strongSliceLoad B J t ρ hm hs p (v,0) =
      (∑ i, ∑ j, weightedValue _ (hm i j) (freeAssembledTangent c (p,B.w p) v i j)) +
      weightedValue _ hs (strongReadingScalar v) := by
  let P : FieldInput := (p,B.w p)
  let u : FieldInput := (v,0)
  let line := fun s : ℝ => P + s • u
  have hline : HasDerivAt line u 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add P
    rwa [one_smul] at h
  have h0 : line 0 = P := by simp [line]
  have hS : HasFDerivAt (strongSliceReading c J t ρ hm hs)
      (strongSliceLoad B J t ρ hm hs p) (line 0) := by
    rw [h0]
    exact ((strongSliceReading_contDiff c J t ρ hm hs).differentiable (by simp) _).hasFDerivAt
  have hM (i j : Index) := (weightedValue _ (hm i j)).hasFDerivAt.comp_hasDerivAt 0
    (freeAssembledTangent_hasDerivAt c P v i j)
  let S := (weightedValue _ hs).comp (strongReadingScalar.comp
    (ContinuousLinearMap.fst ℝ Phase (Auxiliary 2)))
  have hscalar := S.hasFDerivAt.comp_hasDerivAt 0 hline
  exact (hS.comp_hasDerivAt 0 hline).unique
    ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hM i j).add hscalar)

theorem freeMetricTangent_label {c : Constants} (z : Label) (i j : Axis) (r : Space3) :
    freeMetricTangent c (sliceLabelPhase c z) i j r =
      c.kappa * position (energyData c z) (tt i j) r := by
  have h := congrArg (fun V : DensityValues => V.metric i j)
    (fieldValues_eq_baseDensityValues c (Canonical.CarrierLabels.smoothLabels c z) 0 r)
  change kr i j + freeMetricTangent c (sliceLabelPhase c z) i j r = _ at h
  have hz : realizeAux (0 : Auxiliary 2) = 0 := by
    simp [realizeAux, BoundedContinuousFunction.coe_zero]
    rfl
  rw [hz] at h
  change kr i j + freeMetricTangent c (sliceLabelPhase c z) i j r =
    (1 + 0) * kr i j + c.kappa * position (energyData c z) (tt i j) r at h
  simpa only [add_zero, one_mul, add_right_inj] using h


/-- A real label functional bounded in the ordinary one-particle norm. -/
def OrdinarySliceBound (c : Constants) (F : Label → ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ z : Label, |F z| ≤ C * normAmp (amplitude c.hbar z)

private theorem ordinarySliceBound_add {c : Constants} {F G : Label → ℝ}
    (hF : OrdinarySliceBound c F) (hG : OrdinarySliceBound c G) :
    OrdinarySliceBound c (fun z => F z + G z) := by
  obtain ⟨C,hC,hF⟩ := hF
  obtain ⟨D,hD,hG⟩ := hG
  exact ⟨C + D, add_nonneg hC hD, fun z => (abs_add_le _ _).trans
    (by rw [add_mul]; exact add_le_add (hF z) (hG z))⟩

private theorem ordinarySliceBound_sum {c : Constants} {ι : Type*}
    (s : Finset ι) {F : ι → Label → ℝ} (hF : ∀ i ∈ s, OrdinarySliceBound c (F i)) :
    OrdinarySliceBound c (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      ordinarySliceBound_add (hF i (Finset.mem_insert_self _ _))
        (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem ordinarySliceBound_const_mul {c : Constants} {F : Label → ℝ}
    (hF : OrdinarySliceBound c F) (a : ℝ) :
    OrdinarySliceBound c (fun z => a * F z) := by
  obtain ⟨C,hC,hF⟩ := hF
  refine ⟨|a| * C, by positivity, fun z => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hF z) (abs_nonneg _)

private theorem ordinarySliceBound_position (c : Constants) (i : Component)
    {a : Space3 → ℝ} (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    OrdinarySliceBound c (fun z => ∫ r, a r * position (energyData c z) i r) := by
  let q := hk.toSchwartzMap ha
  obtain ⟨C,hC,h⟩ := slicePosition_test_bound c i q
  refine ⟨C,hC,fun z => ?_⟩
  have hq (r : Space3) : q r = a r := rfl
  simpa only [hq, mul_comm (a _) (position (energyData c z) i _)] using h z

private theorem freeMetricTangent_bound (c : Constants) (i j : Axis)
    {a : Space3 → ℝ} (ha : ContDiff ℝ ∞ a) (hK : HasCompactSupport a)
    (b : SpatialValue) (hb : ContDiff ℝ ∞ (b : Space3 → ℝ)) :
    OrdinarySliceBound c (fun z =>
      weightedValue a (ha.continuous.integrable_of_hasCompactSupport hK)
        (freeMetricTangent c (sliceLabelPhase c z) i j * b)) := by
  have h := ordinarySliceBound_const_mul
    (ordinarySliceBound_position c (tt i j) (ha.mul hb) hK.mul_right) c.kappa
  convert h using 1
  funext z
  change (∫ r, a r * (freeMetricTangent c (sliceLabelPhase c z) i j * b) r) = _
  rw [← integral_const_mul]
  congr 1
  funext r
  rw [BoundedContinuousFunction.mul_apply, freeMetricTangent_label]
  ring

private theorem sliceMetricWeight_smoothCompact {J : Source} {t : ℝ} {ρ : Space3 → ℝ}
    (hJ : MetricSource J.1) (hρ : ContDiff ℝ ∞ ρ) (i j : Index) :
    ContDiff ℝ ∞ (sliceWeight J t ρ i j) ∧ HasCompactSupport (sliceWeight J t ρ i j) := by
  let g : Space3 → Four := fun r => (t, r)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  let entry : Tensor →L[ℝ] ℝ :=
    ({ toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hM : ContDiff ℝ ∞ J.1 := contDiff_infty.mpr hJ.2.1
  refine ⟨(entry.contDiff.comp (hM.comp hg)).mul hρ, ?_⟩
  refine HasCompactSupport.intro (hJ.1.image continuous_snd) fun r hr => ?_
  have hp : (t,r) ∉ tsupport J.1 := fun hp => hr ⟨(t,r), hp, rfl⟩
  simp [sliceWeight, image_eq_zero_of_notMem_tsupport hp]

private theorem sliceScalarWeight_smoothCompact {J : Source} {t : ℝ} {ρ : Space3 → ℝ}
    (hJ : HasCompactSupport J.2) (hS : ContDiff ℝ ∞ J.2) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ (sliceScalarWeight J t ρ) ∧ HasCompactSupport (sliceScalarWeight J t ρ) := by
  let g : Space3 → Four := fun r => (t, r)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  refine ⟨(hS.comp hg).mul hρ, ?_⟩
  refine HasCompactSupport.intro (hJ.image continuous_snd) fun r hr => ?_
  have hp : (t,r) ∉ tsupport J.2 := fun hp => hr ⟨(t,r), hp, rfl⟩
  simp [sliceScalarWeight, image_eq_zero_of_notMem_tsupport hp]

theorem physicalSliceValues_smooth {c : Constants} (B : StationaryEnergy c)
    {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y) :
    ContDiff ℝ ∞ (fun r => massElement (liftMetric c y (B.lift y) r)) ∧
      ∀ i : Axis, ContDiff ℝ ∞ (sliceShift (coordinates 2 y, B.w (coordinates 2 y)) i :
        Space3 → ℝ) := by
  let a := B.lift y
  have hstat := (B.constrained y hy hys).1
  have hu : ContDiff ℝ ∞ a.1.1 := contDiff_infty.mpr
    (hstat.regular _ (auxiliarySlot_mem a (false,none))).1
  have hn : ContDiff ℝ ∞ (fun r => 1 + a.2.1 r) := contDiff_const.add
    (contDiff_infty.mpr (hstat.regular _ (auxiliarySlot_mem a (true,none))).1)
  have hv (i : Axis) : ContDiff ℝ ∞ (a.2.2 i) := contDiff_infty.mpr
    (hstat.regular _ (auxiliarySlot_mem a (true,some i))).1
  have hp (i : Component) : ContDiff ℝ ∞ (position y i) := by
    have h := position_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => y)
      (fun _ _ => hys) (fun _ => contDiff_const.contDiffOn) i
    rw [Set.univ_prod_univ, contDiffOn_univ] at h
    exact h.comp (f := fun r : Space3 => ((0 : ℝ), r)) (contDiff_const.prodMk contDiff_id)
  have hh (i j : Axis) : ContDiff ℝ ∞ (fun r => spatialMetric c y a r i j) :=
    ((contDiff_const.add hu).mul contDiff_const).add (contDiff_const.mul (hp (tt i j)))
  have hb (i : Axis) : ContDiff ℝ ∞ (fun r => ∑ j, spatialMetric c y a r i j * a.2.2 j r) :=
    ContDiff.sum fun j _ => (hh i j).mul (hv j)
  have hmetric (i j : Index) : ContDiff ℝ ∞ (fun r => liftMetric c y a r i j) := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hn.pow 2).neg.add (ContDiff.sum fun k _ => (hb k).mul (hv k))
    · exact hb _
    · exact hb _
    · exact hh _ _
  refine ⟨?_, hv⟩
  have hdet : ContDiff ℝ ∞ (fun r => (liftMetric c y a r).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun s _ => contDiff_const.mul
      (contDiff_prod fun _ _ => hmetric _ _)
  refine hdet.neg.sqrt fun r => neg_ne_zero.mpr ?_
  simpa only [Pi.zero_apply, add_zero, a, StationaryEnergy.lift] using (hstat.margins r).2.2.2.ne

theorem strongSliceLoad_free_bound {c : Constants} (B : StationaryEnergy c)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (t : ℝ) {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    (hm : ∀ i j, Integrable (sliceWeight J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) i j))
    (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c y (B.lift y) r)))) :
    OrdinarySliceBound c (fun z => strongSliceLoad B J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs
      (coordinates 2 y) (sliceLabelPhase c z,0)) := by
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  let p : FieldInput := (coordinates 2 y, B.w (coordinates 2 y))
  obtain ⟨hρ,hV⟩ := physicalSliceValues_smooth B hy hys
  have hM (i j : Index) (k l : Axis) (b : SpatialValue) (hb : ContDiff ℝ ∞ (b : Space3 → ℝ)) :
      OrdinarySliceBound c (fun z => weightedValue _ (hm i j)
        (freeMetricTangent c (sliceLabelPhase c z) k l * b)) :=
    freeMetricTangent_bound c k l (sliceMetricWeight_smoothCompact hJ.1 hρ i j).1
      (sliceMetricWeight_smoothCompact hJ.1 hρ i j).2 b hb
  have hS : OrdinarySliceBound c (fun z => weightedValue _ hs (strongReadingScalar (sliceLabelPhase c z))) := by
    obtain ⟨h₁,h₂⟩ := sliceScalarWeight_smoothCompact hJ.2.1 (contDiff_infty.mpr hJ.2.2.1) hρ
    have he (z : Label) (r : Space3) :
        strongReadingScalar (sliceLabelPhase c z) r = position (energyData c z) sc r :=
      strongReadingScalar_eq (Canonical.CarrierLabels.smoothLabels c z) r
    simpa only [weightedValue, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, he]
      using ordinarySliceBound_position c sc h₁ h₂
  have hM' (i j : Index) : OrdinarySliceBound c (fun z =>
      weightedValue _ (hm i j) (freeAssembledTangent c p (sliceLabelPhase c z) i j)) := by
    induction i using Fin.cases <;> induction j using Fin.cases
    · simp only [freeAssembledTangent, Fin.cases_zero, freeShiftTangent, Finset.sum_mul, map_sum,
        mul_assoc]
      exact ordinarySliceBound_sum _ fun k _ => ordinarySliceBound_sum _ fun l _ =>
        hM 0 0 k l _ ((hV l).mul (hV k))
    · simp only [freeAssembledTangent, Fin.cases_zero, Fin.cases_succ, freeShiftTangent, map_sum]
      exact ordinarySliceBound_sum _ fun k _ => hM 0 _ _ k _ (hV k)
    · simp only [freeAssembledTangent, Fin.cases_zero, Fin.cases_succ, freeShiftTangent, map_sum]
      exact ordinarySliceBound_sum _ fun k _ => hM _ 0 _ k _ (hV k)
    · simpa only [freeAssembledTangent, Fin.cases_succ, mul_one] using
        hM _ _ _ _ 1 (contDiff_const : ContDiff ℝ ∞ (fun _ : Space3 => (1 : ℝ)))
  simp_rw [strongSliceLoad_free_eq]
  exact ordinarySliceBound_add
    (ordinarySliceBound_sum _ fun i _ => ordinarySliceBound_sum _ fun j _ => hM' i j) hS


/-- The precise stationary adjoint input for the auxiliary slice load.
Both equations use the unsourced strong action at the selected stationary slice.
The second tests the mixed Hessian only against the adjoint solution. -/
def SliceAuxiliaryAdjoint {c : Constants} (B : StationaryEnergy c)
    (p : Phase) (L : FieldInput →L[ℝ] ℝ) : Prop :=
  let H := fderiv ℝ (fderiv ℝ B.A) (p, B.w p)
  ∃ a : Auxiliary 2, (∀ u : Auxiliary 2, H (0,u) (0,a) = L (0,u)) ∧
    OrdinarySliceBound c (fun z => H (sliceLabelPhase c z,0) (0,a))

private theorem energyData_pair_toEnergy (c : Constants) (z : Label) (a : Amp) :
    pairAmp (energyData c z) a = pairAmp (amplitude c.hbar z) (toEnergy c a) := by
  unfold pairAmp
  congr 1
  funext k
  apply Finset.sum_congr rfl
  intro i _
  simp only [energyData, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  ring

/-- The book's energy-dual representative supplies the ordinary label bound
when it remains an amplitude after multiplication by the square-root energy. -/
theorem ordinarySliceBound_of_energy_pair (c : Constants) {F : Label → ℝ}
    {a : Amp} (ha : Amplitude (toEnergy c a))
    (hF : ∀ z, F z = 2 * (pairAmp (energyData c z) a).re) :
    OrdinarySliceBound c F := by
  refine ⟨2 * normAmp (toEnergy c a), by rw [← ampLp_norm ha]; positivity, fun z => ?_⟩
  rw [hF, energyData_pair_toEnergy, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖pairAmp (amplitude c.hbar z) (toEnergy c a)‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (normAmp (amplitude c.hbar z) * normAmp (toEnergy c a)) :=
      mul_le_mul_of_nonneg_left (pair_bound (amplitude_valid c.quantum z) ha) (by norm_num)
    _ = _ := by ring

theorem physicalSliceVariation_bound_of_adjoint {c : Constants} (B : StationaryEnergy c)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (t : ℝ) {y : Amp} (hy : inBall B.radius y) (hys : SmoothEnergy y)
    (hm : ∀ i j, Integrable (sliceWeight J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) i j))
    (hs : Integrable (sliceScalarWeight J t (fun r => massElement (liftMetric c y (B.lift y) r))))
    (hA : SliceAuxiliaryAdjoint B (coordinates 2 y) (strongSliceLoad B J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs (coordinates 2 y))) :
    OrdinarySliceBound c (physicalSliceVariation B J t
      (fun r => massElement (liftMetric c y (B.lift y) r)) hm hs (coordinates 2 y)) := by
  let p := coordinates 2 y
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
  let L := strongSliceLoad B J t ρ hm hs p
  obtain ⟨a,ha,hb⟩ := hA
  have haux (z : Label) :
      L (0,fderiv ℝ B.w p (sliceLabelPhase c z)) = -H (sliceLabelPhase c z,0) (0,a) := by
    rw [← ha]
    exact stationarySlice_linearized B hy hys z a
  have hneg : OrdinarySliceBound c (fun z => -H (sliceLabelPhase c z,0) (0,a)) := by
    obtain ⟨C,hC,hb⟩ := hb
    exact ⟨C,hC,fun z => by rw [abs_neg]; exact hb z⟩
  have hfree := strongSliceLoad_free_bound B hJ t hy hys hm hs
  have hsum := ordinarySliceBound_add hfree hneg
  convert hsum using 1
  funext z
  rw [physicalSliceVariation_split]
  exact congrArg (fun x : ℝ => L (sliceLabelPhase c z,0) + x) (haux z)

/-- At each interior signed-wait date the actual derivative has the
one-particle representative, provided the stationary adjoint input holds. -/
theorem physicalSliceDual_of_adjoint {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hlift : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (hA : ∀ t ∈ interior d i,
      let y := Canonical.segment e d i t
      let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
      ∀ (hm : ∀ i j, Integrable (sliceWeight J t ρ i j))
        (hs : Integrable (sliceScalarWeight J t ρ)),
        SliceAuxiliaryAdjoint B (coordinates 2 y)
          (strongSliceLoad B J t ρ hm hs (coordinates 2 y))) :
    ∃ f, Canonical.SliceDual e d i J f := by
  apply slice_dual e hd hi
  intro t ht
  let y := Canonical.segment e d i t
  let ρ := fun r => massElement (liftMetric c y (B.lift y) r)
  have hy := segment_branch e hd hi ht
  have hyB : inBall B.radius y := ⟨hy.ball.1, hy.ball.2.trans_le hr⟩
  obtain ⟨hm,hs⟩ := completeSource_sliceWeights_integrable (t := t) hJ
    (physicalSliceDensity_continuous B hyB hy.smooth)
  obtain ⟨C,hC,hb⟩ := physicalSliceVariation_bound_of_adjoint B hJ t hyB hy.smooth hm hs
    (hA t ht hm hs)
  refine ⟨physicalSliceVariation B J t ρ hm hs (coordinates 2 y), C, hC, fun z => ⟨?_,hb z⟩⟩
  exact sliceReading_hasDerivAt_of_matched e B hr hlift hy.ball hy.smooth J t z hm hs

end QG.Scalar.Fields
