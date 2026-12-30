import QG.Scalar.Measurements.Area.Traces.TensorTest

/-! First metric jets and the covariant momentum of an affine ray.
Lowering the velocity index before varying the geodesic equation
leaves only spatial derivatives of the free metric in the forcing. -/

noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Fields Geometry.Gauge QG.Scalar.Laboratory
open private freeVariationTensor flatBlock_pair from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatCone_metric_block flatBlock freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular

set_option maxHeartbeats 700000

section Mixed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} {p : E}

private theorem slice_eq (hf : ContDiffAt ℝ 2 f (0,p)) :
    (fun x => deriv (fun a => f (a,x)) 0) =ᶠ[𝓝 p] fun x => fderiv ℝ f (0,x) (1,0) := by
  have h := ((continuous_const.prodMk continuous_id').continuousAt (x := p)).tendsto.eventually
    (hf.eventually (by norm_num))
  filter_upwards [h] with x hx
  exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))).deriv

theorem slice_smooth (hf : ContDiffAt ℝ 2 f (0,p)) :
    ContDiffAt ℝ 1 (fun x => deriv (fun a => f (a,x)) 0) p :=
  (((hf.fderiv_right (m := 1) (by norm_num)).comp p
    (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (slice_eq hf)

theorem mixed (hf : ContDiffAt ℝ 2 f (0,p)) (w : E) :
    HasDerivAt (fun a => fderiv ℝ (fun x => f (a,x)) p w)
      (fderiv ℝ (fun x => deriv (fun a => f (a,x)) 0) p w) 0 := by
  let L := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hi (a : ℝ) : HasFDerivAt (fun x => (a,x)) L p :=
    (hasFDerivAt_const a p).prodMk (hasFDerivAt_id p)
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have hr := (ContinuousLinearMap.apply ℝ F ((1,0) : ℝ × E)).hasFDerivAt.comp p
    (hD.comp p (hi 0))
  rw [DFunLike.congr_fun (hr.congr_of_eventuallyEq (slice_eq hf)).fderiv w]
  change HasDerivAt _ (fderiv ℝ (fderiv ℝ f) (0,p) (0,w) (1,0)) 0
  rw [hf.isSymmSndFDerivAt (by norm_num) (0,w) (1,0)]
  have ht := hD.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
  refine ((ContinuousLinearMap.apply ℝ F ((0,w) : ℝ × E)).hasFDerivAt.comp_hasDerivAt
    0 ht).congr_of_eventuallyEq ?_
  have h := ((continuous_id'.prodMk continuous_const).continuousAt (x := (0 : ℝ))).tendsto.eventually
    (hf.eventually (by norm_num))
  filter_upwards [h] with a ha
  exact DFunLike.congr_fun (((ha.differentiableAt (by norm_num)).hasFDerivAt.comp p (hi a)).fderiv) w

theorem vary_deriv {f : ℝ × ℝ → F} {t : ℝ} {v : ℝ → F} {d : F}
    (hf : ContDiffAt ℝ 2 f (0,t))
    (ht : ∀ᶠ a in 𝓝 (0 : ℝ), HasDerivAt (fun u => f (a,u)) (v a) t)
    (hd : HasDerivAt v d 0) :
    HasDerivAt (fun u => deriv (fun a => f (a,u)) 0) d t := by
  have hm : HasDerivAt (fun a => deriv (fun u => f (a,u)) t)
      (deriv (fun u => deriv (fun a => f (a,u)) 0) t) 0 := mixed hf 1
  rw [← hm.unique (hd.congr_of_eventuallyEq (ht.mono fun _ h => h.deriv))]
  exact (slice_smooth hf).differentiableAt_one.hasDerivAt

end Mixed

variable {c : Constants} {x : Realized c} {z : Amp} {g : ℝ → Metric4} {V : Set (ℝ × Four)}

def Tangent (g : ℝ → Metric4) (c : Constants) (z : Amp) : Prop :=
  ∀ p : Four, ∀ i j, HasDerivAt (fun a => g a p i j) (freeVariationTensor c z p i j) 0

theorem flat_tangent (c : Constants) (z : Amp) : Tangent (Canonical.FlatCone.metric c z) c z := by
  intro p i j
  simp_rw [flatCone_metric_block]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const
      (freeMetricEntry c z p i j)).const_add ((1 : Mat3) i j)
    rw [one_mul] at hd
    exact hd

theorem physical_tangent (e : Canonical.Background x) (hz : SmoothEnergy (toEnergy c z)) :
    Tangent (metric e (toEnergy c z)) c z :=
  fun p i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp (metric_deriv e hz p) i) j

theorem MetricDomain.flat_pair (h : MetricDomain g V) (p v w : Four) :
    metricPair (g 0 p) v w = minkowski v w := by
  have hf : assemble 1 1 0 = flatBlock 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [flatBlock, assemble]
  rw [h.flat,hf]
  exact flatBlock_pair _ _

theorem MetricDomain.entries (h : MetricDomain g V) (p : Four) (i j : Index) :
    ContDiffAt ℝ 3 (fun q : ℝ × Four => g q.1 q.2 i j) (0,p) :=
  ((h.smooth i j).contDiffAt (h.domain.mem_nhds (h.zero p))).of_le (by simp)

theorem Tangent.entry (h : MetricDomain g V) (hg : Tangent g c z) (i j : Index) :
    ContDiff ℝ 1 (fun p => freeVariationTensor c z p i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have he (q : Four) := (hg q i j).deriv
  simp_rw [← he]
  exact slice_smooth ((h.entries p i j).of_le (by decide))

theorem Tangent.moving (h : MetricDomain g V) (hg : Tangent g c z) {p : ℝ → Four}
    (hp : DifferentiableAt ℝ p 0) (i j : Index) :
    HasDerivAt (fun a => g a (p a) i j) (freeVariationTensor c z (p 0) i j) 0 :=
  moving_deriv (f := fun a q => g a q i j) ((h.entries _ i j).differentiableAt (by decide))
    (fun q => by rw [h.flat]) (hg _ i j) hp.hasDerivAt

theorem Tangent.moving_partial (h : MetricDomain g V) (hg : Tangent g c z) {p : ℝ → Four}
    (hp : DifferentiableAt ℝ p 0) (i j b : Index) :
    HasDerivAt (fun a => d4 (fun q => g a q i j) b (p a))
      (d4 (fun q => freeVariationTensor c z q i j) b (p 0)) 0 := by
  let f (q : ℝ × Four) := g q.1 q.2 i j
  have he : DifferentiableAt ℝ (fun q : ℝ × Four => d4 (fun s => g q.1 s i j) b q.2) (0,p 0) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (0,p 0) :=
      ((h.entries _ i j).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
    refine ((ContinuousLinearMap.apply ℝ ℝ ((0,unit4 b) : ℝ × Four)).differentiableAt.comp
      (0,p 0) hd).congr_of_eventuallyEq ?_
    filter_upwards [(h.entries (p 0) i j).eventually (by norm_num)] with q hq
    have hj : HasFDerivAt (fun u : Four => (q.1,u))
        ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    exact DFunLike.congr_fun (((hq.differentiableAt (by decide)).hasFDerivAt.comp q.2
      hj).fderiv) (unit4 b)
  have hd := mixed (f := f) ((h.entries (p 0) i j).of_le (by decide)) (unit4 b)
  have heq (q : Four) : deriv (fun a => f (a,q)) 0 = freeVariationTensor c z q i j :=
    (hg q i j).deriv
  simp_rw [heq] at hd
  exact moving_deriv (f := fun a x => d4 (fun s => g a s i j) b x) he
    (w := 0) (fun q => by simp [h.flat,d4]) hd hp.hasDerivAt

end QG.Scalar.Measurements.Area.Sky
