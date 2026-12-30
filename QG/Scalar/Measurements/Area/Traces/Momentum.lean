import QG.Scalar.Measurements.Area.Traces.Jet

/-! The signed first variation in lower spatial coordinates. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null Fields Geometry.Gauge QG.Scalar.Laboratory
open private metricPair_comm connectionAlong_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation
open private metricPair_compatibility coordinate_unit from QG.Scalar.Fields.Reconstruction.CausalNormal
open private freeVariationTensor hasDerivAt_metricPair from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

set_option maxHeartbeats 850000

private theorem momentum {G : Metric4} {D : Set Four} (hD : IsOpen D)
    (hs : ∀ x ∈ D, (G x).IsSymm) {p v : ℝ → Four} {t : ℝ} (hp : p t ∈ D)
    (hn : (G (p t)).det ≠ 0) (hg : ∀ i j, DifferentiableAt ℝ (fun q => G q i j) (p t))
    (hx : HasDerivAt p (v t) t)
    (hv : HasDerivAt v (-connectionAlong G (p t) (v t) (v t)) t) (b : Index) :
    HasDerivAt (fun s => metricPair (G (p s)) (v s) (unit4 b))
      (metricPair (matrixD G b (p t)) (v t) (v t) / 2) t := by
  have hSym : ∀ y ∈ D, (G y)ᵀ = G y := fun y hy => hs y hy
  have hc := metricPair_compatibility hD hSym hp (isUnit_iff_ne_zero.mpr hn) (unit4 b) (v t) (v t)
  have hsum : (∑ i, at4 (unit4 b) i • matrixD G i (p t)) = matrixD G b (p t) := by
    simp [← coordinate_apply,coordinate_unit,ite_smul]
  have hComm := connectionAlong_comm (g := G) (p := p t)
    (Filter.mem_of_superset (hD.mem_nhds hp) fun y hy => hs y hy) (unit4 b) (v t)
  rw [hsum, hComm, metricPair_comm (hs _ hp) _ (v t)] at hc
  have h0 : metricPair (G (p t)) 0 (unit4 b) = 0 := by
    simp [metricPair, ← coordinate_apply]
  refine (hasDerivAt_metricPair_covariant hD hSym hp (isUnit_iff_ne_zero.mpr hn) hg
    hx hv (hasDerivAt_const t (unit4 b))).congr_deriv ?_
  rw [neg_add_cancel, h0, zero_add, zero_add]
  linarith only [hc]

variable {g : ℝ → Metric4} {V : Set (ℝ × Four)} {c : Constants} {z : Amp}
  {tip : Four} {E : Frame} {r : ℝ} {n : Space3}

def line (tip : Four) (n : Space3) (t : ℝ) := tip + t • ((-1,n) : Four)

/-- The variation of the lowered spatial velocity along the geodesic. -/
def momentumJet (g : ℝ → Metric4) (tip : Four) (E : Frame)
    (n : Space3) (b : Axis) (t : ℝ) :=
  deriv (fun a => metricPair (g a (rays g tip E a n t)) (speed g tip E a n t)
    (unit4 b.succ)) 0

def displacement (U : ℝ → Rays) (n : Space3) (t : ℝ) :=
  deriv (fun a => U a n t) 0

def force (c : Constants) (z : Amp) (p : Four) (n : Space3) (b : Axis) :=
  metricPair (matrixD (freeVariationTensor c z) b.succ p) (-1,n) (-1,n) / 2

def tilt (c : Constants) (z : Amp) (p : Four) (n : Space3) (b : Axis) :=
  metricPair (freeVariationTensor c z p) (-1,n) (unit4 b.succ)

variable {B t : ℝ}

private theorem force_jet (h : MetricDomain g V) (hg : Tangent g c z)
    {p v : ℝ → Four} (hp : DifferentiableAt ℝ p 0) (hv : DifferentiableAt ℝ v 0)
    (hv₀ : v 0 = (-1,n)) (b : Axis) :
    HasDerivAt (fun a => metricPair (matrixD (g a) b.succ (p a)) (v a) (v a) / 2)
      (force c z (p 0) n b) 0 := by
  have hd := hasDerivAt_metricPair (g := fun a => matrixD (g a) b.succ (p a))
    (G := matrixD (freeVariationTensor c z) b.succ (p 0))
    (fun i j => hg.moving_partial h hp i j b.succ) hv.hasDerivAt hv.hasDerivAt
  have h₀ (v w : Four) : metricPair (matrixD (g 0) b.succ (p 0)) v w = 0 := by
    simp [metricPair,matrixD_apply,h.flat,d4]
  rw [h₀,h₀,add_zero,add_zero,hv₀] at hd
  exact hd.div_const 2

theorem affine_angle (h : MetricDomain g V) (e : Vertex g tip E r) (ht : 0 ≤ t) :
    ContDiff ℝ 1 (fun n => displacement (rays g tip E) n t) ∧
    ∀ n : Space3, ContDiffAt ℝ 2 (fun q : ℝ × Space3 => rays g tip E q.1 q.2 t) (0,n) := by
  obtain ⟨ε,hε,d,hd,_,u⟩ := slab_exists h e (show 0 < t+1 by linarith)
  have hc (n : Space3) :
      ContDiffAt ℝ 2 (fun q : ℝ × Space3 => rays g tip E q.1 q.2 t) (0,n) := by
    have hp : ((0,n),t) ∈ (Ioo (-ε) ε ×ˢ (univ : Set Space3)) ×ˢ Ioo (-d) (t+1+d) :=
      ⟨⟨⟨neg_lt_zero.mpr hε,hε⟩,mem_univ _⟩,by constructor <;> linarith⟩
    exact ((u.ray.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt
      (((isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo).mem_nhds hp)).comp (0,n)
        (f := fun q : ℝ × Space3 => (q,t)) (contDiffAt_id.prodMk contDiffAt_const)
  exact ⟨contDiff_iff_contDiffAt.mpr (fun n => slice_smooth (hc n)),hc⟩

private theorem along (h : MetricDomain g V) (e : Vertex g tip E r)
    (hn : n ∈ collar) (ht : 0 ≤ t) :
    let U := rays g tip E
    let W := speed g tip E
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => U q.1 n q.2) (0,t) ∧
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ => W q.1 n q.2) (0,t) ∧
    ∀ᶠ a in 𝓝 0, (a,U a n t) ∈ V ∧ HasDerivAt (U a n) (W a n t) t ∧
      HasDerivAt (W a n) (-connectionAlong (g a) (U a n t) (W a n t) (W a n t)) t := by
  obtain ⟨ε,hε,d,hd,_,u⟩ := slab_exists h e (show 0 < t+1 by linarith)
  have hp : ((0,n),t) ∈ (Ioo (-ε) ε ×ˢ (univ : Set Space3)) ×ˢ Ioo (-d) (t+1+d) :=
    ⟨⟨⟨neg_lt_zero.mpr hε,hε⟩,mem_univ _⟩,by constructor <;> linarith⟩
  have ho := ((isOpen_Ioo.prod isOpen_univ).prod isOpen_Ioo).mem_nhds hp
  have hi : ContDiff ℝ 2 (fun q : ℝ × ℝ => ((q.1,n),q.2)) :=
    (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  refine ⟨((u.ray.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt ho).comp (0,t)
      (f := fun q : ℝ × ℝ => ((q.1,n),q.2)) hi.contDiffAt,
    ((u.velocity.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt ho).comp (0,t)
      (f := fun q : ℝ × ℝ => ((q.1,n),q.2)) hi.contDiffAt,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hp.1.1] with a ha
  exact u.evolve _ ha _ hn _ hp.2

theorem momentumJet_deriv (h : MetricDomain g V) (e : Vertex g tip E r)
    (hg : Tangent g c z) (hn : n ∈ collar) (b : Axis) (ht : 0 ≤ t) :
    HasDerivAt (momentumJet g tip E n b) (force c z (line tip n t) n b) t := by
  let U := rays g tip E
  let W := speed g tip E
  let P (q : ℝ × ℝ) := metricPair (g q.1 (U q.1 n q.2)) (W q.1 n q.2) (unit4 b.succ)
  obtain ⟨hu,hw,hev⟩ := along h e hn ht
  have hp : ContDiffAt ℝ 2 P (0,t) := by
    have hc (i j : Index) : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => g q.1 (U q.1 n q.2) i j) (0,t) :=
      ((h.entries (U 0 n t) i j).of_le (show (2 : ℕ∞ω) ≤ 3 by decide)).comp (0,t)
        (f := fun q : ℝ × ℝ => (q.1,U q.1 n q.2)) (contDiffAt_fst.prodMk hu)
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    simp only [← coordinate_apply]
    exact ((hc i j).mul ((coordinate i).contDiff.contDiffAt.comp (0,t) hw)).mul
      (contDiffAt_const (c := coordinate j (unit4 b.succ)))
  refine vary_deriv hp (v := fun a => metricPair (matrixD (g a) b.succ (U a n t))
    (W a n t) (W a n t) / 2) ?_ ?_
  · filter_upwards [hev] with a ha
    let D := (fun p => (a,p)) ⁻¹' V
    have hd : IsOpen D := h.domain.preimage (continuous_const.prodMk continuous_id')
    have hx : U a n t ∈ D := ha.1
    refine momentum hd (G := g a) (fun p hp => h.symm (a,p) hp) hx
      (h.det (a,U a n t) ha.1) ?_ ha.2.1 ha.2.2 _
    intro i j
    have hc := (h.smooth i j).contDiffAt (h.domain.mem_nhds ha.1)
    exact (hc.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ (fun a : ℝ => (a,t)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hforce := force_jet h hg (p := fun a => U a n t) (v := fun a => W a n t)
    ((hu.differentiableAt (by decide)).comp (0 : ℝ) (f := fun a => (a,t))
      (g := fun q : ℝ × ℝ => U q.1 n q.2) hi)
    ((hw.differentiableAt (by decide)).comp (0 : ℝ) (f := fun a => (a,t))
      (g := fun q : ℝ × ℝ => W q.1 n q.2) hi) (speed_vacuum h e n hn t) b
  rw [show U 0 n t = line tip n t from rays_vacuum h e n t] at hforce
  exact hforce

def offset (g : ℝ → Metric4) (tip : Four) (E : Frame) (n : Space3) (t : ℝ) :=
  displacement (rays g tip E) n t - t • deriv E 0 (-1,n)

theorem Vertex.derivative (e : Vertex g tip E r) :
    HasDerivAt E (deriv E 0) 0 :=
  ((e.smooth.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr e.radius) e.radius)).differentiableAt
    (by simp)).hasDerivAt

theorem offset_smooth (h : MetricDomain g V) (e : Vertex g tip E r) (ht : 0 ≤ t) :
    ContDiff ℝ 1 (fun n => offset g tip E n t) :=
  (affine_angle h e ht).1.sub (((deriv E 0).contDiff.comp
    (show ContDiff ℝ 1 (fun x : Space3 => ((-1,x) : Four)) from
      contDiff_const.prodMk contDiff_id)).const_smul t)

theorem offset_zero (h : MetricDomain g V) (e : Vertex g tip E r) (hn : n ∈ collar) :
    offset g tip E n 0 = 0 := by
  obtain ⟨ε,hε,_,_,_,u⟩ := slab_exists h e (B := 1) zero_lt_one
  have hz : (fun a => rays g tip E a n 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => tip := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with a ha
    exact (u.launch _ ha n hn).1
  simp [offset,displacement,hz.deriv_eq]

theorem velocity_variation (h : MetricDomain g V) (e : Vertex g tip E r) (hg : Tangent g c z)
    (hn : n ∈ collar) (b : Axis) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (displacement (rays g tip E) n s).2 b)
      (momentumJet g tip E n b t - tilt c z (line tip n t) n b) t := by
  let U := rays g tip E
  let W := speed g tip E
  obtain ⟨hu,hw,hev⟩ := along h e hn ht
  have hi : DifferentiableAt ℝ (fun a : ℝ => (a,t)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hU : DifferentiableAt ℝ (fun a => U a n t) 0 :=
    (hu.differentiableAt (by decide)).comp (0 : ℝ) (f := fun a => (a,t))
      (g := fun q : ℝ × ℝ => U q.1 n q.2) hi
  have hW : DifferentiableAt ℝ (fun a => W a n t) 0 :=
    (hw.differentiableAt (by decide)).comp (0 : ℝ) (f := fun a => (a,t))
      (g := fun q : ℝ × ℝ => W q.1 n q.2) hi
  let v := deriv (fun a => W a n t) 0
  have hd : HasDerivAt (displacement U n) v t :=
    vary_deriv hu (hev.mono fun _ ha => ha.2.1) hW.hasDerivAt
  have hm := hasDerivAt_metricPair (g := fun a => g a (U a n t))
    (fun i j => hg.moving h hU i j) hW.hasDerivAt (hasDerivAt_const (0 : ℝ) (unit4 b.succ))
  have hv : minkowski v (unit4 b.succ) = v.2 b := by
    simp [minkowski, unit4, axis, EuclideanSpace.inner_single_right]
  have hm' : momentumJet g tip E n b t =
      tilt c z (line tip n t) n b + v.2 b := by
    change deriv (fun a => metricPair (g a (U a n t)) (W a n t) (unit4 b.succ)) 0 = _
    rw [hm.deriv,h.flat_pair,h.flat_pair,show U 0 n t = line tip n t from rays_vacuum h e n t,
      show W 0 n t = (-1,n) from speed_vacuum h e n hn t]
    change _ + minkowski v _ + _ = _
    rw [hv]
    simp [tilt, minkowski]
  rw [hm',add_sub_cancel_left]
  exact (coordinate b.succ).hasFDerivAt.comp_hasDerivAt t hd

theorem offset_deriv (h : MetricDomain g V) (e : Vertex g tip E r) (hg : Tangent g c z)
    (hn : n ∈ collar) (b : Axis) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (offset g tip E n s).2 b)
      ((momentumJet g tip E n b t - momentumJet g tip E n b 0) -
        (tilt c z (line tip n t) n b - tilt c z tip n b)) t := by
  obtain ⟨ε,hε,_,_,_,u⟩ := slab_exists h e (B := 1) zero_lt_one
  have hW : HasDerivAt (fun a => speed g tip E a n 0) (deriv E 0 (-1,n)) 0 := by
    refine ((ContinuousLinearMap.apply ℝ Four ((-1,n) : Four)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) e.derivative).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with a ha
    exact (u.launch _ ha n hn).2
  obtain ⟨hu,_,hev⟩ := along h e hn le_rfl
  have hd := (coordinate b.succ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (vary_deriv hu (hev.mono fun _ ha => ha.2.1) hW)
  have he : (deriv E 0 (-1,n)).2 b = momentumJet g tip E n b 0 - tilt c z tip n b := by
    have hV := velocity_variation h e hg hn b le_rfl
    rw [show line tip n 0 = tip by simp [line]] at hV
    exact hd.unique hV
  have hs := (velocity_variation h e hg hn b ht).sub
    ((hasDerivAt_id' t).mul_const ((deriv E 0 (-1,n)).2 b))
  refine hs.congr_deriv ?_
  rw [he]
  ring

end QG.Scalar.Measurements.Area.Sky
