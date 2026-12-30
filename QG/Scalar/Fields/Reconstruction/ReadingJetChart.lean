import QG.Scalar.Fields.Reconstruction.ReadingNodes
import QG.Scalar.Fields.Reconstruction.MetricJetRead

/-! The actual finite sampling map into the metric and matter jet space. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

variable {c : Constants} {x : Realized c} {n : ℕ} {a : Sampling n} {b : ℕ → Amp}
  (e : Canonical.Background x) {φ : Function4}

private def sampledMetricEntry (φ : Function4) (p : Four) (u : SampleSpace a)
    (i j : Index) (indices : List Index) : ℝ :=
  ∑ l,
    let y := combination b (u l)
    a.weight l * jet4 φ indices (-a.offset l) * liftMetric c y (e.lift y) (p + a.offset l).2 i j

/-- The geometric two-jet and canonical matter data sampled at the prescribed nodes. -/
def finiteReadingJet (b : ℕ → Amp) (φ : Function4) (p : Four) (a : Sampling n) (u : SampleSpace a) :
    ReadingJet :=
  ((Matrix.of fun i j => sampledMetricEntry (b := b) e φ p u i j [],
    fun k => Matrix.of fun i j => sampledMetricEntry (b := b) e φ p u i j [k],
    fun k l => Matrix.of fun i j => sampledMetricEntry (b := b) e φ p u i j [k,l]),
    ∑ j, a.weight j * φ (-a.offset j) * position (combination b (u j)) sc (p + a.offset j).2,
    fun i => ∑ j,
      let y := combination b (u j)
      a.weight j * φ (-a.offset j) * Canonical.scalarGradient c y (e.lift y) (p + a.offset j).2 i)

/-- The metric part is the two-jet of the canonical finite sampled metric. -/
theorem finiteReadingJet_metric_eq (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (p : Four) (u : SampleSpace a) :
    (finiteReadingJet e b φ p a u).1 = metricJetAt (finiteReadMetric e b φ p a u) p := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (Prod.ext (funext fun k => Matrix.ext fun i j => ?_)
    (funext fun k => funext fun l => Matrix.ext fun i j => ?_))
  · exact (finiteRead_metric_jet_eq e b hφ p a u i j [] (by simp)).symm
  · exact (finiteRead_metric_jet_eq e b hφ p a u i j [k] (by simp)).symm
  · exact (finiteRead_metric_jet_eq e b hφ p a u i j [k,l] (by simp)).symm

/-- At a nondegenerate finite sampled metric, every canonical reading is
the corresponding algebraic evaluation of the finite jet. -/
theorem finiteRead_eq_finiteReadingJet (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (p : Four) (u : SampleSpace a)
    (hdet : (finiteReadingJet e b φ p a u).1.1.det ≠ 0) (r : Reading) :
    Canonical.finiteRead e b φ p a u r = readingJetValue (finiteReadingJet e b φ p a u) r := by
  let g := finiteReadMetric e b φ p a u
  let f : Function4 := fun z => ∑ j, a.weight j * φ (z - (p + a.offset j)) *
    position (combination b (u j)) sc (p + a.offset j).2
  let d : Form4 := fun i => ∑ j,
    let y := combination b (u j)
    a.weight j * φ (p - (p + a.offset j)) * Canonical.scalarGradient c y (e.lift y) (p + a.offset j).2 i
  have hg (i j : Index) : ContDiffAt ℝ 2 (fun z => g z i j) p := by
    apply ContDiff.contDiffAt
    simp only [g, finiteReadMetric, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun j _ => (contDiff_const.mul ((hφ 2).comp
      (contDiff_id.sub contDiff_const))).mul contDiff_const
  have hj : finiteReadingJet e b φ p a u = (metricJetAt g p, f p, d) := by
    refine Prod.ext (finiteReadingJet_metric_eq e hφ p u) ?_
    have hsub (z : Four) : p - (p + z) = -z := by abel
    change _ = (f p, d)
    simp only [finiteReadingJet, f, d, hsub]
  rw [hj] at hdet ⊢
  exact (readingJetValue_eq_sampledComponent hg hdet f d r).symm

/-- The entire finite sampled jet is jointly continuous on the stationary chart. -/
theorem finiteReadingJet_continuousOn (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
    (hlift : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
    (hb : XBasis b) :
    ContinuousOn (fun q : Four × SampleSpace a => finiteReadingJet e b φ q.1 a q.2)
      (univ ×ˢ readingChart e b a) := by
  obtain ⟨hg,hf,hd⟩ := readingNodes_continuous (a := a) e B hr hlift hb
  have hentry (indices : List Index) (i j : Index) : ContinuousOn
      (fun q : Four × SampleSpace a => sampledMetricEntry e φ q.1 q.2 i j indices)
      (univ ×ˢ readingChart e b a) :=
    continuousOn_finsetSum _ fun l _ => (hg l i j).const_mul _
  have hmatrix (indices : List Index) : ContinuousOn
      (fun q : Four × SampleSpace a => Matrix.of fun i j => sampledMetricEntry e φ q.1 q.2 i j indices)
      (univ ×ˢ readingChart e b a) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => hentry indices i j
  exact ((hmatrix []).prodMk ((continuousOn_pi.mpr fun k => hmatrix [k]).prodMk
    (continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun l => hmatrix [k,l]))).prodMk
    ((continuousOn_finsetSum _ fun j _ => (hf j).const_mul _).prodMk
      (continuousOn_pi.mpr fun i => continuousOn_finsetSum _ fun j _ => (hd j i).const_mul _))

/-- The open region on which the nodes are on the same branch and the
reconstructed metric is nonsingular. -/
def regularReadingChart (b : ℕ → Amp) (φ : Function4) (a : Sampling n) : Set (Four × SampleSpace a) :=
  (univ ×ˢ readingChart e b a) ∩
    {q | (finiteReadingJet e b φ q.1 a q.2).1.1.det ≠ 0}

variable (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
  (hlift : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y) (hb : XBasis b)

include hr hlift hb in
theorem regularReadingChart_open : IsOpen (regularReadingChart e b φ a) :=
  (finiteReadingJet_continuousOn e B hr hlift hb).isOpen_inter_preimage
    (isOpen_univ.prod (readingChart_open e hb)) readingJet_isOpen_nonsingular

include hr hlift hb in
theorem regularReadingChart_finiteRead_continuous (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (r : Reading) :
    ContinuousOn (fun q : Four × SampleSpace a => Canonical.finiteRead e b φ q.1 a q.2 r)
      (regularReadingChart e b φ a) := by
  refine ((readingJetValue_continuousOn r).comp
    ((finiteReadingJet_continuousOn e B hr hlift hb).mono inter_subset_left) (fun _ hq => hq.2)).congr ?_
  exact fun q hq => finiteRead_eq_finiteReadingJet e hφ q.1 q.2 hq.2 r

include hr hlift hb in
theorem regularReadingChart_finiteRead_smooth (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (p : Four)
    (m : ℕ) (r : Reading) :
    ContDiffOn ℝ m (fun u => Canonical.finiteRead e b φ p a u r)
      ((fun u => (p,u)) ⁻¹' regularReadingChart e b φ a) := by
  apply strongFiniteRead_contDiffOn e B hr hlift hb φ hφ p
    ((regularReadingChart_open (b := b) (φ := φ) (a := a) e B hr hlift hb).preimage
      (continuous_const.prodMk continuous_id)) (fun _ hu => hu.1.2)
  intro u hu
  have h := hu.2
  change (finiteReadingJet e b φ p a u).1.1.det ≠ 0 at h
  rw [finiteReadingJet_metric_eq e hφ p u] at h
  exact h

end QG.Scalar.Fields
