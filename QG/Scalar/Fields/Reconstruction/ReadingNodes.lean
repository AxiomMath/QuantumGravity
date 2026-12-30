import QG.Scalar.Fields.Reconstruction.ReadingFields
import QG.Scalar.Fields.Reconstruction.FiniteReadingSmooth

/-! The actual node smoothness and continuity on the finite coordinate chart. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {n : ℕ} {a : Sampling n}
  {b : ℕ → Amp} (e : Canonical.Background x)

/-- All nodes stay inside the same strong stationary ball. -/
def readingChart (b : ℕ → Amp) (a : Sampling n) : Set (SampleSpace a) :=
  {u | ∀ j, xNorm 2 (combination b (u j)) < e.radius}

theorem readingChart_open (hb : XBasis b) : IsOpen (readingChart e b a) := by
  have hr := e.positive.1
  rw [show readingChart e b a =
    ⋂ j : Fin a.count, {u | (∑ k : Fin a.rank, (u j k) ^ 2) < e.radius ^ 2} by
      ext u
      simp only [readingChart, mem_ofPred_eq, mem_iInter, ← combination_xNorm_two_sq hb]
      exact forall_congr' fun j => (sq_lt_sq₀ (xNorm_nonneg _ _) hr.le).symm]
  exact isOpen_iInter_of_finite fun j => isOpen_lt
    (continuous_finsetSum _ fun k _ => (((continuous_apply k).comp (continuous_apply j)).pow 2))
    continuous_const

theorem readingChart_onBranch (hb : XBasis b) {u : SampleSpace a} (hu : u ∈ readingChart e b a)
    (j : Fin a.count) : Canonical.TangentBuffer.OnBranch e.stationaryBranch (combination b (u j)) :=
  combination_onBranch e hb (u j) (hu j)

variable (B : StationaryEnergy c) (hr : e.radius ≤ B.radius)
  (hlift : ∀ y, inBall e.radius y → SmoothEnergy y → e.lift y = B.lift y)
  (hb : XBasis b)

include hr hb in
private theorem readingChart_node_ball {u : SampleSpace a} (hu : u ∈ readingChart e b a) (j : Fin a.count) :
    inBall B.radius (combination b (u j)) :=
  ⟨combination_smoothEnergy hb (u j) 2, (hu j).trans_le hr⟩

include hlift hb in
private theorem readingChart_node_lift {u : SampleSpace a} (hu : u ∈ readingChart e b a) (j : Fin a.count) :
    e.lift (combination b (u j)) = B.lift (combination b (u j)) :=
  hlift _ (readingChart_onBranch e hb hu j).ball (combination_smoothEnergy hb _)

include hr hlift hb in
/-- Smoothness in the coordinates of each actual field that enters the
sampled finite reading. The spatial position of each node is fixed here. -/
theorem readingNodes_smooth (r : Fin a.count → Space3) :
    (∀ (m : ℕ) j i k, ContDiffOn ℝ m (fun u : SampleSpace a =>
      let y := combination b (u j)
      liftMetric c y (e.lift y) (r j) i k) (readingChart e b a)) ∧
    (∀ (m : ℕ) j, ContDiffOn ℝ m (fun u : SampleSpace a =>
      position (combination b (u j)) sc (r j)) (readingChart e b a)) ∧
    (∀ (m : ℕ) j i, ContDiffOn ℝ m (fun u : SampleSpace a =>
      let y := combination b (u j)
      Canonical.scalarGradient c y (e.lift y) (r j) i) (readingChart e b a)) := by
  let P (j : Fin a.count) : SampleSpace a →L[ℝ] Phase :=
    readingPhase b a.rank ∘L ContinuousLinearMap.proj j
  have hP (j : Fin a.count) (u : SampleSpace a) : P j u = coordinates 2 (combination b (u j)) :=
    readingPhase_eq hb (u j)
  refine ⟨?_,?_,?_⟩
  · intro m j i k
    apply ContDiffOn.congr (f := fun u => strongReadingMetric B (P j u) (r j) i k)
    · intro u hu
      have hz : P j u ∈ readingBall B := hP j u ▸
        reading_coordinates_ball B (readingChart_node_ball e B hr hb hu j)
      exact (((strongReadingMetric_contDiffAt B hz (r j) i k).comp u
        (P j).contDiff.contDiffAt).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt
    · intro u hu
      change liftMetric c (combination b (u j)) (e.lift (combination b (u j))) (r j) i k =
        strongReadingMetric B (P j u) (r j) i k
      rw [hP, strongReadingMetric_eq B (combination_smoothEnergy hb _),
        ← readingChart_node_lift e B hlift hb hu]
  · intro m j
    have h : ContDiff ℝ m (fun u => strongReadingScalar (P j u) (r j)) :=
      (BoundedContinuousFunction.evalCLM ℝ (r j) ∘L strongReadingScalar ∘L P j).contDiff
    exact h.contDiffOn.congr fun u _ => by
      rw [hP, strongReadingScalar_eq (combination_smoothEnergy hb _)]
  · intro m j i
    apply ContDiffOn.congr (f := fun u => strongReadingGradient B (P j u) (r j) i)
    · intro u hu
      have hY := readingChart_node_ball e B hr hb hu j
      have hz : P j u ∈ readingBall B := hP j u ▸ reading_coordinates_ball B hY
      have hdet : 0 < (spatialBlock (strongReadingMetric B (P j u) (r j))).det :=
        hP j u ▸ reading_metric_det_pos B hY (combination_smoothEnergy hb _) (r j)
      exact (((strongReadingGradient_contDiffAt B hz (r j) hdet i).comp u
        (P j).contDiff.contDiffAt).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)).contDiffWithinAt
    · intro u hu
      change Canonical.scalarGradient c (combination b (u j)) (e.lift (combination b (u j))) (r j) i =
        strongReadingGradient B (P j u) (r j) i
      rw [hP, strongReadingGradient_eq B (combination_smoothEnergy hb _),
        ← readingChart_node_lift e B hlift hb hu]

include hr hlift hb in
/-- The three exact node fields are jointly continuous in the centre and
in the node coordinates. -/
theorem readingNodes_continuous :
    (∀ j i k, ContinuousOn (fun q : Four × SampleSpace a =>
      let y := combination b (q.2 j)
      liftMetric c y (e.lift y) (q.1 + a.offset j).2 i k) (univ ×ˢ readingChart e b a)) ∧
    (∀ j, ContinuousOn (fun q : Four × SampleSpace a =>
      position (combination b (q.2 j)) sc (q.1 + a.offset j).2) (univ ×ˢ readingChart e b a)) ∧
    (∀ j i, ContinuousOn (fun q : Four × SampleSpace a =>
      let y := combination b (q.2 j)
      Canonical.scalarGradient c y (e.lift y) (q.1 + a.offset j).2 i) (univ ×ˢ readingChart e b a)) := by
  let H (j : Fin a.count) (q : Four × SampleSpace a) : Phase × Space3 :=
    (readingPhase b a.rank (q.2 j), (q.1 + a.offset j).2)
  have hH (j : Fin a.count) : Continuous (H j) := by dsimp [H]; fun_prop
  have hP (j : Fin a.count) (q : Four × SampleSpace a) :
      (H j q).1 = coordinates 2 (combination b (q.2 j)) := readingPhase_eq hb _
  refine ⟨?_,?_,?_⟩
  · intro j i k
    apply ContinuousOn.congr (f := fun q => strongReadingMetric B (H j q).1 (H j q).2 i k)
    · intro q hq
      have hz : (H j q).1 ∈ readingBall B := hP j q ▸
        reading_coordinates_ball B (readingChart_node_ball e B hr hb hq.2 j)
      exact ((strongReadingMetric_continuousAt B hz i k).comp (hH j).continuousAt).continuousWithinAt
    · intro q hq
      change liftMetric c (combination b (q.2 j)) (e.lift (combination b (q.2 j))) (q.1 + a.offset j).2 i k =
        strongReadingMetric B (H j q).1 (H j q).2 i k
      rw [hP, strongReadingMetric_eq B (combination_smoothEnergy hb _),
        ← readingChart_node_lift e B hlift hb hq.2]
  · intro j
    exact (strongReadingScalar_continuous.comp (hH j)).continuousOn.congr fun q _ => by
      change position (combination b (q.2 j)) sc (q.1 + a.offset j).2 =
        strongReadingScalar (H j q).1 (H j q).2
      rw [hP, strongReadingScalar_eq (combination_smoothEnergy hb _)]
  · intro j i
    apply ContinuousOn.congr (f := fun q => strongReadingGradient B (H j q).1 (H j q).2 i)
    · intro q hq
      have hY := readingChart_node_ball e B hr hb hq.2 j
      have hz : (H j q).1 ∈ readingBall B := hP j q ▸ reading_coordinates_ball B hY
      have hd : 0 < (spatialBlock (strongReadingMetric B (H j q).1 (H j q).2)).det :=
        hP j q ▸ reading_metric_det_pos B hY (combination_smoothEnergy hb _) _
      exact ((strongReadingGradient_continuousAt B hz hd i).comp (hH j).continuousAt).continuousWithinAt
    · intro q hq
      change Canonical.scalarGradient c (combination b (q.2 j)) (e.lift (combination b (q.2 j))) (q.1 + a.offset j).2 i =
        strongReadingGradient B (H j q).1 (H j q).2 i
      rw [hP, strongReadingGradient_eq B (combination_smoothEnergy hb _),
        ← readingChart_node_lift e B hlift hb hq.2]

include hr hlift hb in
/-- The canonical finite reading is smooth on every open chart patch on
which its actual averaged metric is nonsingular. -/
theorem strongFiniteRead_contDiffOn (φ : Function4) (hφ : ∀ m : ℕ, ContDiff ℝ m φ)
    (p : Four) {U : Set (SampleSpace a)} (hU : IsOpen U) (hchart : U ⊆ readingChart e b a)
    (hUinv : ∀ u ∈ U, (finiteReadMetric e b φ p a u p).det ≠ 0) (m : ℕ) (r : Reading) :
    ContDiffOn ℝ m (fun u => Canonical.finiteRead e b φ p a u r) U := by
  obtain ⟨hg,hf,hd⟩ := readingNodes_smooth e B hr hlift hb (fun j => (p + a.offset j).2)
  exact finiteRead_contDiffOn e b φ hφ p a hU (fun m j i k => (hg m j i k).mono hchart)
    (fun m j => (hf m j).mono hchart) (fun m j i => (hd m j i).mono hchart) hUinv m r

end QG.Scalar.Fields
