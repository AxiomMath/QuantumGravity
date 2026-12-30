import QG.Scalar.Geometry.Spacetime.IsometryConnection

/-! The local reduced equations for the actual pulled-back developments. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

theorem contDiffOn_metric_of_entries {U : Set Four} (hU : IsOpen U)
    {g : Metric4} {n : WithTop ℕ∞} (hg : ∀ i j, ContDiffOn ℝ n (fun x => g x i j) U) :
    ContDiffOn ℝ n g U := by
  intro p hp
  exact (ADM.contDiffAt_metric_iff.mpr fun i j => (hg i j).contDiffAt (hU.mem_nhds hp)).contDiffWithinAt

theorem pullMetric_smoothAt {u : Four → Four} {g : Metric4} {p : Four}
    {n : ℕ} (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) (hg : ContDiffAt ℝ n g (u p)) :
    ContDiffAt ℝ n (pullMetric u g) p := by
  have h := hu.fderiv_right (m := n) (by exact_mod_cast le_rfl)
  have hJ : ContDiffAt ℝ n (jacobian u) p := ADM.contDiffAt_metric_iff.mpr fun i j => by
    simpa only [jacobian, matrixOf_apply, ← coordinate_apply, Function.comp_def] using
      (coordinate i).contDiff.contDiffAt.comp p (h.clm_apply (contDiffAt_const (c := unit4 j)))
  have hJT : ContDiffAt ℝ n (fun z => (jacobian u z)ᵀ) p :=
    ADM.contDiffAt_metric_iff.mpr fun i j => (ADM.contDiffAt_metric_iff.mp hJ) j i
  have hgu : ContDiffAt ℝ n (g ∘ u) p := hg.comp p (hu.of_le (by exact_mod_cast Nat.le_succ _))
  exact (hJT.mul hgu).mul hJ

/-- On any open source, a harmonic chart carries a smooth Einstein–scalar
solution to the reduced equations on the target. -/
theorem harmonicChart_equations_on {c : Constants} {G : Metric4} {Φ : Function4}
    (C : OpenPartialHomeomorph Four Four)
    (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hEntries : ∀ i j, ContDiffOn ℝ ∞ (fun q => G q i j) C.source)
    (hΦ : ContDiffOn ℝ ∞ Φ C.source)
    (hSymm : ∀ q ∈ C.source, (G q)ᵀ = G q)
    (hDet : ∀ q ∈ C.source, IsUnit (G q).det)
    (hEq : ∀ q ∈ C.source, fieldEq c G Φ q = 0)
    (hW : ∀ q ∈ C.source, ∀ a, box G (coordinate a ∘ C) q = 0) :
    let g := pullMetric C.symm G
    let φ := Φ ∘ C.symm
    (∀ n : ℕ, ContDiffOn ℝ n g C.target ∧ ContDiffOn ℝ n φ C.target) ∧
      ∀ p ∈ C.target, (g p).IsSymm ∧ IsUnit (g p).det ∧
        (∀ a, contractedConnection g a p = 0) ∧
        (∀ i j, metricWaveTerm g i j p =
          2 * harmonicRicciRemainder (g p)⁻¹ (fun k => matrixD g k p) i j -
            c.gamma * (d4 φ i p * d4 φ j p)) ∧
        ∑ a, ∑ b, (g p)⁻¹ a b * d4 (d4 φ b) a p = 0 := by
  intro g φ
  have hg (n : ℕ) : ContDiffOn ℝ n G C.source :=
    contDiffOn_metric_of_entries C.open_source fun i j => (hEntries i j).of_le (by simp)
  have hφ (n : ℕ) : ContDiffOn ℝ n Φ C.source := hΦ.of_le (by simp)
  have hJ (p) (hp : p ∈ C.target) : IsUnit (jacobian C.symm p).det := by
    have hq := C.map_target hp
    exact inverseJacobian_isUnit C hp
      (((hC 1).1.contDiffAt (C.open_source.mem_nhds hq)).differentiableAt one_ne_zero)
      (((hC 1).2.contDiffAt (C.open_target.mem_nhds hp)).differentiableAt one_ne_zero)
  have hG (n : ℕ) : ContDiffOn ℝ n g C.target := by
    intro p hp
    have hq := C.map_target hp
    exact (pullMetric_smoothAt ((hC (n+1)).2.contDiffAt (C.open_target.mem_nhds hp))
      ((hg n).contDiffAt (C.open_source.mem_nhds hq))).contDiffWithinAt
  have hs (p) (hp : p ∈ C.target) : (g p).IsSymm := by
    change (pullMetric C.symm G p)ᵀ = pullMetric C.symm G p
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSymm _ (C.map_target hp), Matrix.mul_assoc]
  have hn (p) (hp : p ∈ C.target) : IsUnit (g p).det :=
    pullMetric_isUnit (hJ p hp) (hDet _ (C.map_target hp))
  have hΓ (p) (hp : p ∈ C.target) := harmonic_of_coordinate_waves C hC
    (fun i j => (hEntries i j).of_le (by simp)) hSymm hDet hW hp
  refine ⟨fun n => ⟨hG n, (hφ n).comp (hC n).2 (fun _ hp => C.map_target hp)⟩,
    fun p hp => ⟨hs p hp, hn p hp, hΓ p hp, ?_⟩⟩
  have hq := C.map_target hp
  have he := fieldEq_pullback_on C.open_target C.open_source hp hq (hC 3).2 (hg 2) (hφ 2)
    hSymm (hJ p hp) (hDet _ hq) (hEq _ hq)
  have hN : ∀ᶠ z in 𝓝 p, z ∈ C.target := C.open_target.mem_nhds hp
  exact harmonicEinstein_equations ((hG 2).contDiffAt hN) (hN.mono hn)
    (hN.mono hs) (hN.mono hΓ) he

/-- A supplied harmonic coordinate chart on a solved wait carries the
full metric and scalar equations to the reduced system on its target. -/
theorem SolvedWait.harmonicChart_equations {c : Constants} {A : Wait} (hA : SolvedWait c A)
    (C : OpenPartialHomeomorph Four Four) (hSource : C.source ⊆ A.times ×ˢ univ)
    (hC : ∀ n : ℕ, ContDiffOn ℝ n C C.source ∧ ContDiffOn ℝ n C.symm C.target)
    (hSymm : ∀ q ∈ C.source, (A.metric q)ᵀ = A.metric q)
    (hW : ∀ q ∈ C.source, ∀ a, box A.metric (coordinate a ∘ C) q = 0) :
    let g := pullMetric C.symm A.metric
    let φ := A.scalar ∘ C.symm
    (∀ n : ℕ, ContDiffOn ℝ n g C.target ∧ ContDiffOn ℝ n φ C.target) ∧
      ∀ p ∈ C.target, (g p).IsSymm ∧ IsUnit (g p).det ∧
        (∀ a, contractedConnection g a p = 0) ∧
        (∀ i j, metricWaveTerm g i j p =
          2 * harmonicRicciRemainder (g p)⁻¹ (fun k => matrixD g k p) i j -
            c.gamma * (d4 φ i p * d4 φ j p)) ∧
        ∑ a, ∑ b, (g p)⁻¹ a b * d4 (d4 φ b) a p = 0 :=
  harmonicChart_equations_on C hC (fun i j => (hA.metric_smooth i j).mono hSource)
    (hA.scalar_smooth.mono hSource) hSymm
    (fun q hq => isUnit_iff_ne_zero.mpr (hA.margins q (hSource hq).1).2.2.ne)
    (fun q hq => hA.equations q (hSource hq).1) hW

end QG.Scalar.Geometry
