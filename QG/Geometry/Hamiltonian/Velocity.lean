import QG.Geometry.Hamiltonian.GeneratorIntegral

/-! Regularity of the metric component of the gauge-preserving
generator at the same weighted order as the momentum. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

set_option synthInstance.maxSize 1024

def RegularVelocity (X : Space3 → Direction) : Prop :=
  ∀ i j, ContDiff ℝ 1 (fun x => (X x).metric i j) ∧ Falls 7 (fun x => (X x).metric i j)

theorem regular_velocity (c : Constants) :
    ∀ᶠ Z in 𝓝 (0 : FreeData 5),
      let p := readPotential ((einsteinGerm c 5).solve Z)
      let m := readPotential ((einsteinGauge c 5).correction Z)
      RegularVelocity (generator c (readData Z) p (1 + m.u) m.Y) := by
  let S := einsteinGerm c 5
  let G := einsteinGauge c 5
  have M := fieldBounds_of_analytic (Z := id) (P := G.correction)
    rfl G.correction_zero analyticAt_id G.correction_analytic
  have hn : WithConstant (5+2) (fun Z => 1 + (readPotential (G.correction Z)).u) :=
    (WithConstant.const _ 1).add M.u.adjoin
  have h (i j : Axis) := S.bounds.rate c hn M.Y i j
  have he := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (h i j).smooth.and (h i j).decay.eventually_falls
  filter_upwards [he] with Z hZ
  intro p m i j
  simp only [metric_component]
  exact ⟨(hZ i j).1.of_le (by norm_num), (hZ i j).2⟩

theorem velocity_symmetric {c : Constants} {z : Fields} {p : Potentials}
    (H : Symmetric c z p) (N : Function3) (V : Vector3) (x : Space3) :
    (generator c z p N V x).metric.IsSymm := by
  let h := z.metric c p
  let P := z.momentum c p
  have hh : ∀ y, (h y).IsSymm := H.1
  have hp : (P x).IsSymm := H.2 x
  have hs : (h x * P x * h x).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, (hh x).eq, hp.eq, Matrix.mul_assoc]
  have hl : (metricLie h V x).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have he : (fun y => h y j i) = fun y => h y i j := funext fun y => (hh y).apply i j
    simp only [metricLie, Matrix.of_apply, lieMetric, entryD, he]
    exact Finset.sum_congr rfl fun k _ => by
      rw [(hh x).apply i k, (hh x).apply j k, add_right_comm]
  unfold generator
  change (N x • speed c.gamma (h x) (P x) + metricLie h V x).IsSymm
  rw [Matrix.IsSymm, transpose_add, transpose_smul, speed, transpose_smul, transpose_sub,
    transpose_smul, hs.eq, (hh x).eq, hl.eq]

end QG.Geometry.Hamiltonian
