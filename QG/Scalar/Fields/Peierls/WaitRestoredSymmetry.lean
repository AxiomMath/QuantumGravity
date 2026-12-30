import QG.Scalar.Fields.Peierls.WaitGaugeRestoredAddition

/-! Symmetry of the exact causal Legendre direction. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets

private theorem boundaryGeometricMomentum_symm {c : Constants} {g : Metric4} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) : (boundaryGeometricMomentum c g p).IsSymm := by
  let h := fun q => spatialBlock (g q)
  let N := fun q => blockLapse (g q)
  let V := fun i q => shiftOf (g q) i
  have hh : ∀ᶠ q in 𝓝 p, (h q).IsSymm := hg.mono fun q hq => hq.submatrix Fin.succ
  have hK : (Matrix.of (secondForm h N V p)).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have he : (fun q => h q j i) =ᶠ[𝓝 p] (fun q => h q i j) :=
      hh.mono fun q hq => hq.apply i j
    have hd (a : Index) : d4 (fun q => h q j i) a p = d4 (fun q => h q i j) a p :=
      congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 a)) he.fderiv_eq
    change secondForm h N V p j i = secondForm h N V p i j
    simp only [secondForm, lapseCurvature, normalD, hd]
    congr 2
    ring
  let P := legendreMomentum c.gamma (h p) (Matrix.of (secondForm h N V p))
  change Pᵀ = P
  simp only [P, legendreMomentum, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_mul, hh.self_of_nhds.inv.eq, hK.eq, Matrix.mul_assoc]

/-- Symmetric germs give symmetric canonical directions. The affine
Legendre curves have equal transposed entries throughout the parameter line. -/
theorem boundaryLegendreDirection_symm {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {p : Four} (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (hu : ∀ᶠ q in 𝓝 p, (u.1 q).IsSymm) :
    (boundaryLegendreDirection c g φ u p).metric.IsSymm ∧
    (boundaryLegendreDirection c g φ u p).momentum.IsSymm := by
  refine ⟨hu.self_of_nhds.submatrix Fin.succ, ?_⟩
  apply Matrix.IsSymm.ext
  intro i j
  change deriv (fun s => boundaryGeometricMomentum c (affineMetric g u.1 s) p j i) 0 =
    deriv (fun s => boundaryGeometricMomentum c (affineMetric g u.1 s) p i j) 0
  congr 1
  funext s
  have hs : ∀ᶠ q in 𝓝 p, (affineMetric g u.1 s q).IsSymm := by
    filter_upwards [hg, hu] with q hq hqu
    change (g q + s • u.1 q)ᵀ = _
    simp only [Matrix.transpose_add, Matrix.transpose_smul, hq.eq, hqu.eq]
    rfl
  exact (boundaryGeometricMomentum_symm hs).apply i j

/-- The exact compact causal difference plus its restoring Lie variation
has symmetric spatial metric and tensor momentum at every interior date. -/
theorem wait_restoredLegendreDirection_symm {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    (u : ℝ → QG.Scalar.Geometry.Dirichlet.Potential 2) {t : ℝ} (ht : t ∈ interior d i) (z : Space3) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let W := Null.movePoints g φ (ret - adv) (wait_flatGaugeCorrectionVector e d i u)
    let Z := boundaryLegendreDirection c g φ W (t,z)
    Z.metric.IsSymm ∧ Z.momentum.IsSymm := by
  intro g φ W Z
  let S := interior d i ×ˢ (univ : Set Space3)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hw := wait_development_regular e hd hi
  have hg (q : Four) (hq : q ∈ S) : (g q).IsSymm := (hw.signature q hq).1
  have hNear : ∀ᶠ q in 𝓝 (t,z), q ∈ S := hS.mem_nhds ⟨ht,mem_univ _⟩
  apply boundaryLegendreDirection_symm (hNear.mono hg)
  filter_upwards [hNear] with q hq
  have hC := (hr.2 q hq.1).1.sub (ha.2 q hq.1).1
  have hNearQ : ∀ᶠ w in 𝓝 q, w ∈ S := hS.mem_nhds hq
  have hL := lie_isSymm (X := wait_flatGaugeCorrectionVector e d i u) (hNearQ.mono hg)
  change ((ret.1 q - adv.1 q) + Null.lie g (wait_flatGaugeCorrectionVector e d i u) q).IsSymm
  exact hC.add hL

end QG.Scalar.Fields
