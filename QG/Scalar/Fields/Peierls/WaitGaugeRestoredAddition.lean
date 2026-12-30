import QG.Scalar.Fields.Peierls.WaitBoundaryLinear
import QG.Scalar.Fields.Peierls.WaitPeierlsLegendre
import QG.Scalar.Fields.Peierls.PeierlsGaugePairing

/-! Spatial regularity of the actual corrected causal direction. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
set_option maxHeartbeats 1500000

/-- The actual geometric Legendre direction after restoration decomposes
pointwise into the compact causal direction and the canonical gauge
generator with the selected lapse and shift on the same slice. -/
theorem wait_restoredLegendreDirection_eq_add_generator {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {J ret adv : Source}
    (hr : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J ret true)
    (ha : Green c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) (interior d i) J adv false)
    {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {t : ℝ} (ht : t ∈ interior d i) (z : Space3) :
    let g := Canonical.waitMetric e d i
    let φ := Canonical.waitScalar e d i
    let y := Canonical.segment e d i t
    let a := e.lift y
    let b := realizeAux ((0,u t) : Auxiliary 2)
    let U := ret - adv
    let X := wait_flatGaugeCorrectionVector e d i u
    boundaryLegendreDirection c g φ (Null.movePoints g φ U X) (t,z) =
      addCanonicalDirection (boundaryLegendreDirection c g φ U (t,z))
        (generator c (Canonical.Energy.data y) (Canonical.Energy.potentials a) b.2.1 b.2.2 z) := by
  intro g φ y a b U X
  let S := interior d i ×ˢ (univ : Set Space3)
  let V : Source := (Null.lie g X, fun p => fderiv ℝ φ p (X p))
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have H := wait_development_regular e hd hi
  have hg (j k : Index) : ContDiffOn ℝ ∞ (fun p => g p j k) S :=
    contDiffOn_infty.mpr fun n => H.metric j k n
  have hφ : ContDiffOn ℝ ∞ φ S := contDiffOn_infty.mpr H.scalar
  have hX := wait_flatGaugeCorrectionVector_smooth e hd hi hu
  have hUm : ContDiffOn ℝ ∞ U.1 S :=
    contDiffOn_infty.mpr fun n => ((hr.1 n).1.sub (ha.1 n).1).mono fun _ hp => hp.1
  have hU₁ (j k : Index) : ContDiffOn ℝ ∞ (fun p => U.1 p j k) S := by
    intro p hp
    exact (contDiffAt_metric_iff.mp (hUm.contDiffAt (hS.mem_nhds hp)) j k).contDiffWithinAt
  have hU₂ : ContDiffOn ℝ ∞ U.2 S :=
    contDiffOn_infty.mpr fun n => ((hr.1 n).2.sub (ha.1 n).2).mono fun _ hp => hp.1
  have hV₁ (j k : Index) : ContDiffOn ℝ ∞ (fun p => V.1 p j k) S :=
    lie_entry_smooth hS hg hX j k
  have hV₂ : ContDiffOn ℝ ∞ V.2 S := (hφ.fderiv_of_isOpen hS (by simp)).clm_apply hX
  have hVs (p : Four) (hp : p ∈ S) : (V.1 p).IsSymm := by
    apply lie_isSymm
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (H.signature q hq).1
  have hSym (p : Four) (hp : p ∈ S) : (g p).IsSymm ∧ (U.1 p).IsSymm ∧ (V.1 p).IsSymm :=
    ⟨(H.signature p hp).1, (hr.2 p hp.1).1.sub (ha.2 p hp.1).1, hVs p hp⟩
  have hP := actualWait_positive_blocks (e := e) hd hi (p := (t,z)) ht
  have hAdd := boundaryLegendreDirection_add (c := c) hS hg hφ hU₁ hU₂ hV₁ hV₂ hSym
    (p := (t,z)) ⟨ht,mem_univ _⟩ hP.1 hP.2
  have hG : boundaryLegendreDirection c g φ V (t,z) =
      generator c (Canonical.Energy.data y) (Canonical.Energy.potentials a) b.2.1 b.2.2 z :=
    wait_correction_boundaryLegendreDirection_eq_generator e hd hi hu (p := (t,z)) ht
  change boundaryLegendreDirection c g φ (U + V) (t,z) = _
  rw [hAdd,hG]
  rfl


/-- The restoring multiplier orbit is smooth in the completed auxiliary
norm at every date of the same signed interior. -/
theorem waitGauge_multiplierOrbit_slice {I : Set ℝ} {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (I ×ˢ (univ : Set Space3))) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun z : Space3 => auxShift z ((0,u t) : Auxiliary 2)) := by
  let f : Four → Auxiliary 2 := fun p => auxShift p.2 ((0,u p.1) : Auxiliary 2)
  let j : Space3 → Four := fun z => (t,z)
  have hf : ContDiffOn ℝ ∞ f (I ×ˢ (univ : Set Space3)) := hu
  have hj : ContDiffOn ℝ ∞ j univ :=
    (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (id : Space3 → Space3))).contDiffOn
  have hjI : MapsTo j univ (I ×ˢ (univ : Set Space3)) := fun _ _ => ⟨ht,mem_univ _⟩
  have hComp : ContDiffOn ℝ ∞ (f ∘ j) univ := hf.comp hj hjI
  exact contDiffOn_univ.mp hComp

end QG.Scalar.Fields
