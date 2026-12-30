import QG.Scalar.Fields.Peierls.WaitCausalGaugeRestoration
import QG.Scalar.Fields.Reconstruction.ReadingAssembly

/-! The ADM Legendre momenta and deformation configurations on the actual wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Canonical QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet
open QG.Geometry (lieMetric normalSpeed)
open QG.Geometry.Hamiltonian

private theorem wait_regularADM {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {p : Four} (hp : p.1 ∈ interior d i) :
    RegularADM (waitSpatialMetric e d i) (waitLapse e d i) (fun k q => waitShift e d i q k) p := by
  obtain ⟨J,hJ⟩ := wait_openADM e hd hi
  have hJp := (hJ.openDate.prod isOpen_univ).mem_nhds
    (show p ∈ J ×ˢ (univ : Set Space3) from ⟨hJ.interior_subset hp,mem_univ _⟩)
  have hNear := (isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show p ∈ interior d i ×ˢ (univ : Set Space3) from ⟨hp,mem_univ _⟩)
  exact ⟨fun j k => ((hJ.spatial_smooth j k).contDiffAt hJp).of_le (by simp),
    (hJ.lapse_smooth.contDiffAt hJp).of_le (by simp),
    fun k => ((hJ.shift_smooth k).contDiffAt hJp).of_le (by simp),
    mem_of_superset hNear fun q hq =>
      ⟨(wait_ADM_positive e hd hi hq.1).1,(wait_ADM_positive e hd hi hq.1).2.1⟩⟩

/-- The geometric second form and scalar normal rate give the original
canonical momenta on every open date of the stored signed wait. -/
theorem wait_legendre_momenta_eq_canonical {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {p : Four} (hp : p.1 ∈ interior d i) :
    let y := Canonical.segment e d i p.1
    let a := e.lift y
    let h := waitSpatialMetric e d i
    let N := waitLapse e d i
    let V := fun k q => waitShift e d i q k
    tensorLegendreRate c h N V p = spatialMomentum c y a p.2 ∧
      scalarLegendreRate h N V (Canonical.waitScalar e d i) p = velocity y sc p.2 := by
  rcases p with ⟨t,r⟩
  intro y a h N V
  have H := wait_regularADM e hd hi hp
  obtain ⟨δ,_,_,_,hI,hReg,_⟩ := e.regularOpening hd hi
  have hVel := hReg.velocity t (Ioo_subset_Icc_self (hI hp)) r
  have hK : Matrix.of (secondForm h N V (t,r)) =
      canonicalSecondForm c.gamma (h (t,r)) (spatialMomentum c y a r) := by
    ext j k
    apply H.secondForm_eq
    intro j k
    have hD := hVel.metric j k
    simp only [generator, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, metricLie,
      Matrix.of_apply, Energy.metric_data, Energy.momentum_data] at hD
    exact hD
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hPos := wait_ADM_positive e hd hi hp
  constructor
  · unfold tensorLegendreRate
    rw [hK, legendreMomentum_canonicalSecondForm c.gamma _ _ hγ hPos.1]
  · have hG := wait_scalarGradient e hd hi hp
    have hTime := congrFun hG 0
    have hSpace (j : Axis) := congrFun hG j.succ
    have hD : normalD V (Canonical.waitScalar e d i) (t,r) =
        N (t,r) * velocity y sc r / Real.sqrt (h (t,r)).det := by
      rw [normalD, hTime]
      simp_rw [hSpace]
      change N (t,r) * velocity y sc r / Real.sqrt (h (t,r)).det +
        (∑ j, a.2.2 j r * partialD (position y sc) j r) -
        (∑ j, a.2.2 j r * partialD (position y sc) j r) = _
      exact add_sub_cancel_right ..
    have hN : N (t,r) ≠ 0 := hPos.2.1.ne'
    have hv : Real.sqrt (h (t,r)).det ≠ 0 := (Real.sqrt_pos.mpr hPos.1.det_pos).ne'
    rw [scalarLegendreRate,hD]
    field_simp

/-- The smooth restoring vector gives precisely the metric and scalar
configuration variations of the canonical generator on the same wait. -/
theorem wait_correction_configuration_eq_generator {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ} (hd : Canonical.Regular e d)
    (hi : i < d.length) {u : ℝ → Potential 2}
    (hu : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
      (interior d i ×ˢ univ)) {p : Four} (hp : p.1 ∈ interior d i) :
    let y := Canonical.segment e d i p.1
    let a := e.lift y
    let b := realizeAux ((0,u p.1) : Auxiliary 2)
    let G := generator c (Energy.data y) (Energy.potentials a) b.2.1 b.2.2 p.2
    let X := wait_flatGaugeCorrectionVector e d i u
    (∀ j k : Axis, Null.lie (Canonical.waitMetric e d i) X p j.succ k.succ = G.metric j k) ∧
      fderiv ℝ (Canonical.waitScalar e d i) p (X p) = G.phi := by
  rcases p with ⟨t,r⟩
  intro y a b G X
  let q : Four := (t,r)
  let h := waitSpatialMetric e d i
  let N := waitLapse e d i
  let V := fun k p => waitShift e d i p k
  let φ := Canonical.waitScalar e d i
  let n : Function4 := fun s => (realizeAux ((0,u s.1) : Auxiliary 2)).2.1 s.2
  let Y : Axis → Function4 := fun k s => (realizeAux ((0,u s.1) : Auxiliary 2)).2.2 k s.2
  have H := wait_regularADM e hd hi hp
  obtain ⟨I,hI⟩ := wait_openADM e hd hi
  have hI₀ := (hI.openDate.prod isOpen_univ).mem_nhds
    (show q ∈ I ×ˢ (univ : Set Space3) from ⟨hI.interior_subset hp,mem_univ _⟩)
  have hS₀ := (isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show q ∈ interior d i ×ˢ (univ : Set Space3) from ⟨hp,mem_univ _⟩)
  have hn : ContDiffAt ℝ ∞ n q := (contDiffOn_flatGaugeMultiplier hu none).contDiffAt hS₀
  have hY (k : Axis) : ContDiffAt ℝ ∞ (Y k) q :=
    (contDiffOn_flatGaugeMultiplier hu (some k)).contDiffAt hS₀
  have hN₀ : N q ≠ 0 := H.positive.self_of_nhds.2.ne'
  have ha : DifferentiableAt ℝ (fun p => n p / N p) q :=
    (hn.div (hI.lapse_smooth.contDiffAt hI₀) hN₀).differentiableAt (by simp)
  have hW (k : Axis) : DifferentiableAt ℝ (V k) q := (H.shift k).differentiableAt (by simp)
  have hφ := (hI.scalar_smooth.contDiffAt hI₀).differentiableAt (by simp)
  have hs : (h q).IsSymm := Matrix.isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1
  have hhh : (fun z => h (t,z)) = (Energy.data y).metric c (Energy.potentials a) :=
    (Energy.metric_data c y a).symm
  have hφeq : (fun z => φ (t,z)) = (Energy.data y).phi := rfl
  have hLeg := wait_legendre_momenta_eq_canonical e hd hi hp
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity).ne'
  have hK (j k : Axis) : secondForm h N V q j k =
      canonicalSecondForm c.gamma (h q) (spatialMomentum c y a r) j k := by
    have hK := canonicalSecondForm_legendreMomentum c.gamma (h q)
      (Matrix.of (secondForm h N V q)) hγ H.positive.self_of_nhds.1
    change canonicalSecondForm c.gamma (h q) (tensorLegendreRate c h N V q) = _ at hK
    rw [hLeg.1] at hK
    exact congrArg (fun M : Mat3 => M j k) hK.symm
  have hNormal : normalD V φ q = N q * (velocity y sc r / Real.sqrt (h q).det) := by
    have hπ := hLeg.2
    change Real.sqrt (h q).det / N q * normalD V φ q = velocity y sc r at hπ
    have hv : Real.sqrt (h q).det ≠ 0 := (Real.sqrt_pos.mpr H.positive.self_of_nhds.1.det_pos).ne'
    field_simp [hN₀,hv] at hπ ⊢
    linear_combination hπ
  have hGen := generator_configuration_eq_adm c (Energy.data y) (Energy.potentials a)
    (P := fun s => spatialMomentum c y a s.2) (π := fun s => velocity y sc s.2)
    (N := n) (V := Y) (t := t) (r := r)
    hhh (congrFun (Energy.momentum_data c y a).symm r) hφeq rfl hs
    (fun j k => (H.spatial j k).differentiableAt (by simp))
    (fun k => (hY k).differentiableAt (by simp)) hφ
  constructor
  · intro j k
    change Null.lie (admMetric h N V) (flatGaugeVector N n V Y) q j.succ k.succ = _
    rw [lie_spatial_eq_flatGaugeVector hs ha hW (fun k => (hY k).differentiableAt (by simp)),hGen.1]
    have hC : lapseCurvature h V q j k =
        N q * canonicalSecondForm c.gamma (h q) (spatialMomentum c y a r) j k := by
      have hk := hK j k
      unfold secondForm at hk
      exact (div_eq_iff hN₀).mp hk |>.trans (mul_comm _ _)
    rw [hC]
    simp only [speed, canonicalSecondForm, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  · change fderiv ℝ φ q (flatGaugeVector N n V Y q) = _
    rw [lie_scalar_eq_flatGaugeVector,hNormal,hGen.2]
    field_simp
    simp only [q]
    ring

end QG.Scalar.Fields
