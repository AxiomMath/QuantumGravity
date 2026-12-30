import QG.Scalar.Geometry.Spacetime.ADMPath
import QG.Scalar.Geometry.Spacetime.ADMSpatialEquation

/-! The spacetime Einstein–scalar equation from the local canonical equations
and stationarity on a smooth open slab. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical QG.Geometry
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

private theorem momentum_differentiableAt {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {I : Set ℝ} (hI : IsOpen I) (hSmooth : RegularSlices.SmoothFields lift f I)
    {t : ℝ} (ht : t ∈ I) (r : Space3) (i j : Axis) :
    DifferentiableAt ℝ (fun q : ScalarModel.Four => spatialMomentum c (f q.1) (lift (f q.1)) q.2 i j) (t,r) := by
  let Y (a : Axis) (q : ScalarModel.Four) : ℝ := (lift (f q.1)).1.2 a q.2
  let S : Set ScalarModel.Four := I ×ˢ Set.univ
  have hO : IsOpen S := hI.prod isOpen_univ
  have hIn : (t,r) ∈ S := ⟨ht, trivial⟩
  have hN : S ∈ 𝓝 (t,r) := hO.mem_nhds hIn
  have hg (a b : Axis) :
      (fun q : ScalarModel.Four => partialD ((lift (f q.1)).1.2 a) b q.2) =ᶠ[𝓝 (t,r)]
        d4 (Y a) b.succ := by
    filter_upwards [hN] with q hq
    have hd := ((hSmooth.longitudinal a).contDiffAt (hO.mem_nhds hq)).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    exact (d4_space hd b).symm
  have hd (a b : Axis) : DifferentiableAt ℝ (d4 (Y a) b.succ) (t,r) := by
    have hy : ContDiffAt ℝ 2 (Y a) (t,r) :=
      ((hSmooth.longitudinal a).contDiffAt hN).of_le (by simp)
    exact (d4_smooth_at hy b.succ).differentiableAt one_ne_zero
  have hD (a b : Axis) :
      DifferentiableAt ℝ (fun q : ScalarModel.Four => partialD ((lift (f q.1)).1.2 a) b q.2) (t,r) :=
    (hd a b).congr_of_eventuallyEq (hg a b)
  have hs : DifferentiableAt ℝ (fun q : ScalarModel.Four => ∑ k : Axis, partialD ((lift (f q.1)).1.2 k) k q.2) (t,r) :=
    DifferentiableAt.fun_sum fun k _ => hD k k
  have hv : DifferentiableAt ℝ (fun q : ScalarModel.Four => velocity (f q.1) (tt i j) q.2) (t,r) :=
    ((hSmooth.velocity (tt i j)).contDiffAt hN).differentiableAt (by simp)
  simp only [spatialMomentum, Matrix.of_apply]
  have hv' := hv.mul_const c.kappa⁻¹
  have hSum := ((hv'.fun_add (hD i j)).fun_add (hD j i)).fun_sub (hs.const_mul (2 / 3 * kr i j))
  simp only [div_eq_mul_inv]
  exact hSum

/-- The spatial equation uses the full metric and momentum rates, and the
normal and mixed Einstein equations use the canonical constraints. -/
theorem fieldEq_path {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {I : Set ℝ} (hI : IsOpen I) (hSmooth : RegularSlices.SmoothFields lift f I)
    (hStationary : ∀ s ∈ I, SmoothEnergy (f s) ∧ Energy.Stationary c (f s) 0 (lift (f s)))
    (hVelocity : ∀ s ∈ I, ∀ y, RegularSlices.Velocities c lift f s y)
    {t : ℝ} (ht : t ∈ I) (r : Space3)
    (hScalar : box (metricPath c lift f) (scalarPath f) (t,r) = 0)
    (hMomentum : ∀ i j : Axis,
      let a := lift (f t)
      let G := Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
        (1 + a.2.1) a.2.2 r
      HasDerivAt (fun s => spatialMomentum c (f s) (lift (f s)) r i j) (G.momentum i j) t) :
    fieldEq c (metricPath c lift f) (scalarPath f) (t,r) = 0 := by
  apply fieldEq_path_of_spatial hI hSmooth hStationary hVelocity ht r hScalar
  let h := fun q : ScalarModel.Four => spatialMetric c (f q.1) (lift (f q.1)) q.2
  let P := fun q : ScalarModel.Four => spatialMomentum c (f q.1) (lift (f q.1)) q.2
  let N : Function4 := fun q => 1 + (lift (f q.1)).2.1 q.2
  let V : Axis → Function4 := fun i q => (lift (f q.1)).2.2 i q.2
  let φ := scalarPath f
  let z (s : ℝ) := Energy.data (f s)
  let p (s : ℝ) := Energy.potentials (lift (f s))
  have hmetric (s : ℝ) : (fun y => h (s,y)) = (z s).metric c (p s) :=
    (Energy.metric_data c (f s) (lift (f s))).symm
  have hmomentum (s : ℝ) : (fun y => P (s,y)) = (z s).momentum c (p s) :=
    (Energy.momentum_data c (f s) (lift (f s))).symm
  have regular {s : ℝ} (hs : s ∈ I) (y : Space3) : RegularADM h N V (s,y) := by
    have ho := (hI.prod isOpen_univ).mem_nhds (show (s,y) ∈ I ×ˢ Set.univ from ⟨hs, trivial⟩)
    refine ⟨fun i j => ?_, ?_, fun i => ?_, ?_⟩
    · exact ((hSmooth.metric c i.succ j.succ).contDiffAt ho).of_le (by simp)
    · exact ((contDiffOn_const.add hSmooth.lapse).contDiffAt ho).of_le (by simp)
    · exact ((hSmooth.shift i).contDiffAt ho).of_le (by simp)
    · exact mem_of_superset ho fun q hq =>
        ⟨((hStationary q.1 hq.1).2.margins q.2).1, ((hStationary q.1 hq.1).2.margins q.2).2.1⟩
  have hform (i j : Axis) : (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) i j := by
    have ho := (hI.prod isOpen_univ).mem_nhds (show (t,r) ∈ I ×ˢ Set.univ from ⟨ht, trivial⟩)
    filter_upwards [ho] with q hq
    rcases q with ⟨s,y⟩
    rw [← congrFun (hmomentum s).symm y]
    apply (regular hq.1 y).secondForm_eq
    intro a b
    have hm := (hVelocity s hq.1 y).metric a b
    change HasDerivAt (fun u => h (u,y) a b)
      ((Hamiltonian.generator c (z s) (p s) (fun x => N (s,x)) (fun i x => V i (s,x)) y).metric a b) s at hm
    simp only [Hamiltonian.generator, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Hamiltonian.metricLie, Matrix.of_apply, ← hmetric] at hm
    exact hm
  have hφsmooth : DifferentiableAt ℝ φ (t,r) :=
    (hSmooth.scalar.contDiffAt ((hI.prod isOpen_univ).mem_nhds
      (show (t,r) ∈ I ×ˢ Set.univ from ⟨ht, trivial⟩))).differentiableAt (by simp)
  have hφS (i : Axis) : d4 φ i.succ (t,r) = partialD (z t).phi i r := d4_space hφsmooth i
  have hPs : (P (t,r)).IsSymm := by
    rw [show P (t,r) = (z t).momentum c (p t) r from congrFun (hmomentum t) r]
    exact (Energy.regularPoint_of_stationary (hStationary t ht).2 (hStationary t ht).1).symmetric r
  have hC := stationary_adm_equations (hStationary t ht).1 (hStationary t ht).2 r
  exact (regular ht r).ricciSpatial_eq c (z t) (p t) (hmetric t) (hmomentum t)
    (momentum_differentiableAt hI hSmooth ht r) hPs hform hφS hC.1 hMomentum

end QG.Scalar.Geometry.ADM
