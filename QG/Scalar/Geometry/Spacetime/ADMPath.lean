import QG.Scalar.Geometry.Spacetime.ADMEinsteinAssembly
import QG.Scalar.Geometry.Spacetime.ADMNormalConstraint
import QG.Scalar.Geometry.Spacetime.ADMMixedConstraint
import QG.Scalar.Geometry.Dirichlet.StationaryConstraints

/-! On the smooth stationary branch the scalar equation and both ADM
constraints give all but the spatial Einstein–scalar equations. -/

noncomputable section
open Filter QG.ScalarModel QG.Canonical QG.Geometry
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

theorem fieldEq_path_of_spatial {c : Constants} {lift : Amp → Aux} {f : ℝ → Amp}
    {I : Set ℝ} (hI : IsOpen I) (hSmooth : RegularSlices.SmoothFields lift f I)
    (hStationary : ∀ s ∈ I, SmoothEnergy (f s) ∧ Energy.Stationary c (f s) 0 (lift (f s)))
    (hVelocity : ∀ s ∈ I, ∀ y, RegularSlices.Velocities c lift f s y)
    {t : ℝ} (ht : t ∈ I) (r : Space3)
    (hScalar : box (metricPath c lift f) (scalarPath f) (t,r) = 0)
    (hSpatial : ∀ i j : Axis,
      ricci (metricPath c lift f) (t,r) i.succ j.succ =
        (c.gamma / 2) * (d4 (scalarPath f) i.succ (t,r) * d4 (scalarPath f) j.succ (t,r))) :
    fieldEq c (metricPath c lift f) (scalarPath f) (t,r) = 0 := by
  let h := fun p : ScalarModel.Four => spatialMetric c (f p.1) (lift (f p.1)) p.2
  let N : Function4 := fun p => 1 + (lift (f p.1)).2.1 p.2
  let V : Axis → Function4 := fun i p => (lift (f p.1)).2.2 i p.2
  let φ := scalarPath f
  let a := lift (f t)
  let z := Energy.data (f t)
  let p := Energy.potentials a
  have he : (fun y => h (t,y)) = z.metric c p := (Energy.metric_data c (f t) a).symm
  have regular (y : Space3) : RegularADM h N V (t,y) := by
    have ho := (hI.prod isOpen_univ).mem_nhds (show (t,y) ∈ I ×ˢ Set.univ from ⟨ht, trivial⟩)
    refine ⟨fun i j => ?_, ?_, fun i => ?_, ?_⟩
    · exact ((hSmooth.metric c i.succ j.succ).contDiffAt ho).of_le (by simp)
    · exact ((contDiffOn_const.add hSmooth.lapse).contDiffAt ho).of_le (by simp)
    · exact ((hSmooth.shift i).contDiffAt ho).of_le (by simp)
    · exact mem_of_superset ho fun q hq =>
        ⟨((hStationary q.1 hq.1).2.margins q.2).1, ((hStationary q.1 hq.1).2.margins q.2).2.1⟩
  have hLeg (y : Space3) (i j : Axis) :
      secondForm h N V (t,y) i j =
        canonicalSecondForm c.gamma (h (t,y)) (z.momentum c p y) i j := by
    apply (regular y).secondForm_eq
    intro a b
    have hm := (hVelocity t ht y).metric a b
    change HasDerivAt (fun s => h (s,y) a b)
      ((Hamiltonian.generator c z p (fun x => N (t,x)) (fun i x => V i (t,x)) y).metric a b) t at hm
    simp only [Hamiltonian.generator, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Hamiltonian.metricLie, Matrix.of_apply, ← he] at hm
    exact hm
  have hφsmooth : DifferentiableAt ℝ φ (t,r) :=
    (hSmooth.scalar.contDiffAt ((hI.prod isOpen_univ).mem_nhds
      (show (t,r) ∈ I ×ˢ Set.univ from ⟨ht, trivial⟩))).differentiableAt (by simp)
  have hφS (i : Axis) : d4 φ i.succ (t,r) = partialD z.phi i r :=
    d4_space hφsmooth i
  have hφN : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det) := by
    have hp : deriv (fun s => φ (s,r)) t =
        (Hamiltonian.generator c z p (fun x => N (t,x)) (fun i x => V i (t,x)) r).phi :=
      (hVelocity t ht r).scalar.deriv
    rw [normalD, d4_time hφsmooth, hp]
    change ((Hamiltonian.generator c z p (fun x => N (t,x)) (fun i x => V i (t,x)) r).phi -
      ∑ k, V k (t,r) * d4 φ k.succ (t,r)) = _
    simp only [Hamiltonian.generator, hφS, ← he, add_sub_cancel_right]
  have hReg := Energy.regularPoint_of_stationary (hStationary t ht).2 (hStationary t ht).1
  have hC := stationary_adm_equations (hStationary t ht).1 (hStationary t ht).2 r
  exact (regular r).fieldEq_of_projections c hSpatial
    (fun j => (regular r).ricciMixed_eq c z p he (hReg.metric.of_le (by decide))
      hReg.momentum hReg.symmetric hReg.positive hLeg hφS hφN j (hC.2 j))
    ((regular r).normalEinstein_eq_stress c z p he (hReg.symmetric r) (hLeg r) hφS hφN hC.1)
    hScalar

end QG.Scalar.Geometry.ADM
