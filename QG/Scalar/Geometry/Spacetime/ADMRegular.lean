import QG.Scalar.Geometry.Spacetime.ADMConnection

/-! Local hypotheses for the ADM curvature identities. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

structure RegularADM (h : Four → Mat3) (N : Function4) (V : Axis → Function4) (x : Four) : Prop where
  spatial (i j : Axis) : ContDiffAt ℝ 2 (fun p => h p i j) x
  lapse : ContDiffAt ℝ 2 N x
  shift (i : Axis) : ContDiffAt ℝ 2 (V i) x
  positive : ∀ᶠ p in 𝓝 x, (h p).PosDef ∧ 0 < N p

namespace RegularADM
variable {h : Four → Mat3} {N : Function4} {V : Axis → Function4} {x : Four}
  (H : RegularADM h N V x)
include H

theorem symmetry : ∀ᶠ p in 𝓝 x, (admMetric h N V p).IsSymm :=
  H.positive.mono fun _ hp => assemble_symm _ _ _ (isHermitian_iff_isSymm.mp hp.1.1)

theorem metric : ContDiffAt ℝ 2 (admMetric h N V) x := by
  let lower := fun (i : Axis) (p : Four) => ∑ j, h p i j * V j p
  have hlower (i : Axis) : ContDiffAt ℝ 2 (lower i) x :=
    ContDiffAt.sum fun j _ => (H.spatial i j).mul (H.shift j)
  have h00 : ContDiffAt ℝ 2 (fun p => -(N p)^2 + ∑ i, lower i p * V i p) x :=
    (H.lapse.pow 2).neg.add (ContDiffAt.sum fun i _ => (hlower i).mul (H.shift i))
  apply contDiffAt_metric_iff.mpr
  intro i j
  refine Fin.cases (fun j => ?_) (fun a j => ?_) i j
  · exact Fin.cases h00 hlower j
  · exact Fin.cases (hlower a) (H.spatial a) j

theorem frame : ContDiffAt ℝ 2 (admFrame V) x := admFrame_smooth_at H.shift

theorem metric_unit : IsUnit (admMetric h N V x).det := by
  obtain ⟨hp, hn⟩ := H.positive.self_of_nhds
  rw [admMetric, det_assemble _ _ _ (isHermitian_iff_isSymm.mp hp.1)]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn.ne')) hp.det_pos.ne')

theorem connection_germ (i : Index) :
    frameConnection (admMetric h N V) (admFrame V) i =ᶠ[𝓝 x] admConnection h N V i := by
  have he (k : Axis) : ∀ᶠ p in 𝓝 x, ContDiffAt ℝ 1 (V k) p :=
    ((H.shift k).of_le (show 1 ≤ 2 by norm_num)).eventually (by simp)
  have hv := eventually_all.mpr he
  filter_upwards [(H.metric.of_le (show 1 ≤ 2 by norm_num)).eventually (by simp),
    H.lapse.eventually (by simp), hv, H.positive, H.positive.eventually_nhds] with p hp hN hV hp' hz
  exact frameConnection_adm hp (hN.differentiableAt two_ne_zero) hV
    (hz.mono fun q hq => isHermitian_iff_isSymm.mp hq.1.1) hp'.1 hp'.2 i

theorem compatibility_germ (i : Index) :
    Gauge.matrixD (admMetric h N V) i =ᶠ[𝓝 x] fun p =>
      (Gauge.gamma (admMetric h N V) i p)ᵀ * admMetric h N V p +
        admMetric h N V p * Gauge.gamma (admMetric h N V) i p := by
  filter_upwards [H.positive.eventually_nhds, H.positive] with p hp hp'
  have hs : ∀ᶠ q in 𝓝 p, (admMetric h N V q).IsSymm :=
    hp.mono fun q hq => assemble_symm _ _ _ (isHermitian_iff_isSymm.mp hq.1.1)
  have hu : IsUnit (admMetric h N V p).det := by
    rw [admMetric, det_assemble _ _ _ (isHermitian_iff_isSymm.mp hp'.1.1)]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp'.2.ne')) hp'.1.det_pos.ne')
  exact (connection_local hs hu).1 i

theorem torsion_germ (i j a : Index) :
    (fun p => Gauge.gamma (admMetric h N V) i p a j) =ᶠ[𝓝 x]
      fun p => Gauge.gamma (admMetric h N V) j p a i := by
  filter_upwards [H.positive.eventually_nhds, H.positive] with p hp hp'
  have hs : ∀ᶠ q in 𝓝 p, (admMetric h N V q).IsSymm :=
    hp.mono fun q hq => assemble_symm _ _ _ (isHermitian_iff_isSymm.mp hq.1.1)
  have hu : IsUnit (admMetric h N V p).det := by
    rw [admMetric, det_assemble _ _ _ (isHermitian_iff_isSymm.mp hp'.1.1)]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp'.2.ne')) hp'.1.det_pos.ne')
  exact (connection_local hs hu).2 i j a

theorem ricci_symmetry : (ricci (admMetric h N V) x).IsSymm :=
  ricci_symmetric_local H.metric H.metric_unit H.compatibility_germ H.torsion_germ

theorem curvature_skew (i j : Index) :
    (frameCurvature (admMetric h N V) (admFrame V) i j x)ᵀ *
      frameMetric (admMetric h N V) (admFrame V) x +
      frameMetric (admMetric h N V) (admFrame V) x *
        frameCurvature (admMetric h N V) (admFrame V) i j x = 0 :=
  frameCurvature_metric_skew H.metric H.frame H.metric_unit (shiftFrame_isUnit_det fun k => V k x)
    H.compatibility_germ i j

theorem ricci (i j : Index) :
    ((admFrame V x)ᵀ * ScalarModel.ricci (admMetric h N V) x * admFrame V x) i j =
      ∑ a, frameCurvature (admMetric h N V) (admFrame V) a j x a i :=
  (frameRicci H.metric H.frame H.metric_unit (shiftFrame_isUnit_det fun k => V k x) i j).symm

end RegularADM
end QG.Scalar.Geometry.ADM
