import QG.Scalar.Geometry.Spacetime.ADMRicci

/-! Differentiation along the affine line through the lapse-scaled normal. -/

noncomputable section
open Filter QG.ScalarModel QG.Geometry
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

def normalVector (V : Axis → Function4) (x : ScalarModel.Four) : ScalarModel.Four :=
  unit4 0 - ∑ k, V k x • unit4 k.succ

def normalLine (V : Axis → Function4) (x : ScalarModel.Four) (s : ℝ) : ScalarModel.Four :=
  x + s • normalVector V x

theorem normalLine_zero (V : Axis → Function4) (x : ScalarModel.Four) : normalLine V x 0 = x := by
  simp [normalLine]

theorem continuous_normalLine (V : Axis → Function4) (x : ScalarModel.Four) :
    Continuous (normalLine V x) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem normalLine_derivative {u : Function4} {x : ScalarModel.Four}
    (hu : DifferentiableAt ℝ u x) (V : Axis → Function4) :
    HasDerivAt (fun s => u (normalLine V x s)) (normalD V u x) 0 := by
  let w := normalVector V x
  have hl : HasDerivAt (normalLine V x) w 0 := by
    change HasDerivAt (fun s : ℝ => x + s • w) w 0
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hu' : HasFDerivAt u (fderiv ℝ u x) (normalLine V x 0) := by
    rw [normalLine_zero]
    exact hu.hasFDerivAt
  have he : normalD V u x = (fderiv ℝ u x) w := by
    simp only [w, normalVector, normalD, d4, map_sub, map_sum, map_smul, smul_eq_mul]
  exact he ▸ hu'.comp_hasDerivAt 0 hl

theorem RegularADM.sliceLapseHessian_eq {h : ScalarModel.Four → Mat3} {N : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (i j : Axis) :
    sliceLapseHessian h N (t,r) i j =
      covHess (fun y => h (t,y)) (fun y => N (t,y)) i j r := by
  have hD : ∀ᶠ y : Space3 in 𝓝 r, DifferentiableAt ℝ N (t,y) := by
    have ht : Tendsto (fun y : Space3 => (t,y)) (𝓝 r) (𝓝 (t,r)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact ht.eventually ((H.lapse.eventually (by simp)).mono fun _ hp =>
      hp.differentiableAt two_ne_zero)
  have he (i : Axis) : (fun y => d4 N i.succ (t,y)) =ᶠ[𝓝 r]
      partialD (fun y => N (t,y)) i :=
    hD.mono fun _ hp => d4_space hp i
  have hd (i j : Axis) : d4 (d4 N i.succ) j.succ (t,r) =
      partialD (partialD (fun y => N (t,y)) i) j r := by
    rw [d4_space ((d4_smooth_at H.lapse i.succ).differentiableAt one_ne_zero)]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis j)) (he i).fderiv_eq
  have hΓ (a : Axis) : sliceConnection h (t,r) a j i = gamma3 (fun y => h (t,y)) r a i j :=
    ((H.sliceConnection_torsion_germ a j i).eq_of_nhds).trans
      ((H.sliceConnection_restrict a i j).eq_of_nhds)
  rw [sliceLapseHessian, d4_comm_at H.lapse, hd]
  simp only [hΓ, d4_space (H.lapse.differentiableAt two_ne_zero), covHess]

end QG.Scalar.Geometry.ADM
