import QG.Scalar.Geometry.Spacetime.SpatialPullback
import QG.Scalar.Geometry.Spacetime.ShiftCommutator
import QG.Scalar.Geometry.Dirichlet.HamiltonianJet

/-! A smooth path of coordinate maps with prescribed initial shift. -/

noncomputable section
open Matrix Filter
open scoped Topology ContDiff
namespace QG.Geometry.SpatialPullback
open ScalarModel Hamiltonian

/-- The spatial vector represented by the three shift components. -/
def shiftVector (X : Vector3) (x : Space3) : Space3 := WithLp.toLp 2 (fun i => X i x)

@[simp] theorem shiftVector_apply (X : Vector3) (x : Space3) (i : Axis) :
    shiftVector X x i = X i x := rfl

theorem shiftVector_smooth {n : WithTop ℕ∞} {X : Vector3}
    (hX : ∀ i, ContDiff ℝ n (X i)) : ContDiff ℝ n (shiftVector X) :=
  (contDiff_piLp 2).mpr hX

/-- The coordinate map has velocity (X) at parameter zero. -/
def shiftMap (X : Vector3) (t : ℝ) (x : Space3) : Space3 :=
  x + t • shiftVector X x

@[simp] theorem shiftMap_zero (X : Vector3) (x : Space3) : shiftMap X 0 x = x := by
  simp [shiftMap]

theorem shiftMap_smooth {n : WithTop ℕ∞} {X : Vector3} (hX : ∀ i, ContDiff ℝ n (X i))
    (t : ℝ) : ContDiff ℝ n (shiftMap X t) :=
  contDiff_id.add ((shiftVector_smooth hX).const_smul t)

theorem shiftMap_joint {n : WithTop ℕ∞} {X : Vector3} (hX : ∀ i, ContDiff ℝ n (X i)) :
    ContDiff ℝ n (fun p : ℝ × Space3 => shiftMap X p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.smul ((shiftVector_smooth hX).comp contDiff_snd))

/-- The coordinate matrix of the spatial derivative of the shift. -/
def shiftGradient (X : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => partialD (X i) j x

theorem jacobian3_shiftMap {X : Vector3} (hX : Current X) (t : ℝ) (x : Space3) :
    jacobian3 (shiftMap X t) x = 1 + t • shiftGradient X x := by
  let L := fderiv ℝ (shiftVector X) x
  have hXv := (shiftVector_smooth hX).differentiable one_ne_zero
  have hs : HasFDerivAt (shiftMap X t) (ContinuousLinearMap.id ℝ Space3 + t • L) x :=
    (hasFDerivAt_id x).add ((hXv x).hasFDerivAt.const_smul t)
  ext i j
  rw [jacobian3, hs.fderiv]
  have hi : partialD (X i) j x = L (axis j) i := by
    let π := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) i
    have he : X i = π ∘ shiftVector X := rfl
    rw [he, partialD, fderiv_comp x π.differentiableAt (hXv x), π.fderiv]
    rfl
  simp only [Matrix.of_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    _root_.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    shiftGradient, hi]
  change axis j i + t * L (axis j) i = (1 : Mat3) i j + t * L (axis j) i
  simp [axis, PiLp.single_apply, Matrix.one_apply]

theorem jacobian3_shiftMap_zero {X : Vector3} (hX : Current X) (x : Space3) :
    jacobian3 (shiftMap X 0) x = 1 := by
  rw [jacobian3_shiftMap hX, zero_smul, add_zero]

theorem jacobian3_shiftMap_variation {X : Vector3} (hX : Current X) (x : Space3) :
    MatVariation (fun t => jacobian3 (shiftMap X t) x) (shiftGradient X x) := by
  intro i j
  simp_rw [jacobian3_shiftMap hX, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (one_mul _)

theorem jacobian3_shiftMap_det_deriv {X : Vector3} (hX : Current X) (x : Space3) :
    HasDerivAt (fun t => (jacobian3 (shiftMap X t) x).det) (divergence X x) 0 := by
  have hM := jacobian3_shiftMap_variation hX x
  have hD := hM.det (by rw [jacobian3_shiftMap_zero hX, Matrix.det_one]; exact zero_lt_one)
  simpa only [jacobian3_shiftMap_zero hX, inv_one, Matrix.mul_one, Matrix.det_one,
    mul_one, Matrix.trace, Matrix.diag_apply, shiftGradient, Matrix.of_apply, divergence] using hD

theorem jacobian3_shiftMap_joint {X : Vector3} {n : ℕ}
    (hX : ∀ i, ContDiff ℝ (n+1 : ℕ) (X i)) (i j : Axis) :
    ContDiff ℝ n (fun p : ℝ × Space3 => jacobian3 (shiftMap X p.1) p.2 i j) := by
  have hx : Current X := fun i => (hX i).of_le (by simp)
  simp only [jacobian3_shiftMap hx, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    shiftGradient, Matrix.of_apply]
  exact contDiff_const.add (contDiff_fst.mul ((partialD_smooth (hX i) j).comp contDiff_snd))

theorem jacobian3_shiftMap_det_pos {X : Vector3} (hX : Current X)
    (hK : ∀ i, HasCompactSupport (X i)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, 0 < (jacobian3 (shiftMap X t) x).det := by
  let K := ⋃ i, tsupport (X i)
  have hC : IsCompact K := isCompact_iUnion fun i => hK i
  have hCont : Continuous (fun p : ℝ × Space3 => (jacobian3 (shiftMap X p.1) p.2).det) := by
    apply Continuous.matrix_det
    exact continuous_pi fun i => continuous_pi fun j =>
      (jacobian3_shiftMap_joint (n := 0) hX i j).continuous
  have hall := hC.eventually_forall_of_forall_eventually
    (P := fun t x => 0 < (jacobian3 (shiftMap X t) x).det) (x₀ := (0 : ℝ))
    (fun y hy => ContinuousAt.eventually_lt continuousAt_const hCont.continuousAt (by
      rw [jacobian3_shiftMap_zero hX, Matrix.det_one]; exact zero_lt_one))
  filter_upwards [hall] with t ht x
  by_cases hx : x ∈ K
  · exact ht x hx
  · have h0 (i : Axis) : X i =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩)
    have hGrad : shiftGradient X x = 0 := by
      ext i j
      change partialD (X i) j x = 0
      rw [partialD, (h0 i).fderiv_eq (𝕜 := ℝ)]
      simp
    rw [jacobian3_shiftMap hX, hGrad, smul_zero, add_zero, Matrix.det_one]
    exact zero_lt_one

private theorem axis_sum (v : Space3) : (∑ i, v i • axis i) = v := by
  ext j
  change (∑ i, v i • axis i) j = v j
  simp [axis, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, mul_ite]

theorem spatial_linear_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space3 →L[ℝ] E) (v : Space3) : L v = ∑ i, v i • L (axis i) := by
  simp_rw [← map_smul]
  rw [← map_sum, axis_sum]

theorem partialD_pull {u : Space3 → Space3} {f : Function3} {x : Space3}
    (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f (u x)) (i : Axis) :
    partialD (f ∘ u) i x = ∑ j, jacobian3 u x j i * partialD f j (u x) := by
  rw [partialD, fderiv_comp x hf hu]
  exact spatial_linear_expansion (fderiv ℝ f (u x)) (fderiv ℝ u x (axis i))

theorem shiftMap_comp_deriv {X : Vector3} {f : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (shiftMap X t x)) (shiftAct X f x) 0 := by
  have hs : HasDerivAt (fun t => shiftMap X t x) (shiftVector X x) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (shiftVector X x) |>.const_add x |>.congr_deriv (one_smul _ _)
  have hF : HasFDerivAt f (fderiv ℝ f x) (shiftMap X 0 x) := by simpa using hf.hasFDerivAt
  have hd := hF.comp_hasDerivAt 0 hs
  rw [spatial_linear_expansion] at hd
  exact hd

theorem curvatureVolume_smooth {h : Metric3} (hh : MatSmooth 3 h)
    (hp : ∀ x, 0 < (h x).det) : ContDiff ℝ 1 (curvatureVolume h) := by
  change ContDiff ℝ 1 (fun x => curvatureVolume h x)
  simp only [curvatureVolume, scalar3, Finset.mul_sum]
  have hΓ (a i j : Axis) : ContDiff ℝ 2 (fun x => gamma3 h x a i j) := by
    unfold gamma3
    apply ContDiff.div_const
    apply ContDiff.sum
    intro b hb
    have hdet : ContDiff ℝ 2 (fun x => (h x).det) := by
      simp only [Matrix.det_apply']
      exact ContDiff.sum fun σ _ => contDiff_const.mul
        (contDiff_prod fun k _ => hh.of_le (by decide) (σ k) k)
    have hI : ContDiff ℝ 2 (fun x => (h x)⁻¹ a b) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
        Matrix.adjugate_apply]
      refine (hdet.inv fun x => (hp x).ne').mul ?_
      simp only [Matrix.det_apply']
      refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => ?_)
      by_cases hk : σ k = b
      · simp only [hk, Matrix.updateRow_self]
        exact contDiff_const
      · simp only [Matrix.updateRow_ne hk]
        exact hh.of_le (by decide) (σ k) k
    exact hI.mul (((partialD_smooth (m := 2) (hh b j) i).add
      (partialD_smooth (m := 2) (hh b i) j)).sub (partialD_smooth (m := 2) (hh i j) b))
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  have hR : ContDiff ℝ 1 (fun x => ricci3 h x i j) := by
    unfold ricci3
    exact ContDiff.sum fun k _ =>
      (((partialD_smooth (m := 1) (hΓ k i j) k).sub
        (partialD_smooth (m := 1) (hΓ k i k) j)).add
          (ContDiff.sum fun l _ => (((hΓ k k l).of_le (by decide)).mul
            ((hΓ l i j).of_le (by decide))).sub (((hΓ k j l).of_le (by decide)).mul
            ((hΓ l i k).of_le (by decide)))))
  simp only [← mul_assoc]
  exact (densInv_smooth (hh.of_le (by decide)) hp i j).mul hR

/-- First-order Lie derivative of the ADM scalar-curvature density. -/
theorem curvatureVolume_shift_deriv {h : Metric3} {X : Vector3} (hh : MatSmooth 3 h)
    (hs : ∀ x, (h x).IsSymm) (hp : ∀ x, 0 < (h x).det)
    (hX : ∀ i, ContDiff ℝ 3 (X i)) (hK : ∀ i, HasCompactSupport (X i)) (x : Space3) :
    HasDerivAt (fun t => curvatureVolume (pullMetric3 (shiftMap X t) h) x)
      (divergence (transport X (curvatureVolume h)) x) 0 := by
  have hx : Current X := fun i => (hX i).of_le (by decide)
  have hC := curvatureVolume_smooth hh hp
  have hD := (jacobian3_shiftMap_det_deriv hx x).mul
    (shiftMap_comp_deriv (X := X) (hC.differentiable one_ne_zero x))
  simp only [jacobian3_shiftMap_zero hx, Matrix.det_one, one_mul, shiftMap_zero] at hD
  have hd : HasDerivAt (fun t => (jacobian3 (shiftMap X t) x).det * curvatureVolume h (shiftMap X t x))
      (divergence (transport X (curvatureVolume h)) x) 0 := by
    rw [transport_div X hx hC, add_comm]
    exact hD
  exact hd.congr_of_eventuallyEq
    ((jacobian3_shiftMap_det_pos hx hK).mono fun t ht =>
      pullMetric3_curvatureVolume (shiftMap_smooth hX t) (hh.of_le (by decide)) hs ht hp x)

end QG.Geometry.SpatialPullback
