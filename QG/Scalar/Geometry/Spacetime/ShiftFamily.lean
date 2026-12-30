import QG.Scalar.Geometry.Spacetime.ShiftCanonical

/-! The canonical coordinate path is represented by the actual raw
Hamiltonian fields at fixed chart potentials. -/

noncomputable section
open Matrix Filter
open scoped Topology ContDiff

set_option maxHeartbeats 600000
namespace QG.Geometry.SpatialPullback
open ScalarModel Hamiltonian QG.Scalar.Geometry

/-- A smooth parameter compression with derivative one at the center. -/
def compress (r t : ℝ) := t / (1 + (t / r) ^ 2)

@[simp] theorem compress_zero (r : ℝ) : compress r 0 = 0 := by simp [compress]

theorem compress_smooth (r : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (compress r) :=
  contDiff_id.div (contDiff_const.add ((contDiff_id.div_const r).pow 2))
    (fun t => by positivity)

theorem compress_deriv (r : ℝ) : HasDerivAt (compress r) 1 0 := by
  have hd := (hasDerivAt_id (0 : ℝ)).fun_div
    ((((hasDerivAt_id (0 : ℝ)).div_const r).pow 2).const_add 1)
    (by simp : (1 + ((fun t : ℝ => t / r) 0) ^ 2) ≠ 0)
  change HasDerivAt (fun t : ℝ => t / (1 + (t / r) ^ 2)) 1 0
  simpa using hd

theorem compress_bound {r : ℝ} (hr : 0 < r) (t : ℝ) : |compress r t| < r := by
  have hs : 0 < 1 + (t / r) ^ 2 := by positivity
  rw [compress, abs_div, abs_of_pos hs, div_lt_iff₀ hs, ← div_lt_iff₀' hr]
  rw [← show |t/r| = |t|/r by rw [abs_div,abs_of_pos hr]]
  nlinarith [sq_nonneg (|t / r| - (1/2 : ℝ)), sq_abs (t/r)]

/-- Pullback of a canonical state, represented by the unconstrained raw
slots while keeping the chart potentials fixed. -/
def pullFields (c : Constants) (z : Fields) (p : Potentials)
    (u : Space3 → Space3) : Fields where
  q i j x := z.q i j x + (pullMetric3 u (z.metric c p) x i j - z.metric c p x i j) / c.kappa
  p i j x := z.p i j x + c.kappa *
    (pullMomentum3 u (z.momentum c p) x i j - z.momentum c p x i j)
  phi := z.phi ∘ u
  pi := pullScalarMomentum3 u z.pi

@[simp] theorem pullFields_metric (c : Constants) (z : Fields) (p : Potentials)
    (u : Space3 → Space3) : (pullFields c z p u).metric c p = pullMetric3 u (z.metric c p) := by
  funext x
  ext i j
  simp only [Fields.metric, pullFields, Matrix.of_apply]
  field_simp [(kappa_pos c).ne']
  ring

@[simp] theorem pullFields_momentum (c : Constants) (z : Fields) (p : Potentials)
    (u : Space3 → Space3) : (pullFields c z p u).momentum c p =
      pullMomentum3 u (z.momentum c p) := by
  funext x
  ext i j
  simp only [Fields.momentum, pullFields, Matrix.of_apply]
  field_simp [(kappa_pos c).ne']
  ring

theorem pullFields_shift_zero {X : Vector3} (hX : Current X) (c : Constants)
    (z : Fields) (p : Potentials) : pullFields c z p (shiftMap X 0) = z := by
  cases z
  simp only [pullFields, pullMetric3_shift_zero hX, pullMomentum3_shift_zero hX,
    pullScalarMomentum3_shift_zero hX, Function.comp_def, shiftMap_zero, sub_self, zero_div,
    mul_zero, add_zero]

private theorem joint_det {n : ℕ} {f : ScalarModel.Four → Mat3}
    (hf : ∀ i j, ContDiff ℝ n (fun x => f x i j)) :
    ContDiff ℝ n (fun x => (f x).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun j _ => hf (σ j) j)

private theorem joint_inv {n : ℕ} {f : ScalarModel.Four → Mat3}
    (hf : ∀ i j, ContDiff ℝ n (fun x => f x i j)) (hn : ∀ x, (f x).det ≠ 0)
    (i j : Axis) : ContDiff ℝ n (fun x => (f x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((joint_det hf).inv hn).mul (joint_det ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne ha] using hf a b

private theorem joint_mul {n : ℕ} {f g : ScalarModel.Four → Mat3}
    (hf : ∀ i j, ContDiff ℝ n (fun x => f x i j)) (hg : ∀ i j, ContDiff ℝ n (fun x => g x i j))
    (i j : Axis) : ContDiff ℝ n (fun x => (f x * g x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hf i k).mul (hg k j)

theorem pullFields_shift_family {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    {r : ℝ} (hJ : ∀ t x, 0 < (jacobian3 (shiftMap X (compress r t)) x).det) :
    HamiltonianFamily c (fun t => pullFields c z p (shiftMap X (compress r t))) (fun _ => p) := by
  let U : ScalarModel.Four → Space3 := fun x => shiftMap X (compress r x.1) x.2
  let J : ScalarModel.Four → Mat3 := fun x => jacobian3 (shiftMap X (compress r x.1)) x.2
  have hu (n : ℕ) (hn : n ≤ 3) : ContDiff ℝ n U :=
    (shiftMap_joint (fun i => (hX i).of_le (by exact_mod_cast hn))).comp
      (((compress_smooth r n).comp contDiff_fst).prodMk contDiff_snd)
  have hj (i j : Axis) : ContDiff ℝ 2 (fun x => J x i j) :=
    (jacobian3_shiftMap_joint (n := 2) hX i j).comp
      (((compress_smooth r 2).comp contDiff_fst).prodMk contDiff_snd)
  have hj1 (i j : Axis) : ContDiff ℝ 1 (fun x => J x i j) := (hj i j).of_le (by decide)
  have hi := joint_inv hj1 (fun x => (hJ x.1 x.2).ne')
  have hH (i j : Axis) : ContDiff ℝ 2 (fun x => z.metric c p (U x) i j) :=
    (H.metric.smooth i j).comp (hu 2 (by decide))
  have hp (i j : Axis) : ContDiff ℝ 1 (fun x => z.momentum c p (U x) i j) :=
    (H.momentum i j).comp (hu 1 (by decide))
  constructor
  · intro i j
    simp only [pullFields_metric, pullMetric3]
    exact joint_mul (joint_mul (fun i j => hj j i) hH) hj i j
  · intro i j
    simp only [pullFields_momentum, pullMomentum3, Matrix.smul_apply, smul_eq_mul]
    exact (joint_det hj1).mul (joint_mul (joint_mul hi hp) (fun i j => hi j i) i j)
  · exact H.scalar.comp (hu 2 (by decide))
  · exact (joint_det hj1).mul (H.pi.comp (hu 1 (by decide)))

theorem pullFields_shift_regular {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X : Vector3} (hX : ∀ i, ContDiff ℝ 3 (X i))
    {r : ℝ} (hJ : ∀ t x, 0 < (jacobian3 (shiftMap X (compress r t)) x).det) (t : ℝ) :
    RegularState c (pullFields c z p (shiftMap X (compress r t))) p := by
  let u := shiftMap X (compress r t)
  let w := pullFields c z p u
  let g := z.metric c p
  let h := pullMetric3 u g
  let J := jacobian3 u
  have hU : ContDiff ℝ 3 u := shiftMap_smooth hX (compress r t)
  have hU1 : ContDiff ℝ 1 u := hU.of_le (by decide)
  have hU2 : ContDiff ℝ 2 u := hU.of_le (by decide)
  have hJp (x : Space3) : 0 < (J x).det := hJ t x
  have hJ2 : MatSmooth 2 J := jacobian3_smooth (n := 2) hU
  have hDet : ContDiff ℝ 1 (fun x => (J x).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun k _ => hJ2.of_le (m := 1) (by decide) (σ k) k)
  have hInv : MatSmooth 1 (fun x => (J x)⁻¹) := by
    intro i j
    have hVol := hDet.sqrt (fun x => (hJp x).ne')
    have he : (fun x => (J x)⁻¹ i j) =
        fun x => densInv J x i j / Real.sqrt (J x).det := by
      funext x
      simp only [densInv, Matrix.smul_apply, smul_eq_mul,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hJp x)).ne']
    rw [he]
    exact (densInv_smooth hJ2 hJp i j).div hVol (fun x => (Real.sqrt_pos.mpr (hJp x)).ne')
  have hMom : MatSmooth 1 (w.momentum c p) := by
    have hPc : MatSmooth 1 (z.momentum c p ∘ u) := fun i j => (H.momentum i j).comp hU1
    rw [show w.momentum c p = _ from pullFields_momentum c z p u]
    intro i j
    simp only [pullMomentum3, Matrix.smul_apply, smul_eq_mul]
    exact hDet.mul (((hInv.mul hPc).mul hInv.transpose) i j)
  have he : w.metric c p = h := pullFields_metric c z p u
  have hReg : RegularMetric h := by
    refine ⟨pullMetric3_smooth (n := 2) hU H.metric.smooth, ?_, ?_, ?_⟩
    · intro x
      exact pullMetric3_symm (u := u) (h := g) (H.metric.symm (u x))
    · intro x
      exact pullMetric3_pos (u := u) (h := g) (isUnit_iff_ne_zero.mpr (hJp x).ne') (H.metric.pos (u x))
    · rw [show (fun x => Real.sqrt (h x).det) =
        (fun x => (J x).det * Real.sqrt (g (u x)).det) from
          funext fun x => pullMetric3_volume (u := u) (h := g) (hJp x).le]
      exact hDet.mul (H.metric.volume.comp hU1)
  refine ⟨he.symm ▸ hReg, ?_, hMom, H.scalar.comp hU2, hDet.mul (H.pi.comp hU1)⟩
  intro x
  rw [show w.momentum c p = _ from pullFields_momentum c z p u]
  unfold pullMomentum3 Matrix.IsSymm
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (H.symmetric (u x)).eq, Matrix.mul_assoc]

theorem pullFields_shift_direction {c : Constants} {z : Fields} {p : Potentials}
    (H : RegularState c z p) {X : Vector3} (hX : Current X) (r : ℝ) (x : Space3) :
    direction c (fun t => pullFields c z p (shiftMap X (compress r t))) (fun _ => p) x =
      generator c z p 0 X x := by
  have ha := compress_deriv r
  have hd (i j : Axis) := ((pullMetric3_shift_variation
    (H.metric.smooth.of_le (by decide)) hX x i j).comp_of_eq 0 ha (compress_zero r).symm)
  have hp (i j : Axis) := ((pullMomentum3_shift_variation H.momentum hX x i j).comp_of_eq 0 ha (compress_zero r).symm)
  have hf := (shiftMap_comp_deriv (X := X) (H.scalar.differentiable (by decide) x)).comp_of_eq 0 ha (compress_zero r).symm
  have hw := (pullScalarMomentum3_shift_deriv H.pi hX x).comp_of_eq 0 ha (compress_zero r).symm
  simp only [mul_one] at hd hp hf hw
  have hgen : generator c z p 0 X x =
      ⟨metricLie (z.metric c p) X x, momentumLie (z.momentum c p) X x,
        shiftAct X z.phi x, divergence (transport X z.pi) x⟩ := by
    -- The zero lapse contributes zero in each Hamiltonian slot.
    have hc : CurvatureChange.hessian (z.metric c p) 0 x = 0 := by
      ext i j
      simp [CurvatureChange.hessian, covHess]
    have hr : raised (z.metric c p x)⁻¹ 0 = 0 := by
      ext i j
      simp [raised]
    have hF : scalarFlow (z.metric c p) z 0 X = transport X z.pi := by
      funext i y
      simp [scalarFlow, transport]
    simp [generator, Hamiltonian.stress, CurvatureChange.load, hc, hr, dot3, hF, shiftAct]
  rw [hgen]
  unfold direction
  simp only [pullFields_metric, pullFields_momentum]
  congr 1
  · ext i j
    exact (hd i j).deriv
  · ext i j
    exact (hp i j).deriv
  · exact hf.deriv
  · exact hw.deriv

end QG.Geometry.SpatialPullback
