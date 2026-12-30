import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleCutChart
import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocitySpin

/-! Rotation, screening and the fixed reversal on orientation-and-length coordinates. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ComplexConjugate Matrix

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass QG.Scalar.Binding
open BindingSourceRotation (spinMix spinEntry spinWeight)
open RowSign (weight)

open private vacancySO3Frame vacancySO3Basis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private spatialRotationLorentz from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
open private reserve_spinMix_transport reserve_transport_compose
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private sum_axis from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
open private rotationTrans rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

/-- The spatial rotation which acts by the supplied matrix in the standard basis. -/
def tripleMatrixRotation (g : VacancySO3) : VacancyRotation :=
  (vacancySO3Frame g).rotation

private theorem tripleMatrixRotation_axis (g : VacancySO3) (i j : Fin 3) :
    (tripleMatrixRotation g).val (axis j) i = g.val i j := by
  change ((vacancySO3Frame g).rotation.val (axis j)) i = _
  rw [VacancyProperFrame.rotation_axis]
  rfl

theorem vacancySpatialRotationMatrix_tripleMatrixRotation (g : VacancySO3) :
    vacancySpatialRotationMatrix (tripleMatrixRotation g) = g := by
  apply Subtype.ext
  ext i j
  change (tripleMatrixRotation g).val (vacancyFrameBasis j) i = _
  rw [show vacancyFrameBasis j = axis j from EuclideanSpace.basisFun_apply (Fin 3) ℝ j]
  exact tripleMatrixRotation_axis g i j

private theorem tripleMatrixRotation_coord (g : VacancySO3) (k : Space3) (i : Fin 3) :
    (tripleMatrixRotation g).val k i = ∑ j, g.val i j * k j := by
  let L : Space3 →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i ∘ₗ
    (tripleMatrixRotation g).val.toLinearEquiv.toLinearMap
  have he := congrArg L (sum_axis k)
  rw [map_sum] at he
  simpa only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    PiLp.projₗ_apply, smul_eq_mul, tripleMatrixRotation_axis, mul_comm, L] using he.symm

private theorem tripleMatrixRotation_mul (g h : VacancySO3) :
    (tripleMatrixRotation (g * h)).val =
      (tripleMatrixRotation h).val.trans (tripleMatrixRotation g).val := by
  apply vacancyFrameBasis.toBasis.ext_linearIsometryEquiv
  intro j
  rw [show vacancyFrameBasis.toBasis j = axis j from EuclideanSpace.basisFun_apply (Fin 3) ℝ j]
  ext i
  rw [LinearIsometryEquiv.trans_apply, tripleMatrixRotation_axis, tripleMatrixRotation_coord]
  change (g.val * h.val) i j = _
  simp only [tripleMatrixRotation_axis, Matrix.mul_apply]

private theorem tripleMatrixRotation_one : (tripleMatrixRotation 1).val =
    LinearIsometryEquiv.refl ℝ Space3 := by
  apply vacancyFrameBasis.toBasis.ext_linearIsometryEquiv
  intro j
  rw [show vacancyFrameBasis.toBasis j = axis j from EuclideanSpace.basisFun_apply (Fin 3) ℝ j]
  ext i
  change (tripleMatrixRotation 1).val (axis j) i = axis j i
  rw [tripleMatrixRotation_axis]
  simp [axis, Matrix.one_apply, eq_comm]

private theorem tripleMatrixRotation_inv (g : VacancySO3) :
    (tripleMatrixRotation g⁻¹).val = (tripleMatrixRotation g).val.symm := by
  ext k : 1
  apply (tripleMatrixRotation g).val.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he : (tripleMatrixRotation g⁻¹).val.trans (tripleMatrixRotation g).val =
      LinearIsometryEquiv.refl ℝ Space3 := by
    rw [← tripleMatrixRotation_mul, mul_inv_cancel, tripleMatrixRotation_one]
  exact congrArg (fun R : Space3 ≃ₗᵢ[ℝ] Space3 => R k) he

private theorem spatialRotationLorentz_rest (R : VacancyRotation) :
    (spatialRotationLorentz R).L (1, 0) = (1, 0) :=
  Prod.ext rfl (map_zero R.val)

private theorem spatialRotationLorentz_compose (R T : VacancyRotation) :
    composeBoost (spatialRotationLorentz R) (spatialRotationLorentz T) =
      spatialRotationLorentz (rotationTrans T R) := by
  rfl

private theorem spatialRotationLorentz_inverse (R : VacancyRotation) :
    inverseBoost (spatialRotationLorentz R) = spatialRotationLorentz (rotationInv R) := by
  rfl

private theorem spatialRotationLorentz_rotation (R : VacancyRotation) :
    (vacancyLorentzRotation (spatialRotationLorentz R) (spatialRotationLorentz_rest R)).val =
      R.val := by
  ext k : 1
  exact (congrArg Prod.snd (vacancyLorentzRotation_apply (spatialRotationLorentz R)
    (spatialRotationLorentz_rest R) (0, k))).symm

/-- Rotate both indices of each tensor leg and fix the scalar indices. -/
def tripleSpinRotate (g : VacancySO3) (v : FixedTotalSpin 1) : FixedTotalSpin 1 :=
  WithLp.toLp 2 (spinMix (tripleMatrixRotation g).val v.ofLp)

private theorem tripleSpinRotate_transport (g : VacancySO3) {q : Shell 3}
    {v : FixedTotalSpin 1} (hv : SpinScreened q v.ofLp) :
    (tripleSpinRotate g v).ofLp = transport (spatialRotationLorentz (tripleMatrixRotation g)).L
      q v.ofLp := by
  let R := tripleMatrixRotation g
  have hr := reserve_spinMix_transport (spatialRotationLorentz R)
    (spatialRotationLorentz_rest R) hv
  rwa [spatialRotationLorentz_rotation] at hr

theorem tripleSpinRotate_screen (g : VacancySO3) {q : Shell 3} (hq : ∀ i, q i ≠ 0)
    {v : FixedTotalSpin 1} (hv : SpinScreened q v.ofLp) :
    SpinScreened ((tripleMatrixRotation g).val ∘ q) (tripleSpinRotate g v).ofLp := by
  rw [tripleSpinRotate_transport g hv]
  exact transport_lorentz_screen (spatialRotationLorentz (tripleMatrixRotation g)) hq hv

theorem norm_tripleSpinRotate (g : VacancySO3) {q : Shell 3} (hq : ∀ i, q i ≠ 0)
    {v : FixedTotalSpin 1} (hv : SpinScreened q v.ofLp) :
    ‖tripleSpinRotate g v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖(tripleSpinRotate g v).ofLp i‖ ^ 2) = ∑ i, ‖v.ofLp i‖ ^ 2
  rw [tripleSpinRotate_transport g hv]
  exact transport_lorentz_norm_sq (spatialRotationLorentz (tripleMatrixRotation g)) hq hv

theorem tripleSpinRotate_mul (g h : VacancySO3) {q : Shell 3} (hq : ∀ i, q i ≠ 0)
    {v : FixedTotalSpin 1} (hv : SpinScreened q v.ofLp) :
    tripleSpinRotate g (tripleSpinRotate h v) = tripleSpinRotate (g * h) v := by
  apply WithLp.ofLp_injective 2
  rw [tripleSpinRotate_transport g (tripleSpinRotate_screen h hq hv),
    tripleSpinRotate_transport h hv, tripleSpinRotate_transport _ hv]
  let G := spatialRotationLorentz (tripleMatrixRotation g)
  let H := spatialRotationLorentz (tripleMatrixRotation h)
  change transport G.L (fun i => momentumMap H (q i)) (transport H.L q v.ofLp) = _
  have he : composeBoost G H = spatialRotationLorentz (tripleMatrixRotation (g * h)) := by
    rw [spatialRotationLorentz_compose]
    congr 1
    apply Subtype.ext
    exact (tripleMatrixRotation_mul g h).symm
  rw [reserve_transport_compose G H hq, he]

theorem tripleSpinRotate_inv (g : VacancySO3) {q : Shell 3} (hq : ∀ i, q i ≠ 0)
    {v : FixedTotalSpin 1} (hv : SpinScreened q v.ofLp) :
    tripleSpinRotate g⁻¹ (tripleSpinRotate g v) = v := by
  apply WithLp.ofLp_injective 2
  rw [tripleSpinRotate_transport g⁻¹ (tripleSpinRotate_screen g hq hv),
    tripleSpinRotate_transport g hv]
  have he : spatialRotationLorentz (tripleMatrixRotation g⁻¹) =
      inverseBoost (spatialRotationLorentz (tripleMatrixRotation g)) := by
    rw [spatialRotationLorentz_inverse]
    congr 1
    apply Subtype.ext
    exact tripleMatrixRotation_inv g
  rw [he]
  exact transport_lorentz_inverse (spatialRotationLorentz (tripleMatrixRotation g)) hq hv

theorem measurable_tripleSpinRotate :
    Measurable (fun z : VacancySO3 × FixedTotalSpin 1 => tripleSpinRotate z.1 z.2) := by
  refine (WithLp.measurable_toLp 2 (Spins 3 → ℂ)).comp (Measurable.of_eval fun i => ?_)
  change Measurable (fun z : VacancySO3 × FixedTotalSpin 1 =>
    spinMix (tripleMatrixRotation z.1).val z.2.ofLp i)
  unfold spinMix spinWeight
  apply Finset.measurable_sum
  intro j _
  apply Measurable.mul _ ((PiLp.continuous_apply 2 (fun _ : Spins 3 => ℂ) j).measurable.comp
    measurable_snd)
  apply Finset.measurable_prod
  intro l _
  rcases i l with ⟨a, b⟩ | _ <;> rcases j l with ⟨r, s⟩ | _ <;>
    simp only [spinEntry, tripleMatrixRotation_axis]
  · have h (a r : Fin 3) : Measurable (fun z : VacancySO3 × FixedTotalSpin 1 =>
        (z.1.val a r : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply r).comp
        ((measurable_pi_apply a).comp (measurable_subtype_coe.comp measurable_fst)))
    exact (h a r).mul (h b s)
  all_goals exact measurable_const

theorem tripleSpinRotate_parity (g : VacancySO3) (v : FixedTotalSpin 1) (i : Spins 3) :
    weight i * (tripleSpinRotate g v).ofLp i =
      (tripleSpinRotate g (WithLp.toLp 2 (fun j => weight j * v.ofLp j))).ofLp i := by
  simp only [tripleSpinRotate, WithLp.ofLp_toLp, spinMix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : ∀ l : Fin 3, j l = sc ↔ i l = sc
  · have hw : weight i = weight j := by
      unfold weight
      exact Finset.prod_congr rfl fun l _ => if_congr (h l).symm rfl rfl
    rw [hw]
    ring
  · obtain ⟨l, hl⟩ := not_forall.mp h
    have hz : spinEntry (tripleMatrixRotation g).val (i l) (j l) = 0 := by
      rcases hi : i l with _ | a <;> rcases hj : j l with _ | b
      · exact (hl (by simp [sc, hi, hj])).elim
      · simp [spinEntry]
      · simp [spinEntry]
      · exact (hl (by cases a; cases b; simp [sc, hi, hj])).elim
    rw [spinWeight, Finset.prod_eq_zero (Finset.mem_univ l) hz]
    ring

theorem tripleSpinRotate_conj (g : VacancySO3) (v : FixedTotalSpin 1) (i : Spins 3) :
    conj ((tripleSpinRotate g v).ofLp i) =
      (tripleSpinRotate g (WithLp.toLp 2 (fun j => conj (v.ofLp j)))).ofLp i := by
  have hentry (a b : Component) : conj (spinEntry (tripleMatrixRotation g).val a b) =
      spinEntry (tripleMatrixRotation g).val a b := by
    rcases a with ⟨i, j⟩ | _ <;> rcases b with ⟨r, s⟩ | _ <;> simp [spinEntry]
  simp only [tripleSpinRotate, WithLp.ofLp_toLp, spinMix, spinWeight, map_sum, map_prod,
    map_mul, hentry]

end QG.Scalar.Scattering.AnnularFrame
