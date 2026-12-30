import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingHamilton

/-! Conversion of assembled isotropic ADM data to the full grazing cone symbol. -/

noncomputable section
open Set
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel QG.Canonical

set_option autoImplicit false

/-- The original Cartesian cone symbol on an isotropic ADM slice.
The shift enters with its canonical minus sign. -/
theorem pilotGrazing_coneFrequency_of_ADM {g : Metric4} {t : ℝ} {y p : Space3}
    {ψ N V : ℝ} (hψ : 0 < ψ) (hN : 0 < N)
    (hg : g (t,y) = assemble (ψ ^ 4 • (1 : Mat3)) N
      (fun i => V * grazingUnitRadius y i)) :
    ScalarModel.Stations.coneFrequency g t y p = (N / ψ ^ 2) * ‖p‖ -
      V * ⟪grazingUnitRadius y,p⟫_ℝ := by
  let H : Mat3 := ψ ^ 4 • 1
  have hH : H.PosDef := by
    have he : H = Matrix.diagonal (fun _ : Axis => ψ ^ 4) := by
      ext i j
      by_cases h : i = j <;> simp [H, h]
    rw [he, Matrix.posDef_diagonal_iff]
    intro i
    positivity
  have hi : H⁻¹ = (ψ ^ 4)⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hψ.ne'), one_smul]
  have hSum : (∑ i, ∑ j, H⁻¹ i j * p i * p j) = (ψ ^ 4)⁻¹ * ‖p‖ ^ 2 := by
    rw [hi, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.smul_apply, pow_two, mul_assoc]
    · intro j _ h
      simp [Matrix.smul_apply, Ne.symm h]
    · simp
  have hRoot : Real.sqrt ((ψ ^ 4)⁻¹ * ‖p‖ ^ 2) = ‖p‖ / ψ ^ 2 := by
    have he : (ψ ^ 4)⁻¹ * ‖p‖ ^ 2 = (‖p‖ / ψ ^ 2) ^ 2 := by
      field_simp
    rw [he, Real.sqrt_sq (by positivity)]
  have hShift : (∑ i : Axis, (V * grazingUnitRadius y i) * p i) =
      V * ⟪grazingUnitRadius y,p⟫_ℝ := by
    rw [grazingInner_coords, Finset.mul_sum]
    simp only [mul_assoc]
  unfold ScalarModel.Stations.coneFrequency
  change lapseOf (g (t,y)) * _ - _ = _
  rw [hg, Energy.lapseOf_assemble H N _ hH hN, Energy.spatialBlock_assemble,
    Energy.shiftOf_assemble H N _ hH, hSum, hRoot, hShift]
  ring

/-- Joint radial coefficient regularity realizes the smooth signed ADM germ
needed by the local flow, away from zero radius and zero covector. -/
theorem pilotGrazing_coneFrequency_contDiffOn {g : Metric4} {v V : ℝ → ℝ → ℝ}
    {U : Set (ℝ × Space3 × Space3)} {W : Set (ℝ × ℝ)}
    (hMap : MapsTo (fun a : ℝ × Space3 × Space3 => (a.1,‖a.2.1‖)) U W)
    (hy : ∀ a ∈ U, a.2.1 ≠ 0) (hp : ∀ a ∈ U, a.2.2 ≠ 0)
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) W)
    (hV : ContDiffOn ℝ 2 (Function.uncurry V) W)
    (hEq : ∀ a ∈ U, ScalarModel.Stations.coneFrequency g a.1 a.2.1 a.2.2 =
      pilotRadialCone v V a.1 a.2.1 a.2.2) :
    ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 =>
      ScalarModel.Stations.coneFrequency g a.1 a.2.1 a.2.2) U := by
  have hY : ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 => a.2.1) U := by fun_prop
  have hP : ContDiffOn ℝ 2 (fun a : ℝ × Space3 × Space3 => a.2.2) U := by fun_prop
  have hR := hY.norm ℝ hy
  have hM := hP.norm ℝ hp
  have hF := contDiff_fst.contDiffOn.prodMk hR
  have hV' := hV.comp hF hMap
  have hv' := hv.comp hF hMap
  have hN := (hR.inv (fun a ha => norm_ne_zero_iff.mpr (hy a ha))).smul hY
  exact ((hv'.mul hM).sub (hV'.mul (hN.inner ℝ hP))).congr hEq

end QG.Scalar.Laboratory.NativePilotAdmission
