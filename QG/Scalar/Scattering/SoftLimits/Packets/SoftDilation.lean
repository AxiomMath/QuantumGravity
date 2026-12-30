import QG.Scalar.Scattering.Products.OrderedProductMotion
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! The anisotropic shell chart of the two hard legs and one soft leg. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel

private def softLeg (a : ℝ) : Fin 3 → ℝ := ![a, a, a ^ 6]

private theorem softLeg_pos {a : ℝ} (ha : 0 < a) (j : Fin 3) : 0 < softLeg a j := by
  fin_cases j <;> simp [softLeg, ha, pow_pos ha]

private def legDilation (b : Fin 3 → ℝ) (hb : ∀ j, b j ≠ 0) : Shell 3 ≃ᵐ Shell 3 :=
  MeasurableEquiv.piCongrRight (fun j => MeasurableEquiv.smul₀ (b j) (hb j))

private def softDilation {a : ℝ} (ha : 0 < a) : Shell 3 ≃ᵐ Shell 3 :=
  legDilation (softLeg a) (fun j => (softLeg_pos ha j).ne')

private theorem softDilation_apply {a : ℝ} (ha : 0 < a) (k : Shell 3) :
    softDilation ha k = ![a • k 0, a • k 1, a ^ 6 • k 2] := by
  funext j
  fin_cases j <;> rfl

private theorem softDilation_symm_apply {a : ℝ} (ha : 0 < a) (k : Shell 3) :
    (softDilation ha).symm k = ![a⁻¹ • k 0, a⁻¹ • k 1, (a ^ 6)⁻¹ • k 2] := by
  funext j
  fin_cases j <;> rfl

private theorem map_legDilation (b : Fin 3 → ℝ) (hb : ∀ j, 0 < b j) :
    (volume : Measure (Shell 3)).map (legDilation b (fun j => (hb j).ne')) =
      ENNReal.ofReal ((∏ j, b j ^ 3)⁻¹) • volume := by
  let s (j : Fin 3) : ℝ≥0∞ := ENNReal.ofReal ((b j ^ 3)⁻¹)
  have hLeg (j : Fin 3) :
      (volume : Measure Space3).map (fun k => b j • k) = s j • volume := by
    rw [Measure.map_addHaar_smul volume (hb j).ne', finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (hb j).le 3))]
  let (j : Fin 3) : SigmaFinite ((volume : Measure Space3).map (fun k => b j • k)) :=
    (measurableEmbedding_const_smul₀ (hb j).ne').sigmaFinite_map
  have hScalar : (∏ j, s j) = ENNReal.ofReal ((∏ j, b j ^ 3)⁻¹) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    dsimp only [s]
    have h0 : 0 ≤ (b 0 ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (hb 0).le 3)
    have h1 : 0 ≤ (b 1 ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (hb 1).le 3)
    rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 h1), ← mul_inv, ← mul_inv]
  calc
    _ = Measure.pi (fun j => (volume : Measure Space3).map (fun k => b j • k)) :=
      Measure.pi_map_pi (fun j => (measurable_const_smul (b j)).aemeasurable)
    _ = (∏ j, s j) • volume := by
      apply Measure.pi_eq
      intro sets _
      simp_rw [hLeg, Measure.smul_apply, smul_eq_mul, volume_pi_pi, Finset.prod_mul_distrib]
    _ = _ := by rw [hScalar]

private theorem map_softDilation_symm {a : ℝ} (ha : 0 < a) :
    (volume : Measure (Shell 3)).map (softDilation ha).symm = ENNReal.ofReal (a ^ 24) • volume := by
  let b (j : Fin 3) := (softLeg a j)⁻¹
  have hb (j : Fin 3) : 0 < b j := inv_pos.mpr (softLeg_pos ha j)
  change (volume : Measure (Shell 3)).map (legDilation b (fun j => (hb j).ne')) = _
  rw [map_legDilation b hb]
  congr 2
  rw [Fin.prod_univ_three]
  change ((a⁻¹)^3 * (a⁻¹)^3 * ((a^6)⁻¹)^3)⁻¹ = a^24
  simp only [inv_pow, ← mul_inv, inv_inv]
  ring

private theorem softDilation_symm_qmp {a : ℝ} (ha : 0 < a) :
    Measure.QuasiMeasurePreserving (softDilation ha).symm (volume : Measure (Shell 3)) volume := by
  refine ⟨(softDilation ha).symm.measurable, ?_⟩
  rw [map_softDilation_symm ha]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

private theorem jac_softDilation (c : Constants) {a : ℝ} (ha : 0 < a) (k : Shell 3) :
    jac c (softDilation ha k) = a ^ 4 * jac c k := by
  calc
    _ = (∏ j : Fin 3, Real.sqrt (softLeg a j)) * jac c k := by
      unfold jac
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      change Real.sqrt ((2 * Real.pi)^3 * 2 * ‖softLeg a j • k j‖ / c.hbar^3) = _
      rw [norm_smul, Real.norm_of_nonneg (softLeg_pos ha j).le, ← Real.sqrt_mul (softLeg_pos ha j).le]
      congr 1
      ring
    _ = _ := by
      rw [Fin.prod_univ_three]
      change Real.sqrt a * Real.sqrt a * Real.sqrt (a ^ 6) * jac c k = a ^ 4 * jac c k
      rw [← pow_two (Real.sqrt a), Real.sq_sqrt ha.le,
        show a ^ 6 = (a ^ 3)^2 by ring, Real.sqrt_sq (by positivity : 0 ≤ a ^ 3)]
      ring

private theorem softPacket_pullback {a : ℝ} (ha : 0 < a) (v : Sector 3) :
    softPacket a v = fun k i => (Real.sqrt 3 * a^(-8 : ℤ) : ℝ) * v ((softDilation ha).symm k) i := by
  funext k i
  rw [softDilation_symm_apply]
  rfl

private theorem cartesian_softPacket (c : Constants) {a : ℝ} (ha : 0 < a) (v : Sector 3) :
    cartesian c (softPacket a v) =
      fun k i => (Real.sqrt 3 * (a^12)⁻¹ : ℝ) * cartesian c v ((softDilation ha).symm k) i := by
  let D := softDilation ha
  funext k i
  have harg : D.symm (c.hbar • k) = c.hbar • D.symm k := by
    funext j
    change (softLeg a j)⁻¹ • (c.hbar • k j) = c.hbar • ((softLeg a j)⁻¹ • k j)
    exact smul_comm _ _ _
  have hj : jac c (c.hbar • k) = a^4 * jac c (c.hbar • D.symm k) := by
    have h := jac_softDilation c ha (D.symm (c.hbar • k))
    change jac c (D (D.symm (c.hbar • k))) = a^4 * jac c (D.symm (c.hbar • k)) at h
    rwa [D.apply_symm_apply, harg] at h
  have hpower : (a : ℂ)^(-8 : ℤ) * ((a : ℂ)^4)⁻¹ = ((a : ℂ)^12)⁻¹ := by
    rw [zpow_neg]
    change ((a : ℂ)^8)⁻¹ * ((a : ℂ)^4)⁻¹ = ((a : ℂ)^12)⁻¹
    rw [← mul_inv]
    exact congrArg Inv.inv (pow_add (a : ℂ) 8 4).symm
  unfold cartesian
  rw [softPacket_pullback ha]
  change (Real.sqrt 3 * a^(-8 : ℤ) : ℝ) * v (D.symm (c.hbar • k)) i /
      (jac c (c.hbar • k) : ℂ) =
    (Real.sqrt 3 * (a^12)⁻¹ : ℝ) * (v (c.hbar • D.symm k) i / (jac c (c.hbar • D.symm k) : ℂ))
  rw [harg, hj]
  push_cast
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, ← hpower]
  ring

private theorem ordered_softPullback {a : ℝ} (ha : 0 < a) {v : Sector 3}
    (hv : Ordered v) (z : ℂ) : Ordered (fun k i => z * v ((softDilation ha).symm k) i) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hComp : MemLp (fun k => v ((softDilation ha).symm k) i) 2 volume := by
      apply MemLp.comp_of_map (g := fun k => v k i) _
        (softDilation ha).symm.measurable.aemeasurable
      rw [map_softDilation_symm ha]
      exact (hv.1 i).smul_measure ENNReal.ofReal_ne_top
    exact hComp.const_mul z
  · filter_upwards [(softDilation_symm_qmp ha).ae hv.2] with k hk i j
    have hScreen : Screen ((softLeg a j)⁻¹ • k j)
        (fun s => v ((softDilation ha).symm k) (Function.update i j s)) := hk i j
    exact Boson.screen_smul z
      (screen_of_smul (inv_ne_zero (softLeg_pos ha j).ne') hScreen)

/-- The hard and soft momentum dilation transports the Cartesian screen and L² condition. -/
theorem ordered_softPacket (c : Constants) {a : ℝ} (ha : 0 < a) (v : Sector 3)
    (hv : Ordered (cartesian c v)) : Ordered (cartesian c (softPacket a v)) := by
  rw [cartesian_softPacket c ha]
  exact ordered_softPullback ha hv _

/-- The physical support scales by (a,a,a^6) on the three ordered legs. -/
theorem supported_softPacket {P : Set (Shell 3)} {v : Sector 3}
    (hv : supported P v) {a : ℝ} (ha : 0 < a) :
    supported ((fun k => ![a • k 0, a • k 1, a ^ 6 • k 2]) '' P) (softPacket a v) := by
  rw [softPacket_pullback ha]
  refine ⟨ordered_softPullback ha hv.1 _, ?_⟩
  filter_upwards [(softDilation_symm_qmp ha).ae hv.2] with k hk hout
  have hOutside : (softDilation ha).symm k ∉ P := by
    intro hmem
    apply hout
    exact ⟨(softDilation ha).symm k, hmem,
      (softDilation_apply ha _).symm.trans ((softDilation ha).apply_symm_apply k)⟩
  funext i
  rw [hk hOutside, Pi.zero_apply, mul_zero]

/-- The distinguished soft leg retains its spin restriction almost everywhere. -/
theorem softPacket_scalar_zero {a : ℝ} (ha : 0 < a) {v : Sector 3}
    (hv : ∀ᵐ k ∂volume, ∀ i, i 2 = sc → v k i = 0) :
    ∀ᵐ k ∂volume, ∀ i, i 2 = sc → softPacket a v k i = 0 := by
  filter_upwards [(softDilation_symm_qmp ha).ae hv] with k hk i hi
  simp only [softPacket_pullback ha, hk i hi, mul_zero]

/-- The distinguished soft-leg normalization contributes precisely (sqrt{3}). -/
theorem normSector_softPacket (c : Constants) {a : ℝ} (ha : 0 < a) (v : Sector 3) :
    normSector (cartesian c (softPacket a v)) = Real.sqrt 3 * normSector (cartesian c v) := by
  let w : ℝ := Real.sqrt 3 * (a^12)⁻¹
  let F (k : Shell 3) : ℝ := ∑ i, ‖cartesian c v k i‖^2
  have hWeight : w^2 * a^24 = 3 := by
    dsimp only [w]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), inv_pow, ← pow_mul]
    change 3 * (a^24)⁻¹ * a^24 = 3
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]
  have hIntegral : (sectorInner (cartesian c (softPacket a v)) (cartesian c (softPacket a v))).re =
      3 * (sectorInner (cartesian c v) (cartesian c v)).re := by
    simp only [sectorInner_diag_re]
    calc
      _ = ∫ k, w^2 * F ((softDilation ha).symm k) := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro k
        rw [cartesian_softPacket c ha]
        change (∑ i, ‖(w : ℂ) * cartesian c v ((softDilation ha).symm k) i‖^2) =
          w^2 * F ((softDilation ha).symm k)
        have hw : ‖(w : ℂ)‖ = w := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ w)]
        simp only [norm_mul, hw, mul_pow, F, Finset.mul_sum]
      _ = w^2 * (a^24 * ∫ k, F k) := by
        rw [integral_const_mul, ← (softDilation ha).symm.measurableEmbedding.integral_map F,
          map_softDilation_symm ha, integral_smul_measure,
          ENNReal.toReal_ofReal (pow_nonneg ha.le _), smul_eq_mul]
      _ = _ := by rw [← mul_assoc, hWeight]
  rw [normSector, normSector, hIntegral, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]

end QG.Scalar.Scattering
