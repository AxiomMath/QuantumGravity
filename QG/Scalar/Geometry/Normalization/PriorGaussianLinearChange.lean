import QG.Oscillator.Schrodinger
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The change of variables for finite Schrödinger Weyl operators. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel Oscillator

variable {n : ℕ}

private abbrev Change (n : ℕ) := Coord n ≃L[ℝ] Coord n

private def jacobian (A : Change n) : ℝ :=
  |LinearMap.det (A.toLinearEquiv : Coord n →ₗ[ℝ] Coord n)|

private theorem jacobian_pos (A : Change n) : 0 < jacobian A :=
  abs_pos.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

private theorem map_linearChange_volume (A : Change n) :
    Measure.map A volume = ENNReal.ofReal (jacobian A)⁻¹ • volume :=
  by
    change Measure.map (A.toLinearEquiv : Coord n →ₗ[ℝ] Coord n) volume = _
    simpa only [jacobian, abs_inv] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume
        (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

private theorem quasiMeasurePreserving_change (A : Change n) :
    Measure.QuasiMeasurePreserving A volume volume := by
  refine ⟨A.continuous.measurable,?_⟩
  rw [map_linearChange_volume]
  exact Measure.smul_absolutelyContinuous

private theorem memLp_pullback (A : Change n) (u : Osc n) :
    MemLp (fun x => (Real.sqrt (jacobian A) : ℂ) * u (A x)) 2 volume := by
  have h : MemLp (fun x => u x) 2 (volume.map A) := by
    rw [map_linearChange_volume]
    exact (Lp.memLp u).smul_measure ENNReal.ofReal_ne_top
  simpa only [Pi.smul_def, Function.comp_def, smul_eq_mul] using
    (h.comp_of_map A.continuous.measurable.aemeasurable).const_smul (Real.sqrt (jacobian A) : ℂ)

private def linearChangeMap (A : Change n) : Osc n →ₗ[ℂ] Osc n where
  toFun u := (memLp_pullback A u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(memLp_pullback A (u+v)).coeFn_toLp, (memLp_pullback A u).coeFn_toLp,
      (memLp_pullback A v).coeFn_toLp,
      (quasiMeasurePreserving_change A).ae (Lp.coeFn_add u v),
      Lp.coeFn_add ((memLp_pullback A u).toLp _) ((memLp_pullback A v).toLp _)]
      with x huv hu hv huv' hsum
    rw [hsum, huv, Pi.add_apply, hu, hv, huv']
    exact mul_add _ _ _
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_pullback A (c • u)).coeFn_toLp, (memLp_pullback A u).coeFn_toLp,
      (quasiMeasurePreserving_change A).ae (Lp.coeFn_smul c u),
      Lp.coeFn_smul c ((memLp_pullback A u).toLp _)]
      with x hcu hu hcu' hmul
    rw [RingHom.id_apply, hmul, hcu, Pi.smul_apply, hu, hcu']
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem linearChangeMap_apply (A : Change n) (u : Osc n) :
    ∀ᵐ x ∂volume, linearChangeMap A u x = (Real.sqrt (jacobian A) : ℂ) * u (A x) :=
  (memLp_pullback A u).coeFn_toLp

private theorem linearChangeMap_inner (A : Change n) (u v : Osc n) :
    ⟪linearChangeMap A u,linearChangeMap A v⟫_ℂ = ⟪u,v⟫_ℂ := by
  let d := jacobian A
  have hd : 0 < d := jacobian_pos A
  let g (x : Coord n) := conj (u x) * v x
  have hg : AEStronglyMeasurable g (volume.map A) := by
    rw [map_linearChange_volume]
    exact ((Lp.aestronglyMeasurable u).star.mul (Lp.aestronglyMeasurable v)).smul_measure (ENNReal.ofReal (jacobian A)⁻¹)
  have hd' : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = d := by
    exact_mod_cast (Real.mul_self_sqrt hd.le)
  simp only [L2.inner_def, RCLike.inner_apply, mul_comm]
  change (∫ x, conj (linearChangeMap A u x) * linearChangeMap A v x) = ∫ x, g x
  calc
    _ = ∫ x, (d : ℂ) * g (A x) := by
      apply integral_congr_ae
      filter_upwards [linearChangeMap_apply A u,linearChangeMap_apply A v] with x hx hy
      rw [hx,hy,map_mul,Complex.conj_ofReal]
      change (Real.sqrt d : ℂ) * conj (u (A x)) * ((Real.sqrt d : ℂ) * v (A x)) = _
      rw [show _ * _ * (_ * _) = ((Real.sqrt d : ℂ) * Real.sqrt d) * g (A x) by dsimp [g]; ring, hd']
    _ = _ := by
      rw [integral_const_mul, ← integral_map A.continuous.measurable.aemeasurable hg,
        map_linearChange_volume, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le)]
      simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      rw [mul_inv_cancel₀ hd.ne', Complex.ofReal_one, one_mul]

private theorem linearChangeMap_norm (A : Change n) (u : Osc n) :
    ‖linearChangeMap A u‖ = ‖u‖ := by
  have h : ‖linearChangeMap A u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), linearChangeMap_inner, ← norm_sq_eq_re_inner]
  nlinarith only [h, norm_nonneg (linearChangeMap A u), norm_nonneg u]

/-- The Jacobian-normalized linear change of coordinates is unitary
on the finite Lebesgue oscillator space. -/
def linearChange (A : Change n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  LinearIsometryEquiv.ofSurjective
    { linearChangeMap A with norm_map' := linearChangeMap_norm A } fun u => by
      refine ⟨linearChangeMap A.symm u,Lp.ext ?_⟩
      have h := Filter.EventuallyEq.comp_tendsto (linearChangeMap_apply A.symm u)
        (quasiMeasurePreserving_change A).tendsto_ae
      have hd : jacobian A.symm = (jacobian A)⁻¹ := by
        simp [jacobian, LinearEquiv.det_coe_symm]
      have hs : (Real.sqrt (jacobian A) : ℂ) * Real.sqrt (jacobian A.symm) = 1 := by
        have hpos := jacobian_pos A
        rw [hd,Real.sqrt_inv,Complex.ofReal_inv,mul_inv_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne')]
      filter_upwards [linearChangeMap_apply A (linearChangeMap A.symm u),h] with x hx hy
      change linearChangeMap A (linearChangeMap A.symm u) x = u x
      rw [hx,show linearChangeMap A.symm u (A x) =
        (Real.sqrt (jacobian A.symm) : ℂ) * u (A.symm (A x)) from hy,
        A.symm_apply_apply,← mul_assoc,hs,one_mul]

theorem linearChange_apply (A : Change n) (u : Osc n) :
    ∀ᵐ x ∂volume, linearChange A u x = (Real.sqrt (jacobian A) : ℂ) * u (A x) :=
  linearChangeMap_apply A u

/-- The two label coordinates transform by inverse and adjoint, with the
same exact phase and half-translation. -/
theorem linearChange_weylCoord (h : ℝ) (A : Change n) (q p : Coord n) (v : Osc n) :
    linearChange A (weylCoord h q p v) =
      weylCoord h (A.symm q) (ContinuousLinearMap.adjoint A.toContinuousLinearMap p) (linearChange A v) := by
  apply Lp.ext
  have h₁ := Filter.EventuallyEq.comp_tendsto (weylCoord_apply h q p v)
    (quasiMeasurePreserving_change A).tendsto_ae
  have h₂ := Filter.EventuallyEq.comp_tendsto (linearChange_apply A v)
    (measurePreserving_sub_right volume (A.symm q)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [linearChange_apply A (weylCoord h q p v),
    weylCoord_apply h (A.symm q) (ContinuousLinearMap.adjoint A.toContinuousLinearMap p) (linearChange A v),
    h₁,h₂] with x hx hy h₁ h₂
  rw [hx,hy]
  have h₁' : weylCoord h q p v (A x) =
      Complex.exp (Complex.I * (⟪p, A x - (2 : ℝ)⁻¹ • q⟫_ℝ / h : ℝ)) * v (A x - q) := h₁
  have h₂' : linearChange A v (x - A.symm q) =
      (Real.sqrt (jacobian A) : ℂ) * v (A (x - A.symm q)) := h₂
  rw [h₁',h₂',map_sub,A.apply_symm_apply]
  have hphase : ⟪A.toContinuousLinearMap.adjoint p, x - (2 : ℝ)⁻¹ • A.symm q⟫_ℝ =
      ⟪p, A x - (2 : ℝ)⁻¹ • q⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [ContinuousLinearEquiv.coe_coe,map_sub,map_smul,A.apply_symm_apply]
  rw [hphase]
  ring

end QG.Scalar.Geometry.PriorGaussian
