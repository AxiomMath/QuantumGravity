import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import QG.Boson.RealFrame.Space

/-! Finite angular analysis in the actual transverse/scalar solid-angle measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.Null QG.Boson

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

/-- The physical solid-angle vector of the scalar, odd or polar harmonic. -/
def solidModeVector (H : Harmonics) (j : ModeIndex) (n : Angle) : RealFrameFibre :=
  WithLp.toLp 2 (fun a => (angularFiber H j n.val a : ℂ))

theorem solidModeVector_continuous (H : Harmonics) (j : ModeIndex) : Continuous (solidModeVector H j) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp
  apply continuous_pi
  intro a
  apply Complex.continuous_ofReal.comp
  apply (QG.Scalar.Evaporation.angularFiber_continuousOn H j a).comp_continuous continuous_subtype_val
  intro n
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)

private theorem solidModeVector_memLp (H : Harmonics) (j : ModeIndex) : MemLp (solidModeVector H j) 2 solid :=
  (solidModeVector_continuous H j).memLp_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

/-- The physical angular harmonic as a vector of the solid-angle Hilbert space. -/
def solidModeLp (H : Harmonics) (j : ModeIndex) : Lp RealFrameFibre 2 solid :=
  (solidModeVector_memLp H j).toLp _

theorem solidModeLp_orthonormal (H : Harmonics) : Orthonormal ℂ (solidModeLp H) := by
  rw [orthonormal_iff_ite]
  intro i j
  calc
    _ = ∫ n, ⟪solidModeVector H i n, solidModeVector H j n⟫_ℂ ∂solid := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(solidModeVector_memLp H i).coeFn_toLp, (solidModeVector_memLp H j).coeFn_toLp] with n hi hj
      simp only [solidModeLp]
      rw [hi, hj]
    _ = _ := by
      have he (n : Angle) : ⟪solidModeVector H i n, solidModeVector H j n⟫_ℂ =
          ((∑ a, angularFiber H i n.val a * angularFiber H j n.val a : ℝ) : ℂ) := by
        rw [PiLp.inner_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl (fun a _ => by
          change ⟪(angularFiber H i n.val a : ℂ), (angularFiber H j n.val a : ℂ)⟫_ℂ = _
          rw [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm])
      simp_rw [he]
      rw [integral_complex_ofReal, QG.Scalar.Evaporation.angularFiber_inner]
      split <;> simp

/-- The physical finite-channel angular coefficient of a solid-angle vector. -/
def solidModeCoefficient (H : Harmonics) (j : ModeIndex) (f : Angle → RealFrameFibre) : ℂ :=
  ∫ n, ⟪solidModeVector H j n, f n⟫_ℂ ∂solid

theorem solidModeCoefficient_inner (H : Harmonics) (j : ModeIndex) {f : Angle → RealFrameFibre}
    (hf : MemLp f 2 solid) : solidModeCoefficient H j f = ⟪solidModeLp H j, hf.toLp f⟫_ℂ := by
  rw [solidModeCoefficient, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(solidModeVector_memLp H j).coeFn_toLp, hf.coeFn_toLp] with n hj hfn
  simp only [solidModeLp]
  rw [hj, hfn]

theorem solidVector_norm_sq {f : Angle → RealFrameFibre} (hf : MemLp f 2 solid) :
    ‖hf.toLp f‖ ^ 2 = ∫ n, ‖f n‖ ^ 2 ∂solid := by
  have he : ⟪hf.toLp f, hf.toLp f⟫_ℂ = ∫ n, ((‖f n‖ ^ 2 : ℝ) : ℂ) ∂solid := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with n hn
    rw [hn, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at he
  exact Complex.ofReal_injective he

/-- The missing angular weight is exactly the squared error of the
orthogonal projection onto the retained physical modes. -/
theorem solidModeCoefficient_residual {I : Type*} [Fintype I] (H : Harmonics) (mode : I ↪ ModeIndex)
    {f : Angle → RealFrameFibre} (hf : MemLp f 2 solid) :
    (∑ j, ‖solidModeCoefficient H (mode j) f‖ ^ 2) +
      ‖hf.toLp f - ∑ j, solidModeCoefficient H (mode j) f • solidModeLp H (mode j)‖ ^ 2 =
      ∫ n, ‖f n‖ ^ 2 ∂solid := by
  let v (j : I) := solidModeLp H (mode j)
  let x := hf.toLp f
  let a (j : I) := ⟪v j, x⟫_ℂ
  let y := ∑ j, a j • v j
  have hv : Orthonormal ℂ v := (solidModeLp_orthonormal H).comp mode mode.injective
  have hy : ‖y‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 := by
    have he := hv.inner_sum a a Finset.univ
    have he' : ⟪y, y⟫_ℂ = ∑ j, ((‖a j‖ ^ 2 : ℝ) : ℂ) := he.trans
      (Finset.sum_congr rfl fun j _ => by rw [Complex.conj_mul', Complex.ofReal_pow])
    rw [← Complex.ofReal_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow] at he'
    exact Complex.ofReal_injective he'
  have horth : ⟪y, x - y⟫_ℂ = 0 := by
    simp only [y, sum_inner, inner_smul_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_sub_right, hv.inner_right_fintype a j, ← show a j = ⟪v j, x⟫_ℂ from rfl, sub_self, mul_zero]
  have hsplit := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (x - y) horth
  rw [add_sub_cancel, ← pow_two, ← pow_two, ← pow_two, hy, solidVector_norm_sq hf] at hsplit
  simpa only [solidModeCoefficient_inner H _ hf, y, a, x, v] using hsplit.symm

/-- Bessel's inequality on the retained physical angular channels. -/
theorem solidModeCoefficient_bessel {I : Type*} [Fintype I] (H : Harmonics) (mode : I ↪ ModeIndex)
    {f : Angle → RealFrameFibre} (hf : MemLp f 2 solid) :
    (∑ j, ‖solidModeCoefficient H (mode j) f‖ ^ 2) ≤ ∫ n, ‖f n‖ ^ 2 ∂solid := by
  have he := solidModeCoefficient_residual H mode hf
  linarith only [he, sq_nonneg ‖hf.toLp f -
    ∑ j, solidModeCoefficient H (mode j) f • solidModeLp H (mode j)‖]

end QG.Scalar.Records
