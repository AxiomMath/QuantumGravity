import QG.Boson.PhaseLimit
import QG.Boson.Gaussian.Remainder

/-! The weak Wick derivative on commuting coherent vectors. The Taylor
estimate uses only the second moment, uniformly in the number of modes. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Boson
open ScalarModel Recognition

def gaussFactor (u : realFrameSpace) := Complex.exp (-((‖u‖^2 : ℝ) : ℂ) / 2)

theorem gaussFactor_assemble (b : WhiteBasis) {n : ℕ} (a : Fin n → ℝ) :
    gaussFactor (assemble b a) = Complex.exp (-(↑(∑ i, a i ^ 2 : ℝ) : ℂ) / 2) := by
  rw [gaussFactor, ← real_inner_self_eq_norm_sq, assemble_square]

namespace WickForm
variable {H : Hilbert} (S : Sectors H) (b : WhiteBasis) (P : WickForm)

def fourier (u : realFrameSpace) :=
  gaussFactor u * ((P.r : ℂ) - Complex.I * P.L u - P.B u u)

theorem fourier_continuous : Continuous P.fourier := by
  unfold fourier gaussFactor
  have he : Continuous (fun u => P.B u u) := P.B.continuous.clm_apply continuous_id
  exact (by fun_prop : Continuous fun u : realFrameSpace =>
    Complex.exp (-((‖u‖^2 : ℝ) : ℂ) / 2)).mul
    ((continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp P.L.continuous))).sub
      (Complex.continuous_ofReal.comp he))

theorem step_remainder {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    ‖⟪S.vac, S.M (assemble b a) (P.step S b t n S.vac)⟫_ℂ - gaussFactor (assemble b a) -
        Complex.I * (t : ℂ) * P.fourier (assemble b a)‖ ≤ 2 * t ^ 2 * P.moment b := by
  have hf : (∫ x, gaussChar a x * (P.poly b n x : ℂ) ∂gaussLaw 0) =
      P.fourier (assemble b a) := by
    rw [fourier, gaussFactor_assemble, P.linear_assemble b, P.bilinear_assemble b]
    exact wickPoly_char _ _ _ _
  have h₀ : (∫ x, gaussChar a x ∂gaussLaw 0) = gaussFactor (assemble b a) := by
    rw [gauss_integral, gaussFactor_assemble]
    simp [neg_div]
  rw [← S.joint_M b n, step, S.cylinder_apply, boundedMul _ (gaussBB _)
    (bb_comp (waveBB t) (P.measurable b n)), boundedDiag _
    (bbMul (gaussBB _) (bb_comp (waveBB t) (P.measurable b n))), S.joint_vac, ← hf, ← h₀]
  exact (gauss_remainder a (P.mem b n) t).trans
    (mul_le_mul_of_nonneg_left (P.bound b n) (by positivity))

theorem remainder (u : realFrameSpace) (t : ℝ) :
    ‖⟪S.vac, S.M u (P.action S b t S.vac)⟫_ℂ - gaussFactor u -
      Complex.I * (t : ℂ) * P.fourier u‖ ≤ 2 * t ^ 2 * P.moment b := by
  have h := project_tendsto b u
  have hm (v : H.E) := ((S.M_continuous v).tendsto u).comp h
  have hv := unitary_tendsto_apply (U := fun n => S.M (project b n u)) (V := S.M u)
    hm (P.tendsto S b t S.vac)
  have hc : Continuous gaussFactor := by unfold gaussFactor; fun_prop
  have hg := (hc.tendsto _).comp h
  have hp := (P.fourier_continuous.tendsto _).comp h
  apply le_of_tendsto ((((tendsto_const_nhds (x := S.vac)).inner (𝕜 := ℂ) hv).sub hg).sub
    (hp.const_mul (Complex.I * (t : ℂ)))).norm
  exact Eventually.of_forall fun n => P.step_remainder S b (readout b n u) t

theorem M_pair (u v : realFrameSpace) (t : ℝ) :
    ⟪S.M v S.vac, P.action S b t (S.M u S.vac)⟫_ℂ =
      ⟪S.vac, S.M (u-v) (P.action S b t S.vac)⟫_ℂ := by
  rw [action_M, ← (S.M v).inner_map_map S.vac (S.M (u-v) _), S.M_add, add_sub_cancel]

theorem derivative (u v : realFrameSpace) :
    HasDerivAt (fun t => ⟪S.M v S.vac,P.action S b t (S.M u S.vac)⟫_ℂ)
      (Complex.I * P.fourier (u-v)) 0 := by
  simp_rw [M_pair]
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_dist_tendsto_zero]
  simp only [zero_add, P.action_zero, S.M_expect, dist_eq_norm, Complex.real_smul]
  have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have he := (ht.const_mul 2).mul_const (P.moment b)
  rw [mul_zero, zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with t hne
  have h : t ≠ 0 := hne
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  let z := ⟪S.vac, S.M (u-v) (P.action S b t S.vac)⟫_ℂ - gaussFactor (u-v)
  change ‖↑t⁻¹ * z - Complex.I * P.fourier (u-v)‖ ≤ _
  rw [Complex.ofReal_inv, show (t : ℂ)⁻¹ * z - Complex.I * P.fourier (u-v) =
    (t : ℂ)⁻¹ * (z - Complex.I * (t : ℂ) * P.fourier (u-v)) by field_simp, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr h)]
  refine (P.remainder S b (u-v) t).trans_eq ?_
  rw [← sq_abs t]
  ring

end WickForm
end QG.Boson
