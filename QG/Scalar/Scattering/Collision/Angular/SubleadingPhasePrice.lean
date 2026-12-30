import QG.Scalar.Scattering.Collision.Angular.SubleadingScalarSquare
import QG.Scalar.Scattering.Collision.Angular.SubleadingElasticRow
import Mathlib.Analysis.Complex.Exponential

/-! Price the full signed mean before expanding the phase. On compact
angular interiors only one positive power of the eighth-root scale
is needed to absorb every logarithm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel
open private elasticRow_log_limit from QG.Scalar.Scattering.Collision.Angular.SubleadingElasticRow

theorem subleading_phase_price (c : Constants) (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      |commonPhase c A (t^8)| ≤ C*(1+|Real.log t|)^6 := by
  obtain ⟨D,hD,hrow⟩ := subleadingRow_angular_integrable c A
  let a : Angle := ⟨axis 0, by simp [axis]⟩
  let p (r : ℝ) := r*(1-r)-2
  let B := ∫ r in (0:ℝ)..1, p r
  refine ⟨(D+|B|)/2,by positivity,?_⟩
  filter_upwards [hrow] with t hrow
  let H := subleadingRow c A (t^8)
  have hm : Measurable H := by
    change Measurable ((fun z : ℝ × ℝ => subleadingRow c A z.1 z.2) ∘ fun r : ℝ => (t^8,r))
    exact (measurable_subleadingRow c A).comp (measurable_const.prodMk measurable_id)
  have hi := (subleadingAngle_integrable_iff a hm).mp (hrow a).1
  have hp : IntervalIntegrable p volume (0:ℝ) 1 :=
    (show Continuous p by unfold p; fun_prop).intervalIntegrable _ _
  let J := (1+|Real.log t|)^6
  have hJ : 1 ≤ J := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hH : |∫ r in (0:ℝ)..1, H r| ≤ D*J := by
    rw [← subleadingAngle_integral a hm, abs_mul, abs_of_pos (by positivity : 0 < 8*Real.pi)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hrow a).2
    have h := norm_integral_le_integral_norm (μ := phaseTwo) (fun l => H (subleadingAngle a l))
    simp only [Real.norm_eq_abs] at h
    exact h
  change |(∫ r in (0:ℝ)..1, H r - p r)/2| ≤ (D+|B|)/2*J
  rw [intervalIntegral.integral_sub hi hp, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change (|∫ r in (0:ℝ)..1, H r| + |B|)/2 ≤ _
  linarith only [hH,le_mul_of_one_le_right (abs_nonneg B) hJ]

theorem subleading_loop_bounded {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) :
    ∃ M ≥ (1:ℝ), ∀ r ∈ K,
      |subleadingBorn r|+1 ≤ M ∧ |subleadingScalarSquare r + subleadingTensorSquare r| ≤ M := by
  have h : ContinuousOn (fun r => |subleadingBorn r|+1 +
      |subleadingScalarSquare r + subleadingTensorSquare r|) K := by
    intro r hr
    have hr₀ := (hk hr).1.ne'
    have hr₁ := (sub_pos.mpr (hk hr).2).ne'
    have hd := mul_ne_zero hr₀ hr₁
    apply ContinuousAt.continuousWithinAt
    unfold subleadingBorn subleadingScalarSquare subleadingTensorSquare
    fun_prop (disch := assumption)
  obtain ⟨M,hM⟩ := hK.bddAbove_image h
  refine ⟨max 1 M,le_max_left _ _,fun r hr => ?_⟩
  have hb : |subleadingBorn r|+1+|subleadingScalarSquare r+subleadingTensorSquare r| ≤ max 1 M :=
    (hM (mem_image_of_mem _ hr)).trans (le_max_right _ _)
  constructor
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans hb
  · exact (le_add_of_nonneg_left (by positivity)).trans hb

private theorem phase_error_price (C M : ℝ) :
    Tendsto (fun t : ℝ =>
      4*Real.pi*M*(t^8*(C*(1+|Real.log t|)^6)^2) +
      4*Real.pi*(t*(C*(1+|Real.log t|)^6)) +
      2*Real.pi*M*(t^8*(C*(1+|Real.log t|)^6))) (𝓝[>] 0) (𝓝 0) := by
  have h := (((elasticRow_log_limit 12).const_mul (4*Real.pi*M*C^2)).add
    ((subleading_log_price 6).const_mul (4*Real.pi*C))).add
    ((elasticRow_log_limit 6).const_mul (2*Real.pi*M*C))
  simp only [mul_zero,add_zero] at h
  exact h.congr fun _ => by ring

private theorem phase_error_bound {ξ L H f Q t D M : ℝ} (hξ : 0 < ξ) (hL : |L| ≤ D)
    (hsmall : ξ*D ≤ 1) (hH : |H| ≤ M) (hQ : |Q| ≤ M) (hf : |H-f| ≤ t) :
    let x := ξ*L
    let A : ℂ := Complex.ofReal (4*Real.pi*ξ*H)
    let B : ℂ := Complex.I*Complex.ofReal (Real.pi*ξ^2*Q)
    ‖cis x * (A + B) - (A + B + Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*f))‖ ≤
      (4*Real.pi*M*(ξ*D^2) + 4*Real.pi*(t*D) + 2*Real.pi*M*(ξ*D))*ξ^2 := by
  intro x A B
  have hM := (abs_nonneg _).trans hH
  have hD := (abs_nonneg _).trans hL
  have hnorm : ‖Complex.I*(x:ℂ)‖ ≤ ξ*D := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      show x = ξ*L from rfl,abs_mul,abs_of_pos hξ]
    exact mul_le_mul_of_nonneg_left hL hξ.le
  have h₁ : ‖(cis x-1-Complex.I*x)*A‖ ≤ 4*Real.pi*M*(ξ*D^2)*ξ^2 := by
    have hTaylor := (Complex.norm_exp_sub_one_sub_id_le (hnorm.trans hsmall)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    have hA : ‖A‖ ≤ 4*Real.pi*ξ*M := by
      unfold A
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi*ξ)]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
    rw [norm_mul]
    exact (mul_le_mul hTaylor hA (norm_nonneg A) (sq_nonneg _)).trans_eq (by ring)
  have h₂ : ‖Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*(H-f))‖ ≤ 4*Real.pi*(t*D)*ξ^2 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_mul (4*Real.pi*ξ^2),abs_of_pos (by positivity : 0 < 4*Real.pi*ξ^2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hf (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h₃ : ‖(cis x-1)*B‖ ≤ 2*Real.pi*M*(ξ*D)*ξ^2 := by
    have hc := (Complex.norm_exp_sub_one_le (hnorm.trans hsmall)).trans
      (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    have hB : ‖B‖ ≤ Real.pi*ξ^2*M := by
      unfold B
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_pos (by positivity : 0 < Real.pi*ξ^2)]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)
    rw [norm_mul]
    exact (mul_le_mul hc hB (norm_nonneg B) (by positivity)).trans_eq (by ring)
  have he : cis x * (A + B) - (A + B + Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*f)) =
      (cis x-1-Complex.I*x)*A + Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*(H-f)) + (cis x-1)*B := by
    unfold A x
    push_cast
    ring
  rw [he, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

/-- Uniform cost of multiplying the physical target by the inverse
measurement phase, up to the one term cancelled by the scalar square. -/
theorem subleading_phase_expand (c : Constants) (A : CollisionData)
    (K : Set ℝ) (hK : IsCompact K) (hk : K ⊆ Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ ξ in 𝓝[>] (0:ℝ), ∀ r ∈ K,
      let L := commonPhase c A ξ
      let R : ℂ := angularSS c A ξ r
      let Q := subleadingScalarSquare r + subleadingTensorSquare r
      let T : ℂ := R + Complex.I*Complex.ofReal (Real.pi*ξ^2*Q)
      ‖cis (ξ*L) * T - (T + Complex.I*Complex.ofReal (4*Real.pi*ξ^2*L*subleadingBorn r))‖ < ε*ξ^2 := by
  obtain ⟨C,hC,hphase⟩ := subleading_phase_price c A
  obtain ⟨M,_,hM⟩ := subleading_loop_bounded hK hk
  obtain ⟨δ,hδ,hmargin⟩ := subleading_compact_margin hK hk
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs := (elasticRow_log_limit 6).const_mul C
  rw [mul_zero] at hs
  have ht₂ := ht.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at ht₂
  apply subleading_of_pow_eight
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),hphase,subleadingRow_interior c A,
    hs.eventually_lt_const one_pos,ht₂.eventually_lt_const hδ,
    (phase_error_price C M).eventually_lt_const hε] with t ht hL hrow hsmall hd hprice
  intro r hr L R Q T
  have hξ := pow_pos ht.1 8
  have hf := hrow r (hk hr) (hd.le.trans (hmargin r hr))
  have hb : |subleadingRow c A (t^8) r| ≤ M := calc
    _ ≤ |subleadingRow c A (t^8) r - subleadingBorn r| + |subleadingBorn r| :=
      by
        simpa only [sub_add_cancel] using
          abs_add_le (subleadingRow c A (t^8) r - subleadingBorn r) (subleadingBorn r)
    _ ≤ M := by linarith only [hf,ht.2,(hM r hr).1]
  have hs' : t^8*(C*(1+|Real.log t|)^6) ≤ 1 := by
    rw [mul_left_comm]
    exact hsmall.le
  have he : (4*Real.pi*t^8)*subleadingRow c A (t^8) r = angularSS c A (t^8) r := by
    rw [subleadingRow,mul_div_cancel₀ _ (by positivity : 4*Real.pi*t^8 ≠ 0)]
  have h := phase_error_bound hξ hL hs' hb (hM r hr).2 hf
  dsimp only at h
  rw [he] at h
  exact h.trans_lt (mul_lt_mul_of_pos_right hprice (by positivity))

end QG.Scalar.Scattering
