import QG.Scalar.Scattering.Trees.Vertices.FourScalarPlateau
import QG.Scalar.Scattering.Collision.Angular.ScalarPairLoop

/-! Uniform scalar plateau and loop control on a fixed angular and mass margin. -/

noncomputable section
open Filter Set
open scoped BigOperators InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel

theorem scalar_plateau_uniform (A : CollisionData) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) 1, δ ≤ r * (1-r) →
      let d := r * (1-r)
      let w := ξ * Real.sqrt (1-d)
      w ≤ A.edge ∧ A.zeta (w / A.edge) = 1 ∧
      edgeQ A.χ w (d / (1-d) ^ (3/2 : ℝ)) = 1 := by
  obtain ⟨ε, hε, hcut⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (edgeQ_uniform A δ hδ)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε (half_pos A.small.2.1))] with ξ hξ r hr hmin
  let d := r * (1-r)
  let w := ξ * Real.sqrt (1-d)
  let v := d / (1-d) ^ (3/2 : ℝ)
  have hd : 0 < d := hδ.trans_le hmin
  have hb : 0 < 1-d := by dsimp only [d]; nlinarith only [sq_nonneg (r-1/2)]
  have hw : 0 < w := mul_pos hξ.1 (Real.sqrt_pos.mpr hb)
  have hwξ : w ≤ ξ :=
    mul_le_of_le_one_right hξ.1.le (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hd]⟩)
  have hwε : w ≤ ε := hwξ.trans (hξ.2.trans (min_le_left _ _))
  have hwedge : w ≤ A.edge / 2 := hwξ.trans (hξ.2.trans (min_le_right _ _))
  have hv : δ ≤ v := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hb _)).mpr
    refine le_trans (mul_le_of_le_one_right hδ.le ?_) hmin
    exact Real.rpow_le_one hb.le (sub_le_self _ hd.le) (by norm_num)
  have hα : A.zeta (w / A.edge) = 1 := by
    have hratio : w / A.edge ≤ 1/2 := (div_le_iff₀ A.small.2.1).mpr (by linarith only [hwedge])
    rw [CollisionData.zeta, A.step.2.1 _ (by linarith only [hratio]), sub_zero]
  exact ⟨hwedge.trans (half_le_self A.small.2.1.le), hα, hcut ⟨hw, hwε⟩ v hv⟩

set_option maxHeartbeats 750000 in
theorem norm_scalar_loop_uniform (A : CollisionData) {δ L H : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a > (0 : ℝ), ∀ x ∈ Icc L H,
      ∀ r ∈ Ioo (0 : ℝ) 1, δ ≤ r * (1-r) →
      ‖loopInput (a^2 * x) r A.μ A.contact‖ ≤ C * a ^ 4 * (1 + |Real.log a|) ^ (2 : ℕ) := by
  let M := max |Real.log L| |Real.log H|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  let T := 2 + M + Real.log δ⁻¹ + |Real.log (A.μ^2)| + Real.pi
  have hdlog : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ).2 hδ₁)
  have hT : 0 ≤ T := by positivity [Real.pi_pos]
  let C := H^2 / δ * (1152*T^2 + 96*T + 3*|A.contact|)
  refine ⟨C, by positivity, ?_⟩
  intro a ha x hx r hr hfloor
  let ξ := a^2*x
  let ℓ := 1 + |Real.log a|
  let J := scalarLoopLogBound ξ δ A.μ
  have hℓ : 1 ≤ ℓ := by dsimp only [ℓ]; linarith [abs_nonneg (Real.log a)]
  have hx₀ : 0 < x := hL.trans_le hx.1
  have hH : 0 < H := hx₀.trans_le hx.2
  have hξ : 0 < ξ := mul_pos (sq_pos_of_pos ha) hx₀
  have hJ : 0 ≤ J := scalarLoopLogBound_nonneg hδ hδ₁
  have hxlog : |Real.log x| ≤ M := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log hL hx.1)),
      (Real.log_le_log hx₀ hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hξlog : |Real.log ξ| ≤ 2 * |Real.log a| + M := by
    dsimp only [ξ]
    rw [Real.log_mul (sq_pos_of_pos ha).ne' hx₀.ne', Real.log_pow]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, show |((2 : ℕ) : ℝ)| = 2 by norm_num]
    exact add_le_add_right hxlog _
  have hJle : J ≤ T * ℓ := by
    dsimp only [J, scalarLoopLogBound, T, ℓ]
    have hmul := mul_nonneg (show 0 ≤ M + Real.log δ⁻¹ + |Real.log (A.μ ^ 2)| + Real.pi by
      positivity [Real.pi_pos]) (abs_nonneg (Real.log a))
    linarith only [hξlog, hmul]
  have hξb : ξ ^ 2 / (r * (1-r)) ≤ (H ^ 2 / δ) * a ^ 4 := by
    calc
      _ ≤ (a ^ 2 * H)^2 / (r * (1-r)) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hξ.le (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg a)) 2)
          (hδ.le.trans hfloor)
      _ ≤ (a ^ 2 * H)^2 / δ := div_le_div_of_nonneg_left (sq_nonneg _) hδ hfloor
      _ = _ := by ring
  have hℓsq : ℓ ≤ ℓ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hℓ) (show 0 ≤ ℓ by linarith)]
  have hQL : 1152 * J ^ 2 + 96 * J + 3 * |A.contact| ≤
      (1152*T^2 + 96*T + 3 * |A.contact|) * ℓ^2 := by
    have hsq : J^2 ≤ (T * ℓ)^2 := pow_le_pow_left₀ hJ hJle 2
    have hb := mul_le_mul_of_nonneg_left hℓsq hT
    have hc := mul_le_mul_of_nonneg_left (hℓ.trans hℓsq) (abs_nonneg A.contact)
    nlinarith only [hsq, hb, hc, hJle]
  calc
    _ ≤ (ξ ^ 2 / (r*(1-r))) * (1152 * J ^ 2 + 96 * J + 3 * |A.contact|) :=
      norm_loopInput_le_fraction_floor A.contact hξ hr hδ hfloor A.small.1
    _ ≤ ((H ^ 2 / δ) * a^4) * ((1152*T^2 + 96*T + 3 * |A.contact|) * ℓ^2) :=
      mul_le_mul hξb hQL (by positivity) (by positivity)
    _ = _ := by dsimp only [C, ℓ]; ring

end QG.Scalar.Scattering
