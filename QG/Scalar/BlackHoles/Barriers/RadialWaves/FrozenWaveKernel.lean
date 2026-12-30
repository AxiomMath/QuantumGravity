import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperKernel
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! Integrable domination of the Volterra kernel with fixed real frequency. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Barriers

theorem frozenKernel_on {V M : ℝ → ℝ} {k : ℝ} (hk : 0 < k) (hv : Continuous V)
    (hm : Continuous M) (hi : Integrable M) (hb : ∀ x, |V x| ≤ M x * k) :
    KernelOn (frozenKernel V k) univ M := by
  refine ⟨isOpen_univ, hm, hi, fun x => nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb x)) hk,
    ?_, ?_, ?_, ?_⟩
  · intro z _ x q
    let w := (V x : ℂ) / (2 * Complex.I * k)
    have hw : ‖w‖ ≤ M x / 2 := by
      change ‖(V x : ℂ) / (2 * Complex.I * k)‖ ≤ _
      rw [norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hk.le]
      calc
        _ ≤ (M x * k) / (2 * k) := div_le_div_of_nonneg_right (hb x) (by positivity)
        _ = _ := by field_simp
    have hmix (t : ℝ) {u v : ℂ} (hu : ‖u‖ ≤ ‖q‖) (hv' : ‖v‖ ≤ ‖q‖) :
        ‖u + cis t * v‖ ≤ 2 * ‖q‖ := by
      calc
        _ ≤ ‖u‖ + ‖cis t * v‖ := norm_add_le _ _
        _ ≤ ‖q‖ + ‖q‖ := by rw [norm_mul, norm_cis, one_mul]; exact add_le_add hu hv'
        _ = _ := by ring
    have hprod {u : ℂ} (hu : ‖u‖ ≤ 2 * ‖q‖) : ‖w‖ * ‖u‖ ≤ M x * ‖q‖ := by
      calc
        _ ≤ (M x / 2) * (2 * ‖q‖) := mul_le_mul hw hu (norm_nonneg _) (norm_nonneg w |>.trans hw)
        _ = _ := by ring
    change ‖(w * (q.1 + cis (-2*k*x) * q.2), -w * (cis (2*k*x) * q.1 + q.2))‖ ≤ _
    apply norm_prod_le_iff.mpr
    exact ⟨by simpa only [norm_mul] using hprod (hmix _ (norm_fst_le q) (norm_snd_le q)),
      by simpa only [norm_mul, norm_neg, add_comm (cis (2*k*x) * q.1)] using
        hprod (hmix _ (norm_snd_le q) (norm_fst_le q))⟩
  · intro z _ f hf
    dsimp only [frozenKernel, cis]
    fun_prop (disch := simp [Complex.I_ne_zero, hk.ne'])
  · intro t z _ f hf
    dsimp only [frozenKernel]
    fun_prop
  · intro z _ t a y h
    have h₁ : HasSum (fun n => (a n).1) y.1 :=
      h.map (ContinuousLinearMap.fst ℂ ℂ ℂ) continuous_fst
    have h₂ : HasSum (fun n => (a n).2) y.2 :=
      h.map (ContinuousLinearMap.snd ℂ ℂ ℂ) continuous_snd
    let w := (V t : ℂ) / (2 * Complex.I * k)
    exact ((h₁.add (h₂.mul_left (cis (-2*k*t)))).mul_left w).prodMk
      (((h₁.mul_left (cis (2*k*t))).add h₂).mul_left (-w))

end QG.Scalar.Barriers
