import QG.Scalar.Measurements.Stations.Cells.StationRadialOperator
import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

/-! Time derivatives commute with the fixed-radius advanced integral. -/

noncomputable section

open Set Filter BoundedContinuousFunction
open scoped ContDiff Topology Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem radial_time_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {d : ℕ} {g : ℝ → E} (hg : ContDiff ℝ (↑d : WithTop ℕ∞) g)
    (i : ℕ) (hi : i ≤ d) :
    iteratedDeriv i (fun s => L (g s)) = fun s => L (iteratedDeriv i g s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,ih (Nat.le_of_succ_le hi),iteratedDeriv_succ]
    funext s
    have hd := hg.differentiable_iteratedDeriv i (by exact_mod_cast (show i < d from hi)) s
    exact (L.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv

private theorem radial_time_read {d : ℕ} (g : ℝ → ((ℝ × ℝ) →ᵇ ℝ))
    (hg : ContDiff ℝ (↑d : WithTop ℕ∞) g)
    (L : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ℝ) {f : ℝ × ℝ → ℝ} (p : ℝ × ℝ) (B : ℝ)
    (he : ∀ s, f (p.1+s,p.2) = B * L (g s)) (i : ℕ) (hi : i ≤ d) :
    stationWaveTime f i p = B * L (iteratedDeriv i g 0) := by
  have h := congrFun (iteratedDeriv_comp_const_add i (fun t => f (t,p.2)) p.1) 0
  change iteratedDeriv i (fun s => f (p.1+s,p.2)) 0 =
    iteratedDeriv i (fun t => f (t,p.2)) (p.1+0) at h
  rw [add_zero,funext he,iteratedDeriv_const_mul_field,radial_time_linear L hg i hi] at h
  exact h.symm

theorem stationRadialIntegral_shift (P : ℝ → ℝ) (R T L s : ℝ) (g h : ℝ × ℝ → ℝ)
    (he : ∀ p : ℝ × ℝ, g p = h (p.1+s,p.2)) (p : ℝ × ℝ) :
    stationRadialIntegral P R T L g p = stationRadialIntegral P R T L h (p.1+s,p.2) := by
  simp only [stationRadialIntegral,he]
  simp only [add_right_comm p.1 _ s]

theorem stationRadialIntegral_unweight (P : ℝ → ℝ) (R T L : ℝ) (g h : ℝ × ℝ → ℝ)
    (he : ∀ p : ℝ × ℝ, h p = Real.exp (-L*p.1) * g p) (p : ℝ × ℝ) :
    stationRadialIntegral P R T 0 h p =
      Real.exp (-L*p.1) * stationRadialIntegral P R T L g p := by
  let x := stationRadialRadius R p.2
  simp only [stationRadialIntegral,he,neg_zero,zero_mul,Real.exp_zero,mul_one]
  rw [mul_left_comm (Real.exp _) x,← intervalIntegral.integral_const_mul (Real.exp (-L*p.1))]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [mul_add (-L),Real.exp_add]
  ring

/-- If the exponentially weighted translates are smooth in the uniform
norm, the literal time derivatives are continuous and the same integral
formula holds at every derivative order. -/
theorem stationRadialIntegral_time {P : ℝ → ℝ} {R T L : ℝ}
    (A : ((ℝ × ℝ) →ᵇ ℝ) →L[ℝ] ((ℝ × ℝ) →ᵇ ℝ))
    (hA : ∀ (g : (ℝ × ℝ) →ᵇ ℝ) (p : ℝ × ℝ), A g p = stationRadialIntegral P R T L g p)
    {d : ℕ} (g : ℝ → ((ℝ × ℝ) →ᵇ ℝ))
    (hg : ContDiff ℝ (↑d : WithTop ℕ∞) g) {h : ℝ × ℝ → ℝ}
    (he : ∀ s, ∀ p : ℝ × ℝ, h (p.1+s,p.2) = Real.exp (-L*p.1) * g s p) (j : ℕ) (hj : j ≤ d) :
    Continuous (stationWaveTime h j) ∧
    Continuous (stationWaveTime (stationRadialIntegral P R T 0 h) j) ∧
    stationWaveTime (stationRadialIntegral P R T 0 h) j =
      stationRadialIntegral P R T 0 (stationWaveTime h j) := by
  let U := iteratedDeriv j g 0
  have hv (p : ℝ × ℝ) : stationWaveTime h j p = Real.exp (-L*p.1) * U p :=
    radial_time_read g hg (evalCLM ℝ p) p _ (fun s => he s p) j hj
  have hw (p : ℝ × ℝ) : stationWaveTime (stationRadialIntegral P R T 0 h) j p =
      Real.exp (-L*p.1) * A U p := by
    refine radial_time_read g hg ((evalCLM ℝ p).comp A) p _ ?_ j hj
    intro s
    change _ = _ * A (g s) p
    rw [hA,← stationRadialIntegral_unweight P R T L (g s) (fun q => h (q.1+s,q.2)) (he s)]
    exact (stationRadialIntegral_shift P R T 0 s _ h (fun _ => rfl) p).symm
  have hc : Continuous (fun p : ℝ × ℝ => Real.exp (-L*p.1)) := by fun_prop
  refine ⟨(funext hv).symm ▸ hc.mul U.continuous,(funext hw).symm ▸ hc.mul (A U).continuous,?_⟩
  funext p
  rw [hw,hA,stationRadialIntegral_unweight P R T L U _ hv]

end QG.Scalar.Measurements.Stations
