import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! The sum of the exponentially weighted occupation errors vanishes in the narrowing limit. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

/-- A single ceiling sequence below the supplied caps allows convergence
of the entire exponentially weighted sum of physical column distances.
The majorant is independent of the total in the open small-mass chart. -/
theorem exists_continuousAt_ordinaryMixedRestWeightedDistance (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) (θ : ℝ), 0 ≤ θ →
        ∀ {P T : Four}, P ∈ futureCone → c.vertex * invariantMass P < 1 →
          T ∈ futureCone → c.vertex * invariantMass T ≤ 1 →
          ContinuousAt (fun Q => ∑' n, Real.exp (θ * ((n+2 : ℕ) : ℝ)) *
            ‖ordinaryMixedRestColumnLp A c n Q - ordinaryMixedRestColumnLp A c n T‖) P := by
  obtain ⟨R, hR, hpos, hcaps, hreserve⟩ := exists_ordinaryMixedRestColumnLp_degreeReserve cap hcap
  refine ⟨R, hR, hpos, hcaps, ?_⟩
  intro A hA c θ hθ P T hP hPz hT hTz
  let B (n : ℕ) := ordinaryDegreeBudget 1 θ univ (n+4)
  have hBs : Summable B :=
    (summable_nat_add_iff 4).2 (summable_ordinaryDegreeBudget zero_le_one θ univ)
  let w (n : ℕ) := Real.exp (θ * ((n+2 : ℕ) : ℝ))
  have hB {Q : Four} (hQ : Q ∈ futureCone) (hQz : c.vertex * invariantMass Q ≤ 1) (n : ℕ) :
      w n * ‖ordinaryMixedRestColumnLp A c n Q‖ ≤ B n := by
    have hn := hreserve A hA c n hQ
    let z := c.vertex * invariantMass Q
    change ‖ordinaryMixedRestColumnLp A c n Q‖ ≤ ordinaryDegreeBudget z 0 univ (n+4) at hn
    by_cases hd : 5 ≤ n+4 ∧ n+4 ∈ (univ : Set ℕ)
    · have hpow : z ^ ((n+4 : ℕ)-2-1/4 : ℝ) ≤ 1 := by
        apply Real.rpow_le_one (mul_nonneg (vertex_pos c).le (invariantMass_pos_of_future Q hQ).le) hQz
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hw : w n ≤ Real.exp (θ * ((n+4 : ℕ) : ℝ)) := by
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hθ)
      simp only [B, ordinaryDegreeBudget, ite_eq_left hd, Real.one_rpow, mul_one] at ⊢
      simp only [ordinaryDegreeBudget, ite_eq_left hd, zero_mul, Real.exp_zero, mul_one] at hn
      calc
        _ ≤ Real.exp (θ * ((n+4 : ℕ) : ℝ)) * (Real.exp (-((n+4 : ℕ) : ℝ)^3) * 1) :=
          mul_le_mul hw (hn.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)))
            (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := by rw [mul_one, mul_comm]
    · simp only [B, ordinaryDegreeBudget, ite_eq_right hd] at ⊢ hn
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hn
  have hzc : Continuous (fun Q => c.vertex * invariantMass Q) := by
    unfold invariantMass minkowski
    fun_prop
  have hlocal : ∀ᶠ Q in 𝓝 P, Q ∈ futureCone ∧ c.vertex * invariantMass Q < 1 :=
    (show ∀ᶠ Q in 𝓝 P, Q ∈ futureCone from isOpen_futureCone.mem_nhds hP).and
      (hzc.continuousAt.eventually (Iio_mem_nhds hPz))
  let g := ordinaryMixedRestColumnLp A c
  let f (Q : Four) (n : ℕ) := w n * ‖g n Q - g n T‖
  change ContinuousAt (fun Q => ∑' n, f Q n) P
  refine tendsto_tsum_of_dominated_convergence (f := f) (g := f P) (hBs.add hBs) (fun n => ?_) ?_
  · have hn := (continuousAt_ordinaryMixedRestColumnLp A c n hP).tendsto.sub
      (tendsto_const_nhds (x := g n T))
    exact hn.norm.const_mul (w n)
  · filter_upwards [hlocal] with Q hQ
    intro n
    have hw : 0 ≤ w n := Real.exp_nonneg _
    rw [show ‖f Q n‖ = f Q n from Real.norm_of_nonneg (mul_nonneg hw (norm_nonneg _))]
    calc
      _ ≤ w n * (‖g n Q‖ + ‖g n T‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
      _ ≤ _ := by rw [mul_add]; exact add_le_add (hB hQ.1 hQ.2.le n) (hB hT hTz n)

/-- The normalized rest-total envelope sends the sum of the exponentially
weighted occupation errors to zero. -/
theorem exists_tendsto_ordinaryMixedRestWeightedDistance_average (cap : ℕ → ℝ)
    (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) (θ : ℝ), 0 ≤ θ →
        ∀ {m : ℝ}, 0 < m → c.vertex * m < 1 →
          Tendsto (fun δ => ∫ P in futureCone,
            ((((2 * Real.pi)^4)⁻¹) * restWeight m δ P ^ 2) •
              (∑' n, Real.exp (θ * ((n+2 : ℕ) : ℝ)) *
                ‖ordinaryMixedRestColumnLp A c n P - ordinaryMixedRestColumnLp A c n (m, 0)‖))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨R, hR, hpos, hcaps, hcont⟩ :=
    exists_continuousAt_ordinaryMixedRestWeightedDistance cap hcap
  refine ⟨R, hR, hpos, hcaps, ?_⟩
  intro A hA c θ hθ m hm hmz
  let P₀ : Four := (m, 0)
  have hP₀ : P₀ ∈ futureCone := by change ‖(0 : Space3)‖ < m; simpa using hm
  have hP₀z : c.vertex * invariantMass P₀ < 1 := by
    change c.vertex * invariantMass (m, 0) < 1
    rwa [invariantMass_rest m hm.le]
  let f (P : Four) := ∑' n, Real.exp (θ * ((n+2 : ℕ) : ℝ)) *
    ‖ordinaryMixedRestColumnLp A c n P - ordinaryMixedRestColumnLp A c n P₀‖
  have h₀ : f P₀ = 0 := by simp [f]
  have hc {P : Four} (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
      ContinuousAt f P := hcont A hA c θ hθ hP hz hP₀ hP₀z.le
  let S := {P : Four | P ∈ futureCone ∧ c.vertex * invariantMass P < 1}
  have hzc : Continuous (fun P => c.vertex * invariantMass P) := by
    unfold invariantMass minkowski
    fun_prop
  have hs : IsOpen S := isOpen_futureCone.inter (isOpen_lt hzc continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds (show P₀ ∈ S from ⟨hP₀, hP₀z⟩))
  have hsub : Metric.closedBall P₀ (r / 2) ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcf : ContinuousOn f (Metric.closedBall P₀ (r / 2)) :=
    fun P hP => (hc (hsub hP).1 (hsub hP).2).continuousWithinAt
  have h := tendsto_restWeight_average hm (hc hP₀ hP₀z) (half_pos hr)
    ((hcf.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall)
  rw [h₀] at h
  exact h

end QG.Scalar.Scattering
