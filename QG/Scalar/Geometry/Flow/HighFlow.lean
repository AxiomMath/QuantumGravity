import QG.Scalar.Geometry.Flow.HighGrowth
import QG.Scalar.Geometry.Flow.EnergyCoercive
import QG.Scalar.Geometry.Flow.CutStability

/-! Propagation of all higher-order bounds for cutoff trajectories. -/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

namespace PhaseGradient
variable {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)

/-- A common order-six bound propagates bounds at all higher orders,
uniformly in the cutoff and in families with uniformly bounded initial data. -/
theorem high_flow_family {ι : Type*} {r : ℝ} (hr : 0 < r) (h : G.TameRemainders r) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧
      ∀ {s T L : ℝ} {y : ι → Amp} {u : ι → ℕ → ℝ → Amp}, s ≤ r₀ →
        (∀ i, SmoothEnergy (y i)) →
        (∀ m, ∃ K : ℝ, ∀ i, xNorm m (y i) ≤ K) →
        (∀ i N, solves s (fun z => energyCutoff N (G.grad z)) (energyCutoff N (y i)) (u i N) T) →
        (∀ i N t, |t| ≤ T → xNorm 6 (u i N t) ≤ L) →
        ∀ m : ℕ, ∃ C : ℝ, ∀ i N t, |t| ≤ T → xNorm m (u i N t) ≤ C := by
  obtain ⟨rD, hrD, hrDG, hD⟩ := G.high_growth hr h
  obtain ⟨rE, hrE, _, hE⟩ := G.sobolev_coercive
  let r₀ := min rD rE
  have h₀D : r₀ ≤ rD := min_le_left _ _
  have h₀E : r₀ ≤ rE := min_le_right _ _
  refine ⟨r₀, lt_min hrD hrE, h₀D.trans hrDG, ?_⟩
  intro s T L y u hs hy hyB hu h6 m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 6
    · refine ⟨L, ?_⟩
      intro i N t ht
      exact ((lower_X hm (((hu i N).2 t (abs_le.mp ht)).2.1 6)).2).trans (h6 i N t ht)
    · obtain ⟨K, hK⟩ := ih (m - 1) (by omega)
      let P := max 0 K
      have hP : 0 ≤ P := le_max_left _ _
      obtain ⟨Q, hQ, hGrowth⟩ := hD m (by omega) P hP
      obtain ⟨A, hA, hCoerce⟩ := hE m
      have hApos : 0 < A := zero_lt_one.trans_le hA
      obtain ⟨Kinit, hInit⟩ := hyB m
      let M := max 0 Kinit
      have hM : 0 ≤ M := le_max_left _ _
      let Λ := Q * A
      have hΛ : 0 ≤ Λ := mul_nonneg hQ.le hApos.le
      let F := Real.exp ((1 + Λ) * max 0 T)
      refine ⟨Real.sqrt (A * (A * M ^ 2 * F)), ?_⟩
      intro i N t ht
      let f := u i N
      let E (τ : ℝ) := B.sobolevEnergy m (f τ)
      have hEcmp (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
          xNorm m (f τ) ^ 2 ≤ A * E τ ∧ E τ ≤ A * xNorm m (f τ) ^ 2 := by
        have hball := ((hu i N).2 τ hτ).1
        exact hCoerce (f τ) ⟨hball.1, hball.2.trans_le (hs.trans h₀E)⟩ ((hu i N).2 τ hτ).2.1
      have hpos (τ : ℝ) (hτ : τ ∈ Icc (-T) T) : 0 ≤ E τ :=
        nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hEcmp τ hτ).1) hApos
      have hDer (τ : ℝ) (hτ : τ ∈ Icc (-T) T) :
          HasDerivAt E (deriv E τ) τ ∧ |deriv E τ| ≤ Λ * E τ := by
        have hn := abs_le.mpr hτ
        obtain ⟨d, hd, hb⟩ := hGrowth (hs.trans h₀D) (hu i N) τ hn ((hK i N τ hn).trans (le_max_right _ _))
        have he : deriv E τ = d := hd.deriv
        refine ⟨he.symm ▸ hd, ?_⟩
        rw [he]
        exact hb.trans ((mul_le_mul_of_nonneg_left (hEcmp τ hτ).1 hQ.le).trans_eq (by
          change Q * (A * E τ) = Q * A * E τ
          ring))
      have hExp := gronwall_with_error_two_sided hΛ (le_refl (0 : ℝ)) hpos
        (fun τ hτ => (hDer τ hτ).1) (fun τ hτ => by simpa only [add_zero] using (hDer τ hτ).2) ht
      have hT : 0 ≤ T := (abs_nonneg t).trans ht
      have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
      have hwt : xWeight m (f 0) =ᵐ[volume] xWeight m (energyCutoff N (y i)) :=
        (hu i N).1.mono fun k hk => by simp only [f, xWeight, weightedAmp, hk]
      have hnorm0 : xNorm m (f 0) = xNorm m (energyCutoff N (y i)) := by
        simp only [xNorm, normAmp, realFrame_pair_congr hwt hwt]
      have hM0 : xNorm m (f 0) ≤ M := by
        rw [hnorm0]
        exact ((cutoff_order_bound N (hy i m)).2.trans (hInit i)).trans (le_max_right _ _)
      have hE0 : E 0 ≤ A * M ^ 2 := (hEcmp 0 hzero).2.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hM0 2) hApos.le)
      have hEt : E t ≤ (A * M ^ 2) * F := by
        have hEt' : E t ≤ E 0 * Real.exp ((1 + Λ) * |t|) := by simpa only [add_zero] using hExp
        apply hEt'.trans
        refine mul_le_mul hE0 ?_ (Real.exp_pos _).le (mul_nonneg hApos.le (sq_nonneg _))
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.trans (le_max_right _ _))
          (add_nonneg zero_le_one hΛ))
      apply Real.le_sqrt_of_sq_le
      exact (hEcmp t (abs_le.mp ht)).1.trans (mul_le_mul_of_nonneg_left hEt hApos.le)

/-- Bounds at every order for the cutoff trajectories from one smooth
initial amplitude and a common order-six bound. -/
theorem high_flow {r : ℝ} (hr : 0 < r) (h : G.TameRemainders r) :
    ∃ r₀ > 0, r₀ ≤ G.radius ∧
      ∀ {s T L : ℝ} {y : Amp} {u : ℕ → ℝ → Amp}, s ≤ r₀ → SmoothEnergy y →
        (∀ N, solves s (fun z => energyCutoff N (G.grad z)) (energyCutoff N y) (u N) T) →
        (∀ N t, |t| ≤ T → xNorm 6 (u N t) ≤ L) →
        ∀ m : ℕ, ∃ C : ℝ, ∀ N t, |t| ≤ T → xNorm m (u N t) ≤ C := by
  obtain ⟨r₀, hr₀, hr₀G, hh⟩ := G.high_flow_family (ι := Unit) hr h
  refine ⟨r₀, hr₀, hr₀G, ?_⟩
  intro s T L y u hs hy hu hL m
  obtain ⟨C, hC⟩ := hh (y := fun _ => y) (u := fun _ => u) hs (fun _ => hy)
    (fun k => ⟨xNorm k y, fun _ => le_rfl⟩) (fun _ => hu) (fun _ => hL) m
  exact ⟨C, hC ()⟩

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
