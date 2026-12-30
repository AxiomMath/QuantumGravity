import QG.Scalar.Dynamics.Radiation.Counting.LargeClassicalEndpoint

/-! Transfer a local quadratic gradient error to the fitted closing ray. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields
open QG.Scalar.Geometry (xNorm_nonneg xNorm_smul)

set_option autoImplicit false

/-- The entire unit ray is eventually in the gradient estimate's domain.
The closing size is quadratic in the signal, giving a fourth-power error. -/
theorem FittedReturn.trial_ray_price {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {d : History} {y : ℕ → Amp} {L b : ℕ → ℝ} {r : Amp}
    (h : FittedReturn e d b y) (hr : Canonical.ReturnWave e d r) (hs : SmallSignal L b)
    {g : ℕ → ℝ → Amp}
    (hG : ∀ m : ℕ, ∃ k : ℕ, ∃ K ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc (0:ℝ) 1, xNorm k (t • y n) ≤ ε →
        X m (g n t - t • y n) ∧ xNorm m (g n t - t • y n) ≤ K * xNorm k (t • y n)^2) :
    ∀ m : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1,
      X m (g n t - t • y n) ∧ xNorm m (g n t - t • y n) ≤ K * |b n|^4 := by
  intro m
  obtain ⟨k, K, hK, ε, hε, hGrad⟩ := hG m
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨C, hC, hSize⟩ := h.closing_size hr hb k
  have hDecay : Tendsto (fun n => C * (b n)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hb.pow 2).const_mul C
  refine ⟨K*C^2, by positivity, ?_⟩
  filter_upwards [hGrad, hSize, hDecay.eventually_le_const hε] with n hGrad hSize hSmall
  intro t ht
  have hRay : xNorm k (t • y n) ≤ C * (b n)^2 := calc
    _ = |t| * xNorm k (y n) := xNorm_smul t (h.1 n k)
    _ ≤ xNorm k (y n) := mul_le_of_le_one_left (xNorm_nonneg _ _)
      ((abs_of_nonneg ht.1).trans_le ht.2)
    _ ≤ _ := hSize
  obtain ⟨hX, hNorm⟩ := hGrad t ht (hRay.trans hSmall)
  refine ⟨hX, hNorm.trans ?_⟩
  calc
    _ ≤ K * (C * (b n)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hRay 2) hK
    _ = _ := by rw [← sq_abs (b n)]; ring

end QG.Scalar.Dynamics.Radiation
