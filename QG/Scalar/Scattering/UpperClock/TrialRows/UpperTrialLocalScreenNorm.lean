import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedWave

/-! Sharp Hilbert norm of the tensor and scalar Fourier screen. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson.TensorTests

private def trialScreenProject (k : Space3) (v : Fibre) : Fibre :=
  fun a => ∑ d, v d * screenCoordinate d k a

private theorem trialScreenProject_screen (k : Space3) (v : Fibre) :
    Screen k (trialScreenProject k v) := by
  let w (d : Component) : Fibre := v d • screenCoordinate d k
  have hs (d : Component) : Screen k (w d) :=
    Boson.screen_smul _ (screenCoordinate_screen d k)
  have he : trialScreenProject k v = ∑ d, w d := by
    funext a
    simp only [trialScreenProject, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact Finset.sum_induction _ (Screen k) (fun _ _ => Boson.screen_add)
    (Boson.screen_zero _) (fun d _ => hs d)

/-- The physical projection is contractive in the Euclidean norm on
the real tensor coordinates with their complex amplitudes and the
original scalar coordinate. -/
theorem trialScreenProject_sum_norm_sq (k : Space3) (hk : k ≠ 0) (v : Fibre) :
    (∑ a, ‖trialScreenProject k v a‖^2) ≤ ∑ a, ‖v a‖^2 := by
  let P := trialScreenProject k v
  let u : EuclideanSpace ℂ Component := WithLp.toLp 2 P
  let w : EuclideanSpace ℂ Component := WithLp.toLp 2 v
  have hOrth : ⟪u,u⟫_ℂ = ⟪w,u⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, u, w]
    change (∑ a, P a * conj (P a)) = ∑ a, P a * conj (v a)
    calc
      _ = ∑ a, ∑ d, (conj (v d) * conj (screenCoordinate d k a)) * P a := by
        apply Finset.sum_congr rfl
        intro a _
        have h : conj (P a) = ∑ d, conj (v d) * conj (screenCoordinate d k a) := by
          simp only [P, trialScreenProject, map_sum, map_mul]
        rw [h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ d, conj (v d) * ∑ a, conj (screenCoordinate d k a) * P a := by
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = _ := by
        simp only [screenCoordinate_pair hk (trialScreenProject_screen k v), P]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h : ‖u‖^2 ≤ ‖w‖ * ‖u‖ := by
    have he : ‖⟪u,u⟫_ℂ‖ = ‖u‖^2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
    rw [← he, hOrth]
    exact norm_inner_le_norm _ _
  have hU : ‖u‖ ≤ ‖w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hn | hn
    · exact hn ▸ norm_nonneg _
    · by_contra hh
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) hn
      nlinarith only [hp, h]
  have hPow := pow_le_pow_left₀ (norm_nonneg u) hU 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hPow
  exact hPow

end QG.Scalar.Scattering
