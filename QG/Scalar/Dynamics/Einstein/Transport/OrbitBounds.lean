import QG.Scalar.Fields.Operators.Marks
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Dirichlet.HamiltonianBranch

/-! Uniform weighted bounds and convergence on marked canonical orbits. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields
open QG.Scalar.Geometry (solves_xNorm_bounded xNorm_nonneg xNorm_zero)
open QG.Scalar.Geometry.Dirichlet (xNorm_split_bound)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- At each order the weighted bound is uniform over every mark of the
good family, including the initial vacuum and the endpoints of signed waits. -/
theorem marked_follow_xNorm_bound {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {U : Set History} (hU : Canonical.GoodFamily e U) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ d ∈ U, ∀ h, Mark d h → xNorm m (Canonical.follow e h) ≤ K := by
  classical
  rcases hU with hCompact | ⟨d₀, hRegular, rfl⟩
  · obtain ⟨K, hK⟩ := hCompact.2.2 m
    exact ⟨max 0 K, le_max_left _ _, fun d hd h hm =>
      (hK d hd h hm).1.trans (le_max_right _ _)⟩
  · have hSegment (i : Fin d₀.length) :
        ∃ K : ℝ, ∀ t, |t| ≤ |waitTime d₀ i| → xNorm m (Canonical.segment e d₀ i t) ≤ K := by
      obtain ⟨hy, δ, hδ, hSize, hWait⟩ := regular_restart e hRegular i.isLt
      obtain ⟨K, hK⟩ := solves_xNorm_bounded (e.evolution _ δ hy hSize hδ).1 m
      exact ⟨K, fun t ht => hK t (ht.trans hWait)⟩
    choose bound hBound using hSegment
    let K := ∑ i : Fin d₀.length, max 0 (bound i)
    have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => le_max_left _ _
    refine ⟨K, hK, ?_⟩
    intro d hd h hm
    have hd₀ : d = d₀ := Set.mem_singleton_iff.mp hd
    subst d
    rcases hm with rfl | ⟨i, hi, s, hs, rfl⟩
    · change xNorm m 0 ≤ K
      simpa only [xNorm_zero] using hK
    · rw [follow_prefixAt e hi]
      have hTime : |s * waitTime d₀ i| ≤ |waitTime d₀ i| := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hs.2
      let index : Fin d₀.length := ⟨i, hi⟩
      exact (hBound index _ hTime).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun j _ => le_max_left 0 (bound j)) (Finset.mem_univ index)))

/-- Uniform higher-order bounds upgrade vanishing amplitude norm to
vanishing weighted norm at each fixed order. -/
theorem xNorm_tendsto_zero_of_normAmp {y : ℕ → Amp}
    (hy : ∀ n, SmoothEnergy (y n)) (hBound : ∀ m, ∃ K : ℝ, ∀ n, xNorm m (y n) ≤ K)
    (hZero : Tendsto (fun n => normAmp (y n)) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (y n)) atTop (𝓝 0) := by
  intro m
  obtain ⟨K, hK⟩ := hBound (m + 1)
  have hK₀ : 0 ≤ K := (xNorm_nonneg _ _).trans (hK 0)
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (xNorm_nonneg _ _), ?_⟩
  intro ε hε
  let A := 1 + K / (ε / 2)
  have hA : 0 < A :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hK₀ (half_pos hε).le)
  have hTail : A⁻¹ * K ≤ ε / 2 := by
    rw [← div_eq_inv_mul, div_le_iff₀ hA]
    dsimp only [A]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (half_pos hε).ne']
    exact le_add_of_nonneg_left (half_pos hε).le
  have hHead := hZero.const_mul (A ^ m)
  rw [mul_zero] at hHead
  filter_upwards [hHead.eventually_lt_const (half_pos hε)] with n hn
  calc
    xNorm m (y n) ≤ A ^ m * normAmp (y n) + A⁻¹ * xNorm (m + 1) (y n) :=
      xNorm_split_bound hA (hy n (m + 1))
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn
      ((mul_le_mul_of_nonneg_left (hK n) (inv_nonneg.mpr hA.le)).trans hTail)
    _ = ε := add_halves ε

/-- Vanishing amplitude norm on a moving sequence of marks in one good
family implies vanishing weighted norm for every fixed order. -/
theorem marked_follow_xNorm_tendsto_zero {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {U : Set History} (hU : Canonical.GoodFamily e U)
    {d h : ℕ → History} (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hZero : Tendsto (fun n => normAmp (Canonical.follow e (h n))) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun n => xNorm m (Canonical.follow e (h n))) atTop (𝓝 0) := by
  refine xNorm_tendsto_zero_of_normAmp (fun n => (mark_bound e hU (hd n) (hm n)).1) ?_ hZero
  intro m
  obtain ⟨K, _, hK⟩ := marked_follow_xNorm_bound e hU m
  exact ⟨K, fun n => hK (d n) (hd n) (h n) (hm n)⟩

end QG.Scalar.Dynamics.Einstein
