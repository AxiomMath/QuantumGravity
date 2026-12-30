import QG.Scalar.Scattering.Clustering.FastCubicCompact

/-! Uniform bounds and subsequence limits for the Cartesian packet components. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

/-- A smooth packet family on a compact support with every leg bounded away
from zero has uniformly bounded Cartesian components. Their support pulls
back under multiplication by Planck's constant, and a single subsequence
converges at every momentum and spin coordinate. -/
theorem fastCubic_cartesian {c : Constants} {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hF : SmoothPackets c F P) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ p ∈ P, ∀ i, δ ≤ ‖p i‖) :
    ∃ B > (0 : ℝ),
      (∀ u ∈ F, ∀ k i, ‖cartesian c u k i‖ ≤ B ∧ (cartesian c u k i ≠ 0 → c.hbar • k ∈ P)) ∧
      (∀ u : ℕ → Sector n, (∀ j, u j ∈ F) → ∃ r : ℕ → ℕ, StrictMono r ∧
        ∃ g : Sector n, ∀ k i, Tendsto (fun j => cartesian c (u (r j)) k i) atTop (𝓝 (g k i))) := by
  obtain ⟨M, hM⟩ := hF.2 0
  let J := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)
  have hJ : 0 < J := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  let B := max 1 M / J^n
  have hB : 0 < B := div_pos (zero_lt_one.trans_le (le_max_left _ _)) (pow_pos hJ _)
  have hJac (p : Shell n) (hp : p ∈ P) : J^n ≤ jac c p := by
    calc
      J^n = ∏ _i : Fin n, J := by simp
      _ ≤ jac c p := by
        unfold jac
        refine Finset.prod_le_prod₀ (fun _ _ => hJ.le) fun i _ => ?_
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd p hp i) (by positivity [Real.pi_pos]))
          (by positivity [c.quantum])
  refine ⟨B, hB, ?_, ?_⟩
  · intro u hu k i
    have hSupport (hne : cartesian c u k i ≠ 0) : c.hbar • k ∈ P := by
      apply fastFive_mem_of_smooth_ne_zero hP.isClosed hF hu (i := i)
      intro hz
      exact hne (by simp only [cartesian, hz, zero_div])
    refine ⟨?_, hSupport⟩
    by_cases hp : c.hbar • k ∈ P
    · have hJacPos := (pow_pos hJ n).trans_le (hJac _ hp)
      have hPoint : ‖u (c.hbar • k) i‖ ≤ M := by
        simpa only [norm_iteratedFDeriv_zero] using hM u hu i (c.hbar • k)
      unfold cartesian
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hJacPos.le]
      exact div_le_div₀ (zero_le_one.trans (le_max_left _ _))
        (hPoint.trans (le_max_right _ _)) (pow_pos hJ _) (hJac _ hp)
    · have hZero : cartesian c u k i = 0 := by
        by_contra hne
        exact hp (hSupport hne)
      rw [hZero, norm_zero]
      exact hB.le
  · intro u hu
    obtain ⟨r, hr, g, hCont, _, hLim⟩ := fastCubic_compact hP hF u hu
    refine ⟨r, hr, cartesian c g, fun k i => ?_⟩
    have hk : Tendsto (fun _ : ℕ => c.hbar • k) atTop (𝓝 (c.hbar • k)) := tendsto_const_nhds
    exact (fastCubic_compact_moving hCont hLim hk i).div_const (jac c (c.hbar • k) : ℂ)

end QG.Scalar.Scattering
