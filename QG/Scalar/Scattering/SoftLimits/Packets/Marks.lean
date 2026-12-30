import QG.Scalar.Scattering.PhaseSpace.Kinematics

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical

/-- Both marked windows satisfy the mass cutoff and the soft energy bound
on their closed supports in the positive-mass conservation shell. -/
theorem marks_bounds (A : CollisionData) (c : Constants) (M : ℝ)
    (hceil : ∀ m ≥ M, A.ceiling (m / c.mass) = 0) (hRs : A.Rs ≤ c.vertex * M)
    (a : Fin 3) (u : FiveShell) (hu : u ∈ marks A c a) :
    mass u ≤ M ∧ rho u a ≤ envelope c (mass u) := by
  classical
  have hclosed :
      IsClosed {v : FiveShell | mass v ≤ M ∧ rho v a ≤ envelope c (mass v)} :=
    (isClosed_le continuous_mass continuous_const).inter
      (isClosed_le (continuous_rho a) ((continuous_envelope c).comp continuous_mass))
  rw [marks] at hu
  rcases hu with horiginal | hmarked
  · refine closure_minimal ?_ hclosed horiginal
    intro v hv
    change originalWindow A c v.val.1 v.val.2 a ≠ 0 at hv
    dsimp only [originalWindow] at hv
    have hceiling : A.ceiling (mass v / c.mass) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hratio : A.ratio (mass v / c.mass) (rho v a) ≠ 0 :=
      right_ne_zero_of_mul hv
    have ht : mass v / c.mass ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      ⟨div_pos (mass_pos v) (planck_pos c),
        lt_of_not_ge (fun h => hceiling (A.windows.2.2.1 _ h))⟩
    have hrange := (A.windows.2.2.2 _ ht).1 (subset_tsupport _ hratio)
    exact ⟨(lt_of_not_ge (fun h => hceiling (hceil _ h))).le,
      hrange.2.trans (le_max_left _ _)⟩
  · refine closure_minimal ?_ hclosed hmarked
    intro v hv
    change markedWindow A c v.val.1 v.val.2 a ≠ 0 at hv
    dsimp only [markedWindow] at hv
    have hcutoffs := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
    have hmassCutoff : A.zeta (c.vertex * mass v / A.Rs) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hcutoffs)
    have hsoftCutoff : A.χ ((c.vertex * mass v) ^ 4 / rho v a) ≠ 0 :=
      right_ne_zero_of_mul hcutoffs
    constructor
    · by_contra! hm
      have hz : 1 ≤ c.vertex * mass v / A.Rs :=
        (le_div_iff₀ A.decreasing.2.2).2 (by
          simpa only [one_mul] using
            hRs.trans (mul_le_mul_of_nonneg_left hm.le (vertex_pos c).le))
      have hstep : 2 ≤ 2 * (c.vertex * mass v / A.Rs) := by linarith
      exact hmassCutoff (by rw [CollisionData.zeta, A.step.2.2 _ hstep, sub_self])
    · have hsoft : rho v a ≤ (c.vertex * mass v) ^ 4 := by
        by_contra! hρ
        have hpos : 0 < rho v a :=
          (pow_nonneg (mul_pos (vertex_pos c) (mass_pos v)).le 4).trans_lt hρ
        have hstep : (c.vertex * mass v) ^ 4 / rho v a ≤ 1 :=
          (div_le_iff₀ hpos).2 (by simpa only [one_mul] using hρ.le)
        exact hsoftCutoff (A.step.2.1 _ hstep)
      exact hsoft.trans (le_max_right _ _)

end QG.Scalar.Scattering
