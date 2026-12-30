import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

/-! The squared mass profile applied to the unlocalized Taylor limit in physical energy
units. See `sp:II:generators` and `sp:II:dy:fit`. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Scattering
open Canonical.CellRegion (scale)

set_option autoImplicit false

/-- Two physical free-energy factors accompany the stationary remainder
in the unlocalized mass. The selected exterior divides by the Planck
energy coordinate on both sides. -/
theorem newton_shell_normalization (c : Constants) {a e L r : ℝ}
    (ha : 0 < a) (he : 0 < e) (hL : 0 < L) (hr : 0 < r) (R : ℝ) :
    let u := L/r * e
    r/L * movingOrderedWaitTaylorMassProfile c a u ^ 2 * (u^2 * (L/r * R)) =
      AnnularFrame.chi (L*e/(c.mass*a)/r) ^ 2 * (c.mass^2*R) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  intro u
  have hu : u/c.mass/a = L*e/(c.mass*a)/r := by dsimp only [u]; field_simp
  rw [movingOrderedWaitTaylorMassProfile,hu]
  dsimp only [u]
  field_simp

/-- Exact square partition over the finite near list used at the opening. -/
theorem newton_near_partition {E a : ℝ} (ha : 0 < a) (hE : 2*a ≤ E)
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔ E/4 ≤ a*scale i ∧ a*scale i ≤ 4*E) :
    ∑ i ∈ I, AnnularFrame.chi (E/a/scale i)^2 = 1 := by
  have h := AnnularFrame.dyadic_squares 0 (E/a) (by simpa only [zero_add,pow_one,le_div_iff₀ ha] using hE)
  simp only [Nat.zero_le, ite_true] at h
  refine Eq.trans ?_ h
  symm
  apply tsum_eq_sum
  intro i hi
  have hr : 0 < scale i := by unfold scale; positivity
  change AnnularFrame.chi (E/a/scale i)^2 = 0
  suffices hz : AnnularFrame.chi (E/a/scale i) = 0 by rw [hz]; norm_num
  by_contra hn
  obtain ⟨hl,hu⟩ := AnnularFrame.chi_support (subset_tsupport _ hn)
  rw [div_div] at hl hu
  have h₁ := (lt_div_iff₀ (mul_pos ha hr)).mp hl
  have h₂ := (div_lt_iff₀ (mul_pos ha hr)).mp hu
  exact hi ((hI i).mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩)

/-- Evaluate the leading expression with the physical dilation law
`R(x_s) = R(x)/s` and active factors equal to one. -/
theorem newton_dyadic_normalization (c : Constants) {a e L : ℝ}
    (ha : 0 < a) (he : 0 < e) (hL : 0 < L) (hE : 2*(c.mass*a) ≤ L*e)
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔ L*e/4 ≤ c.mass*a*scale i ∧ c.mass*a*scale i ≤ 4*(L*e))
    (R : ℝ) :
    (∑ i ∈ I, let r := scale i
              let u := L/r * e
              r/L * movingOrderedWaitTaylorMassProfile c a u ^ 2 * (u^2 * (L/r * R))) =
      c.mass^2 * R := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  calc
    _ = ∑ i ∈ I, AnnularFrame.chi (L*e/(c.mass*a)/scale i)^2 * (c.mass^2*R) :=
      Finset.sum_congr rfl fun i _ => newton_shell_normalization c ha he hL
        (by unfold scale; positivity) R
    _ = _ := by rw [← Finset.sum_mul, newton_near_partition (mul_pos hm ha) hE I hI, one_mul]

end QG.Scalar.Fields
